import MyMathProject.TopologyPilot.HKPolygonJoin
import MyMathProject.TopologyPilot.HKPolygonOrient

/-! # Merging two labelled faces

A chosen label occurring once in each face becomes an interior seam.
All other labelled sides survive with their exact parameter values.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E V : Type} [DecidableEq E]
  {f : Dart E → V} {w v u p q : List (Dart E)} {e : E}

/-- Two closed faces, reparametrized as subsets of one new face. -/
structure Joint (w v u : List (Dart E)) (e : E) (A B : Disk → Disk) : Prop where
  continuous_left : Continuous A
  continuous_right : Continuous B
  injective_left : Injective A
  injective_right : Injective B
  covers : ∀ z, (∃ x, A x = z) ∨ ∃ y, B y = z
  cross : ∀ x y, A x = B y → ∃ t, x ∈ sides w e t ∧ y ∈ sides v e t
  removed : ∀ t, ∃ z, A '' sides w e t = {z} ∧ B '' sides v e t = {z}
  kept : ∀ a, a ≠ e → ∀ t, A '' sides w a t ∪ B '' sides v a t = sides u a t

private theorem last_points (h : e ∉ labels p) (b : Bool) (t : unitInterval) :
    sides (p ++ [(e,b)]) e t = {mark (p.length + 1) (p.length + read b t)} := by
  simp [sides, points_append, points, points_empty h]

private theorem prior_points {a : E} (h : a ≠ e) (p : List (Dart E)) (b : Bool)
    (t : unitInterval) : sides (p ++ [(e,b)]) a t = points (p.length + 1) a t 0 p := by
  simp [sides, points_append, points, Ne.symm h]

private theorem normal_joint (hp : e ∉ labels p) (hq : e ∉ labels q)
    {A B : Disk → Disk} (h : Joined p.length q.length A B) :
    Joint (p ++ [(e,true)]) (q ++ [(e,false)]) (p ++ q) e A B := by
  refine ⟨h.continuous_left, h.continuous_right, h.injective_left, h.injective_right,
    h.covers, ?_, ?_, ?_⟩
  · intro x y he
    obtain ⟨t,hx,hy⟩ := h.cross x y he
    exact ⟨t, by rw [last_points hp]; exact hx, by rw [last_points hq]; exact hy⟩
  · intro t
    rw [last_points hp, last_points hq, image_singleton, image_singleton]
    exact ⟨_,rfl,congrArg singleton (h.seam t).symm⟩
  · intro a ha t
    rw [prior_points ha, prior_points ha]
    have hp' : A '' points (p.length + 1) a t 0 p =
        points (p.length + q.length : ℝ) a t 0 p := by
      apply image_points
      simpa only [zero_add] using h.left_marks
    have hq' : B '' points (q.length + 1) a t 0 q =
        points (p.length + q.length : ℝ) a t p.length q := by
      apply image_points
      simpa only [zero_add] using h.right_marks
    rw [hp', hq', sides, List.length_append, Nat.cast_add, points_append, zero_add]

private theorem Joint.reparametrize {A B : Disk → Disk} (h : Joint p q u e A B)
    {L R : Disk ≃ₜ Disk} (hL : ∀ a t, L '' sides w a t = sides p a t)
    (hR : ∀ a t, R '' sides v a t = sides q a t) :
    Joint w v u e (A ∘ L) (B ∘ R) := by
  refine ⟨h.continuous_left.comp L.continuous, h.continuous_right.comp R.continuous,
    h.injective_left.comp L.injective, h.injective_right.comp R.injective, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases h.covers z with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · exact Or.inl ⟨L.symm x, by simp⟩
    · exact Or.inr ⟨R.symm y, by simp⟩
  · intro x y he
    obtain ⟨t,hx,hy⟩ := h.cross _ _ he
    rw [← hL, L.injective.mem_set_image] at hx
    rw [← hR, R.injective.mem_set_image] at hy
    exact ⟨t,hx,hy⟩
  · intro t
    simp only [Set.image_comp, hL, hR]
    exact h.removed t
  · intro a ha t
    simp only [Set.image_comp, hL, hR]
    exact h.kept a ha t

variable [DecidableEq V]

/-- Data retained after deleting the shared side e from two faces. -/
structure Merged (f : Dart E → V) (w v u : List (Dart E)) (e : E) : Prop where
  closed : Closed f u
  length : 3 ≤ u.length
  counts : ∀ a, (labels w).count a + (labels v).count a =
    (labels u).count a + if a = e then 2 else 0
  vertices : (w.map f).toFinset ∪ (v.map f).toFinset = (u.map f).toFinset
  joint : ∃ A B, Joint w v u e A B

omit [DecidableEq E] in
private theorem Walk.starts {s t : V} (h : Walk f s p t) (hl : 0 < p.length) :
    s ∈ (p.map f).toFinset := by
  cases p with
  | nil => simp at hl
  | cons a p => simp [h.1]

theorem merge_faces (hw : Closed f w) (hv : Closed f v)
    (lw : 3 ≤ w.length) (lv : 3 ≤ v.length)
    (ew : e ∈ labels w) (ev : e ∈ labels v)
    (hp : (labels w).count e + (labels v).count e ≤ 2) :
    ∃ u, Merged f w v u e := by
  obtain ⟨p,l⟩ := last_side hw (d := (e,true)) ew
  obtain ⟨q,r⟩ := last_side hv (d := (e,false)) ev
  have lp := l.len
  have lq := r.len
  have ppos : 0 < p.length := by omega
  have qpos : 0 < q.length := by omega
  have hl : Walk f (f (e,false)) p (f (e,true)) := l.path
  have hr : Walk f (f (e,true)) q (f (e,false)) := r.path
  refine ⟨p ++ q, ⟨_,walk_append.mpr ⟨_,hl,hr⟩⟩, by rw [List.length_append]; omega,
    ?_, ?_, ?_⟩
  · intro a
    rw [l.counts, r.counts, labels_append, List.count_append]
    by_cases ha : a = e <;> simp only [ha, ↓reduceIte] <;> omega
  · rw [l.verts, r.verts, List.map_append, List.toFinset_append]
    have h₁ := hl.starts ppos
    have h₂ := hr.starts qpos
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | h) | (rfl | h))
      · exact Or.inr h₂
      · exact Or.inl h
      · exact Or.inl h₁
      · exact Or.inr h
    · exact fun h => h.imp Or.inr Or.inr
  · rw [l.counts, r.counts] at hp
    simp only [↓reduceIte] at hp
    have ep : e ∉ labels p := List.count_eq_zero.mp (by omega)
    have eq : e ∉ labels q := List.count_eq_zero.mp (by omega)
    obtain ⟨A,B,h⟩ := exists_join (by exact_mod_cast ppos : (0:ℝ) < p.length)
      (by exact_mod_cast qpos : (0:ℝ) < q.length)
    obtain ⟨L,hL⟩ := l.chart
    obtain ⟨R,hR⟩ := r.chart
    exact ⟨_,_,(normal_joint ep eq h).reparametrize hL hR⟩

end HKPolygon
