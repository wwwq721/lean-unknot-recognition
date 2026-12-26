import MyMathProject.TopologyPilot.HKPolygonSides

/-!
# Transporting side identifications through a quotient

Each label and its local parameter specify a set of points to identify. A
first quotient can already perform some of these identifications. If the
surviving sets are exactly the prescribed sets of the new presentation, its
final quotient is homeomorphic to the original one.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Common relation for one disk and arbitrary families of disks. -/
def Rel (C : E → unitInterval → Set X) (x y : X) : Prop :=
  ∃ e t, x ∈ C e t ∧ y ∈ C e t

/-- A deleted label is permitted precisely when its image has already collapsed. -/
def Transports (C : E → unitInterval → Set X) (D : E → unitInterval → Set Y)
    (G : X → Y) : Prop :=
  ∀ e t, G '' C e t = D e t ∨ (G '' C e t).Subsingleton ∧ D e t = ∅

theorem transport_quotient {C : E → unitInterval → Set X} {D : E → unitInterval → Set Y}
    {G : X → Y} (hg : IsQuotientMap G)
    (hk : ∀ x y, G x = G y → x = y ∨ Rel C x y) (ht : Transports C D G) :
    Nonempty (Quot (Rel C) ≃ₜ Quot (Rel D)) := by
  have hf : ∀ x y, Rel C x y → Quot.mk (Rel D) (G x) = Quot.mk (Rel D) (G y) := by
    rintro x y ⟨e, t, hx, hy⟩
    have hx' := mem_image_of_mem G hx
    have hy' := mem_image_of_mem G hy
    rcases ht e t with he | ⟨hs, _⟩
    · exact Quot.sound ⟨e, t, he ▸ hx', he ▸ hy'⟩
    · exact congrArg _ (hs hx' hy')
  have hconst : ∀ x y, G x = G y → Quot.mk (Rel C) x = Quot.mk (Rel C) y := by
    intro x y h
    exact (hk x y h).elim (congrArg _) Quot.sound
  obtain ⟨g, cg, hgl⟩ := descend hg continuous_quot_mk hconst
  have hr : ∀ u v, Rel D u v → g u = g v := by
    rintro u v ⟨e, t, hu, hv⟩
    rcases ht e t with he | ⟨_, he⟩
    · rw [← he] at hu hv
      obtain ⟨x, hx, rfl⟩ := hu
      obtain ⟨y, hy, rfl⟩ := hv
      rw [hgl, hgl]
      exact Quot.sound ⟨e, t, hx, hy⟩
    · rw [he] at hu
      exact False.elim hu
  let f : Quot (Rel C) → Quot (Rel D) := Quot.lift (Quot.mk (Rel D) ∘ G) hf
  let b : Quot (Rel D) → Quot (Rel C) := Quot.lift g hr
  have hbf : LeftInverse b f := by
    intro z
    exact Quot.inductionOn z hgl
  have hfb : RightInverse b f := by
    intro z
    refine Quot.inductionOn z (fun y => ?_)
    obtain ⟨x, rfl⟩ := hg.surjective y
    change f (g (G x)) = _
    rw [hgl]
    rfl
  exact ⟨⟨⟨f, b, hbf, hfb⟩, continuous_quot_lift hf (continuous_quot_mk.comp hg.continuous),
    continuous_quot_lift hr cg⟩⟩

theorem transport_homeo {C : E → unitInterval → Set X} {D : E → unitInterval → Set Y}
    (G : X ≃ₜ Y) (ht : ∀ e t, G '' C e t = D e t) :
    Nonempty (Quot (Rel C) ≃ₜ Quot (Rel D)) :=
  transport_quotient G.isQuotientMap (fun _ _ h => Or.inl (G.injective h))
    (fun e t => Or.inl (ht e t))

variable [DecidableEq E]

theorem unpaired_disk {w : List (Dart E)} (hw : (labels w).Nodup) :
    Nonempty (Space w ≃ₜ Disk) := by
  have he : ∀ x y, Glue w x y → x = y := by
    rintro x y ⟨e, t, hx, hy⟩
    exact points_subsingleton hw w.length 0 e t hx hy
  let h : Space w → Disk := Quot.lift id he
  have hh : LeftInverse (Quot.mk (Glue w)) h := by
    intro z
    exact Quot.inductionOn z (fun _ => rfl)
  exact ⟨⟨⟨h, Quot.mk _, hh, fun _ => rfl⟩,
    continuous_quot_lift he continuous_id, continuous_quot_mk⟩⟩

theorem rotate_sides (p q : List (Dart E)) (hn : 0 < (p ++ q).length) :
    ∃ H : Disk ≃ₜ Disk, ∀ e t, H '' sides (p ++ q) e t = sides (q ++ p) e t := by
  let n : ℝ := (p ++ q).length
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  have hnq : n = (q ++ p).length := by simp [n, Nat.add_comm]
  have hnlen : n = (p.length : ℝ) + q.length := by simp [n]
  obtain ⟨H,h⟩ := exists_turn hn' q.length
  refine ⟨H, ?_⟩
  intro e t
  have h₁ : H '' points n e t 0 p = points n e t (0 + q.length) p := by
    apply image_points
    intro b hb hbp
    rw [zero_add, zero_add, h b hb (by linarith [Nat.cast_nonneg (α := ℝ) q.length])]
  have h₂ : H '' points n e t (0 + p.length) q = points n e t 0 q := by
    apply image_points
    intro b hb hbq
    rw [zero_add, zero_add, h _ (by positivity) (by linarith),
      show (q.length : ℝ) + (p.length + b) = b + n by linarith, mark_period hn'.ne']
  unfold sides
  rw [← hnq, points_append, points_append, image_union, h₁, h₂, union_comm]

theorem rotate_space (p q : List (Dart E)) (hn : 0 < (p ++ q).length) :
    Nonempty (Space (p ++ q) ≃ₜ Space (q ++ p)) := by
  obtain ⟨H, h⟩ := rotate_sides p q hn
  exact transport_homeo (C := sides (p ++ q)) (D := sides (q ++ p)) H h

end HKPolygon
