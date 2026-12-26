import MyMathProject.TopologyPilot.HKPolygonFamily
import MyMathProject.TopologyPilot.HKPolygonQuotient

/-! # Free sides and the boundary circle

For a family of labelled disks the geometric boundary data are the images
of the sides whose labels occur exactly once, endpoints included.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E F X Y Z : Type}

/-- A homeomorphism carrying one distinguished subset onto the other. -/
def Carries [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T : Set Y) : Prop :=
  ∃ H : X ≃ₜ Y, H '' S = T

section Carries

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Set X} {T : Set Y} {U : Set Z}

theorem Carries.refl (S : Set X) : Carries S S := ⟨Homeomorph.refl _, image_id _⟩

theorem Carries.trans (h : Carries S T) (g : Carries T U) : Carries S U := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨G,hG⟩ := g
  refine ⟨H.trans G, ?_⟩
  change (G ∘ H) '' S = _
  rw [Set.image_comp, hH, hG]

theorem Carries.pointwise (h : Carries S T) :
    ∃ H : X ≃ₜ Y, ∀ x, H x ∈ T ↔ x ∈ S := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H, fun x => by rw [← hH, H.injective.mem_set_image]⟩

end Carries

/-- The boundary circle of the disk, as a subset of the disk. -/
def outer : Set Disk := {z | ‖(z : ℂ)‖ = 1}

@[simp] theorem mark_mem_outer (n b : ℝ) : mark n b ∈ outer := by
  simp [outer,mark]

/-- Images of the free sides in an arbitrary quotient presentation. -/
def freeImages (C : E → unitInterval → Set X) (k : E → ℕ) : Set (Quot (Rel C)) :=
  {x | ∃ (e : E) (t : unitInterval) (y : X),
    k e = 1 ∧ y ∈ C e t ∧ Quot.mk (Rel C) y = x}

variable [DecidableEq E]

/-- The union of the images of the sides with multiplicity one. -/
def rim [Fintype F] (W : F → List (Dart E)) : Set (Realization W) :=
  {x | ∃ (e : E) (t : unitInterval) (i : F) (z : Disk),
    uses W e = 1 ∧ z ∈ sides (W i) e t ∧ Quot.mk (Gluing W) (i,z) = x}

def wordRim (w : List (Dart E)) : Set (Space w) :=
  freeImages (sides w) (fun e => (labels w).count e)

variable {w : List (Dart E)} {e : E} {t : unitInterval} {z : Disk}

theorem sides_outer (h : z ∈ sides w e t) : z ∈ outer := by
  obtain ⟨j,hj,_,rfl⟩ := mem_sides.mp h
  exact mark_mem_outer _ _

theorem sides_label (h : z ∈ sides w e t) : e ∈ labels w := by
  obtain ⟨j,hj,he,_⟩ := mem_sides.mp h
  exact List.mem_map.mpr ⟨_, List.getElem_mem hj, he⟩

private theorem covered_points (hw : 0 < w.length) (n k b : ℝ) (hb : 0 ≤ b)
    (hb' : b ≤ w.length) : ∃ e t, mark n (k+b) ∈ points n e t k w := by
  induction w generalizing k b with
  | nil => simp at hw
  | cons d w ih =>
    rw [List.length_cons, Nat.cast_succ] at hb'
    rcases le_or_gt b 1 with h | h
    · let u : unitInterval := ⟨b,hb,h⟩
      let r := if d.2 then u else unitInterval.symm u
      have hr : read d.2 r = b := by
        cases hd : d.2 <;> simp [read,r,hd,u]
      exact ⟨d.1,r,by simp [points,hr]⟩
    · have hw' : 0 < w.length := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero] at hb'
        linarith
      obtain ⟨e,t,ht⟩ := ih hw' (k+1) (b-1) (by linarith) (by linarith)
      rw [show k+1+(b-1) = k+b by ring] at ht
      exact ⟨e,t,Or.inr ht⟩

/-- The marks of any nonempty word cover precisely the circle. -/
theorem mem_outer_iff_sides (hw : 0 < w.length) :
    z ∈ outer ↔ ∃ e t, z ∈ sides w e t := by
  refine ⟨fun hz => ?_, fun ⟨_,_,h⟩ => sides_outer h⟩
  obtain ⟨⟨u,r⟩,rfl⟩ := cone_surjective 0 z
  have hr : r = 1 := Subtype.ext (by simpa [outer,cone] using hz)
  subst r
  let n : ℝ := w.length
  have hn : 0 < n := by unfold n; exact_mod_cast hw
  have h := covered_points hw n 0 (n * u) (mul_nonneg hn.le u.2.1)
    (mul_le_of_le_one_right hn.le u.2.2)
  have he : mark n (0 + n * u) = cone 0 (u,1) := by
    simp [mark,cone,mul_div_cancel_left₀ _ hn.ne']
  rw [he] at h
  exact h

/-- With no paired labels the quotient map is one-to-one, and all marks
together form the circle. -/
theorem unpaired_boundary (hw : 0 < w.length) (hn : (labels w).Nodup) :
    Carries (wordRim w) outer := by
  have he : ∀ x y, Glue w x y → x = y := by
    rintro x y ⟨e,t,hx,hy⟩
    exact points_subsingleton hn w.length 0 e t hx hy
  let h : Space w → Disk := Quot.lift id he
  have hh : LeftInverse (Quot.mk (Glue w)) h := by
    intro x
    exact Quot.inductionOn x (fun _ => rfl)
  let H : Space w ≃ₜ Disk := ⟨⟨h, Quot.mk _, hh, fun _ => rfl⟩,
    continuous_quot_lift he continuous_id, continuous_quot_mk⟩
  refine ⟨H, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨e,t,x,_,hx,rfl⟩,rfl⟩
    exact sides_outer hx
  · intro x hx
    obtain ⟨e,t,ht⟩ := (mem_outer_iff_sides hw).mp hx
    exact ⟨Quot.mk _ x,⟨e,t,x,List.count_eq_one_of_mem hn (sides_label ht),ht,rfl⟩,rfl⟩

end HKPolygon
