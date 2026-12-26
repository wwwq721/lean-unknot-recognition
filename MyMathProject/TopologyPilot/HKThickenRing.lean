import MyMathProject.TopologyPilot.HKThickenBase

/-!
# A radial embedding along the boundary of a relative product

On the ring outside the square, the radius in the normal disk decreases
from r to r / 2. The angular coordinates come from the product on the rim.
-/
noncomputable section
namespace HKThicken
open Set Metric Topology HKRim HKSpace HKDisk.Tube HKExterior
open scoped Classical

variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {P : Z → S3}

theorem angles (hr : 0 < r) (he : solid r ⊆ e.source)
    (cp : ContinuousOn P box)
    (proper : ∀ z ∈ box, P z ∈ frontier (exterior e r) ↔ z.1 ∈ sphere 0 1) :
    ∃ A : Z → T, ContinuousOn A ringSet ∧
      ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x) := by
  have hm (x : ringSet) : P (foot x.val) ∈ frontier (exterior e r) :=
    (proper _ (band_box (foot_mem x.property))).mpr (foot_mem x.property).1
  let w : ringSet → Wall e r := fun x => ⟨P (foot x.val),hm x⟩
  have cw : Continuous w :=
    (continuousOn_iff_continuous_domRestrict.mp
      (cp.comp foot_cont (fun _ h => band_box (foot_mem h)))).subtype_mk _
  let a := (shellHomeo hr he).symm ∘ w
  let A : Z → T := fun x => if h : x ∈ ringSet then a ⟨x,h⟩ else (1,1)
  have eq (x : ringSet) : A x.val = a x := by simp [A,x.property]
  refine ⟨A,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · rw [show ringSet.domRestrict A = a from funext eq]
    exact (shellHomeo hr he).symm.continuous.comp cw
  · intro x hx
    rw [eq ⟨x,hx⟩]
    exact congrArg Subtype.val ((shellHomeo hr he).apply_symm_apply (w ⟨x,hx⟩))

def rad (r : ℝ) (x : Z) := (2 - ‖x.1‖) * r
def ray (e : OpenPartialHomeomorph X S3) (r : ℝ) (A : Z → T) (x : Z) :=
  e (atRadius (rad r x) (A x))

theorem rad_pos (hr : 0 < r) {x : Z} (hx : x ∈ ringSet) : 0 < rad r x :=
  mul_pos (by linarith [ring_norm hx]) hr

theorem rad_le (hr : 0 < r) {x : Z} (hx : x ∈ ringSet) : rad r x ≤ r := by
  have h : 1 ≤ ‖x.1‖ := hx.1
  exact mul_le_of_le_one_left hr.le (by linarith)

theorem lvl_norm {s : ℝ} (hs : 0 < s) (z : T) : ‖(atRadius s z).2‖ = s := by
  simp [atRadius,abs_of_pos hs]

theorem lvl_inj {s : ℝ} (hs : 0 < s) : Function.Injective (atRadius s) := by
  intro a b h
  have eq : s • (a.2 : ℂ) = s • (b.2 : ℂ) := congrArg Prod.snd h
  exact Prod.ext (congrArg (Prod.fst : X → Circle) h)
    (Circle.ext (smul_right_injective ℂ hs.ne' eq))

theorem rad_source (hr : 0 < r) (he : solid r ⊆ e.source)
    (A : Z → T) {x : Z} (hx : x ∈ ringSet) : atRadius (rad r x) (A x) ∈ e.source :=
  he (solid_norm.mpr ((lvl_norm (rad_pos hr hx) (A x)).le.trans (rad_le hr hx)))

variable {A : Z → T}

theorem ray_cont (hr : 0 < r) (he : solid r ⊆ e.source)
    (ca : ContinuousOn A ringSet) : ContinuousOn (ray e r A) ringSet := by
  let g : Z → X := fun x => atRadius (rad r x) (A x)
  have cg : ContinuousOn g ringSet := by
    have cr : Continuous (rad r) := by unfold rad; fun_prop
    have cs : ContinuousOn (fun x => ((A x).2 : ℂ)) ringSet :=
      continuous_subtype_val.comp_continuousOn ca.snd
    exact ca.fst.prodMk (cr.continuousOn.smul cs)
  exact e.continuousOn.comp cg (fun _ h => rad_source hr he A h)

theorem ray_inj (hr : 0 < r) (he : solid r ⊆ e.source)
    (inj : InjOn P box)
    (ha : ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x)) :
    InjOn (ray e r A) ringSet := by
  intro x hx y hy h
  have eq := e.injOn (rad_source hr he A hx) (rad_source hr he A hy) h
  have hρ : rad r x = rad r y := by
    rw [← lvl_norm (rad_pos hr hx) (A x),← lvl_norm (rad_pos hr hy) (A y)]
    exact congrArg (fun z : X => ‖z.2‖) eq
  have hn : ‖x.1‖ = ‖y.1‖ := by
    have hsub : 2 - ‖x.1‖ = 2 - ‖y.1‖ := mul_right_cancel₀ hr.ne' hρ
    linarith
  rw [hρ] at eq
  apply foot_ext hy hn
  apply inj (band_box (foot_mem hx)) (band_box (foot_mem hy))
  rw [← ha x hx,← ha y hy,lvl_inj (rad_pos hr hy) eq]

theorem ray_cross (hr : 0 < r) (_he : solid r ⊆ e.source)
    {x : Z} (hx : x ∈ ringSet) (hy : ray e r A x ∈ exterior e r) : ‖x.1‖ = 1 := by
  apply le_antisymm _ hx.1
  by_contra! h
  have lt : rad r x < r := mul_lt_of_lt_one_left hr (by linarith)
  exact hy ⟨atRadius (rad r x) (A x),
    (inside_iff _).mpr ((lvl_norm (rad_pos hr hx) _).trans_lt lt),rfl⟩

theorem ray_unit (ha : ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x))
    {x : Z} (hx : x ∈ ringSet) (hn : ‖x.1‖ = 1) : ray e r A x = P x := by
  have hρ : rad r x = r := by norm_num [rad,hn]
  rw [ray,hρ,ha x hx,foot_unit hn]

theorem glue (hr : 0 < r) (he : solid r ⊆ e.source)
    (cp : ContinuousOn P box) (inj : InjOn P box)
    (sub : MapsTo P box (exterior e r))
    (ca : ContinuousOn A ringSet)
    (ha : ∀ x ∈ ringSet, e (atRadius r (A x)) = P (foot x)) :
    ∃ F : Z → S3, ContinuousOn F bigBox ∧ InjOn F bigBox ∧
      EqOn F P box ∧ EqOn F (ray e r A) ringSet := by
  let F : Z → S3 := fun x => if ‖x.1‖ ≤ 1 then P x else ray e r A x
  have hb : EqOn F P box := fun _ hx => ite_eq_left (box_norm hx)
  have hs : EqOn F (ray e r A) ringSet := by
    intro x hx
    by_cases h : ‖x.1‖ ≤ 1
    · exact (ite_eq_left h).trans (ray_unit ha hx (le_antisymm h hx.1)).symm
    · exact ite_eq_right h
  refine ⟨F,(cp.congr hb).union_of_isClosed ((ray_cont hr he ca).congr hs)
    compact_box.isClosed compact_ring.isClosed,?_,hb,hs⟩
  have cross {x y : Z} (hx : x ∈ box) (hy : y ∈ ringSet) (eq : F x = F y) : x = y := by
    rw [hb hx,hs hy] at eq
    have hn := ray_cross hr he hy (eq ▸ sub hx)
    exact inj hx (box_of_ring hy hn) (eq.trans (ray_unit ha hy hn))
  rintro x (hx|hx) y (hy|hy) eq
  · rw [hb hx,hb hy] at eq
    exact inj hx hy eq
  · exact cross hx hy eq
  · exact (cross hy hx eq.symm).symm
  · rw [hs hx,hs hy] at eq
    exact ray_inj hr he inj ha hx hy eq

end HKThicken
end
