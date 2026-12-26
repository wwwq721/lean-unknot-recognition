import MyMathProject.TopologyPilot.HKDiskInterior
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A criterion stated on the two-dimensional parameter plane.
    Only one regular patch on the disk is used. The chart may have no
    transverse differentiability at all. In the affine case injectivity
    of the chart forces the linear part to have rank two. -/

noncomputable section
namespace HKDisk

open Set Metric Topology

/-- The parameter plane, with its induced Euclidean structure. -/
def plane : Submodule ℝ E where
  carrier := {x | x 2 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x 2 = 0 at hx
    change y 2 = 0 at hy
    change (x + y) 2 = 0
    simp [hx, hy]
  smul_mem' := by
    intro a x hx
    change x 2 = 0 at hx
    change (a • x) 2 = 0
    simp [hx]

/-- A geometric condition on the disk itself, independent of how the
    chosen coordinates act in transverse directions. -/
def PlanePatch (e : E → E) (p : plane) : Prop :=
  ∃ B : plane →L[ℝ] E, Function.Injective B ∧
    HasStrictFDerivAt (fun x : plane => e x) B p

theorem planePatch_regularAt {e : E → E} {p : plane} (h : PlanePatch e p) :
    RegularAt e p := by
  obtain ⟨B, inj, dh⟩ := h
  let i := LinearEquiv.ofInjective B.toLinearMap inj
  obtain ⟨A', hA⟩ := Submodule.exists_linearEquiv_restrict_eq i
  let A := A'.toContinuousLinearEquiv
  have eqA (x : plane) : B x = A x := hA x
  let P : E →L[ℝ] plane := plane.orthogonalProjectionOnto
  have eqP (x : plane) : P x = x := by simp [P]
  let T := A.toContinuousLinearMap - B.comp P
  let f (x : E) := e (P x) + T x
  refine ⟨f, A, ?_, ?_⟩
  · have h₁ : HasStrictFDerivAt (fun x : plane => e x) B (P p) := by rw [eqP]; exact dh
    have h₂ := (h₁.comp (p : E) P.hasStrictFDerivAt).add T.hasStrictFDerivAt
    exact h₂.congr_fderiv (by unfold T; abel)
  · refine .of_forall fun x hx => ?_
    let z : plane := ⟨x, hx.2⟩
    change e (P z) + (A z - B (P z)) = e z
    rw [eqP, eqA, sub_self, add_zero]

theorem regularAt_planePatch {e : E → E} {p : plane} (hp : ‖p‖ < 1)
    (h : RegularAt e p) : PlanePatch e p := by
  obtain ⟨f, A, dh, eq⟩ := h
  refine ⟨A.toContinuousLinearMap.comp plane.subtypeL,
    A.injective.comp (Subtype.val_injective), ?_⟩
  refine (dh.comp p plane.subtypeL.hasStrictFDerivAt).congr_of_eventuallyEq ?_
  have he := (continuous_subtype_val (p := fun x => x ∈ plane)).continuousAt (x := p)
  filter_upwards [he.eventually eq, (isOpen_lt continuous_norm continuous_const).mem_nhds hp]
    with x hx hn
  exact hx ⟨le_of_lt hn, x.property⟩

theorem planePatch_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : plane} (hp : ‖p‖ < 1) (h : PlanePatch e p) :
    Ambient (e '' standard) standard :=
  regularAt_ambient sub (p := p) hp p.property (planePatch_regularAt h)

theorem smoothDisk_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : plane} (hp : ‖p‖ < 1) (c : ContDiffAt ℝ 1 (fun x : plane => e x) p)
    (inj : Function.Injective (fderiv ℝ (fun x : plane => e x) p)) :
    Ambient (e '' standard) standard :=
  planePatch_ambient sub hp ⟨_, inj, c.hasStrictFDerivAt one_ne_zero⟩

/-- On an affine patch, local injectivity of the chart forces its affine
    part to have no kernel. This makes a rank certificate unnecessary. -/
theorem affinePatch_injective {e : OpenPartialHomeomorph E E} {p : plane}
    (hp : (p : E) ∈ e.source) {B : plane →L[ℝ] E} {v : E}
    (h : ∀ᶠ x : plane in 𝓝 p, B x + v = e x) : Function.Injective B := by
  intro x y hxy
  have around : ∀ᶠ x : plane in 𝓝 p, (x : E) ∈ e.source ∧ B x + v = e x :=
    ((continuous_subtype_val.continuousAt (x := p)).eventually
      (e.open_source.eventually_mem hp)).and h
  have near (z : plane) : ∀ᶠ t : ℝ in 𝓝 0,
      ((p + t • z : plane) : E) ∈ e.source ∧ B (p + t • z) + v = e (p + t • z : plane) := by
    have ct : Continuous (fun t : ℝ => p + t • z) := by fun_prop
    have ht : Filter.Tendsto (fun t : ℝ => p + t • z) (𝓝 0) (𝓝 p) := by
      simpa using ct.tendsto 0
    exact ht.eventually around
  have nz : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t, ht, ⟨hx, ex⟩, hy, ey⟩ :=
    (nz.and (((near x).and (near y)).filter_mono nhdsWithin_le_nhds)).exists
  have same : p + t • x = p + t • y := by
    apply Subtype.ext
    apply e.injOn hx hy
    rw [← ex, ← ey, map_add, map_add, map_smul, map_smul, hxy]
  exact smul_right_injective plane ht (add_left_cancel same)

/-- Any one affine patch in the interior suffices. This includes a point
    in the interior of a linear face of a polygonal disk parametrization. -/
theorem affineDisk_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : plane} (hp : ‖p‖ < 1) (B : plane →L[ℝ] E) (v : E)
    (h : ∀ᶠ x : plane in 𝓝 p, B x + v = e x) :
    Ambient (e '' standard) standard := by
  have hs : (p : E) ∈ e.source := sub ⟨hp.le, p.property⟩
  exact planePatch_ambient sub hp ⟨B, affinePatch_injective hs h,
    (B.hasStrictFDerivAt.add_const v).congr_of_eventuallyEq h⟩

end HKDisk

