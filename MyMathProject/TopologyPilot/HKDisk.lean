import MyMathProject.TopologyPilot.HKDiskThin
import MyMathProject.TopologyPilot.HKDiskPerturb
import MyMathProject.TopologyPilot.HKDiskMatrix
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# An ambient-unknot criterion from a disk with coordinates

The boundary is an unoriented subset of Euclidean three-space. A chart
must contain the **whole closed disk**, but need not be globally defined.
Its restriction to the disk is required to be regular only at the center.
No ambient extension of the chart or its restriction is part of the input.

* `regularDisk_ambient` gives the sufficient condition.
* `Ambient.chartedDisk` and `Ambient.boundsDisk` give necessary conditions.
* The unqualified converse from an arbitrary embedded disk is not asserted.
-/

noncomputable section
namespace HKDisk

open Set Metric Topology

/-- One three-dimensional coordinate neighborhood of a spanning disk. -/
def ChartedDisk (K : Set E) : Prop :=
  ∃ e : OpenPartialHomeomorph E E, disk ⊆ e.source ∧ e '' standard = K

/-- Only the on-disk germ matters. The routine extension in the transverse
    direction is allowed to differ from the given chart away from the disk. -/
def RegularCenter (e : E → E) : Prop :=
  ∃ (f : E → E) (A : E ≃L[ℝ] E), HasStrictFDerivAt f A.toContinuousLinearMap 0 ∧
    ∀ᶠ x in 𝓝 (0 : E), x ∈ disk → f x = e x

/-- A charted disk with a regular germ in the interior. -/
def RegularDisk (K : Set E) : Prop :=
  ∃ e : OpenPartialHomeomorph E E, disk ⊆ e.source ∧ e '' standard = K ∧ RegularCenter e

theorem Ambient.chartedDisk {K : Set E} (h : Ambient K standard) : ChartedDisk K := by
  obtain ⟨e, he⟩ := h.symm.homeomorph
  exact ⟨e.toOpenPartialHomeomorph, fun _ _ => trivial, he⟩

theorem ChartedDisk.boundsDisk {K : Set E} (h : ChartedDisk K) : BoundsDisk K := by
  obtain ⟨e, sub, rfl⟩ := h
  let f : disk → E := fun x => e x
  have c : Continuous f := e.continuousOn.comp_continuous continuous_subtype_val
    (fun x => sub x.property)
  have inj : Function.Injective f := by
    intro x y heq
    exact Subtype.ext (e.injOn (sub x.property) (sub y.property) heq)
  have kc : IsCompact disk := by
    have hs : IsClosed disk :=
      (isClosed_le continuous_norm continuous_const).inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const)
    exact (isCompact_closedBall (0 : E) 1).of_isClosed_subset hs (fun x hx => by
      rw [mem_closedBall, dist_zero_right]; exact hx.1)
  let _ : CompactSpace disk := isCompact_iff_compactSpace.mp kc
  refine ⟨f, (c.isClosedEmbedding inj).isEmbedding, ?_⟩
  rw [← val_image_rim, image_image]

theorem RegularDisk.chartedDisk {K : Set E} (h : RegularDisk K) : ChartedDisk K := by
  obtain ⟨e, hs, hi, _⟩ := h
  exact ⟨e, hs, hi⟩

/-- After normalizing the derivative, one Lipschitz extension works on a
    full neighborhood and hence simultaneously on all smaller circles. -/
theorem Perturb.near_linear {f : E → E} {A : E ≃L[ℝ] E}
    (hf : HasStrictFDerivAt f A.toContinuousLinearMap 0) :
    ∃ U ∈ 𝓝 (0 : E), ∀ K : Set E, K ⊆ U → Ambient (A '' K) (f '' K) := by
  have h := A.symm.hasStrictFDerivAt.comp (0 : E) hf
  have eq : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by
    ext x i
    simp
  rw [eq] at h
  obtain ⟨U, hu, hit⟩ := Perturb.near_id h
  refine ⟨U, hu, fun K hk => ?_⟩
  have g := (hit K hk).conj A.toHomeomorph
  rw [image_image] at g
  simpa only [ContinuousLinearEquiv.coe_toHomeomorph, A.apply_symm_apply] using g

theorem standard_circle {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Ambient standard (circle r) := by
  have h := Chart.shrink (e := OpenPartialHomeomorph.refl E) (fun _ _ => trivial) hr hr'
  change Ambient (id '' standard) (id '' circle r) at h
  simpa using h

/-- The disk contracts to a small circle inside its one chart. At a regular
    center that circle can be straightened globally by a small perturbation. -/
theorem regularDisk_ambient {K : Set E} (h : RegularDisk K) : Ambient K standard := by
  obtain ⟨e, sub, rfl, f, A, hf, he⟩ := h
  obtain ⟨U, hu, hit⟩ := Perturb.near_linear hf
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hu he)
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (half_pos hε) zero_lt_one
  have hr' : r ≤ 1 := min_le_right _ _
  have inU : circle r ⊆ U ∩ {x | x ∈ disk → f x = e x} := by
    intro x hx
    apply hsub
    rw [mem_ball, dist_zero_right, circle_norm hr hx]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have eq : f '' circle r = e '' circle r :=
    image_congr fun _ hx => (inU hx).2 (circle_in_disk hr hr' hx)
  have core := hit (circle r) (fun _ hx => (inU hx).1)
  rw [eq] at core
  have a : Ambient standard (A '' circle r) :=
    (Mat.linear A).trans ((standard_circle hr hr').conj A.toHomeomorph)
  exact (Chart.shrink sub hr hr').trans (core.symm.trans a.symm)

/-- Affine behavior on the disk near its center suffices, including a
    center in the interior of one nonsingular affine face. -/
theorem affineCenter_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    (A : E ≃L[ℝ] E) (v : E)
    (h : ∀ᶠ x in 𝓝 (0 : E), x ∈ disk → A x + v = e x) :
    Ambient (e '' standard) standard :=
  regularDisk_ambient ⟨e, sub, rfl, fun x => A x + v, A, A.hasStrictFDerivAt.add_const v, h⟩

/-- An invertible derivative of a C¹ chart is needed at just one point. -/
theorem smoothCenter_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    (A : E ≃L[ℝ] E) (c : ContDiffAt ℝ 1 e 0)
    (ha : HasFDerivAt e A.toContinuousLinearMap 0) :
    Ambient (e '' standard) standard :=
  regularDisk_ambient ⟨e, sub, rfl, e, A, c.hasStrictFDerivAt' ha one_ne_zero,
    .of_forall fun _ _ => rfl⟩

end HKDisk

