import MyMathProject.TopologyPilot.HKPolygonBoundary
import MyMathProject.TopologyPilot.HKDiskBase

/-! # Complex and horizontal Euclidean disks

The explicit identification takes z to (Re z, Im z, 0). Its restriction to
the circle and its inverse are available as both pointwise and set lemmas.
-/

noncomputable section
namespace HKPlaneDisc
open HKPolygon Set Topology

/-- The complex coordinate plane in Euclidean three-space. -/
def horizontal : ℂ →ₗᵢ[ℝ] HKDisk.E where
  toFun z := !₂[z.re, z.im, 0]
  map_add' z w := by
    ext i
    fin_cases i <;> simp
  map_smul' r z := by
    ext i
    fin_cases i <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply]
    simp [Fin.sum_univ_succ, sq]

@[simp] theorem horizontal_zero (z : ℂ) : horizontal z 0 = z.re := rfl
@[simp] theorem horizontal_one (z : ℂ) : horizontal z 1 = z.im := rfl
@[simp] theorem horizontal_two (z : ℂ) : horizontal z 2 = 0 := rfl

/-- Read the first two real coordinates as a complex number. -/
def readXY (x : HKDisk.E) : ℂ := Complex.equivRealProdCLM.symm (x 0, x 1)

@[simp] theorem readXY_horizontal (z : ℂ) : readXY (horizontal z) = z :=
  Complex.equivRealProdCLM.symm_apply_apply z

theorem horizontal_readXY {x : HKDisk.E} (hx : x 2 = 0) : horizontal (readXY x) = x := by
  ext i
  fin_cases i <;> simp [readXY,hx]

private def diskEquiv : Disk ≃ ↥HKDisk.disk where
  toFun z := ⟨horizontal z, by
    have hz : ‖(z : ℂ)‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    exact ⟨(horizontal.norm_map _).trans_le hz, horizontal_two _⟩⟩
  invFun x := ⟨readXY x, by
    rw [Metric.mem_closedBall, dist_zero_right, ← horizontal.norm_map, horizontal_readXY x.2.2]
    exact x.2.1⟩
  left_inv z := Subtype.ext (readXY_horizontal z)
  right_inv x := Subtype.ext (horizontal_readXY x.2.2)

/-- Explicit homeomorphism from the complex unit disk to the horizontal disk. -/
def homeo : Disk ≃ₜ ↥HKDisk.disk :=
  Continuous.homeoOfEquivCompactToT2 (f := diskEquiv)
    ((horizontal.continuous.comp continuous_subtype_val).subtype_mk _)

@[simp] theorem homeo_val (z : Disk) : (homeo z : HKDisk.E) = horizontal z := rfl

@[simp] theorem homeo_symm_val (x : ↥HKDisk.disk) : (homeo.symm x : ℂ) = readXY x := rfl

@[simp] theorem mem_rim_iff (z : Disk) : homeo z ∈ HKDisk.rim ↔ z ∈ outer := by
  change ‖horizontal z‖ = 1 ∧ horizontal z 2 = 0 ↔ ‖(z : ℂ)‖ = 1
  simp

@[simp] theorem mem_outer_iff (x : ↥HKDisk.disk) : homeo.symm x ∈ outer ↔ x ∈ HKDisk.rim := by
  rw [← mem_rim_iff, homeo.apply_symm_apply]

theorem image_outer : homeo '' outer = HKDisk.rim := by
  ext x
  rw [homeo.image_eq_preimage_symm, Set.mem_preimage, mem_outer_iff]

theorem symm_image_rim : homeo.symm '' HKDisk.rim = outer := by
  rw [← image_outer, image_image]
  simp

/-- A disk parametrized in complex coordinates gives the horizontal-disk
witness expected by the ambient-isotopy statements. -/
theorem boundsDisk {K : Set HKDisk.E} {g : Disk → HKDisk.E}
    (hg : IsEmbedding g) (hK : g '' outer = K) : HKDisk.BoundsDisk K := by
  refine ⟨g ∘ homeo.symm, hg.comp homeo.symm.isEmbedding, ?_⟩
  rw [Set.image_comp, symm_image_rim, hK]

end HKPlaneDisc
