import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! A small Lipschitz displacement is realized by an ambient isotopy.
    Its inverse varies continuously by the quantitative fixed point estimate.
    The local version extends a displacement in finite dimension. -/

noncomputable section
namespace HKDisk.Perturb

open Set Metric Topology
open scoped NNReal

variable {c : ℝ≥0} {g : E → E} (hc : c < 1) (hg : LipschitzWith c g)

include hc hg in
theorem bound (t : unitInterval) (y : E) :
    ContractingWith c (fun z => y - (t : ℝ) • g z) := by
  refine ⟨hc, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro z w
  rw [dist_sub_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg t.property.1, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg t.property.2).trans (hg.dist_le_mul z w)

def back (hc : c < 1) (hg : LipschitzWith c g) (t : unitInterval) (y : E) :=
  ContractingWith.fixedPoint _ (bound hc hg t y)

include hc hg in
theorem back_cont :
    Continuous (fun p : unitInterval × E => back hc hg p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let x := back hc hg p.1 p.2
  have eq : p.2 - (p.1 : ℝ) • g x = x := (bound hc hg p.1 p.2).fixedPoint_isFixedPt
  let err (q : unitInterval × E) := dist x (q.2 - (q.1 : ℝ) • g x) / (1 - (c : ℝ))
  have cont : Continuous err :=
    (continuous_const.dist (continuous_snd.sub
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const))).div_const _
  have zero : err p = 0 := by simp only [err, eq, dist_self, zero_div]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Filter.Tendsto err (𝓝 p) (𝓝 0) by rw [← zero]; exact cont.continuousAt)
  refine .of_forall fun q => ?_
  change dist (back hc hg q.1 q.2) x ≤ err q
  rw [dist_comm]
  exact (bound hc hg q.1 q.2).dist_fixedPoint_le x

def step (hc : c < 1) (hg : LipschitzWith c g) (t : unitInterval) : E ≃ₜ E where
  toFun x := x + (t : ℝ) • g x
  invFun := back hc hg t
  left_inv x := ((bound hc hg t _).fixedPoint_unique
    (x := x) (show x + (t : ℝ) • g x - (t : ℝ) • g x = x by rw [add_sub_cancel_right])).symm
  right_inv y := eq_sub_iff_add_eq.mp
    (show back hc hg t y = y - (t : ℝ) • g (back hc hg t y) from
      (bound hc hg t y).fixedPoint_isFixedPt.symm)
  continuous_toFun :=
    continuous_id.add ((continuous_const (y := (t : ℝ))).smul hg.continuous)
  continuous_invFun := (back_cont hc hg).comp ((continuous_const (y := t)).prodMk continuous_id)

include hc hg in
theorem image (K : Set E) : Ambient K ((fun x => x + g x) '' K) := by
  refine ⟨step hc hg, ?_, back_cont hc hg, ?_, ?_⟩
  · change Continuous (fun p : unitInterval × E => p.2 + (p.1 : ℝ) • g p.2)
    exact continuous_snd.add
      ((continuous_subtype_val.comp continuous_fst).smul (hg.continuous.comp continuous_snd))
  · apply Homeomorph.ext
    intro x
    change x + ((0 : unitInterval) : ℝ) • g x = x
    simp
  · apply image_congr
    intro x _
    change x + ((1 : unitInterval) : ℝ) • g x = x + g x
    simp

/-- Strict derivative equal to the identity at the origin suffices.
    The value of the map there can be arbitrary. -/
theorem near_id {f : E → E} (hf : HasStrictFDerivAt f (ContinuousLinearMap.id ℝ E) 0) :
    ∃ U ∈ 𝓝 (0 : E), ∀ K : Set E, K ⊆ U → Ambient K (f '' K) := by
  let C := lipschitzExtensionConstant E
  have hC : 0 < C := lipschitzExtensionConstant_pos E
  let d := C⁻¹ / 2
  have hd : 0 < d := div_pos (inv_pos.mpr hC) (by norm_num)
  obtain ⟨U, hU, hu⟩ := hf.approximates_deriv_on_nhds (Or.inr hd)
  obtain ⟨g, hg, eq⟩ := hu.lipschitzOnWith.extend_finite_dimension
  have hl : C * d < 1 := by
    unfold d
    rw [← mul_div_assoc, mul_inv_cancel₀ hC.ne']
    norm_num
  refine ⟨U, hU, fun K hK => ?_⟩
  have he : (fun x => x + g x) '' K = f '' K := by
    apply image_congr
    intro x hx
    have h : f x - x = g x := eq (hK hx)
    rw [← h, add_sub_cancel]
  rw [← he]
  exact image hl hg K

end HKDisk.Perturb

