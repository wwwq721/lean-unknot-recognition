import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Ring

/-! A compactly supported displacement inside every meridional disk of a
    solid torus. The common contraction constant controls the inverse as
    all three parameters (time, longitude and target point) vary. -/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric
open scoped NNReal

abbrev X := Circle × ℂ
abbrev T := Circle × Circle

def solid (r : ℝ) : Set X := univ ×ˢ closedBall (0 : ℂ) r

def graph (f : Circle → ℂ) : Set X := range (fun z => (z, f z))

def core : Set X := graph (fun _ => 0)

def atRadius (r : ℝ) (p : T) : X := (p.1, r • (p.2 : ℂ))

def slope (n : ℤ) : Set T := range (fun z : Circle => (z, z ^ n))

def cut (R : ℝ) (w : ℂ) := max ((R - ‖w‖) / R) 0

variable {r R : ℝ} {u : Circle → ℂ}

theorem cut_lip (hR : 0 < R) (z w : ℂ) :
    |cut R z - cut R w| ≤ dist z w / R := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos hR, abs_sub_comm, dist_eq_norm]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z w) hR.le

def offset (R : ℝ) (u : Circle → ℂ) (t : unitInterval) (z : Circle) (w : ℂ) :=
  cut R w • ((t : ℝ) • u z)

theorem shift_cont (R : ℝ) (cu : Continuous u) :
    Continuous (fun p : unitInterval × X =>
      (p.2.1, p.2.2 + offset R u p.1 p.2.1 p.2.2)) := by
  unfold offset cut
  fun_prop

variable (hr : 0 ≤ r) (big : r < R) (hu : ∀ z, ‖u z‖ ≤ r)

include big hu in
theorem contraction (hr : 0 ≤ r) (t : unitInterval) (z : Circle) (y : ℂ) :
    ContractingWith (⟨r / R, div_nonneg hr (hr.trans big.le)⟩ : ℝ≥0)
      (fun w => y - offset R u t z w) := by
  have hR := hr.trans_lt big
  refine ⟨(div_lt_one hR).mpr big, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x w
  rw [dist_sub_left, dist_eq_norm, offset, offset, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hz : ‖(t : ℝ) • u z‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (hu z)
  refine (mul_le_mul (cut_lip hR x w) hz (norm_nonneg _) (div_nonneg dist_nonneg hR.le)).trans ?_
  change dist x w / R * r ≤ r / R * dist x w
  exact le_of_eq (by ring)

def reverse (hr : 0 ≤ r) (big : r < R) (hu : ∀ z, ‖u z‖ ≤ r)
    (t : unitInterval) (z : Circle) (y : ℂ) :=
  ContractingWith.fixedPoint _ (contraction big hu hr t z y)

theorem reverse_cont (cu : Continuous u) :
    Continuous (fun p : unitInterval × X => reverse hr big hu p.1 p.2.1 p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let w := reverse hr big hu p.1 p.2.1 p.2.2
  have eq : p.2.2 - offset R u p.1 p.2.1 w = w :=
    (contraction big hu hr p.1 p.2.1 p.2.2).fixedPoint_isFixedPt
  let err (q : unitInterval × X) := dist w (q.2.2 - offset R u q.1 q.2.1 w) / (1 - r / R)
  have cont : Continuous err := by unfold err offset; fun_prop
  have zero : err p = 0 := by simp only [err, eq, dist_self, zero_div]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (show Filter.Tendsto err (𝓝 p) (𝓝 0) by rw [← zero]; exact cont.continuousAt)
  refine .of_forall fun q => ?_
  change dist (reverse hr big hu q.1 q.2.1 q.2.2) w ≤ err q
  rw [dist_comm]
  exact (contraction big hu hr q.1 q.2.1 q.2.2).dist_fixedPoint_le w

def slide (hr : 0 ≤ r) (big : r < R) (hu : ∀ z, ‖u z‖ ≤ r)
    (cu : Continuous u) (t : unitInterval) : X ≃ₜ X where
  toFun p := (p.1, p.2 + offset R u t p.1 p.2)
  invFun p := (p.1, reverse hr big hu t p.1 p.2)
  left_inv p := Prod.ext rfl
    ((contraction big hu hr t p.1 _).fixedPoint_unique (x := p.2)
      (show p.2 + offset R u t p.1 p.2 - offset R u t p.1 p.2 = p.2 by
        rw [add_sub_cancel_right])).symm
  right_inv p := Prod.ext rfl (eq_sub_iff_add_eq.mp
    (show reverse hr big hu t p.1 p.2 = p.2 - offset R u t p.1 (reverse hr big hu t p.1 p.2)
      from (contraction big hu hr t p.1 p.2).fixedPoint_isFixedPt.symm))
  continuous_toFun := (shift_cont R cu).comp ((continuous_const (y := t)).prodMk continuous_id)
  continuous_invFun := continuous_fst.prodMk
    ((reverse_cont hr big hu cu).comp ((continuous_const (y := t)).prodMk continuous_id))

theorem slide_fixed (cu : Continuous u) (t : unitInterval) (x : X) (hx : x ∉ solid R) :
    slide hr big hu cu t x = x := by
  have norm : R < ‖x.2‖ := by simpa [solid] using hx
  have h : (R - ‖x.2‖) / R ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr norm.le) (hr.trans big.le)
  change (x.1, x.2 + offset R u t x.1 x.2) = x
  rw [offset, cut, max_eq_right h, zero_smul, add_zero]

theorem slide_start (cu : Continuous u) :
    slide hr big hu cu 0 = Homeomorph.refl X := by
  apply Homeomorph.ext
  intro x
  change (x.1, x.2 + offset R u 0 x.1 x.2) = x
  simp [offset]

theorem slide_core (cu : Continuous u) :
    slide hr big hu cu 1 '' core = graph u := by
  unfold core graph
  rw [← range_comp]
  apply congrArg range
  funext z
  change (z, (0 : ℂ) + offset R u 1 z 0) = (z, u z)
  simp [offset, cut, div_self (hr.trans_lt big).ne']

end HKDisk.Tube

