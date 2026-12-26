import MyMathProject.TopologyPilot.HKDiskWinding

/-! Complex phase on nonzero coordinates, with the boundary ratio rule. -/

noncomputable section
namespace HKDisk.Tube

open Set Topology

def phase (w : ℂ) : Circle :=
  if h : w ≠ 0 then ((homeomorphUnitSphereProd ℂ) ⟨w,h⟩).1 else 1

theorem continuous_phase {Y : Type} [TopologicalSpace Y] {f : Y → ℂ}
    (cf : Continuous f) (nz : ∀ x, f x ≠ 0) :
    Continuous (fun x => phase (f x)) := by
  have c : Continuous (fun x => (⟨f x,nz x⟩ : ({0}ᶜ : Set ℂ))) := cf.subtype_mk _
  exact ((homeomorphUnitSphereProd ℂ).continuous.comp c).fst.congr fun x => by
    simp [phase, nz x]

theorem phase_coe {w : ℂ} (hw : w ≠ 0) :
    (phase w : ℂ) = (‖w‖⁻¹ : ℝ) • w := by
  simp [phase, hw]

theorem phase_real {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : 0 < r) :
    phase (w * (r : ℂ)) = phase w := by
  apply Circle.ext
  rw [phase_coe (mul_ne_zero hw (Complex.ofReal_ne_zero.mpr hr.ne')), phase_coe hw,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_inv,
    mul_comm w, ← Complex.real_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

theorem phase_turn {w : ℂ} (hw : w ≠ 0) (z : Circle) :
    phase (w * (z : ℂ)) = phase w * z := by
  apply Circle.ext
  rw [phase_coe (mul_ne_zero hw z.coe_ne_zero), Circle.coe_mul, phase_coe hw, norm_mul,
    Circle.norm_coe, mul_one, smul_mul_assoc]

theorem phase_ratio {w : ℂ} (hw : w ≠ 0) {r R : ℝ} (hr : 0 < r) (big : r < R)
    (z : Circle) :
    phase (w * (r • (z : ℂ))) / phase (w * ((R - r : ℝ) : ℂ)) = z := by
  rw [Complex.real_smul, ← mul_assoc, phase_turn (mul_ne_zero hw
    (Complex.ofReal_ne_zero.mpr hr.ne')), phase_real hw hr, phase_real hw (sub_pos.mpr big)]
  exact mul_div_cancel_left _ _

end HKDisk.Tube

