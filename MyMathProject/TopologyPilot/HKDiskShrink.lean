import MyMathProject.TopologyPilot.HKDiskChart
import MyMathProject.TopologyPilot.HKDiskRadial
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Compress the boundary of a disk inside a local chart down to any
    concentric subcircle, fixing everything outside a compact subset. -/

noncomputable section
namespace HKDisk

open Set Metric Topology

def circle (r : ℝ) : Set E := (fun x : E => r • x) '' standard

theorem circle_norm {r : ℝ} (hr : 0 < r) {x : E} (hx : x ∈ circle r) :
    ‖x‖ = r := by
  obtain ⟨x, hx, rfl⟩ := hx
  rw [norm_smul, hx.1, mul_one, Real.norm_eq_abs, abs_of_pos hr]

theorem circle_in_disk {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) : circle r ⊆ disk := by
  intro x hx
  refine ⟨(circle_norm hr hx).le.trans hr', ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  simp [hy.2]

namespace Chart

variable {e : OpenPartialHomeomorph E E}

theorem shrink_ball (sub : closedBall (0 : E) 1 ⊆ e.source)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Ambient (e '' standard) (e '' circle r) := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closedBall _ _).exists_cthickening_subset_open e.open_source sub
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  set R := δ + 1
  have hR : 0 < R := by unfold R; positivity
  let a := (1 - r) / (r * δ)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr') (mul_pos hr hδ).le
  let b (t : unitInterval) := (t : ℝ) * a
  have hb (t : unitInterval) : 0 ≤ b t := mul_nonneg t.property.1 ha
  have cb : Continuous b := continuous_subtype_val.mul continuous_const
  let F (t : unitInterval) : E ≃ₜ E := Radial.homeo hR (le_refl 0) (hb t)
  have c : Continuous (fun p : unitInterval × E => F p.1 p.2) :=
    Radial.family hR (fun _ => 0) b continuous_const cb (fun _ => le_refl 0) hb
  have d : Continuous (fun p : unitInterval × E => (F p.1).symm p.2) :=
    Radial.family hR b (fun _ => 0) cb continuous_const hb (fun _ => le_refl 0)
  have start : F 0 = Homeomorph.refl E := by
    apply Homeomorph.ext
    intro x
    change Radial.warp R 0 (b 0) x = x
    simp [Radial.warp, Radial.den, b]
  have fixed (t : unitInterval) (x : E) (hx : x ∉ closedBall (0 : E) R) : F t x = x := by
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact Radial.outside hR (le_refl 0) (b t) hx.le
  have subK : standard ⊆ e.source := by
    intro x hx
    apply sub
    rw [mem_closedBall, dist_zero_right, hx.1]
  have image : F 1 '' standard = circle r := by
    apply image_congr
    intro x hx
    change Radial.warp R 0 (b 1) x = r • x
    have h1 : (1 : ℝ) ≤ R := le_add_of_nonneg_left hδ.le
    rw [Radial.warp, Radial.den, hx.1, min_eq_left h1]
    congr 1
    have id : 1 + (1 - r) / (r * δ) * δ = r⁻¹ := by
      field_simp
      ring
    simp [b, a, R, id]
  rw [← image]
  exact lift (isCompact_closedBall _ _) hsub F c d start fixed subK

end Chart
end HKDisk

