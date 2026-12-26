import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Explicit radial homeomorphisms. Two nonnegative parameters are interchanged
    by inversion. All maps fix the complement of the open ball of radius R. -/

noncomputable section
namespace HKDisk.Radial

open Set Metric

def den (R a b : ℝ) (x : E) : ℝ :=
  1 + b * (R - min ‖x‖ R) + a * min ‖x‖ R

def warp (R a b : ℝ) (x : E) : E :=
  ((1 + a * R) / den R a b x) • x

variable {R a b : ℝ}

theorem den_pos (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    0 < den R a b x := by
  have h : 0 ≤ R - min ‖x‖ R := sub_nonneg.mpr (min_le_right _ _)
  unfold den
  positivity

theorem outside (hR : 0 < R) (ha : 0 ≤ a) (b : ℝ) {x : E} (hx : R ≤ ‖x‖) :
    warp R a b x = x := by
  have hn : 1 + a * R ≠ 0 := by positivity
  simp [warp, den, min_eq_right hx, div_self hn]

theorem inside (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) {x : E} (hx : ‖x‖ ≤ R) :
    ‖warp R a b x‖ ≤ R := by
  have hd := den_pos hR ha hb x
  rw [warp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_mul_eq_mul_div, div_le_iff₀ hd]
  rw [den, min_eq_left hx]
  have pos : 0 ≤ R * b * (R - ‖x‖) := mul_nonneg (mul_nonneg hR.le hb) (sub_nonneg.mpr hx)
  linear_combination hx + pos

theorem inverse (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) (x : E) :
    warp R b a (warp R a b x) = x := by
  rcases le_total R ‖x‖ with h | h
  · rw [outside hR ha b h, outside hR hb a h]
  have hd := den_pos hR ha hb x
  have hd' := den_pos hR hb ha (warp R a b x)
  have hn : ‖warp R a b x‖ = ((1 + a * R) / den R a b x) * ‖x‖ := by
    rw [warp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have mul : (1 + b * R) / den R b a (warp R a b x) * ((1 + a * R) / den R a b x) = 1 := by
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos hd' hd).ne']
    rw [den, min_eq_left (inside hR ha hb h), hn]
    field_simp
    simp only [den, min_eq_left h]
    ring
  change ((1 + b * R) / den R b a (warp R a b x)) •
    (((1 + a * R) / den R a b x) • x) = x
  rw [smul_smul, mul, one_smul]

theorem family (hR : 0 < R) (a b : unitInterval → ℝ) (ca : Continuous a) (cb : Continuous b)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) :
    Continuous (fun p : unitInterval × E => warp R (a p.1) (b p.1) p.2) := by
  have cd : Continuous (fun p : unitInterval × E => den R (a p.1) (b p.1) p.2) := by
    unfold den
    exact (continuous_const.add ((cb.comp continuous_fst).mul
      (continuous_const.sub (continuous_snd.norm.min continuous_const)))).add
      ((ca.comp continuous_fst).mul (continuous_snd.norm.min continuous_const))
  exact ((continuous_const.add ((ca.comp continuous_fst).mul continuous_const)).div cd
    (fun p => (den_pos hR (ha p.1) (hb p.1) p.2).ne')).smul continuous_snd

theorem continuous_warp (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous (warp R a b) := by
  have cd : Continuous (den R a b) := by
    unfold den
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.sub (continuous_norm.min continuous_const)))).add
      (continuous_const.mul (continuous_norm.min continuous_const))
  exact (continuous_const.div cd (fun x => (den_pos hR ha hb x).ne')).smul continuous_id

def homeo (hR : 0 < R) (ha : 0 ≤ a) (hb : 0 ≤ b) : E ≃ₜ E where
  toFun := warp R a b
  invFun := warp R b a
  left_inv := inverse hR ha hb
  right_inv := inverse hR hb ha
  continuous_toFun := continuous_warp hR ha hb
  continuous_invFun := continuous_warp hR hb ha

end HKDisk.Radial

