import MyMathProject.TopologyPilot.HKDisk
import Mathlib.Tactic.Linarith

/-! Move the center to an arbitrary interior point of the disk without
    changing its boundary. A plateau in a Lipschitz cutoff makes the motion
    an exact translation near the origin. -/

noncomputable section
namespace HKDisk
open Set Topology Metric
open scoped NNReal

namespace Shift

def weight (d : ℝ) (x : E) := max ((1 - max ‖x‖ d) / (1 - d)) 0

theorem lip {d : ℝ} (hd : d < 1) (x y : E) :
    |weight d x - weight d y| ≤ dist x y / (1 - d) := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos (sub_pos.mpr hd), abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hd.le)
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [dist_eq_norm]
  exact abs_norm_sub_norm_le x y

theorem shift_lipschitz {d : ℝ} (hd : d < 1) (p : E) :
    LipschitzWith ⟨‖p‖ / (1 - d), div_nonneg (norm_nonneg _) (sub_nonneg.mpr hd.le)⟩
      (fun x => weight d x • p) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (lip hd x y) (norm_nonneg _)).trans ?_
  change dist x y / (1 - d) * ‖p‖ ≤ ‖p‖ / (1 - d) * dist x y
  exact le_of_eq (by ring)

theorem shift_exists (p : E) (hp : ‖p‖ < 1) (hpz : p 2 = 0) :
    ∃ H : E ≃ₜ E, MapsTo H disk disk ∧ EqOn H id standard ∧
      ∀ᶠ x in 𝓝 (0 : E), H x = x + p := by
  let d := (1 - ‖p‖) / 2
  have dp : 0 < d := half_pos (sub_pos.mpr hp)
  have ds : d < 1 := by unfold d; linarith [norm_nonneg p]
  let c : ℝ≥0 := ⟨‖p‖ / (1 - d), div_nonneg (norm_nonneg _) (sub_nonneg.mpr ds.le)⟩
  have hc : c < 1 := by
    change ‖p‖ / (1 - d) < 1
    rw [div_lt_one (sub_pos.mpr ds)]
    unfold d
    linarith
  let H := Perturb.step hc (shift_lipschitz ds p) 1
  have action (x : E) : H x = x + weight d x • p := by
    change x + ((1 : unitInterval) : ℝ) • (weight d x • p) = _
    simp
  have fixed (x : E) (hx : 1 ≤ ‖x‖) : H x = x := by
    have h : (1 - max ‖x‖ d) / (1 - d) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx.trans (le_max_left _ _)))
        (sub_nonneg.mpr ds.le)
    rw [action, weight, max_eq_right h, zero_smul, add_zero]
  refine ⟨H, ?_, fun x hx => fixed x hx.1.ge, ?_⟩
  · intro x hx
    refine ⟨?_, ?_⟩
    · by_contra! hn
      have eq : H x = x := H.injective (fixed _ hn.le)
      rw [eq] at hn
      exact (not_lt.mpr hx.1) hn
    · rw [action]
      simp [hx.2, hpz]
  · filter_upwards [ball_mem_nhds (0 : E) dp] with x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [action, weight, max_eq_right hx.le, div_self (sub_pos.mpr ds).ne',
      max_eq_left zero_le_one, one_smul]

end Shift

/-- Local regularity is needed at one interior point only. No off-disk
    regularity of the coordinate homeomorphism is required. -/
def RegularAt (e : E → E) (p : E) : Prop :=
  ∃ (f : E → E) (A : E ≃L[ℝ] E), HasStrictFDerivAt f A.toContinuousLinearMap p ∧
    ∀ᶠ x in 𝓝 p, x ∈ disk → f x = e x

theorem regularAt_regularDisk {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : E} (hp : ‖p‖ < 1) (hpz : p 2 = 0) (regular : RegularAt e p) :
    RegularDisk (e '' standard) := by
  obtain ⟨f, A, hf, he⟩ := regular
  obtain ⟨H, hm, hb, hu⟩ := Shift.shift_exists p hp hpz
  refine ⟨H.transOpenPartialHomeomorph e, fun _ hx => sub (hm hx), ?_,
    fun x => f (x + p), A, ?_, ?_⟩
  · exact image_congr fun x hx => congrArg e (hb hx)
  · have ha : HasStrictFDerivAt (fun x => x + p) (ContinuousLinearMap.id ℝ E) (0 : E) :=
      (hasStrictFDerivAt_id (0 : E)).add_const p
    have h : HasStrictFDerivAt f A.toContinuousLinearMap ((0 : E) + p) := by simpa using hf
    exact h.comp (0 : E) ha
  · have h : Filter.Tendsto (fun x : E => x + p) (𝓝 0) (𝓝 p) := by
      simpa using! (continuous_id.add (continuous_const (y := p))).tendsto (0 : E)
    filter_upwards [hu, h.eventually he] with x hx heq
    intro xd
    change f (x + p) = e (H x)
    rw [← hx]
    rw [← hx] at heq
    exact heq (hm xd)

theorem regularAt_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : E} (hp : ‖p‖ < 1) (hpz : p 2 = 0) (regular : RegularAt e p) :
    Ambient (e '' standard) standard :=
  regularDisk_ambient (regularAt_regularDisk sub hp hpz regular)

/-- Applies whenever some interior patch is a nonsingular affine patch.
    The linear factor can include arbitrary rotations and changes of scale. -/
theorem affinePatch_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : E} (hp : ‖p‖ < 1) (hpz : p 2 = 0) (A : E ≃L[ℝ] E) (v : E)
    (h : ∀ᶠ x in 𝓝 p, x ∈ disk → A x + v = e x) :
    Ambient (e '' standard) standard :=
  regularAt_ambient sub hp hpz ⟨_, A, A.hasStrictFDerivAt.add_const v, h⟩

theorem smoothPatch_ambient {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {p : E} (hp : ‖p‖ < 1) (hpz : p 2 = 0) (A : E ≃L[ℝ] E)
    (c : ContDiffAt ℝ 1 e p) (ha : HasFDerivAt e A.toContinuousLinearMap p) :
    Ambient (e '' standard) standard :=
  regularAt_ambient sub hp hpz ⟨e, A, c.hasStrictFDerivAt' ha one_ne_zero, .of_forall fun _ _ => rfl⟩

end HKDisk

