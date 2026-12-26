import MyMathProject.TopologyPilot.HKDiskShrink
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The coordinate neighborhood need only contain the flat disk.
    A thin ellipsoid fits into every such neighborhood by compactness. -/

noncomputable section
namespace HKDisk.Chart

open Set Metric Topology WithLp

def thin (d : ℝ) (x : E) : E := toLp 2 fun i => if i = 2 then d * x i else x i

theorem thin_cont : Continuous (fun p : ℝ × E => thin p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  change Continuous (fun p : ℝ × E => if i = 2 then p.1 * p.2 i else p.2 i)
  have h : Continuous (fun p : ℝ × E => p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_snd
  by_cases hi : i = 2
  · simp only [ite_eq_left hi]
    exact continuous_fst.mul h
  · simp only [ite_eq_right hi]
    exact h

theorem thin_inv {d b : ℝ} (h : b * d = 1) : Function.LeftInverse (thin b) (thin d) := by
  intro x
  ext i
  by_cases hi : i = 2 <;> simp [thin, hi, ← mul_assoc, h]

def thinHomeo {d : ℝ} (hd : d ≠ 0) : E ≃ₜ E where
  toFun := thin d
  invFun := thin d⁻¹
  left_inv := thin_inv (inv_mul_cancel₀ hd)
  right_inv := thin_inv (mul_inv_cancel₀ hd)
  continuous_toFun := thin_cont.comp ((continuous_const (y := d)).prodMk continuous_id)
  continuous_invFun := thin_cont.comp ((continuous_const (y := d⁻¹)).prodMk continuous_id)

theorem thin_eq (d : ℝ) {x : E} (hx : x ∈ disk) : thin d x = x := by
  ext i
  by_cases hi : i = 2 <;> simp [thin, hi, hx.2]

theorem thin_zero {x : E} (hx : x ∈ closedBall (0 : E) 1) : thin 0 x ∈ disk := by
  rw [mem_closedBall, dist_zero_right] at hx
  refine ⟨le_trans (norm_le_norm_of_abs_le_abs ?_) hx, by simp [thin]⟩
  intro i
  change |if i = 2 then (0 : ℝ) * x i else x i| ≤ |x i|
  by_cases hi : i = 2 <;> simp [hi, abs_nonneg]

theorem thin_chart {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source) :
    ∃ f : OpenPartialHomeomorph E E, closedBall (0 : E) 1 ⊆ f.source ∧ EqOn f e disk := by
  have h : ({0} : Set ℝ) ×ˢ closedBall (0 : E) 1 ⊆
      (fun p : ℝ × E => thin p.1 p.2) ⁻¹' e.source := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change t = 0 at ht
    subst t
    exact sub (thin_zero hx)
  obtain ⟨U, V, hU, _, hz, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _)
      (e.open_source.preimage thin_cont) h
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hz (mem_singleton 0)))
  have hd : δ / 2 ∈ U := by
    apply hs
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  refine ⟨(thinHomeo (half_pos hδ).ne').transOpenPartialHomeomorph e, ?_, ?_⟩
  · intro x hx
    exact huv (show (δ / 2, x) ∈ U ×ˢ V from ⟨hd, hv hx⟩)
  · intro x hx
    exact congrArg e (thin_eq _ hx)

theorem shrink {e : OpenPartialHomeomorph E E} (sub : disk ⊆ e.source)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    Ambient (e '' standard) (e '' circle r) := by
  obtain ⟨f, hf, eq⟩ := thin_chart sub
  rw [← image_congr (eq.mono standard_subset_disk),
    ← image_congr (eq.mono (circle_in_disk hr hr'))]
  exact shrink_ball hf hr hr'

end HKDisk.Chart

