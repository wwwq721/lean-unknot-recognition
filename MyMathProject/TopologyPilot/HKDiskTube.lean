import MyMathProject.TopologyPilot.HKDiskCollar
import MyMathProject.TopologyPilot.HKDiskFibre
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Homeomorph.Lemmas

/-! A single-valued graph over the longitude in a solid torus is ambient
    isotopic to the core. No surface-isotopy theorem is used in this step. -/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric

variable {e : OpenPartialHomeomorph X E} {r : ℝ}

def shell (e : OpenPartialHomeomorph X E) (r : ℝ) (S : Set T) : Set E :=
  e '' (atRadius r '' S)

theorem level_mem (hr : 0 ≤ r) (p : T) : atRadius r p ∈ solid r := by
  refine ⟨mem_univ _, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  change ‖r • (p.2 : ℂ)‖ ≤ r
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]

theorem larger (hr : 0 ≤ r) (sub : solid r ⊆ e.source) :
    ∃ R, r < R ∧ solid R ⊆ e.source := by
  obtain ⟨U, V, _, op, hU, hV, box⟩ :=
    generalized_tube_lemma isCompact_univ (isCompact_closedBall _ _) e.open_source sub
  obtain ⟨δ, hδ, hs⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open op hV
  rw [cthickening_closedBall hδ.le hr] at hs
  exact ⟨δ + r, lt_add_of_pos_left _ hδ, (prod_mono hU hs).trans box⟩

/-- The point in each disk may depend continuously on longitude. -/
theorem graph_ambient (hr : 0 ≤ r) (sub : solid r ⊆ e.source)
    {u : Circle → ℂ} (cu : Continuous u) (hu : ∀ z, ‖u z‖ ≤ r) :
    Ambient (e '' core) (e '' graph u) := by
  obtain ⟨R, big, hR⟩ := larger hr sub
  let m : Motion X :=
    { run := slide hr big hu cu
      cont := shift_cont R cu
      rev := continuous_snd.fst.prodMk (reverse_cont hr big hu cu)
      start := slide_start hr big hu cu }
  have core_sub : core ⊆ e.source := by
    rintro _ ⟨z, rfl⟩
    exact sub ⟨mem_univ _, mem_closedBall_self hr⟩
  have h := m.ambient e (isCompact_univ.prod (isCompact_closedBall _ _)) hR
    (slide_fixed hr big hu cu) core_sub
  rw [show m.run 1 '' core = graph u from slide_core hr big hu cu] at h
  exact h

/-- A boundary section has the full tube radius. -/
theorem section_ambient (hr : 0 ≤ r) (sub : solid r ⊆ e.source)
    {v : Circle → Circle} (cv : Continuous v) :
    Ambient (e '' core) (shell e r (range fun z => (z, v z))) := by
  let u (z : Circle) := r • (v z : ℂ)
  have cu : Continuous u := (continuous_const (y := r)).smul
    ((show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val).comp cv)
  have hu (z : Circle) : ‖u z‖ ≤ r := by
    simp [u, abs_of_nonneg hr]
  unfold shell
  rw [← range_comp]
  exact graph_ambient hr sub cu hu

/-- This includes all integer framings and does not require an a priori
    ambient isotopy from the boundary curve to a longitude. -/
theorem slope_ambient (hr : 0 ≤ r) (sub : solid r ⊆ e.source) (n : ℤ) :
    Ambient (e '' core) (shell e r (slope n)) :=
  section_ambient hr sub (v := fun z => z ^ n) (by fun_prop)

/-- The geometric hypothesis of meeting every meridian exactly once is
    sufficient. A homeomorphism to the longitude is recovered by compactness. -/
theorem transverse_ambient (hr : 0 ≤ r) (sub : solid r ⊆ e.source)
    {S : Set T} (hs : IsCompact S) (one : Function.Bijective (fun p : S => p.val.1)) :
    Ambient (e '' core) (shell e r S) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let f : S ≃ Circle := Equiv.ofBijective _ one
  have cf : Continuous f := continuous_fst.comp continuous_subtype_val
  let H := cf.homeoOfEquivCompactToT2
  let v (z : Circle) := (H.symm z).val.2
  have cv : Continuous v := continuous_snd.comp (continuous_subtype_val.comp H.symm.continuous)
  have eq : S = range (fun z => (z, v z)) := by
    apply Subset.antisymm
    · intro p hp
      let q : S := ⟨p, hp⟩
      exact ⟨H q, Prod.ext rfl (congrArg (fun x : S => x.val.2) (H.symm_apply_apply q))⟩
    · rintro _ ⟨z, rfl⟩
      have hi : (z, v z) = (H.symm z).val := Prod.ext (H.apply_symm_apply z).symm rfl
      change (z, v z) ∈ S
      rw [hi]
      exact (H.symm z).property
  rw [eq]
  exact section_ambient hr sub cv

end HKDisk.Tube

