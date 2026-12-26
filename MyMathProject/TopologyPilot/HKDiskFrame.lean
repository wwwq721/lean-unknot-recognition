import MyMathProject.TopologyPilot.HKDiskLine
import MyMathProject.TopologyPilot.HKDiskTube

/-!
# Complex line data associated to a solid tube

The local vector (R - ‖w‖, w) has a nonzero first coordinate inside
the tube and a nonzero second coordinate off the core. On its outer
boundary it agrees with (0,R) up to phase, so the Hermitian operators
agree exactly. This construction works in any Hausdorff ambient space.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric Line ComplexConjugate

variable {B : Type} [TopologicalSpace B] {e : OpenPartialHomeomorph X B} {r R : ℝ}

/-- The vector itself is allowed to jump at the outer boundary. -/
def frame (e : OpenPartialHomeomorph X B) (R : ℝ) (y : B) : W := by
  classical
  let w := (e.symm y).2
  exact if y ∈ e '' solid R then ((R - ‖w‖ : ℝ), w) else (0, R)

theorem frame_inside (sub : solid R ⊆ e.source) {x : X} (hx : x ∈ solid R) :
    frame e R (e x) = (↑(R - ‖x.2‖), x.2) := by
  simp [frame, show e x ∈ e '' solid R from ⟨_, hx, rfl⟩, e.left_inv (sub hx)]

theorem solid_norm {x : X} : x ∈ solid r ↔ ‖x.2‖ ≤ r := by
  simp [solid, mem_closedBall]

theorem frame_nonzero (hR : 0 < R) (sub : solid R ⊆ e.source) (y : B) :
    frame e R y ≠ 0 := by
  by_cases hy : y ∈ e '' solid R
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [frame_inside sub hx]
    intro bad
    have h2 : x.2 = 0 := congrArg Prod.snd bad
    have h1 : ((R - ‖x.2‖ : ℝ) : ℂ) = 0 := congrArg Prod.fst bad
    simp [h2, hR.ne'] at h1
  · intro bad
    have h2 : (frame e R y).2 = 0 := congrArg Prod.snd bad
    simp [frame, hy, hR.ne'] at h2

theorem frame_first (big : r < R) (sub : solid R ⊆ e.source)
    {x : X} (hx : x ∈ solid r) : (frame e R (e x)).1 ≠ 0 := by
  have lt := (solid_norm.mp hx).trans_lt big
  rw [frame_inside sub (solid_norm.mpr lt.le)]
  exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr lt).ne'

theorem frame_second (hR : 0 < R) (sub : solid R ⊆ e.source)
    {y : B} (avoid : y ∉ e '' core) : (frame e R y).2 ≠ 0 := by
  by_cases hy : y ∈ e '' solid R
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [frame_inside sub hx]
    intro zero
    exact avoid ⟨x, ⟨x.1, Prod.ext rfl zero.symm⟩, rfl⟩
  · simp [frame, hy, hR.ne']

theorem frame_level (hr : 0 ≤ r) (big : r < R) (sub : solid R ⊆ e.source)
    (p : T) : frame e R (e (atRadius r p)) = (↑(R - r), r • (p.2 : ℂ)) := by
  have eq : ‖(atRadius r p).2‖ = r := by simp [atRadius, abs_of_nonneg hr]
  rw [frame_inside sub (solid_norm.mpr (eq.le.trans big.le)), eq]
  rfl

theorem outer_collapse (w : ℂ) (q : W) :
    collapse (0,w) q = (0, (‖w‖ : ℂ) ^ 2 * q.2) := by
  apply Prod.ext
  · simp [collapse]
  · simp only [collapse, Prod.smul_snd, smul_eq_mul, map_zero, zero_mul, zero_add]
    rw [mul_right_comm, Complex.conj_mul']

theorem collapse_outside (hR : 0 < R) (sub : solid R ⊆ e.source)
    {y : B} (hy : y ∉ e '' (univ ×ˢ ball (0 : ℂ) R)) (q : W) :
    collapse (frame e R y) q = collapse (0,(R : ℂ)) q := by
  by_cases h : y ∈ e '' solid R
  · obtain ⟨x, hx, rfl⟩ := h
    have eq : ‖x.2‖ = R := le_antisymm (solid_norm.mp hx) (not_lt.mp fun lt =>
      hy ⟨x, ⟨mem_univ _, mem_ball_zero_iff.mpr lt⟩, rfl⟩)
    rw [frame_inside sub hx, eq, sub_self, Complex.ofReal_zero, outer_collapse,
      outer_collapse, eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · simp [frame, h]

theorem continuous_frame_inner (sub : solid R ⊆ e.source) :
    ContinuousOn (fun p : B × W => collapse (frame e R p.1) p.2)
      (Prod.fst ⁻¹' (e '' solid R)) := by
  let U := (Prod.fst : B × W → B) ⁻¹' (e '' solid R)
  have cw : ContinuousOn (fun p : B × W => (e.symm p.1).2) U :=
    (e.continuousOn_symm.comp continuous_fst.continuousOn
      (fun _ h => e.mapsTo.image_subset (image_mono sub h))).snd
  have cv : ContinuousOn (fun p : B × W =>
      (((R - ‖(e.symm p.1).2‖ : ℝ) : ℂ), (e.symm p.1).2)) U :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.sub cw.norm))).prodMk cw
  refine (continuous_collapse.comp_continuousOn (cv.prodMk continuous_snd.continuousOn)).congr ?_
  intro p hp
  simp only [Function.comp_apply, frame, ite_eq_left (show p.1 ∈ e '' solid R from hp)]

theorem continuous_frame [T2Space B] (hR : 0 < R) (sub : solid R ⊆ e.source) :
    Continuous (fun p : B × W => collapse (frame e R p.1) p.2) := by
  let F := e '' solid R
  let G := e '' (univ ×ˢ ball (0 : ℂ) R)
  have gf : G ⊆ F := image_mono (prod_mono subset_rfl ball_subset_closedBall)
  have cf : IsClosed F := ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (e.continuousOn.mono sub)).isClosed
  have og : IsOpen G := e.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball)
    ((prod_mono subset_rfl ball_subset_closedBall).trans sub)
  let U := (Prod.fst : B × W → B) ⁻¹' F
  let V := (Prod.fst : B × W → B) ⁻¹' Gᶜ
  have cover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases h : p.1 ∈ G
    · exact .inl (gf h)
    · exact .inr h
  rw [← continuousOn_univ, ← cover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (cf.preimage continuous_fst)
    (og.isClosed_compl.preimage continuous_fst)
  · exact continuous_frame_inner sub
  · have c : Continuous (fun p : B × W => collapse (0,(R : ℂ)) p.2) := by
      unfold collapse
      fun_prop
    exact c.continuousOn.congr fun p hp => collapse_outside hR sub hp p.2

end HKDisk.Tube

