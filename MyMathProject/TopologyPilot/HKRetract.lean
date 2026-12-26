import MyMathProject.TopologyPilot.HKDiskTube
import MyMathProject.TopologyPilot.HKSphere

/-!
# Radial retraction of the knot complement to the compact exterior

Works over any Hausdorff ambient space. The core has a tube given by
coordinates on an open neighbourhood of a closed solid torus.
-/
noncomputable section
namespace HKExterior
open Set Metric Topology HKDisk.Tube
open scoped Classical
variable {M : Type} [TopologicalSpace M] {r : ℝ}

def inside (r : ℝ) : Set X := univ ×ˢ ball 0 r
def wall (r : ℝ) : Set X := univ ×ˢ sphere 0 r

def radial (r : ℝ) (p : X) : X :=
  (p.1, (max r ‖p.2‖ / ‖p.2‖) • p.2)

theorem core_iff (p : X) : p ∈ core ↔ p.2 = 0 := by
  rcases p with ⟨z,w⟩
  simp [core,graph,eq_comm]

theorem solid_iff (p : X) : p ∈ solid r ↔ ‖p.2‖ ≤ r := by
  simp [solid,mem_closedBall]

theorem inside_iff (p : X) : p ∈ inside r ↔ ‖p.2‖ < r := by
  simp [inside,mem_ball]

theorem wall_iff (p : X) : p ∈ wall r ↔ ‖p.2‖ = r := by
  simp [wall]

theorem core_inside (hr : 0 < r) : core ⊆ inside r := by
  intro p hp
  rw [inside_iff,(core_iff p).mp hp,norm_zero]
  exact hr

theorem radial_fix {p : X} (h : p ∉ inside r) (hn : p.2 ≠ 0) : radial r p = p := by
  have h' := le_of_not_gt (mt (inside_iff p).mpr h)
  simp [radial,max_eq_right h',div_self (norm_ne_zero_iff.mpr hn)]

theorem radial_norm {p : X} (hn : p.2 ≠ 0) :
    ‖(radial r p).2‖ = max r ‖p.2‖ := by
  have h := norm_pos_iff.mpr hn
  simp only [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (div_nonneg ((norm_nonneg _).trans (le_max_right r ‖p.2‖)) h.le),
    div_mul_cancel₀ _ h.ne']

theorem radial_cont (r : ℝ) {p : X} (hn : p.2 ≠ 0) :
    ContinuousAt (radial r) p := by
  unfold radial
  exact continuousAt_fst.prodMk
    (((continuousAt_const.max continuousAt_snd.norm).div continuousAt_snd.norm
      (norm_ne_zero_iff.mpr hn)).smul continuousAt_snd)

variable (e : OpenPartialHomeomorph X M)

def exterior (r : ℝ) : Set M := (e '' inside r)ᶜ

def push (r : ℝ) (x : M) : M :=
  if x ∈ e.target then e (radial r (e.symm x)) else x

variable {e} (hr : 0 < r) (he : solid r ⊆ e.source)
include hr he

omit hr he in
theorem good {x : M} (ht : x ∈ e.target) (h : x ∉ e '' core) : (e.symm x).2 ≠ 0 :=
  fun hz => h ⟨_,(core_iff _).mpr hz,e.right_inv ht⟩

omit hr in
theorem chart_mem {x : M} (ht : x ∈ e.target) (h : x ∉ e '' core) :
    radial r (e.symm x) ∈ e.source := by
  have hn := good ht h
  by_cases hb : e.symm x ∈ inside r
  · apply he
    rw [solid_iff,radial_norm hn]
    exact max_le le_rfl ((inside_iff _).mp hb).le
  · rw [radial_fix hb hn]
    exact e.map_target ht

omit he in
theorem fixed {x : M} (h : x ∈ exterior e r) : push e r x = x := by
  unfold push
  split
  · rename_i ht
    have hb : e.symm x ∉ inside r := fun hy => h ⟨_,hy,e.right_inv ht⟩
    have hn : (e.symm x).2 ≠ 0 := fun hz => hb (core_inside hr ((core_iff _).mpr hz))
    rw [radial_fix hb hn,e.right_inv ht]
  · rfl

omit hr in
theorem pushes (x : M) (h : x ∉ e '' core) : push e r x ∈ exterior e r := by
  unfold push
  split
  · rename_i ht
    rintro ⟨p,hp,eq⟩
    have et : inside r ⊆ solid r := prod_mono Subset.rfl ball_subset_closedBall
    have ep := e.injOn (he (et hp)) (chart_mem he ht h) eq
    rw [ep,inside_iff,radial_norm (good ht h)] at hp
    exact (le_max_left _ _).not_gt hp
  · rename_i ht
    rintro ⟨p,hp,rfl⟩
    exact ht (e.map_source (he ⟨trivial,ball_subset_closedBall hp.2⟩))

omit hr in
theorem push_wall {x : M} (hb : x ∈ e '' inside r) (h : x ∉ e '' core) :
    push e r x ∈ e '' wall r ∧ e.symm (push e r x) = radial r (e.symm x) := by
  obtain ⟨p,hp,rfl⟩ := hb
  have hs := he (show p ∈ solid r from ⟨trivial,ball_subset_closedBall hp.2⟩)
  have ht := e.map_source hs
  unfold push
  rw [ite_eq_left ht]
  refine ⟨⟨_,?_,rfl⟩,e.left_inv (chart_mem he ht h)⟩
  rw [wall_iff,radial_norm (good ht h),e.left_inv hs]
  exact max_eq_left ((inside_iff p).mp hp).le

theorem push_cont [T2Space M] : ContinuousOn (push e r) (e '' core)ᶜ := by
  intro x h
  apply ContinuousAt.continuousWithinAt
  by_cases ht : x ∈ e.target
  · have h₁ := e.symm.continuousAt ht
    have h₂ := (radial_cont r (good ht h)).comp h₁
    have h₃ : ContinuousAt (e ∘ (radial r ∘ e.symm)) x :=
      ContinuousAt.comp (e.continuousAt (chart_mem he ht h)) h₂
    refine h₃.congr ?_
    filter_upwards [e.open_target.mem_nhds ht] with y hy
    simp [push,hy]
  · have k : IsCompact (solid r) := isCompact_univ.prod (isCompact_closedBall _ _)
    have ku := (k.image_of_continuousOn (e.continuousOn.mono he)).isClosed
    have hx : x ∈ (e '' solid r)ᶜ := by
      rintro ⟨p,hp,rfl⟩
      exact ht (e.map_source (he hp))
    refine continuousAt_id.congr ?_
    filter_upwards [ku.isOpen_compl.mem_nhds hx] with y hy
    exact (fixed hr (x:=y) (fun h => hy (image_mono
      (prod_mono Subset.rfl ball_subset_closedBall) h))).symm

end HKExterior