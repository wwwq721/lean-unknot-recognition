import MyMathProject.TopologyPilot.HKDiskPhase
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.TietzeExtension

/-!
# Lifting the argument on the two-sphere

Two stereographic charts suffice. Their overlap is a punctured plane,
hence connected, so a common initial value makes the lifts agree. Tietze
extension applied separately to argument and positive norm then extends
a nonvanishing complex function off any closed copy of the sphere.
-/

noncomputable section
namespace HKDisk.Line

open Set Topology Metric Module

abbrev S₂ := sphere (0 : E) 1

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private theorem plane_lift (f : C(S₂,Circle)) (e : OpenPartialHomeomorph S₂ E₂)
    (tgt : e.target = univ) {x : S₂} (hx : x ∈ e.source)
    {a : ℝ} (ha : Circle.exp a = f x) :
    ∃ g : S₂ → ℝ, ContinuousOn g e.source ∧ g x = a ∧
      ∀ y ∈ e.source, Circle.exp (g y) = f y := by
  have ce : Continuous e.symm := continuousOn_univ.mp (tgt ▸ e.continuousOn_symm)
  let F : C(E₂,Circle) := ⟨f ∘ e.symm, f.continuous.comp ce⟩
  have he : Circle.exp a = F (e x) := by
    change Circle.exp a = f (e.symm (e x))
    rw [e.left_inv hx, ha]
  obtain ⟨L, ⟨hl, hL⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F (e x) a he
  refine ⟨L ∘ e, L.continuous.comp_continuousOn e.continuousOn, hl, fun y hy => ?_⟩
  have t : Circle.exp (L (e y)) = f (e.symm (e y)) := congrFun hL (e y)
  rw [e.left_inv hy] at t
  exact t

private theorem overlap (e : OpenPartialHomeomorph S₂ E₂)
    (tgt : e.target = univ) {x : S₂} (hx : x ∈ e.source) :
    IsConnected (e.source ∩ {x}ᶜ) := by
  have ce : Continuous e.symm := continuousOn_univ.mp (tgt ▸ e.continuousOn_symm)
  have eq : e.source ∩ {x}ᶜ = e.symm '' {e x}ᶜ := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨e y, fun h => hn (e.injOn hy hx h), e.left_inv hy⟩
    · rintro ⟨z, hn, rfl⟩
      have hz : z ∈ e.target := tgt.symm ▸ mem_univ z
      refine ⟨e.map_target hz, ?_⟩
      change e.symm z ≠ x
      exact fun h => hn ((e.right_inv hz).symm.trans (congrArg e h))
  rw [eq]
  have h : 1 < finrank ℝ E₂ := by simp [E₂]
  exact (isConnected_compl_singleton_of_one_lt_rank
    (one_lt_rank_of_one_lt_finrank h) (e x)).image _ ce.continuousOn

/-- Every continuous map from the ordinary two-sphere to the circle
    admits a continuous real argument. -/
theorem sphere_argument (f : C(S₂,Circle)) :
    ∃ g : C(S₂,ℝ), ∀ z, Circle.exp (g z) = f z := by
  classical
  let _ : Fact (finrank ℝ E = 2 + 1) := ⟨by simp [E]⟩
  let n : S₂ := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e := stereographic' 2 n
  have te : e.target = univ := stereographic'_target _
  let s := e.symm 0
  have hs : s ∈ e.source := e.map_target (te.symm ▸ mem_univ _)
  let d := stereographic' 2 s
  have td : d.target = univ := stereographic'_target _
  have cover : e.source ∪ d.source = univ := by
    apply eq_univ_of_forall
    intro z
    rw [show d.source = {s}ᶜ from stereographic'_source _]
    by_cases h : z = s
    · exact .inl (h ▸ hs)
    · exact .inr h
  have conn : IsConnected (e.source ∩ d.source) := by
    rw [show d.source = {s}ᶜ from stereographic'_source _]
    exact overlap e te hs
  obtain ⟨x,hx⟩ := conn.nonempty
  obtain ⟨a,ha⟩ := Circle.exp_surjective (f x)
  obtain ⟨u, cu, ux, hu⟩ := plane_lift f e te hx.1 ha
  obtain ⟨v, cv, vx, hv⟩ := plane_lift f d td hx.2 ha
  have agree : EqOn u v (e.source ∩ d.source) :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn conn.isPreconnected
      (cu.mono inter_subset_left) (cv.mono inter_subset_right)
      (fun z hz => (hu z hz.1).trans (hv z hz.2).symm) hx (ux.trans vx.symm)
  let g (z : S₂) := if z ∈ e.source then u z else v z
  have cg : Continuous g := by
    rw [← continuousOn_univ, ← cover]
    refine ContinuousOn.union_of_isOpen (cu.congr ?_) (cv.congr ?_) e.open_source d.open_source
    · intro z hz
      simp [g, hz]
    · intro z hz
      by_cases h : z ∈ e.source
      · simp [g, h, agree ⟨h,hz⟩]
      · simp [g, h]
  refine ⟨⟨g,cg⟩, fun z => ?_⟩
  change Circle.exp (g z) = f z
  by_cases h : z ∈ e.source
  · simp [g, h, hu z h]
  · have hz : z ∈ d.source := (show z ∈ e.source ∪ d.source from
      cover.symm ▸ mem_univ z).resolve_left h
    simp [g, h, hv z hz]

/-- A nonvanishing complex-valued function extends from a closed copy of
    the two-sphere to the entire normal space without introducing zeros. -/
theorem extend_sphere {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    {i : S₂ → Y} (hi : IsClosedEmbedding i) (f : C(S₂,ℂ)) (nz : ∀ x, f x ≠ 0) :
    ∃ g : C(Y,ℂ), (∀ y, g y ≠ 0) ∧ ∀ z, g (i z) = f z := by
  let φ : C(S₂,Circle) := ⟨fun z => Tube.phase (f z), Tube.continuous_phase f.continuous nz⟩
  obtain ⟨a,ha⟩ := sphere_argument φ
  obtain ⟨b,hb⟩ := a.exists_extension' hi
  let n : C(S₂,ℝ) := ⟨fun z => ‖f z‖, f.continuous.norm⟩
  obtain ⟨m,hm,hmn⟩ := n.exists_extension_forall_mem_of_isClosedEmbedding
    (t := Ioi (0 : ℝ)) (fun z => norm_pos_iff.mpr (nz z)) nonempty_Ioi hi
  let g : C(Y,ℂ) := ⟨fun y => m y • (Circle.exp (b y) : ℂ), by fun_prop⟩
  refine ⟨g, fun y => smul_ne_zero (ne_of_gt (hm y)) (Circle.coe_ne_zero _), fun z => ?_⟩
  change m (i z) • (Circle.exp (b (i z)) : ℂ) = _
  rw [show b (i z) = a z from congrFun hb z, ha,
    show m (i z) = ‖f z‖ from congrFun hmn z]
  change ‖f z‖ • (Tube.phase (f z) : ℂ) = f z
  rw [Tube.phase_coe (nz z), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nz z)), one_smul]

end HKDisk.Line

