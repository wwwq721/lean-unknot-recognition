-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Lifting
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL045
import MyMathProject.TopologyPilot.HKPL046

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalExteriorPaths
section
set_option maxHeartbeats 1200000
/-!
# Marked paths on the four original exterior rim intervals

The actual two-strip decomposition supplies the three exterior disks and
their four retained old-rim intervals. Ordered finite PL charts yield paths
in the original target mark, preserving all parameters and both possible
middle endpoint pairings. See Dehn039, sections 3 and 7, and Hatcher,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- A complete ordered PL interval chart and its literal path in the mark.
The marked endpoints retain their original ambient target values. -/
structure MarkedPLIntervalPath {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (Fmark : Set X) (f : E → X) (W : Set E) (a b : E) where
  chart : I01 ≃ₜ W
  chart_finitePL : chart.IsFinitePL
  chart_zero : (chart (0 : unitInterval) : E) = a
  chart_one : (chart (1 : unitInterval) : E) = b
  initial : Fmark
  terminal : Fmark
  initial_val : (initial : X) = f a
  terminal_val : (terminal : X) = f b
  path : Path initial terminal
  path_val : ∀ t : I01, (path t : X) = f (chart t)
  path_range : range (fun t : I01 ↦ (path t : X)) = f '' W

/-- An actual finite PL old-rim interval yields its ordered marked path
using continuity only on the source disk. -/
theorem nonempty_markedPLIntervalPath
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {S Q W : Set E} {a b : E} {Fmark : Set X} (f : E → X)
    (hf : ContinuousOn f S) (hfmark : MapsTo f Q Fmark)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hWS : W ⊆ S) (hWQ : W ⊆ Q) :
    Nonempty (MarkedPLIntervalPath Fmark f W a b) := by
  obtain ⟨p, hp, hp0, hp1⟩ := hW.exists_unitInterval_chart_with_endpoints hab
  let x : Fmark := ⟨f a, hfmark (hWQ (hW.1 (by simp)))⟩
  let y : Fmark := ⟨f b, hfmark (hWQ (hW.1 (by simp)))⟩
  let r : Path x y :=
    { toFun := fun t ↦ ⟨f (p t), hfmark (hWQ (p t).property)⟩
      continuous_toFun := (hf.comp_continuous
        (continuous_subtype_val.comp p.continuous) (fun t ↦ hWS (p t).property)).subtype_mk _
      source' := Subtype.ext (congrArg f hp0)
      target' := Subtype.ext (congrArg f hp1) }
  refine ⟨{
    chart := p, chart_finitePL := hp, chart_zero := hp0, chart_one := hp1
    initial := x, terminal := y, initial_val := rfl, terminal_val := rfl
    path := r, path_val := fun _ ↦ rfl, path_range := ?_ }⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p t, (p t).property, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := p.surjective ⟨w, hw⟩
    exact ⟨t, congrArg f (congrArg Subtype.val ht)⟩

/-- Construct the four full exterior paths from the original source disk
and its two embedded strips. The outer C interval is ordered as the return
path; both middle endpoint permutations remain explicit. -/
theorem exists_original_exterior_paths
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q) (c : Bool → P2 → E)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {Fmark : Set X} (f : E → X) (hf : ContinuousOn f S) (hfmark : MapsTo f Q Fmark) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let a0 := c false (0, farArmParameter (!s0))
      let a1 := c false (1, farArmParameter (!s0))
      let l0 := c false (0, farArmParameter s0)
      let l1 := c false (1, farArmParameter s0)
      let r0 := c true (0, farArmParameter s1)
      let r1 := c true (1, farArmParameter s1)
      let c0 := c true (0, farArmParameter (!s1))
      let c1 := c true (1, farArmParameter (!s1))
      let WA := c false '' arm (farArmParameter (!s0))
      let WL := c false '' arm (farArmParameter s0)
      let WR := c true '' arm (farArmParameter s1)
      let WC := c true '' arm (farArmParameter (!s1))
      ∃ (_pA : MarkedPLIntervalPath Fmark f (A ∩ Q) a0 a1)
        (_pC : MarkedPLIntervalPath Fmark f (C ∩ Q) c1 c0)
        (_pL : MarkedPLIntervalPath Fmark f L l0 u)
        (_pR : MarkedPLIntervalPath Fmark f R v l1),
        IsFinitePLBallPair P2 A ((A ∩ Q) ∪ WA) ∧
        IsFinitePLBallPair P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
        IsFinitePLBallPair P2 C ((C ∩ Q) ∪ WC) ∧
        Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
        ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
        (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
        (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
        Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
        IsFinitePLBallPair ℝ (A ∩ Q) {a0, a1} ∧
        IsFinitePLBallPair ℝ (C ∩ Q) {c0, c1} ∧
        ((u = r0 ∧ v = r1) ∨ (u = r1 ∧ v = r0)) ∧ u ≠ v ∧
        IsFinitePLBallPair ℝ L {l0, u} ∧ IsFinitePLBallPair ℝ R {v, l1} ∧
        Disjoint L R ∧ L ∪ R = M ∩ Q ∧
        L ∩ WL = {l0} ∧ R ∩ WL = {l1} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} := by
  obtain ⟨A, M, C, L, R, s0, s1, u, v, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0, hAI, hCI, hpair, huv,
    hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ⟩ :=
    exists_strip_exterior_disks_with_rim_intervals hS c hcPL hci hcS hcQ hdisj
  have hfar (s : Bool) : farArmParameter s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [farArmParameter]
  have hpoint (i s : Bool) (t : I01) :
      c i ((t : ℝ), farArmParameter s) ∈ c i '' source :=
    ⟨((t : ℝ), farArmParameter s), ⟨t.property, hfar s⟩, rfl⟩
  have hu : u ∈ c true '' source := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hpoint true s1 0
    · exact hpoint true s1 1
  have hv : v ∈ c true '' source := by
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hpoint true s1 1
    · exact hpoint true s1 0
  have hlne : c false (0, farArmParameter s0) ≠ u := by
    intro heq
    exact Set.disjoint_left.mp hdisj (heq ▸ hpoint false s0 0) hu
  have hrne : v ≠ c false (1, farArmParameter s0) := by
    intro heq
    exact Set.disjoint_left.mp hdisj (hpoint false s0 1) (heq ▸ hv)
  obtain ⟨_, hane, _⟩ := exists_embedded_strip_arm_parameter
    (c false) (hcPL false) (hci false) (farArmParameter (!s0)) (hfar (!s0))
  obtain ⟨_, hcne, _⟩ := exists_embedded_strip_arm_parameter
    (c true) (hcPL true) (hci true) (farArmParameter (!s1)) (hfar (!s1))
  have hLQ : L ⊆ Q := (subset_union_left.trans hLRQ.subset).trans inter_subset_right
  have hRQ : R ⊆ Q := (subset_union_right.trans hLRQ.subset).trans inter_subset_right
  obtain ⟨pA⟩ := nonempty_markedPLIntervalPath f hf hfmark hAI hane
    (inter_subset_right.trans hS.1) inter_subset_right
  have hCI' : IsFinitePLBallPair ℝ (C ∩ Q)
      {c true (1, farArmParameter (!s1)), c true (0, farArmParameter (!s1))} := by
    rwa [pair_comm]
  obtain ⟨pC⟩ := nonempty_markedPLIntervalPath f hf hfmark hCI' hcne.symm
    (inter_subset_right.trans hS.1) inter_subset_right
  obtain ⟨pL⟩ := nonempty_markedPLIntervalPath f hf hfmark hL hlne (hLQ.trans hS.1) hLQ
  obtain ⟨pR⟩ := nonempty_markedPLIntervalPath f hf hfmark hR hrne (hRQ.trans hS.1) hRQ
  exact ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, hpair, huv, hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalResolutionWordPaths
section
set_option maxHeartbeats 1200000
/-!
# Resolution-word paths constructed from the original exterior intervals

The actual strip-complement intervals supply all four exterior paths.
The source-selected tube symmetry identifies their marked endpoints with
the constructed radial end data. The two middle endpoint pairings give
the two word cases, preserving the full original interval parameters.
See Dehn039, sections 3 and 6--7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct all exterior word paths from the original disk, strips,
sheet formulas and marked tube ends. The actual source pairing determines
which of the two path types and word calculations occurs. -/
theorem exists_original_resolution_word_paths
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q) (c : Bool → P2 → E)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {Fmark : Set X} (f : E → X) (hf : ContinuousOn f S) (hfmark : MapsTo f Q Fmark)
    (τ : C3 → X) (hτ : ContinuousOn τ tube)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    (hsheet0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (hsheet1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    {b : ℝ} (hb : b < 1) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let τ' := τ ∘ tubeArmOrientation s0 s1
      let a0 := c false (0, farArmParameter (!s0))
      let a1 := c false (1, farArmParameter (!s0))
      let oldL0 := c false (0, farArmParameter s0)
      let oldL1 := c false (1, farArmParameter s0)
      let oldR0 := c true (0, farArmParameter s1)
      let oldR1 := c true (1, farArmParameter s1)
      let c0 := c true (0, farArmParameter (!s1))
      let c1 := c true (1, farArmParameter (!s1))
      let WA := c false '' arm (farArmParameter (!s0))
      let WL := c false '' arm (farArmParameter s0)
      let WR := c true '' arm (farArmParameter s1)
      let WC := c true '' arm (farArmParameter (!s1))
      ∃ (pA : MarkedPLIntervalPath Fmark f (A ∩ Q) a0 a1)
        (pC : MarkedPLIntervalPath Fmark f (C ∩ Q) c1 c0)
        (pL : MarkedPLIntervalPath Fmark f L oldL0 u)
        (pR : MarkedPLIntervalPath Fmark f R v oldL1)
        (E0 : MarkedResolutionEndData Fmark τ' b 0)
        (E1 : MarkedResolutionEndData Fmark τ' b 1),
        IsFinitePLBallPair P2 A ((A ∩ Q) ∪ WA) ∧
        IsFinitePLBallPair P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
        IsFinitePLBallPair P2 C ((C ∩ Q) ∪ WC) ∧
        Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
        ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
        (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
        (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
        Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
        IsFinitePLBallPair ℝ (A ∩ Q) {a0, a1} ∧
        IsFinitePLBallPair ℝ (C ∩ Q) {c0, c1} ∧ u ≠ v ∧
        IsFinitePLBallPair ℝ L {oldL0, u} ∧ IsFinitePLBallPair ℝ R {v, oldL1} ∧
        Disjoint L R ∧ L ∪ R = M ∩ Q ∧
        L ∩ WL = {oldL0} ∧ R ∩ WL = {oldL1} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} ∧
        (((u = oldR0 ∧ v = oldR1) ∧
          ∃ (a : Path E0.a E1.a) (β : Path E1.r E1.l)
            (γ : Path E1.c E0.c) (d : Path E0.l E0.r),
            (∀ t : I01, (a t : X) = f (pA.chart t)) ∧
            (∀ t : I01, (β t : X) = f (pR.chart (unitInterval.symm t))) ∧
            (∀ t : I01, (γ t : X) = f (pC.chart t)) ∧
            (∀ t : I01, (d t : X) = f (pL.chart (unitInterval.symm t))) ∧
            ∀ (base : Fmark) (p : Path base E0.z) (q : Path base E1.z),
              let Aword := basedPathWord (p.trans E0.ra) (q.trans E1.ra) a
              let Bword := basedPathWord (q.trans E1.rr) (q.trans E1.rl) β
              let Cword := basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ
              let Dword := basedPathWord (p.trans E0.rl) (p.trans E0.rr) d
              basedPathWord (p.trans E0.ra) (p.trans E0.ra)
                  (((a.trans E1.U).trans γ).trans E0.U.symm) = Aword * Cword ∧
                basedPathWord (p.trans E0.ra) (p.trans E0.ra)
                  (((((((a.trans E1.L.symm).trans β.symm).trans E1.R).trans γ).trans
                    E0.R.symm).trans d.symm).trans E0.L) =
                    Aword * Bword⁻¹ * Cword * Dword⁻¹) ∨
         ((u = oldR1 ∧ v = oldR0) ∧
          ∃ (a : Path E1.a E0.a) (β : Path E0.r E1.l)
            (γ : Path E1.c E0.c) (d : Path E0.l E1.r),
            (∀ t : I01, (a t : X) = f (pA.chart (unitInterval.symm t))) ∧
            (∀ t : I01, (β t : X) = f (pL.chart t)) ∧
            (∀ t : I01, (γ t : X) = f (pC.chart t)) ∧
            (∀ t : I01, (d t : X) = f (pR.chart t)) ∧
            ∀ (base : Fmark) (p : Path base E0.z) (q : Path base E1.z),
              let Aword := basedPathWord (q.trans E1.ra) (p.trans E0.ra) a
              let Bword := basedPathWord (p.trans E0.rr) (q.trans E1.rl) β
              let Cword := basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ
              let Dword := basedPathWord (p.trans E0.rl) (q.trans E1.rr) d
              basedPathWord (q.trans E1.ra) (q.trans E1.ra)
                  (((a.trans E0.U).trans γ.symm).trans E1.U.symm) = Aword * Cword⁻¹ ∧
                basedPathWord (q.trans E1.ra) (q.trans E1.ra)
                  (((((((a.trans E0.L.symm).trans d).trans E1.R).trans γ).trans
                    E0.R.symm).trans β).trans E1.L) = Aword * Dword * Cword * Bword)) := by
  obtain ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, hpair, huv, hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ⟩ :=
    exists_original_exterior_paths hS c hcPL hci hcS hcQ hdisj f hf hfmark
  let τ' := τ ∘ tubeArmOrientation s0 s1
  have hτ' : ContinuousOn τ' tube := hτ.comp
    (tubeArmOrientation s0 s1).continuous.continuousOn
    (fun z hz ↦ (tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
  have hτmark' (z : C3) (hz : z ∈ tube) (ht : z.2 = 0 ∨ z.2 = 1) : τ' z ∈ Fmark := by
    apply hτmark _ ((tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
    simpa only [tubeArmOrientation_longitudinal] using ht
  obtain ⟨E0, E1, hwordsA, hwordsB⟩ :=
    exists_marked_resolution_end_word_calculations τ' hτ' hτmark' hb
  have hcorners (t : I01) := reoriented_tube_old_arm_equations f (c false) (c true)
    τ hsheet0 hsheet1 s0 s1 t
  have hAa0 : pA.initial = E0.a := Subtype.ext
    (pA.initial_val.trans ((hcorners 0).1.trans E0.a_val.symm))
  have hAa1 : pA.terminal = E1.a := Subtype.ext
    (pA.terminal_val.trans ((hcorners 1).1.trans E1.a_val.symm))
  have hCc1 : pC.initial = E1.c := Subtype.ext
    (pC.initial_val.trans ((hcorners 1).2.2.2.trans E1.c_val.symm))
  have hCc0 : pC.terminal = E0.c := Subtype.ext
    (pC.terminal_val.trans ((hcorners 0).2.2.2.trans E0.c_val.symm))
  have hLr0 : pL.initial = E0.r := Subtype.ext
    (pL.initial_val.trans ((hcorners 0).2.2.1.trans E0.r_val.symm))
  have hRr1 : pR.terminal = E1.r := Subtype.ext
    (pR.terminal_val.trans ((hcorners 1).2.2.1.trans E1.r_val.symm))
  let γ : Path E1.c E0.c := pC.path.cast hCc1.symm hCc0.symm
  refine ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR, E0, E1,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, huv, hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ, ?_⟩
  rcases hpair with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hLl0 : pL.terminal = E0.l := Subtype.ext
      (pL.terminal_val.trans ((congrArg f hu).trans
        ((hcorners 0).2.1.trans E0.l_val.symm)))
    have hRl1 : pR.initial = E1.l := Subtype.ext
      (pR.initial_val.trans ((congrArg f hv).trans
        ((hcorners 1).2.1.trans E1.l_val.symm)))
    let a : Path E0.a E1.a := pA.path.cast hAa0.symm hAa1.symm
    let β : Path E1.r E1.l := pR.path.symm.cast hRr1.symm hRl1.symm
    let d : Path E0.l E0.r := pL.path.symm.cast hLl0.symm hLr0.symm
    refine Or.inl ⟨⟨hu, hv⟩, a, β, γ, d, pA.path_val,
      (fun t ↦ pR.path_val (unitInterval.symm t)), pC.path_val,
      (fun t ↦ pL.path_val (unitInterval.symm t)), ?_⟩
    intro base p q
    exact hwordsA base p q a β γ d
  · have hLl1 : pL.terminal = E1.l := Subtype.ext
      (pL.terminal_val.trans ((congrArg f hu).trans
        ((hcorners 1).2.1.trans E1.l_val.symm)))
    have hRl0 : pR.initial = E0.l := Subtype.ext
      (pR.initial_val.trans ((congrArg f hv).trans
        ((hcorners 0).2.1.trans E0.l_val.symm)))
    let a : Path E1.a E0.a := pA.path.symm.cast hAa1.symm hAa0.symm
    let β : Path E0.r E1.l := pL.path.cast hLr0.symm hLl1.symm
    let d : Path E0.l E1.r := pR.path.cast hRl0.symm hRr1.symm
    refine Or.inr ⟨⟨hu, hv⟩, a, β, γ, d,
      (fun t ↦ pA.path_val (unitInterval.symm t)), pL.path_val, pC.path_val, pR.path_val, ?_⟩
    intro base p q
    exact hwordsB base p q a β γ d

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalOldEndPaths
section
set_option maxHeartbeats 1200000
/-!
# The original strip ends are the reoriented old diagonals

The exact affine parameter is retained across the source strip, the original
sheet formula, and the marked diagonal constructed in the endpoint square.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The selected orientation sends both entire new diagonals to the
original outer-to-middle sheet parameters, with the same parameter value. -/
theorem tubeArmOrientation_old_diagonals (s0 s1 : Bool) (t : ℝ) (s : unitInterval) :
    tubeArmOrientation s0 s1 ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), t) =
      ((originalStripEndParameter s0 s, originalStripEndParameter s0 s), t) ∧
    tubeArmOrientation s0 s1 ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), t) =
      ((originalStripEndParameter s1 s, -originalStripEndParameter s1 s), t) := by
  cases s0 <;> cases s1 <;> constructor <;>
    ext <;> simp [tubeArmOrientation, originalStripEndParameter, farArmParameter] <;> ring

/-- The original two sheet equations identify both full strip-end paths
with the actual reoriented diagonals in the target. -/
theorem reoriented_tube_old_end_equations
    {E X : Type*} [TopologicalSpace E]
    (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (hc0 : ContinuousOn c0 source) (hc1 : ContinuousOn c1 source)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) (t s : unitInterval) :
    f (originalStripEndPath c0 hc0 t s0 s) =
      (τ ∘ tubeArmOrientation s0 s1) ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ)) ∧
    f (originalStripEndPath c1 hc1 t s1 s) =
      (τ ∘ tubeArmOrientation s0 s1) ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ)) := by
  obtain ⟨hAR, hCL⟩ := tubeArmOrientation_old_diagonals s0 s1 (t : ℝ) s
  dsimp only [Function.comp_apply]
  rw [hAR, hCL, originalStripEndPath_val, originalStripEndPath_val]
  exact ⟨h0 _ ⟨t.property, originalStripEndParameter_mem s0 s⟩,
    h1 _ ⟨t.property, originalStripEndParameter_mem s1 s⟩⟩

/-- The marked old diagonal data evaluates to the original source strip
paths after the original map, at every parameter including both endpoints. -/
theorem marked_old_end_data_original_strip_values
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {Fmark : Set X}
    (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (hc0 : ContinuousOn c0 source) (hc1 : ContinuousOn c1 source)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) {b : ℝ} (t : unitInterval)
    (d : MarkedResolutionEndData Fmark (τ ∘ tubeArmOrientation s0 s1) b t)
    (D : MarkedResolutionOldEndData d) (s : unitInterval) :
    (D.AR s : X) = f (originalStripEndPath c0 hc0 t s0 s) ∧
      (D.CL s : X) = f (originalStripEndPath c1 hc1 t s1 s) := by
  obtain ⟨hAR, hCL⟩ := reoriented_tube_old_end_equations f c0 c1 τ hc0 hc1 h0 h1 s0 s1 t s
  exact ⟨(D.AR_val s).trans hAR.symm, (D.CL_val s).trans hCL.symm⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Geometry.Riemannian.Metric
section
set_option maxHeartbeats 1200000
/-! Source: Mapher06/Poincare-MorganTian, `PoincareMT/Definitions/Ch01/RiemannianMetric.lean`,
revision `b2c3c64781fee22edfd683a224d4f8d280e2e9ce`. Only imports and module placement are changed.
See `references/ricci-flow/mapher/shared-foundations.json`. -/


/-!
# Explicit Riemannian metric and connection data

The chosen metric is an argument of each operation, including extended distance.
This follows Morgan-Tian, printed pp. 3-4, using Mathlib's tangent bundle and
connection conventions. The distance uses C^1 paths; transport to the book's
smooth-path convention is a separate obligation. See reviews/contracts/metric-v1.md.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Bundle ENNReal

universe u

namespace PoincareMT

/-- A smooth positive-definite symmetric metric on a manifold without boundary. -/
abbrev RiemannianMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (TangentSpace (𝓡 n) : M → Type _)

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

namespace RiemannianMetric

/-- The norm of a tangent vector in the explicitly chosen metric. -/
noncomputable def tangentNorm (g : RiemannianMetric n M) (x : M)
    (v : TangentSpace (𝓡 n) x) : ℝ :=
  Real.sqrt (g.inner x v v)

/-- The derivative-integral functional; geometric length requires a regular path. -/
noncomputable def pathELength (g : RiemannianMetric n M) (γ : ℝ → M)
    (a b : ℝ) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.pathELength (𝓡 n) γ a b

/-- The infimum of C^1 path lengths, retaining infinity between path components. -/
noncomputable def edist (g : RiemannianMetric n M) (x y : M) : ℝ≥0∞ :=
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  Manifold.riemannianEDist (𝓡 n) x y

/-- An open metric ball, with the empty set as its value for nonpositive radii. -/
def ball (g : RiemannianMetric n M) (x : M) (r : ℝ) : Set M :=
  {y | g.edist x y < ENNReal.ofReal r}

end RiemannianMetric

end PoincareMT
end

-- PoincareLib.Geometry.RicciFlow.CanonicalNeighborhood.RoundCylinder
section
set_option maxHeartbeats 1200000
/-!
# Round-cylinder metrics and spatial jet comparison

Adapted from Mapher, `PoincareMT/Definitions/Ch09/RoundCylinderGeometry.lean`, commit
`4a6b36794e04c3fac86663910a73a924fed43f23`.
Declaration bodies are retained; only the required definition closure is imported.
See `references/ricci-flow/mapher/reviewed-bounded-distance.md`.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators

universe u

namespace PoincareMT

abbrev UnitTwoSphere :=
  {x : EuclideanSpace ℝ (Fin 3) // x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}

abbrev RoundCylinderSpace := UnitTwoSphere × ℝ

abbrev RoundCylinderCoordinates := EuclideanSpace ℝ (Fin 2) × ℝ

abbrev RoundCylinderTangent (z : RoundCylinderSpace) :=
  TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) z

abbrev RoundCylinderTwoTensor :=
  (z : RoundCylinderSpace) → RoundCylinderTangent z → RoundCylinderTangent z → ℝ

noncomputable def EvolvingRoundCylinderMetric (u : ℝ) : RoundCylinderTwoTensor :=
  fun z v w ↦
    2 * (1 - u) * inner ℝ
      (mfderiv (𝓡 2) (𝓡 3) (fun x : UnitTwoSphere ↦ x.1) z.1 v.1)
      (mfderiv (𝓡 2) (𝓡 3) (fun x : UnitTwoSphere ↦ x.1) z.1 w.1) +
      v.2 * w.2

noncomputable def roundCylinderCoordinateBasis : Fin 3 → RoundCylinderCoordinates :=
  ![(EuclideanSpace.basisFun (Fin 2) ℝ 0, 0),
    (EuclideanSpace.basisFun (Fin 2) ℝ 1, 0), (0, 1)]

noncomputable def roundCylinderPullback
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (coordinate : RoundCylinderSpace → M) :
    RoundCylinderTwoTensor :=
  fun z v w ↦ g.inner (coordinate z)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z w)

noncomputable def roundCylinderTensorCoefficient (B : RoundCylinderTwoTensor)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    (p : RoundCylinderCoordinates) (a b : Fin 3) : ℝ :=
  let z : RoundCylinderSpace := (c.symm p.1, p.2)
  let v := roundCylinderCoordinateBasis a
  let w := roundCylinderCoordinateBasis b
  B z (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 v.1, v.2)
    (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 w.1, w.2)

noncomputable def roundCylinderGram (u : ℝ)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    (p : RoundCylinderCoordinates) : Matrix (Fin 3) (Fin 3) ℝ :=
  roundCylinderTensorCoefficient (EvolvingRoundCylinderMetric u) c p

noncomputable def roundCylinderChristoffel (u : ℝ)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    (p : RoundCylinderCoordinates) (a b d : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 3, (roundCylinderGram u c p)⁻¹ a j *
    (fderiv ℝ (fun q ↦ roundCylinderGram u c q d j) p
        (roundCylinderCoordinateBasis b) +
      fderiv ℝ (fun q ↦ roundCylinderGram u c q b j) p
        (roundCylinderCoordinateBasis d) -
      fderiv ℝ (fun q ↦ roundCylinderGram u c q b d) p
        (roundCylinderCoordinateBasis j))

noncomputable def roundCylinderTensorDerivative (u : ℝ)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    {r : ℕ} (T : RoundCylinderCoordinates → (Fin r → Fin 3) → ℝ) :
    RoundCylinderCoordinates → (Fin (r + 1) → Fin 3) → ℝ :=
  fun p a ↦
    fderiv ℝ (fun q ↦ T q (fun i ↦ a i.succ)) p
        (roundCylinderCoordinateBasis (a 0)) -
      ∑ i : Fin r, ∑ j : Fin 3,
        roundCylinderChristoffel u c p j (a 0) (a i.succ) *
          T p (Function.update (fun k ↦ a k.succ) i j)

noncomputable def roundCylinderIteratedDerivative (u : ℝ)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    (B : RoundCylinderTwoTensor) :
    (k : ℕ) → RoundCylinderCoordinates → (Fin (2 + k) → Fin 3) → ℝ
  | 0 => fun p a ↦ roundCylinderTensorCoefficient B c p (a 0) (a 1) -
      roundCylinderGram u c p (a 0) (a 1)
  | k + 1 => roundCylinderTensorDerivative u c (roundCylinderIteratedDerivative u c B k)

noncomputable def roundCylinderTensorNormSquared (u : ℝ)
    (c : OpenPartialHomeomorph UnitTwoSphere (EuclideanSpace ℝ (Fin 2)))
    (p : RoundCylinderCoordinates) {r : ℕ} (T : (Fin r → Fin 3) → ℝ) : ℝ :=
  ∑ a : Fin r → Fin 3, ∑ b : Fin r → Fin 3,
    (∏ i : Fin r, (roundCylinderGram u c p)⁻¹ (a i) (b i)) * T a * T b

noncomputable def roundCylinderJetErrorSquared (u : ℝ) (B : RoundCylinderTwoTensor)
    (order : ℕ) (z : RoundCylinderSpace) : ℝ :=
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) z.1
  let p : RoundCylinderCoordinates := (c z.1, z.2)
  ∑ k ∈ Finset.range (order + 1),
    roundCylinderTensorNormSquared u c p (roundCylinderIteratedDerivative u c B k p)

def RoundCylinderTensorSmoothOn (epsilon : ℝ) (B : RoundCylinderTwoTensor) : Prop :=
  ∀ (q : UnitTwoSphere) (a b : Fin 3),
    ContDiffOn ℝ ∞
      (fun p : RoundCylinderCoordinates =>
        roundCylinderTensorCoefficient B
          (chartAt (EuclideanSpace ℝ (Fin 2)) q) p a b)
      ((chartAt (EuclideanSpace ℝ (Fin 2)) q).target ×ˢ
        Set.Ioo (-epsilon⁻¹) epsilon⁻¹)

def RoundCylinderClose (epsilon u : ℝ) (B : RoundCylinderTwoTensor) : Prop :=
  RoundCylinderTensorSmoothOn epsilon B ∧
    ∃ bound : ℝ, bound < epsilon ^ 2 ∧
      ∀ z : RoundCylinderSpace, z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
        roundCylinderJetErrorSquared u B ⌊epsilon⁻¹⌋₊ z ≤ bound

def RoundCylinderFamilyClose (epsilon : ℝ) (I : Set ℝ)
    (B : ℝ → RoundCylinderTwoTensor) : Prop :=
  (∀ u ∈ I, RoundCylinderTensorSmoothOn epsilon (B u)) ∧
    ∃ bound : ℝ, bound < epsilon ^ 2 ∧
      ∀ u ∈ I, ∀ z : RoundCylinderSpace,
        z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ →
          roundCylinderJetErrorSquared u (B u) ⌊epsilon⁻¹⌋₊ z ≤ bound

end PoincareMT
end

-- PoincareLib.Geometry.RicciFlow.CanonicalNeighborhood.Models
section
set_option maxHeartbeats 1200000
/-!
# Smooth models of canonical neighborhoods

Adapted from Mapher, `PoincareMT/Definitions/Ch09/NeckCapTopology.lean`, commit
`4a6b36794e04c3fac86663910a73a924fed43f23`.
Declaration bodies are retained; only the required definition closure is imported.
See `references/ricci-flow/mapher/reviewed-bounded-distance.md`.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators

universe u

namespace PoincareMT

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M]

abbrev UnitThreeSphere :=
  {x : EuclideanSpace ℝ (Fin 4) // x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

instance realProjectiveThreeSetoid : Setoid UnitThreeSphere where
  r x y := x = y ∨ x = -y
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x; exact Or.inl rfl
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h]; simp)
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (by simpa [hxy] using hyz)
      · exact Or.inr (by simpa [hyz] using hxy)
      · exact Or.inl (by rw [hxy, hyz]; simp)

abbrev RealProjectiveThree := Quotient realProjectiveThreeSetoid

abbrev PuncturedRealProjectiveThree (p : RealProjectiveThree) :=
  {q : RealProjectiveThree // q ≠ p}

structure StandardProjectiveSmoothCover (Q : Type u) [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] where
  cover : UnitThreeSphere → Q
  surjective : Function.Surjective cover
  fibers : ∀ x y, cover x = cover y ↔ x = y ∨ x = -y
  local_diffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ cover

structure StandardPuncturedProjectiveCover (Q : Type u) [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
    (p : RealProjectiveThree) (U : Set Q) where
  cover : UnitThreeSphere → Q
  image_eq : cover '' {x | Quotient.mk' x ≠ p} = U
  fibers : ∀ x y : UnitThreeSphere, Quotient.mk' x ≠ p → Quotient.mk' y ≠ p →
    (cover x = cover y ↔ x = y ∨ x = -y)
  local_diffeomorph : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ cover
    {x | Quotient.mk' x ≠ p}

structure SmoothProjectiveDoubleModel (Q : Type u) [TopologicalSpace Q]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] where
  compact : IsCompact (Set.univ : Set Q)
  connected : IsConnected (Set.univ : Set Q)
  sphere : Set Q
  first_region : Set Q
  second_region : Set Q
  first_open : IsOpen first_region
  second_open : IsOpen second_region
  disjoint : Disjoint first_region second_region
  sphere_disjoint : Disjoint sphere (first_region ∪ second_region)
  cover : first_region ∪ second_region ∪ sphere = Set.univ
  first_puncture : RealProjectiveThree
  second_puncture : RealProjectiveThree
  first_model : StandardPuncturedProjectiveCover Q first_puncture first_region
  second_model : StandardPuncturedProjectiveCover Q second_puncture second_region
  collar : RoundCylinderSpace → Q
  collar_local_diffeomorph : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ))
    (𝓡 3) ∞ collar (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  collar_injective : Set.InjOn collar (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1)
  collar_open : IsOpen (collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1))
  collar_sphere : collar '' (Set.univ ×ˢ ({0} : Set ℝ)) = sphere
  collar_negative : collar '' (Set.univ ×ˢ Set.Ioo (-1 : ℝ) 0) ⊆ first_region
  collar_positive : collar '' (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1) ⊆ second_region

inductive CapModelKind
  | euclidean
  | puncturedProjective
deriving DecidableEq

structure CapModelEquivalence (kind : CapModelKind) (p : RealProjectiveThree)
    (carrier : Set M) where
  model : Type u
  model_topology : TopologicalSpace model
  model_charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model
  model_manifold : IsManifold (𝓡 3) ∞ model
  standard_model :
    letI : TopologicalSpace model := model_topology
    match kind with
    | .euclidean => model ≃ₜ ULift.{u} (EuclideanSpace ℝ (Fin 3))
    | .puncturedProjective =>
        model ≃ₜ ULift.{u} (PuncturedRealProjectiveThree p)
  standard_smooth :
    letI : TopologicalSpace model := model_topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model := model_charted
    match kind with
    | .euclidean => Nonempty (Diffeomorph (𝓡 3) (𝓡 3) model
        (EuclideanSpace ℝ (Fin 3)) ∞)
    | .puncturedProjective =>
        Nonempty (StandardPuncturedProjectiveCover model p Set.univ)
  forward : M → model
  inverse : model → M
  inverse_mem : ∀ y, inverse y ∈ carrier
  left_inverse : ∀ x ∈ carrier, inverse (forward x) = x
  right_inverse : ∀ y, forward (inverse y) = y
  forward_smooth :
    letI : TopologicalSpace model := model_topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model := model_charted
    letI : IsManifold (𝓡 3) ∞ model := model_manifold
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ forward carrier
  inverse_smooth :
    letI : TopologicalSpace model := model_topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model := model_charted
    letI : IsManifold (𝓡 3) ∞ model := model_manifold
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ inverse Set.univ

inductive ClosedComponentKind
  | threeSphere
  | realProjectiveThree
  | realProjectiveThreeConnectedSum
deriving DecidableEq

structure RealProjectiveThreeConnectedSumModel (Y : Type u)
    (τ : TopologicalSpace Y) where
  sphere : Set Y
  sphere_model : sphere ≃ₜ UnitTwoSphere
  first_piece : Set Y
  second_piece : Set Y
  union_eq : first_piece ∪ second_piece = Set.univ
  intersection_eq : first_piece ∩ second_piece = sphere
  first_puncture : RealProjectiveThree
  second_puncture : RealProjectiveThree
  first_piece_model :
    letI : TopologicalSpace Y := τ
    (first_piece \ sphere : Set Y) ≃ₜ PuncturedRealProjectiveThree first_puncture
  second_piece_model :
    letI : TopologicalSpace Y := τ
    (second_piece \ sphere : Set Y) ≃ₜ PuncturedRealProjectiveThree second_puncture

structure ClosedComponentModel (kind : ClosedComponentKind) where
  carrier : Type u
  carrier_topology : TopologicalSpace carrier
  compact : CompactSpace carrier
  connected : IsConnected (Set.univ : Set carrier)
  standard_model :
    match kind with
    | .threeSphere => carrier ≃ₜ UnitThreeSphere
    | .realProjectiveThree => carrier ≃ₜ RealProjectiveThree
    | .realProjectiveThreeConnectedSum =>
        RealProjectiveThreeConnectedSumModel carrier carrier_topology

structure SmoothClosedComponentModel (kind : ClosedComponentKind) (Y : Set M) where
  model : Type u
  model_topology : TopologicalSpace model
  model_charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model
  model_manifold : IsManifold (𝓡 3) ∞ model
  standard_model :
    letI : TopologicalSpace model := model_topology
    match kind with
    | .threeSphere => model ≃ₜ UnitThreeSphere
    | .realProjectiveThree => model ≃ₜ RealProjectiveThree
    | .realProjectiveThreeConnectedSum =>
        RealProjectiveThreeConnectedSumModel model model_topology
  standard_smooth :
    letI : TopologicalSpace model := model_topology
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) model := model_charted
    match kind with
    | .threeSphere => Nonempty (Diffeomorph (𝓡 3) (𝓡 3) model UnitThreeSphere ∞)
    | .realProjectiveThree => Nonempty (StandardProjectiveSmoothCover model)
    | .realProjectiveThreeConnectedSum => Nonempty (SmoothProjectiveDoubleModel model)
  forward : model → M
  inverse : M → model
  forward_mem : ∀ y, forward y ∈ Y
  left_inverse : ∀ x ∈ Y, forward (inverse x) = x
  right_inverse : ∀ y, inverse (forward y) = y
  forward_smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ forward
  inverse_smooth : ContMDiffOn (𝓡 3) (𝓡 3) ∞ inverse Y

structure ClosedComponentCertificate (kind : ClosedComponentKind) (Y : Set M) where
  model : ClosedComponentModel.{u} kind
  homeomorph :
    letI : TopologicalSpace model.carrier := model.carrier_topology
    Y ≃ₜ model.carrier
  connected : IsConnected Y
  compact : IsCompact Y
  component : ∃ x : M, Y = connectedComponent x
  smooth_model : SmoothClosedComponentModel kind Y
  model_transport :
    letI : TopologicalSpace model.carrier := model.carrier_topology
    letI : TopologicalSpace smooth_model.model := smooth_model.model_topology
    ∃ e : model.carrier ≃ₜ smooth_model.model,
      ∀ x : Y, e (homeomorph x) = smooth_model.inverse x.1

end PoincareMT
end

-- PoincareLib.Topology.Manifold.NeckCap.Models
section
set_option maxHeartbeats 1200000
/-!
# Cylinder and sphere-bundle models

Adapted from Mapher, `PoincareMT/Definitions/Ch09/NeckCapTopology.lean`, commit
`f927d9e1f0810042766d3b5f64d3f4da02ee93cc`. Declaration bodies are retained.
The standard projective and closed-component models are imported from the
canonical-neighborhood model module.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Bundle ENNReal

universe u

namespace PoincareMT

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M]

abbrev UnitCircle :=
  {x : EuclideanSpace ℝ (Fin 2) // x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}

abbrev CapModel (kind : CapModelKind) (p : RealProjectiveThree) : Type u :=
  match kind with
  | .euclidean => ULift.{u} (EuclideanSpace ℝ (Fin 3))
  | .puncturedProjective => ULift.{u} (PuncturedRealProjectiveThree p)

/-- A standard smooth cylinder on the actual displayed open region. -/
structure OpenCylinderModel (U : Set M) where
  homeomorph : (UnitTwoSphere × Set.Ioo (0 : ℝ) 1) ≃ₜ U
  coordinate : RoundCylinderSpace → M
  coordinate_eq : ∀ z : UnitTwoSphere × Set.Ioo (0 : ℝ) 1,
    homeomorph z = coordinate (z.1, (z.2 : ℝ))
  coordinate_smooth : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
    (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  inverse : M → RoundCylinderSpace
  inverse_mem : ∀ x ∈ U, inverse x ∈ Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  left_inverse : Set.LeftInvOn inverse coordinate (Set.univ ×ˢ Set.Ioo (0 : ℝ) 1)
  right_inverse : Set.LeftInvOn coordinate inverse U
  inverse_smooth : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ inverse U

def OpenCylinderModel.tail {U : Set M} (T : OpenCylinderModel U)
    (side : Bool) (a : ℝ) : Set M :=
  T.coordinate '' (Set.univ ×ˢ if side then Set.Ioo a 1 else Set.Ioo 0 a)

def OpenCylinderModel.middleSphere {U : Set M} (T : OpenCylinderModel U) : Set M :=
  T.coordinate '' (Set.univ ×ˢ ({1 / 2} : Set ℝ))

def SmoothSphereIsotopicIn (U S₀ S₁ : Set M) : Prop :=
  ∃ H : ℝ × UnitTwoSphere → M,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ H
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun z ↦ H (t, z)) ∧
        Set.range (fun z ↦ H (t, z)) ⊆ U) ∧
    Set.range (fun z ↦ H (0, z)) = S₀ ∧ Set.range (fun z ↦ H (1, z)) = S₁

structure SphereBundleCircleModel where
  carrier : Type u
  carrier_topology : TopologicalSpace carrier
  carrier_charted : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier
  carrier_manifold : IsManifold (𝓡 3) ∞ carrier
  projection : carrier → UnitCircle
  projection_continuous : Continuous projection
  projection_surjective : Function.Surjective projection
  projection_smooth : ContMDiff (𝓡 3) (𝓡 1) ∞ projection
  local_trivialization : ∀ b : UnitCircle, ∃ U : Set UnitCircle,
    IsOpen U ∧ b ∈ U ∧
      ∃ f : carrier → UnitTwoSphere × UnitCircle,
      ∃ g : UnitTwoSphere × UnitCircle → carrier,
        f '' (projection ⁻¹' U) = Set.univ ×ˢ U ∧
        Set.LeftInvOn g f (projection ⁻¹' U) ∧
        Set.LeftInvOn f g (Set.univ ×ˢ U) ∧
        ContMDiffOn (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ f (projection ⁻¹' U) ∧
        ContMDiffOn ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (Set.univ ×ˢ U) ∧
        ∀ x ∈ projection ⁻¹' U, (f x).2 = projection x

end PoincareMT
end

-- PoincareLib.Topology.Manifold.NeckCap.Fibration.Quotient.Circle
section
set_option maxHeartbeats 1200000
/-!
# Smooth unit-period coordinates on the model circle

The circle in the sphere-bundle contract is the unit sphere in Euclidean
two-space. Transfer the standard complex exponential to that exact model,
with period one and fibers given by integer differences.

Reference: Morgan--Tian, corrected Lemma A.20, p. 508.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped Manifold ContDiff Topology

namespace PoincareMT

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

/-- The standard complex circle and the Euclidean circle have the same
smooth sphere structure under the orthonormal real coordinate map. -/
noncomputable def complexCircleDiffeomorph :
    Diffeomorph (𝓡 1) (𝓡 1) Circle UnitCircle ∞ where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z, by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
      using z.norm_coe⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z, by
    change Complex.orthonormalBasisOneI.repr.symm z ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
      using z.property⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z)
  contMDiff_toFun := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (contMDiff_coe_sphere (n := 1))).codRestrict_sphere (n := 1) (fun z => by
      simpa only [comp_apply, Metric.mem_sphere, dist_zero_right,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.norm_map] using z.property)
  contMDiff_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 1))).codRestrict_sphere (n := 1) (fun z => by
        simpa only [comp_apply, Metric.mem_sphere, dist_zero_right,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LinearIsometryEquiv.norm_map] using z.property)

/-- The unit-period exponential into the exact frozen circle model. -/
noncomputable def unitCircleExp (t : ℝ) : UnitCircle :=
  complexCircleDiffeomorph (Circle.exp ((2 * Real.pi) * t))

theorem contMDiff_unitCircleExp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ unitCircleExp :=
  complexCircleDiffeomorph.contMDiff.comp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)

theorem unitCircleExp_surjective : Surjective unitCircleExp := by
  intro z
  obtain ⟨t, ht⟩ := Circle.exp_surjective (complexCircleDiffeomorph.symm z)
  refine ⟨t / (2 * Real.pi), ?_⟩
  dsimp [unitCircleExp]
  rw [mul_div_cancel₀ _ (ne_of_gt Real.two_pi_pos), ht,
    complexCircleDiffeomorph.apply_symm_apply]

theorem unitCircleExp_eq_iff {s t : ℝ} :
    unitCircleExp s = unitCircleExp t ↔ ∃ n : ℤ, s = t + n := by
  change complexCircleDiffeomorph.toEquiv (Circle.exp ((2 * Real.pi) * s)) =
    complexCircleDiffeomorph.toEquiv (Circle.exp ((2 * Real.pi) * t)) ↔ _
  rw [complexCircleDiffeomorph.toEquiv.injective.eq_iff, Circle.exp_eq_exp]
  apply exists_congr
  intro n
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · intro h
    rw [h]
    ring

theorem unitCircleExp_periodic : Periodic unitCircleExp 1 := by
  intro t
  exact unitCircleExp_eq_iff.mpr ⟨1, by simp⟩

theorem unitCircleExp_add_int (t : ℝ) (n : ℤ) :
    unitCircleExp (t + n) = unitCircleExp t :=
  unitCircleExp_eq_iff.mpr ⟨n, rfl⟩

theorem isCoveringMap_unitCircleExp : IsCoveringMap unitCircleExp := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (2 * Real.pi) (ne_of_gt Real.two_pi_pos))
  exact (Circle.isCoveringMap_exp.comp_homeomorph e).homeomorph_comp
    complexCircleDiffeomorph.toHomeomorph

/-- The standard exponential has smooth local inverse branches on every
translated open interval of angular length `2 * pi`. -/
theorem isLocalDiffeomorph_circleExp : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  intro a
  let V : Set Circle := {z | ((z / Circle.exp a : Circle) : ℂ) ∈ Complex.slitPlane}
  have hrotate : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle => (z : ℂ) / (Circle.exp a : ℂ)) :=
    (contDiff_id.div_const _).contMDiff.comp (contMDiff_coe_sphere (n := 1))
  let P : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞ := {
    toFun := Circle.exp
    invFun := fun z => a + Complex.arg (z / Circle.exp a : Circle)
    source := Ioo (a - Real.pi) (a + Real.pi)
    target := V
    map_source' := by
      intro t ht
      change ((Circle.exp t / Circle.exp a : Circle) : ℂ) ∈ Complex.slitPlane
      rw [← Circle.exp_sub, Circle.coe_exp]
      apply Complex.expOpenPartialHomeomorph.map_source
      change (-(Real.pi) < (((t - a : ℝ) : ℂ) * Complex.I).im) ∧
        ((((t - a : ℝ) : ℂ) * Complex.I).im < Real.pi)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      constructor <;> linarith [ht.1, ht.2]
    map_target' := by
      intro z hz
      have hlo := Complex.neg_pi_lt_arg ((z / Circle.exp a : Circle) : ℂ)
      have hhi := lt_of_le_of_ne (Complex.arg_le_pi ((z / Circle.exp a : Circle) : ℂ))
        (Complex.slitPlane_arg_ne_pi hz)
      constructor <;> linarith
    left_inv' := by
      intro t ht
      rw [← Circle.exp_sub, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
      ring
    right_inv' := by
      intro z _
      rw [Circle.exp_add, Circle.exp_arg]
      simp [div_eq_mul_inv, mul_left_comm]
    open_source := isOpen_Ioo
    open_target := Complex.isOpen_slitPlane.preimage hrotate.continuous
    contMDiffOn_toFun := contMDiff_circleExp.contMDiffOn
    contMDiffOn_invFun := by
      intro z hz
      have hlog : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞
          (fun z : Circle => Complex.log ((z : ℂ) / (Circle.exp a : ℂ))) z :=
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ).contMDiffAt.comp z (hrotate z)
      have him := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hlog
      have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun z : Circle => Complex.arg (z / Circle.exp a : Circle)) z := by
        change ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun z : Circle => (Complex.log ((z : ℂ) / (Circle.exp a : ℂ))).im) z at him
        simpa only [Complex.log_im, Circle.coe_div] using him
      exact ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp z harg).contMDiffWithinAt }
  exact ⟨P, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    fun _ _ => rfl⟩

theorem isLocalDiffeomorph_unitCircleExp :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ unitCircleExp := by
  let e : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toEquiv := Equiv.mulLeft₀ (2 * Real.pi) (ne_of_gt Real.two_pi_pos)
    contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
    contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  intro t
  exact ((e.isLocalDiffeomorph t).comp (𝓡 1) Circle
    (isLocalDiffeomorph_circleExp (e t))).comp (𝓡 1) UnitCircle
      (complexCircleDiffeomorph.isLocalDiffeomorph (Circle.exp (e t)))

end PoincareMT
end

-- PoincareLib.Topology.Manifold.Schoenflies.Isotopy.Circle.Reparametrization.Lift
section
set_option maxHeartbeats 1200000
/-! # Smooth real lifts of circle diffeomorphisms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Poincare.Manifold.Schoenflies

private abbrev E2 := EuclideanSpace Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1

open PoincareMT

/-- A continuous lift through the standard circle covering is smooth whenever
the map it lifts is smooth. -/
theorem contDiff_circle_lift {f : Real → S1}
    (hf : ContMDiff 𝓘(Real, Real) (𝓡 1) ∞ f)
    {L : Real → Real} (hL : Continuous L)
    (hlift : ∀ t, unitCircleExp (L t) = f t) : ContDiff Real ∞ L := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let H := isLocalDiffeomorph_unitCircleExp (L t)
  have hs : ContMDiffAt 𝓘(Real, Real) 𝓘(Real, Real) ∞
      (fun s => H.localInverse (f s)) t := by
    have h := H.localInverse_contMDiffAt
    rw [hlift t] at h
    exact h.comp t (hf t)
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hL.continuousAt
    (H.localInverse.open_target.mem_nhds H.localInverse_mem_target)] with s hs
  rw [← hlift s]
  exact (H.localInverse_left_inv hs).symm

/-- Every smooth circle diffeomorphism lifts to a smooth diffeomorphism of the
real line. The inverse lift is fixed by its value over the initial point. -/
theorem exists_real_diffeomorph_lift_circle
    (q : Diffeomorph (𝓡 1) (𝓡 1) S1 S1 ∞) :
    ∃ L : Real ≃ₘ[Real] Real, ∀ t,
      unitCircleExp (L t) = q (unitCircleExp t) := by
  obtain ⟨b, hb⟩ := unitCircleExp_surjective (q (unitCircleExp 0))
  obtain ⟨L, ⟨hL0, hL⟩, _⟩ := isCoveringMap_unitCircleExp.existsUnique_continuousMap_lifts
    ⟨fun t => q (unitCircleExp t), q.continuous.comp contMDiff_unitCircleExp.continuous⟩
    0 b hb
  have hLt (t : Real) : unitCircleExp (L t) = q (unitCircleExp t) := congrFun hL t
  have hb' : unitCircleExp 0 = q.symm (unitCircleExp (L 0)) := by rw [hLt]; simp
  obtain ⟨K, ⟨hK0, hK⟩, _⟩ := isCoveringMap_unitCircleExp.existsUnique_continuousMap_lifts
    ⟨fun t => q.symm (unitCircleExp t),
      q.symm.continuous.comp contMDiff_unitCircleExp.continuous⟩ (L 0) 0 hb'
  have hKt (t : Real) : unitCircleExp (K t) = q.symm (unitCircleExp t) := congrFun hK t
  have hKL : (fun t => K (L t)) = id :=
    isCoveringMap_unitCircleExp.eq_of_comp_eq (K.continuous.comp L.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) 0 hK0
  have hLK : (fun t => L (K t)) = id :=
    isCoveringMap_unitCircleExp.eq_of_comp_eq (L.continuous.comp K.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) (L 0) (by simp [hK0])
  let D : Real ≃ₘ[Real] Real := {
    toFun := L
    invFun := K
    left_inv := congrFun hKL
    right_inv := congrFun hLK
    contMDiff_toFun := (contDiff_circle_lift
      (q.contMDiff.comp contMDiff_unitCircleExp) L.continuous hLt).contMDiff
    contMDiff_invFun := (contDiff_circle_lift
      (q.symm.contMDiff.comp contMDiff_unitCircleExp) K.continuous hKt).contMDiff }
  exact ⟨D, hLt⟩

/-- An increasing real lift of an injective circle map advances by one
unit period. Injectivity rules out winding more than once. -/
theorem add_one_of_strictMono_circle_lift {L : Real → Real}
    (hL : Continuous L) (hm : StrictMono L)
    (hperiod : ∀ t, unitCircleExp (L (t + 1)) = unitCircleExp (L t))
    (hinj : ∀ s t, unitCircleExp (L s) = unitCircleExp (L t) →
      unitCircleExp s = unitCircleExp t) :
    ∀ t, L (t + 1) = L t + 1 := by
  intro t
  obtain ⟨n, hn⟩ := unitCircleExp_eq_iff.mp (hperiod t)
  have hnpos : (0 : Real) < n := by linarith [hm (show t < t + 1 by linarith)]
  have hn1 : (1 : Real) ≤ n := by
    exact_mod_cast (show (1 : Int) ≤ n by exact Int.add_one_le_iff.mpr (by exact_mod_cast hnpos))
  have hlow : L t + 1 ≤ L (t + 1) := by linarith
  apply le_antisymm _ hlow
  by_contra h
  have hhigh : L t + 1 < L (t + 1) := lt_of_not_ge h
  obtain ⟨u, hu, hLu⟩ := intermediate_value_Ioo
    (show t ≤ t + 1 by linarith) hL.continuousOn
    (show L t + 1 ∈ Ioo (L t) (L (t + 1)) from ⟨by linarith, hhigh⟩)
  have huexp : unitCircleExp u = unitCircleExp t := hinj u t (by
    rw [hLu, unitCircleExp_periodic])
  obtain ⟨k, hk⟩ := unitCircleExp_eq_iff.mp huexp
  have hk0 : (0 : Real) < k := by linarith [hu.1]
  have hk1 : (k : Real) < 1 := by linarith [hu.2]
  have : (0 : Int) < k := by exact_mod_cast hk0
  have : (k : Int) < 1 := by exact_mod_cast hk1
  omega

/-- The ordinary derivative of a smooth real diffeomorphism never vanishes. -/
theorem deriv_real_diffeomorph_ne_zero (L : Real ≃ₘ[Real] Real) (t : Real) :
    deriv L t ≠ 0 := by
  have hd := ((L.symm.contDiff.differentiable (by simp)) (L t)).hasDerivAt.comp t
    ((L.contDiff.differentiable (by simp)) t).hasDerivAt
  have he : (fun s => L.symm (L s)) = (fun s : Real => s) := by ext s; simp
  change HasDerivAt (fun s => L.symm (L s)) _ t at hd
  rw [he] at hd
  have hv := hd.unique (hasDerivAt_id t)
  intro hz
  simp [hz] at hv

end Poincare.Manifold.Schoenflies
end
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.RotatedResolutionWords
section
set_option maxHeartbeats 1200000
/-!
# Cyclic rotation of the actual resolution paths

The terminal attachment is based at its C endpoint, whereas the end-word
calculation starts at A. Cyclic rotation conjugates the based word with the
actual endpoint whiskers and preserves membership in the original normal
subgroup. See Dehn039, sections 6--7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

variable {X : Type*} [TopologicalSpace X] {b x y : X}

/-- Rotating two actual path portions conjugates their word; the two
endpoint whiskers are arbitrary retained paths from the original basepoint. -/
theorem basedPathWord_cycle (p : Path b x) (q : Path b y)
    (a : Path x y) (c : Path y x) :
    basedPathWord q q (c.trans a) =
      (basedPathWord p q a)⁻¹ * basedPathWord p p (a.trans c) * basedPathWord p q a := by
  rw [basedPathWord_trans q p q, basedPathWord_trans p q p]
  group

/-- Normal-subgroup membership is unchanged by cyclic rotation, including
the change between the two actual endpoint whiskers. -/
theorem basedPathWord_cycle_mem_iff
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x) :
    basedPathWord q q (c.trans a) ∈ J ↔ basedPathWord p p (a.trans c) ∈ J := by
  rw [basedPathWord_trans q p q, basedPathWord_trans p q p]
  exact Subgroup.Normal.mem_comm_iff ‹J.Normal›

end PoincareMT.M76.Dehn

namespace Path

open PoincareMT.M76.Dehn

variable {X : Type*} [TopologicalSpace X] {b x y : X}

/-- Endpoint-relative homotopies retain the ordinary whiskered loop class. -/
theorem whiskeredLoopClass_congr (p : Path b x) {a c : Path x x}
    (h : a.Homotopic c) : p.whiskeredLoopClass a = p.whiskeredLoopClass c := by
  exact inv_injective (basedPathWord_congr p p h)

/-- The ordinary, uninverted whiskered class has the same explicit
conjugation formula under rotation of two path portions. -/
theorem whiskeredLoopClass_cycle (p : Path b x) (q : Path b y)
    (a : Path x y) (c : Path y x) :
    q.whiskeredLoopClass (c.trans a) =
      (basedPathWord p q a)⁻¹ * p.whiskeredLoopClass (a.trans c) * basedPathWord p q a := by
  have h := congrArg Inv.inv (basedPathWord_cycle p q a c)
  simpa only [basedPathWord_loop, inv_inv, mul_inv_rev, mul_assoc] using h

/-- Cyclically rotated loops have equivalent membership in a normal
subgroup, with no compatibility requirement on their actual whiskers. -/
theorem whiskeredLoopClass_cycle_mem_iff
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x) :
    q.whiskeredLoopClass (c.trans a) ∈ J ↔ p.whiskeredLoopClass (a.trans c) ∈ J := by
  simpa only [basedPathWord_loop, J.inv_mem_iff] using basedPathWord_cycle_mem_iff J p q a c

/-- The rotation transfer also applies to the actual endpoint-relative
homotopic representatives returned by a source-rim construction. -/
theorem whiskeredLoopClass_cycle_mem_iff_of_homotopic
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x)
    {old : Path x x} {rotated : Path y y}
    (hold : old.Homotopic (a.trans c)) (hrotated : rotated.Homotopic (c.trans a)) :
    q.whiskeredLoopClass rotated ∈ J ↔ p.whiskeredLoopClass old ∈ J := by
  rw [whiskeredLoopClass_congr q hrotated, whiskeredLoopClass_congr p hold]
  exact whiskeredLoopClass_cycle_mem_iff J p q a c

/-- An excluded actual rim remains excluded after rotation and replacement
by an endpoint-relative homotopic rim, with the new actual endpoint whisker. -/
theorem whiskeredLoopClass_cycle_excluded_of_homotopic
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y) (a : Path x y) (c : Path y x)
    {old : Path x x} {rotated : Path y y}
    (hold : old.Homotopic (a.trans c)) (hrotated : rotated.Homotopic (c.trans a))
    (hout : p.whiskeredLoopClass old ∉ J) : q.whiskeredLoopClass rotated ∉ J :=
  fun h ↦ hout ((whiskeredLoopClass_cycle_mem_iff_of_homotopic J p q a c
    hold hrotated).mp h)

end Path

namespace PoincareMT.M76.Dehn

variable {X : Type*} [TopologicalSpace X] {b x y : X}

/-- The literal two rotated candidates inherit exclusion without any
homotopy input, even for independently chosen A and C whiskers. -/
theorem resolution_cycle_excluded_exact
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (pA : Path b x) (pC : Path b y)
    (a₀ a₁ : Path x y) (c₀ c₁ : Path y x)
    (hout : pA.whiskeredLoopClass (a₀.trans c₀) ∉ J ∨
      pA.whiskeredLoopClass (a₁.trans c₁) ∉ J) :
    pC.whiskeredLoopClass (c₀.trans a₀) ∉ J ∨
      pC.whiskeredLoopClass (c₁.trans a₁) ∉ J :=
  hout.imp (fun h hm ↦ h ((Path.whiskeredLoopClass_cycle_mem_iff J pA pC a₀ c₀).mp hm))
    (fun h hm ↦ h ((Path.whiskeredLoopClass_cycle_mem_iff J pA pC a₁ c₁).mp hm))

/-- Transfer the excluded-candidate disjunction to the two cyclically
rotated actual rims. Both candidates keep their chosen endpoint whisker. -/
theorem resolution_cycle_excluded
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (pA : Path b x) (pC : Path b y)
    (a₀ a₁ : Path x y) (c₀ c₁ : Path y x)
    {old₀ old₁ : Path x x} {new₀ new₁ : Path y y}
    (hOld₀ : old₀.Homotopic (a₀.trans c₀)) (hOld₁ : old₁.Homotopic (a₁.trans c₁))
    (hNew₀ : new₀.Homotopic (c₀.trans a₀)) (hNew₁ : new₁.Homotopic (c₁.trans a₁))
    (hout : pA.whiskeredLoopClass old₀ ∉ J ∨ pA.whiskeredLoopClass old₁ ∉ J) :
    pC.whiskeredLoopClass new₀ ∉ J ∨ pC.whiskeredLoopClass new₁ ∉ J :=
  hout.imp (Path.whiskeredLoopClass_cycle_excluded_of_homotopic J pA pC a₀ c₀ hOld₀ hNew₀)
    (Path.whiskeredLoopClass_cycle_excluded_of_homotopic J pA pC a₁ c₁ hOld₁ hNew₁)

variable {z0 z1 a0 a1 c0 c1 l0 l1 r0 r1 : X}

/-- Starting the case-(a) full traversals at C0 gives `A C` and
`D⁻¹ A B⁻¹ C`, with the literal C0 radial whisker. -/
theorem rotated_resolution_end_words_case_a
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a0 a1) (β : Path r1 l1) (c : Path c1 c0) (d : Path l0 r0) :
    let A := basedPathWord (p.trans ra0) (q.trans ra1) a
    let B := basedPathWord (q.trans rr1) (q.trans rl1) β
    let C := basedPathWord (q.trans rc1) (p.trans rc0) c
    let D := basedPathWord (p.trans rl0) (p.trans rr0) d
    basedPathWord (p.trans rc0) (p.trans rc0)
        (((U0.symm.trans a).trans U1).trans c) = A * C ∧
      basedPathWord (p.trans rc0) (p.trans rc0)
        (((((((R0.symm.trans d.symm).trans L0).trans a).trans L1.symm).trans
          β.symm).trans R1).trans c) = D⁻¹ * A * B⁻¹ * C := by
  dsimp only
  have hu0 := basedPathWord_end_path p ra0 rc0 U0 hU0
  have hl0 := basedPathWord_end_path p rl0 ra0 L0 hL0
  have hr0 := basedPathWord_end_path p rr0 rc0 R0 hR0
  have hu1 := basedPathWord_end_path q ra1 rc1 U1 hU1
  have hl1 := basedPathWord_end_path q rl1 ra1 L1 hL1
  have hr1 := basedPathWord_end_path q rr1 rc1 R1 hR1
  constructor
  · rw [basedPathWord_trans (p.trans rc0) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (p.trans rc0) (q.trans ra1) (q.trans rc1),
      basedPathWord_trans (p.trans rc0) (p.trans ra0) (q.trans ra1),
      basedPathWord_symm, hu0, hu1, inv_one, one_mul, mul_one]
  · rw [basedPathWord_trans (p.trans rc0) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (p.trans rc0) (q.trans rr1) (q.trans rc1),
      basedPathWord_trans (p.trans rc0) (q.trans rl1) (q.trans rr1),
      basedPathWord_trans (p.trans rc0) (q.trans ra1) (q.trans rl1),
      basedPathWord_trans (p.trans rc0) (p.trans ra0) (q.trans ra1),
      basedPathWord_trans (p.trans rc0) (p.trans rl0) (p.trans ra0),
      basedPathWord_trans (p.trans rc0) (p.trans rr0) (p.trans rl0)]
    simp only [basedPathWord_symm, hl0, hr0, hl1, hr1, inv_one, one_mul, mul_one]

/-- Rotating the case-(b) full traversals to C0 gives `C⁻¹ A` and
`B A D C`, retaining the same geometric orientations and actual whisker. -/
theorem rotated_resolution_end_words_case_b
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a1 a0) (β : Path r0 l1) (c : Path c1 c0) (d : Path l0 r1) :
    let A := basedPathWord (q.trans ra1) (p.trans ra0) a
    let B := basedPathWord (p.trans rr0) (q.trans rl1) β
    let C := basedPathWord (q.trans rc1) (p.trans rc0) c
    let D := basedPathWord (p.trans rl0) (q.trans rr1) d
    basedPathWord (p.trans rc0) (p.trans rc0)
        (((c.symm.trans U1.symm).trans a).trans U0) = C⁻¹ * A ∧
      basedPathWord (p.trans rc0) (p.trans rc0)
        (((((((R0.symm.trans β).trans L1).trans a).trans L0.symm).trans
          d).trans R1).trans c) = B * A * D * C := by
  dsimp only
  have hu0 := basedPathWord_end_path p ra0 rc0 U0 hU0
  have hl0 := basedPathWord_end_path p rl0 ra0 L0 hL0
  have hr0 := basedPathWord_end_path p rr0 rc0 R0 hR0
  have hu1 := basedPathWord_end_path q ra1 rc1 U1 hU1
  have hl1 := basedPathWord_end_path q rl1 ra1 L1 hL1
  have hr1 := basedPathWord_end_path q rr1 rc1 R1 hR1
  constructor
  · rw [basedPathWord_trans (p.trans rc0) (p.trans ra0) (p.trans rc0),
      basedPathWord_trans (p.trans rc0) (q.trans ra1) (p.trans ra0),
      basedPathWord_trans (p.trans rc0) (q.trans rc1) (q.trans ra1)]
    simp only [basedPathWord_symm, hu0, hu1, inv_one, mul_one]
  · rw [basedPathWord_trans (p.trans rc0) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (p.trans rc0) (q.trans rr1) (q.trans rc1),
      basedPathWord_trans (p.trans rc0) (p.trans rl0) (q.trans rr1),
      basedPathWord_trans (p.trans rc0) (p.trans ra0) (p.trans rl0),
      basedPathWord_trans (p.trans rc0) (q.trans ra1) (p.trans ra0),
      basedPathWord_trans (p.trans rc0) (q.trans rl1) (q.trans ra1),
      basedPathWord_trans (p.trans rc0) (p.trans rr0) (q.trans rl1)]
    simp only [basedPathWord_symm, hl0, hr0, hl1, hr1, inv_one, one_mul, mul_one]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.CircleRimReparametrization
section
set_option maxHeartbeats 1200000
/-!
# Reparametrizing actual marked circle loops

Real covering lifts determine the orientation of a circle homeomorphism.
The resulting loop comparison retains the actual endpoint paths.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped unitInterval

namespace PoincareMT.M76.Dehn

open PoincareMT Poincare.Manifold.Schoenflies

/-- An actual circle homeomorphism has an actual real homeomorphism lift. -/
theorem exists_real_homeomorph_lift_circle (q : UnitCircle ≃ₜ UnitCircle) :
    ∃ L : ℝ ≃ₜ ℝ, ∀ t, unitCircleExp (L t) = q (unitCircleExp t) := by
  obtain ⟨b, hb⟩ := unitCircleExp_surjective (q (unitCircleExp 0))
  obtain ⟨L, ⟨hL0, hL⟩, _⟩ := isCoveringMap_unitCircleExp.existsUnique_continuousMap_lifts
    ⟨fun t => q (unitCircleExp t), q.continuous.comp contMDiff_unitCircleExp.continuous⟩
    0 b hb
  have hLt (t : ℝ) : unitCircleExp (L t) = q (unitCircleExp t) := congrFun hL t
  have hb' : unitCircleExp 0 = q.symm (unitCircleExp (L 0)) := by rw [hLt]; simp
  obtain ⟨K, ⟨hK0, hK⟩, _⟩ := isCoveringMap_unitCircleExp.existsUnique_continuousMap_lifts
    ⟨fun t => q.symm (unitCircleExp t),
      q.symm.continuous.comp contMDiff_unitCircleExp.continuous⟩ (L 0) 0 hb'
  have hKt (t : ℝ) : unitCircleExp (K t) = q.symm (unitCircleExp t) := congrFun hK t
  have hKL : (fun t => K (L t)) = id :=
    isCoveringMap_unitCircleExp.eq_of_comp_eq (K.continuous.comp L.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) 0 hK0
  have hLK : (fun t => L (K t)) = id :=
    isCoveringMap_unitCircleExp.eq_of_comp_eq (L.continuous.comp K.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) (L 0) (by simp [hK0])
  let H : ℝ ≃ₜ ℝ := {
    toFun := L
    invFun := K
    left_inv := congrFun hKL
    right_inv := congrFun hLK
    continuous_toFun := L.continuous
    continuous_invFun := K.continuous }
  exact ⟨H, hLt⟩

/-- The integer displacement of a circle homeomorphism lift is either
preserved or reversed, uniformly for all real starting points. -/
theorem real_circle_lift_orientation (q : UnitCircle ≃ₜ UnitCircle)
    (L : ℝ ≃ₜ ℝ) (hL : ∀ t, unitCircleExp (L t) = q (unitCircleExp t)) :
    (∀ t, L (t + 1) = L t + 1) ∨ (∀ t, L (t + 1) = L t - 1) := by
  have hsame (s t : ℝ) (h : unitCircleExp s = unitCircleExp t) :
      unitCircleExp (L s) = unitCircleExp (L t) := by rw [hL, hL, h]
  have hinj (s t : ℝ) (h : unitCircleExp (L s) = unitCircleExp (L t)) :
      unitCircleExp s = unitCircleExp t := by
    rw [hL, hL] at h
    exact q.injective h
  rcases L.continuous.strictMono_of_inj L.injective with hm | hm
  · exact Or.inl (add_one_of_strictMono_circle_lift L.continuous hm
      (fun t => hsame (t + 1) t (unitCircleExp_periodic t)) hinj)
  · have hm' : StrictMono (fun t : ℝ => L (-t)) := fun a b hab => hm (neg_lt_neg hab)
    have hperiod' : ∀ t, unitCircleExp (L (-(t + 1))) = unitCircleExp (L (-t)) := by
      intro t
      apply hsame
      exact unitCircleExp_eq_iff.mpr ⟨-1, by simp; ring⟩
    have hinj' (s t : ℝ) (h : unitCircleExp (L (-s)) = unitCircleExp (L (-t))) :
        unitCircleExp s = unitCircleExp t := by
      obtain ⟨n, hn⟩ := unitCircleExp_eq_iff.mp (hinj (-s) (-t) h)
      exact unitCircleExp_eq_iff.mpr ⟨-n, by push_cast; linarith⟩
    have hp := add_one_of_strictMono_circle_lift (L.continuous.comp continuous_neg)
      hm' hperiod' hinj'
    right
    intro t
    have hh := hp (-(t + 1))
    dsimp only [Function.comp_apply] at hh
    have he : - (-(t + 1) + 1) = t := by ring
    rw [he, neg_neg] at hh
    linarith

variable {X : Type*} [TopologicalSpace X]

/-- Two actual whiskers for one loop give the same normal-subgroup test. -/
theorem whiskeredLoopClass_change_path_mem_iff {b x : X}
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p q : Path b x) (a : Path x x) :
    q.whiskeredLoopClass a ∈ J ↔ p.whiskeredLoopClass a ∈ J := by
  have h := Path.whiskeredLoopClass_cycle_mem_iff J p q (Path.refl x) a
  rw [Path.whiskeredLoopClass_congr q (Path.Homotopic.trans_refl a),
    Path.whiskeredLoopClass_congr p (Path.Homotopic.refl_trans a)] at h
  exact h

/-- The image of a real path whose endpoints differ by an integer is a
literal circle loop, with the endpoint identification retained. -/
def realPathCircleLoop {x : ℝ} {n : ℤ} (a : Path x (x + n)) :
    Path (unitCircleExp x) (unitCircleExp x) :=
  (a.map contMDiff_unitCircleExp.continuous).cast rfl (unitCircleExp_add_int x n).symm

/-- Real paths with the same integer displacement give conjugate circle
loops via the actual straight segment between their initial lifts. -/
theorem realPathCircleLoop_homotopic {x y : ℝ} {n : ℤ}
    (a : Path x (x + n)) (c : Path y (y + n)) :
    (realPathCircleLoop a).Homotopic
      ((((Path.segment x y).map contMDiff_unitCircleExp.continuous).trans
        (realPathCircleLoop c)).trans
          ((Path.segment x y).map contMDiff_unitCircleExp.continuous).symm) := by
  let d := Path.segment x y
  let e := Path.segment (y + (n : ℝ)) (x + n)
  have h := (SimplyConnectedSpace.paths_homotopic a ((d.trans c).trans e)).map
    ⟨unitCircleExp, contMDiff_unitCircleExp.continuous⟩
  have h' := h.pathCast rfl (unitCircleExp_add_int x n).symm
  have he : (e.map contMDiff_unitCircleExp.continuous).cast
      (unitCircleExp_add_int y n).symm (unitCircleExp_add_int x n).symm =
      (d.map contMDiff_unitCircleExp.continuous).symm := by
    apply Path.ext
    funext t
    change unitCircleExp (AffineMap.lineMap (y + (n : ℝ)) (x + n) (t : ℝ)) =
      unitCircleExp (AffineMap.lineMap x y (1 - (t : ℝ)))
    have heq : AffineMap.lineMap (y + (n : ℝ)) (x + n) (t : ℝ) =
        AffineMap.lineMap x y (1 - (t : ℝ)) + n := by
      simp only [AffineMap.lineMap_apply, smul_eq_mul, vsub_eq_sub, vadd_eq_add]
      ring
    rw [heq, unitCircleExp_add_int]
  simpa only [Path.map_trans, Path.cast_trans _ _ rfl
    (unitCircleExp_add_int y n).symm (unitCircleExp_add_int x n).symm,
    Path.cast_trans _ _ rfl rfl (unitCircleExp_add_int y n).symm,
    Path.cast_rfl_rfl, he, realPathCircleLoop] using h'

/-- Any two equal-displacement covering paths retain the same subgroup
membership after an arbitrary continuous target map and actual whiskers. -/
theorem realPathCircleLoop_mem_iff {x y : ℝ} {n : ℤ}
    (a : Path x (x + n)) (c : Path y (y + n)) (f : C(UnitCircle, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f (unitCircleExp x))) (q : Path b (f (unitCircleExp y))) :
    q.whiskeredLoopClass ((realPathCircleLoop c).map f.continuous) ∈ J ↔
      p.whiskeredLoopClass ((realPathCircleLoop a).map f.continuous) ∈ J := by
  let d := ((Path.segment x y).map contMDiff_unitCircleExp.continuous).map f.continuous
  have h := (realPathCircleLoop_homotopic a c).map f
  simp only [Path.map_trans, ← Path.map_symm] at h
  rw [Path.whiskeredLoopClass_congr p h]
  have he : p.whiskeredLoopClass
      ((d.trans ((realPathCircleLoop c).map f.continuous)).trans d.symm) =
      (p.trans d).whiskeredLoopClass ((realPathCircleLoop c).map f.continuous) := by
    exact inv_injective (basedPathWord_radial p p d d _).symm
  rw [he]
  exact whiskeredLoopClass_change_path_mem_iff J (p.trans d) q _

/-- Integer advances follow from the unit advance of a real lift. -/
theorem real_lift_add_int {L : ℝ → ℝ} {e : ℝ}
    (hp : ∀ t, L (t + 1) = L t + e) (t : ℝ) (n : ℤ) :
    L (t + n) = L t + n * e := by
  have hper : Function.Periodic (fun s => L s - s * e) 1 := by
    intro s
    dsimp only
    rw [hp]
    ring
  have h := hper.int_mul n t
  simp only [mul_one] at h
  linarith

/-- Every supplied circle loop is the literal projection of an actual
real path with integral endpoint displacement. -/
theorem exists_realPathCircleLoop {z : UnitCircle} (rho : Path z z) :
    ∃ (x : ℝ) (n : ℤ) (a : Path x (x + n)) (hx : z = unitCircleExp x),
      rho = (realPathCircleLoop a).cast hx hx := by
  obtain ⟨x, hx⟩ := unitCircleExp_surjective z
  obtain ⟨A, hA, hA0⟩ := isCoveringMap_unitCircleExp.exists_path_lifts
    rho.toContinuousMap x (by simpa using hx.symm)
  have hA1 : unitCircleExp (A 1) = unitCircleExp x := by
    have h := congrFun hA 1
    change unitCircleExp (A 1) = rho 1 at h
    simpa only [Path.target, hx] using h
  obtain ⟨n, hn⟩ := unitCircleExp_eq_iff.mp hA1
  let a : Path x (x + n) := {
    toContinuousMap := A
    source' := hA0
    target' := hn }
  refine ⟨x, n, a, hx.symm, ?_⟩
  apply Path.ext
  funext t
  exact (congrFun hA t).symm

/-- Equal winding, including its actual change of initial point, suffices
for membership after mapping to any target. -/
theorem circleLoop_homeomorph_mem_iff {z : UnitCircle} (rho : Path z z)
    (h : UnitCircle ≃ₜ UnitCircle) (f : C(UnitCircle, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f z)) (q : Path b (f (h z))) :
    q.whiskeredLoopClass ((rho.map h.continuous).map f.continuous) ∈ J ↔
      p.whiskeredLoopClass (rho.map f.continuous) ∈ J := by
  obtain ⟨L, hL⟩ := exists_real_homeomorph_lift_circle h
  obtain ⟨x, n, a, hx, rfl⟩ := exists_realPathCircleLoop rho
  subst z
  let p' := p
  let q' : Path b (f (unitCircleExp (L x))) := q.cast rfl (congrArg f (hL x))
  rcases real_circle_lift_orientation h L hL with hp | hp
  · have hn : L (x + n) = L x + n := by
      simpa using real_lift_add_int hp x n
    let c : Path (L x) (L x + n) := (a.map L.continuous).cast rfl hn.symm
    have hc : (realPathCircleLoop c).map f.continuous =
        (((realPathCircleLoop a).map h.continuous).map f.continuous).cast
          (congrArg f (hL x)) (congrArg f (hL x)) := by
      apply Path.ext
      funext t
      exact congrArg f (hL (a t))
    have H := realPathCircleLoop_mem_iff a c f J p' q'
    rw [hc] at H
    exact H
  · have hn : L (x + n) = L x + (-n : ℤ) := by
      have hp' : ∀ t, L (t + 1) = L t + (-1 : ℝ) := by intro t; simpa [sub_eq_add_neg] using hp t
      have hh := real_lift_add_int hp' x n
      simpa using hh
    let c : Path (L x) (L x + (-n : ℤ)) := (a.map L.continuous).cast rfl hn.symm
    let ar : Path (x + n) ((x + n) + (-n : ℤ)) := a.symm.cast rfl (by push_cast; ring)
    let pr : Path b (f (unitCircleExp (x + n))) :=
      p.cast rfl (congrArg f (unitCircleExp_add_int x n))
    have hc : (realPathCircleLoop c).map f.continuous =
        (((realPathCircleLoop a).map h.continuous).map f.continuous).cast
          (congrArg f (hL x)) (congrArg f (hL x)) := by
      apply Path.ext
      funext t
      exact congrArg f (hL (a t))
    have ha : (realPathCircleLoop ar).map f.continuous =
        ((realPathCircleLoop a).map f.continuous).symm.cast
          (congrArg f (unitCircleExp_add_int x n))
          (congrArg f (unitCircleExp_add_int x n)) := rfl
    have H := realPathCircleLoop_mem_iff ar c f J pr q'
    rw [hc, ha] at H
    change q.whiskeredLoopClass (((realPathCircleLoop a).map h.continuous).map f.continuous) ∈ J ↔
      p.whiskeredLoopClass ((realPathCircleLoop a).map f.continuous) ∈ J
    have H' : q.whiskeredLoopClass (((realPathCircleLoop a).map h.continuous).map f.continuous) ∈ J ↔
        p.whiskeredLoopClass ((realPathCircleLoop a).map f.continuous).symm ∈ J := H
    have hs : p.whiskeredLoopClass ((realPathCircleLoop a).map f.continuous).symm =
        (p.whiskeredLoopClass ((realPathCircleLoop a).map f.continuous))⁻¹ := by
      have hh := congrArg Inv.inv (basedPathWord_symm p p
        ((realPathCircleLoop a).map f.continuous))
      simpa only [basedPathWord_loop, inv_inv] using hh
    simpa only [hs, J.inv_mem_iff] using H'

/-- The comparison transports through any actual homeomorphism to the
circle, and retains the entire originally supplied loop. -/
theorem circleLikeLoop_homeomorph_mem_iff
    {C : Type*} [TopologicalSpace C] (e : C ≃ₜ UnitCircle)
    {z : C} (rho : Path z z) (h : C ≃ₜ C) (f : C(C, X))
    {b : X} (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f z)) (q : Path b (f (h z))) :
    q.whiskeredLoopClass ((rho.map h.continuous).map f.continuous) ∈ J ↔
      p.whiskeredLoopClass (rho.map f.continuous) ∈ J := by
  let k := e.symm.trans (h.trans e)
  let g : C(UnitCircle, X) := f.comp ⟨e.symm, e.symm.continuous⟩
  have hp : g (e z) = f z := by simp [g]
  have hq : g (k (e z)) = f (h z) := by simp [g, k]
  have H := circleLoop_homeomorph_mem_iff (rho.map e.continuous) k g J
    (p.cast rfl hp) (q.cast rfl hq)
  have h0 : (rho.map e.continuous).map g.continuous =
      (rho.map f.continuous).cast hp hp := by
    apply Path.ext
    funext t
    change f (e.symm (e (rho t))) = f (rho t)
    rw [e.symm_apply_apply]
  have h1 : (((rho.map e.continuous).map k.continuous).map g.continuous) =
      ((rho.map h.continuous).map f.continuous).cast hq hq := by
    apply Path.ext
    funext t
    change f (e.symm (e (h (e.symm (e (rho t)))))) = f (h (rho t))
    simp only [e.symm_apply_apply]
  rw [h0, h1] at H
  exact H

end PoincareMT.M76.Dehn
end
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneSquareCircle
section
set_option maxHeartbeats 1200000
/-!
# The actual square-circle coordinate in the marked meridian

The zero-width square annulus gives the literal unit square circle.
Its real lift has finite PL formulas after every finite PL parameter
map, including wrapped angles through all cyclic seams. See Hamilton
p.67 and M76 derivation338.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "C8" => AddCircle (4 * (2 : ℝ))

private noncomputable def squareCenter : (ℝ × ℝ) ≃ᴬ[ℝ] V2 :=
  (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-1, -1)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousAffineEquiv

private theorem squareCenter_apply (p : ℝ × ℝ) :
    squareCenter p = ![-1 + p.1, -1 + p.2] := rfl

private theorem squareCenter_mem (p : ℝ × ℝ) :
    squareCenter p ∈ Q ↔ p ∈ PLAnnularStrip.squareAnnulus 2 0 := by
  have hle : ‖squareCenter p‖ ≤ 1 ↔
      p.1 ∈ Icc (0 : ℝ) 2 ∧ p.2 ∈ Icc (0 : ℝ) 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    simp only [squareCenter_apply, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_le, mem_Icc]
    constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
      constructor <;> constructor <;> linarith
  have hlt : ‖squareCenter p‖ < 1 ↔
      p.1 ∈ Ioo (0 : ℝ) 2 ∧ p.2 ∈ Ioo (0 : ℝ) 2 := by
    rw [pi_norm_lt_iff (by norm_num)]
    simp only [squareCenter_apply, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, abs_lt, mem_Ioo]
    constructor <;> rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ <;>
      constructor <;> constructor <;> linarith
  rw [mem_sphere_zero_iff_norm, show ‖squareCenter p‖ = 1 ↔
    ‖squareCenter p‖ ≤ 1 ∧ ¬ ‖squareCenter p‖ < 1 by
      constructor
      · intro h; exact ⟨h.le, not_lt.mpr h.ge⟩
      · rintro ⟨h, h'⟩; exact le_antisymm h (le_of_not_gt h'), hle, hlt]
  simp only [PLAnnularStrip.squareAnnulus, neg_zero, add_zero, sub_zero,
    mem_sdiff, mem_prod]

private theorem exists_squareCircle :
    ∃ zeta : C8 ≃ₜ Q, ∀ z : C8,
      (zeta z : V2) = squareCenter (PLAnnularStrip.annulusMap 2 (by norm_num) (z, 0)) := by
  obtain ⟨e, he⟩ := PLAnnularStrip.exists_annulus_homeomorph
    (L := (2 : ℝ)) (d := 0) (by norm_num) (by norm_num) (by norm_num)
  let i : C8 ≃ₜ C8 × Icc (-(0 : ℝ)) 0 :=
    { toFun := fun z => (z, ⟨0, by norm_num⟩)
      invFun := Prod.fst
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨z, t⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have ht := t.property
          simp only [neg_zero, mem_Icc] at ht
          exact le_antisymm ht.1 ht.2
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  have himage : squareCenter '' PLAnnularStrip.squareAnnulus 2 0 = Q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (squareCenter_mem x).mpr hx
    · intro hy
      refine ⟨squareCenter.symm y, ?_, squareCenter.apply_symm_apply y⟩
      exact (squareCenter_mem _).mp (by simpa using hy)
  let a := (squareCenter.toHomeomorph.image
    (PLAnnularStrip.squareAnnulus 2 0)).trans (Homeomorph.setCongr himage)
  refine ⟨i.trans (e.trans a), ?_⟩
  intro z
  change squareCenter (e (i z)) = _
  rw [he]
  rfl

/-- The literal perimeter coordinate of the unit square circle.
Its period is eight, with the four sides in their original order.
See Hamilton p.67 and derivation338. -/
noncomputable def squareCircle : C8 ≃ₜ Q :=
  Classical.choose exists_squareCircle

/-- Every quotient parameter has the checked square-annulus value.
See derivation338. -/
theorem squareCircle_apply (z : C8) :
    (squareCircle z : V2) =
      squareCenter (PLAnnularStrip.annulusMap 2 (by norm_num) (z, 0)) :=
  Classical.choose_spec exists_squareCircle z

/-- Substituting a finite PL real angle preserves finite PL on its
entire closed source, even when the angle crosses many periods.
See the exact square-circle construction in derivation338. -/
theorem finitePiecewiseAffineOn_squareCircle_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {f : E → ℝ} {S : Set E} (hf : FinitePiecewiseAffineOn f S) :
    FinitePiecewiseAffineOn
      (fun x => (squareCircle ((f x : ℝ) : C8) : V2)) S := by
  have hzero : FinitePiecewiseAffineOn (fun _ : E => (0 : ℝ)) S := by
    obtain ⟨K, hK, hKS, _⟩ := hf
    exact ⟨K, hK, hKS, K.affineOnFaces_affine (ContinuousAffineMap.const ℝ E 0)⟩
  have hPL := PLAnnularStrip.locallyPiecewiseAffineOn_annulusMap_lift
    (L := (2 : ℝ)) (d := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hcomp := hPL.comp_finitePiecewiseAffineOn (hf.prod_mk hzero)
    (by intro x hx; exact ⟨mem_univ _, by norm_num⟩)
  exact (hcomp.postcomp squareCenter.toContinuousAffineMap).congr
    (fun x _ => (squareCircle_apply _).symm)

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.SquareRimReparametrization
section
set_option maxHeartbeats 1200000
/-!
# Normal-subgroup invariance of the entire marked square rim

An actual square-rim homeomorphism can change orientation and initial point.
The full reparametrized loop retains membership, or exclusion, in every
normal subgroup, with arbitrary actual basepoint paths.
-/

noncomputable section
set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The existing perimeter homeomorphism identifies the square rim with
the standard unit circle. No traversal or winding certificate is assumed. -/
def squareRimUnitCircle : Q ≃ₜ UnitCircle :=
  HamiltonIndexOne.squareCircle.symm.trans
    ((AddCircle.homeomorphCircle (by norm_num : 4 * (2 : ℝ) ≠ 0)).trans
      complexCircleDiffeomorph.toHomeomorph)

variable {X : Type*} [TopologicalSpace X]

/-- Reparametrizing the actual full square rim by a homeomorphism preserves
the original normal-subgroup test, including arbitrary endpoint whiskers. -/
theorem squareRimLoop_homeomorph_mem_iff
    (h : Q ≃ₜ Q) (f : C(Q, X)) {b : X}
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f squareRimBase)) (q : Path b (f (h squareRimBase))) :
    q.whiskeredLoopClass ((squareRimLoop.map h.continuous).map f.continuous) ∈ J ↔
      p.whiskeredLoopClass (squareRimLoop.map f.continuous) ∈ J :=
  circleLikeLoop_homeomorph_mem_iff squareRimUnitCircle squareRimLoop h f J p q

/-- The original excluded full rim remains excluded after an actual rim
homeomorphism, without a supplied homotopy or orientation choice. -/
theorem squareRimLoop_homeomorph_excluded
    (h : Q ≃ₜ Q) (f : C(Q, X)) {b : X}
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b (f squareRimBase)) (q : Path b (f (h squareRimBase)))
    (hout : p.whiskeredLoopClass (squareRimLoop.map f.continuous) ∉ J) :
    q.whiskeredLoopClass ((squareRimLoop.map h.continuous).map f.continuous) ∉ J :=
  fun hin => hout ((squareRimLoop_homeomorph_mem_iff h f J p q).mp hin)

/-- A constructed marked disk's stored exclusion is retained by every
actual homeomorphic full-rim traversal and any actual new whisker. -/
theorem MarkedBoundaryPLLoopDisk.reparametrized_rim_excluded
    {ι : Type*} {e : ι → OpenPartialHomeomorph X V3} {R F : Set X}
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (d : MarkedBoundaryPLLoopDisk e R F base J)
    (h : Q ≃ₜ Q) (q : Path base (d.rim (h squareRimBase))) :
    q.whiskeredLoopClass ((squareRimLoop.map h.continuous).map d.rim.continuous) ∉ J :=
  squareRimLoop_homeomorph_excluded h d.rim J d.basepath q d.outside

end PoincareMT.M76.Dehn
end
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalRimWordExclusionHelpers
section
set_option maxHeartbeats 1200000
/-! # Literal path comparisons for the complete original marked rim -/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1

/-- The full interval chart, regarded as an ambient path. -/
def MarkedPLIntervalPath.sourcePath
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {F : Set X} {f : E → X} {W : Set E} {a b : E}
    (p : MarkedPLIntervalPath F f W a b) : Path a b where
  toFun t := p.chart t
  continuous_toFun := continuous_subtype_val.comp p.chart.continuous
  source' := p.chart_zero
  target' := p.chart_one

/-- Pointwise target formulas compose with the literal path concatenation. -/
theorem path_trans_target_values
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {F : Set X}
    (f : E → X) {x y z : E} {u v w : F}
    (p : Path x y) (q : Path y z) (a : Path u v) (b : Path v w)
    (ha : ∀ t, (a t : X) = f (p t)) (hb : ∀ t, (b t : X) = f (q t)) :
    ∀ t, (a.trans b t : X) = f (p.trans q t) := by
  intro t
  simp only [Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _

/-- A literal full-rim parametrization constructed from a square-rim
homeomorphism inherits the original marked rim's exclusion. -/
theorem original_square_rim_excluded_of_values
    {X : Type*} [TopologicalSpace X] {F : Set X}
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (f : V2 → X) (rim : C(Q2, F))
    (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (hout : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J)
    (H : Q2 ≃ₜ Q2)
    {x : F} (rho : Path x x)
    (hrho : ∀ t, (rho t : X) = f (H (squareRimLoop t)))
    (p : Path base x) : p.whiskeredLoopClass rho ∉ J := by
  have hx : rim (H squareRimBase) = x := by
    apply Subtype.ext
    exact (hboundary _).symm.trans (by simpa using (hrho 0).symm)
  have he : ((squareRimLoop.map H.continuous).map rim.continuous) =
      rho.cast hx hx := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hboundary _).symm.trans (hrho t).symm
  have hnew := squareRimLoop_homeomorph_excluded H rim J basepath (p.cast rfl hx) hout
  rw [he] at hnew
  exact hnew

/-- The original stored whisker extends along the actual original rim to
the initial point of a full homeomorphic traversal. -/
theorem original_square_rim_nonempty_whisker
    {X : Type*} [TopologicalSpace X] {F : Set X} {base : F}
    (f : V2 → X) (rim : C(Q2, F))
    (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase)) (H : Q2 ≃ₜ Q2)
    {x : F} (rho : Path x x)
    (hrho : ∀ t, (rho t : X) = f (H (squareRimLoop t))) :
    Nonempty (Path base x) := by
  let : PathConnectedSpace UnitCircle :=
    unitCircleExp_surjective.pathConnectedSpace contMDiff_unitCircleExp.continuous
  let : PathConnectedSpace Q2 :=
    squareRimUnitCircle.symm.surjective.pathConnectedSpace squareRimUnitCircle.symm.continuous
  have hx : x = rim (H squareRimBase) := by
    apply Subtype.ext
    have hr : (x : X) = f (H squareRimBase) := by simpa using hrho 0
    exact hr.trans (hboundary _)
  exact ⟨(basepath.trans
    ((PathConnectedSpace.somePath squareRimBase (H squareRimBase)).map rim.continuous)).cast
      rfl hx⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalResolutionWordExclusion
section
set_option maxHeartbeats 1200000
/-!
# The excluded original word from the actual marked disk and strips

The selected exterior geometry is retained with the full original rim
normalization. Both source endpoint pairings give an excluded old word.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1

/-- The exact source-selected exterior geometry, charts, end data and
full original rim used by the old-word exclusion calculation. -/
structure OriginalResolutionWordExclusionData
    {X : Type*} [TopologicalSpace X]
    (f : V2 → X) (Fmark : Set X)
    (base : Fmark) (J : Subgroup (FundamentalGroup Fmark base))
    (c : Bool → P2 → V2) (τ : C3 → X) (b : ℝ) where
  A : Set V2
  M : Set V2
  C : Set V2
  L : Set V2
  R : Set V2
  s0 : Bool
  s1 : Bool
  u : V2
  v : V2
  pA : MarkedPLIntervalPath Fmark f (A ∩ Q2)
    (c false (0, farArmParameter (!s0))) (c false (1, farArmParameter (!s0)))
  pC : MarkedPLIntervalPath Fmark f (C ∩ Q2)
    (c true (1, farArmParameter (!s1))) (c true (0, farArmParameter (!s1)))
  pL : MarkedPLIntervalPath Fmark f L (c false (0, farArmParameter s0)) u
  pR : MarkedPLIntervalPath Fmark f R v (c false (1, farArmParameter s0))
  E0 : MarkedResolutionEndData Fmark (τ ∘ tubeArmOrientation s0 s1) b 0
  E1 : MarkedResolutionEndData Fmark (τ ∘ tubeArmOrientation s0 s1) b 1
  D0 : MarkedResolutionOldEndData E0
  D1 : MarkedResolutionOldEndData E1
  diskA : IsFinitePLBallPair P2 A ((A ∩ Q2) ∪ c false '' arm (farArmParameter (!s0)))
  diskM : IsFinitePLBallPair P2 M
    (((M ∩ Q2) ∪ c false '' arm (farArmParameter s0)) ∪ c true '' arm (farArmParameter s1))
  diskC : IsFinitePLBallPair P2 C ((C ∩ Q2) ∪ c true '' arm (farArmParameter (!s1)))
  disjointAM : Disjoint A M
  disjointMC : Disjoint M C
  disjointAC : Disjoint A C
  cover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = D2
  strip0A : (c false '' source) ∩ A = c false '' arm (farArmParameter (!s0))
  strip0M : (c false '' source) ∩ M = c false '' arm (farArmParameter s0)
  strip1M : (c true '' source) ∩ M = c true '' arm (farArmParameter s1)
  strip1C : (c true '' source) ∩ C = c true '' arm (farArmParameter (!s1))
  oppositeA : Disjoint A (c true '' source)
  oppositeC : Disjoint C (c false '' source)
  intervalA : IsFinitePLBallPair ℝ (A ∩ Q2)
    {c false (0, farArmParameter (!s0)), c false (1, farArmParameter (!s0))}
  intervalC : IsFinitePLBallPair ℝ (C ∩ Q2)
    {c true (0, farArmParameter (!s1)), c true (1, farArmParameter (!s1))}
  endpointsDistinct : u ≠ v
  intervalL : IsFinitePLBallPair ℝ L {c false (0, farArmParameter s0), u}
  intervalR : IsFinitePLBallPair ℝ R {v, c false (1, farArmParameter s0)}
  disjointLR : Disjoint L R
  middleRim : L ∪ R = M ∩ Q2
  leftArm0 : L ∩ c false '' arm (farArmParameter s0) = {c false (0, farArmParameter s0)}
  rightArm0 : R ∩ c false '' arm (farArmParameter s0) = {c false (1, farArmParameter s0)}
  leftArm1 : L ∩ c true '' arm (farArmParameter s1) = {u}
  rightArm1 : R ∩ c true '' arm (farArmParameter s1) = {v}
  H : Q2 ≃ₜ Q2
  H_finitePL : H.IsFinitePL
  H_base : (H squareRimBase : V2) = c false (0, farArmParameter (!s0))
  rho : Path E0.a E0.a
  complement : Path E0.a E1.a
  rho_val : ∀ t : unitInterval, (rho t : X) = f (H (squareRimLoop t))
  cases :
    ((u = c true (0, farArmParameter s1) ∧ v = c true (1, farArmParameter s1)) ∧
      ∃ (a : Path E0.a E1.a) (β : Path E1.r E1.l)
        (γ : Path E1.c E0.c) (d : Path E0.l E0.r),
        (∀ t : unitInterval, (a t : X) = f (pA.chart t)) ∧
        (∀ t : unitInterval, (β t : X) = f (pR.chart (unitInterval.symm t))) ∧
        (∀ t : unitInterval, (γ t : X) = f (pC.chart t)) ∧
        (∀ t : unitInterval, (d t : X) = f (pL.chart (unitInterval.symm t))) ∧
        complement = ((((((D0.AR.trans d.symm).trans D0.CL.symm).trans γ.symm).trans
          D1.CL).trans β.symm).trans D1.AR.symm) ∧
        rho.Homotopic (a.trans complement.symm) ∧
        ∀ (p : Path base E0.z) (q : Path base E1.z),
          basedPathWord (p.trans E0.ra) (q.trans E1.ra) a *
            basedPathWord (q.trans E1.rr) (q.trans E1.rl) β *
            basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ *
            basedPathWord (p.trans E0.rl) (p.trans E0.rr) d ∉ J) ∨
    ((u = c true (1, farArmParameter s1) ∧ v = c true (0, farArmParameter s1)) ∧
      ∃ (a : Path E1.a E0.a) (β : Path E0.r E1.l)
        (γ : Path E1.c E0.c) (d : Path E0.l E1.r),
        (∀ t : unitInterval, (a t : X) = f (pA.chart (unitInterval.symm t))) ∧
        (∀ t : unitInterval, (β t : X) = f (pL.chart t)) ∧
        (∀ t : unitInterval, (γ t : X) = f (pC.chart t)) ∧
        (∀ t : unitInterval, (d t : X) = f (pR.chart t)) ∧
        complement = ((((((D0.AR.trans β).trans D1.CL.symm).trans γ).trans
          D0.CL).trans d).trans D1.AR.symm) ∧
        rho.Homotopic (a.symm.trans complement.symm) ∧
        ∀ (p : Path base E0.z) (q : Path base E1.z),
          basedPathWord (q.trans E1.ra) (p.trans E0.ra) a *
            basedPathWord (p.trans E0.rr) (q.trans E1.rl) β *
            basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ *
            basedPathWord (p.trans E0.rl) (q.trans E1.rr) d ∉ J)

/-- Construct the complete old-rim normalization and excluded old word
directly from the original square map, marked rim, two strips and tube. -/
theorem nonempty_original_resolution_word_exclusion_data
    {X : Type*} [TopologicalSpace X] {Fmark : Set X}
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)} [J.Normal]
    (f : V2 → X) (hf : ContinuousOn f D2) (rim : C(Q2, Fmark))
    (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J)
    (c : Bool → P2 → V2)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (τ : C3 → X) (hτ : ContinuousOn τ tube)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    (hsheet0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (hsheet1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    {b : ℝ} (hb : b < 1) :
    Nonempty (OriginalResolutionWordExclusionData f Fmark base J c τ b) := by
  have hS : IsFinitePLBallPair P2 D2 Q2 :=
    (isFinitePLBallPair_unit_cube (ι := Fin 2)).model_equiv
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have hfmark : MapsTo f Q2 Fmark := by
    intro x hx
    rw [hboundary ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  have hc (i : Bool) : ContinuousOn (c i) source := (hcPL i).continuousOn
  have hfQ := hf.mono hS.1
  obtain ⟨A, M, C, L, R, s0, s1, u, v, pA, pC, pL, pR, E0, E1,
    hA, hM, hC, hAM, hMC, hAC, hcover, h0A, h0M, h1M, h1C, hA1, hC0,
    hAI, hCI, huv, hLI, hRI, hLR, hLRQ, hLW, hRW, hLZ, hRZ, hcases⟩ :=
    exists_original_resolution_word_paths hS c hcPL hci hcS hcQ hdisj f
      hf hfmark τ hτ hτmark hsheet0 hsheet1 hb
  let τ' := τ ∘ tubeArmOrientation s0 s1
  have hτ' : ContinuousOn τ' tube := hτ.comp
    (tubeArmOrientation s0 s1).continuous.continuousOn
    (fun z hz ↦ (tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
  have hτmark' (z : C3) (hz : z ∈ tube) (ht : z.2 = 0 ∨ z.2 = 1) : τ' z ∈ Fmark := by
    apply hτmark _ ((tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
    simpa only [tubeArmOrientation_longitudinal] using ht
  obtain ⟨D0⟩ := nonempty_marked_resolution_old_end_data τ' hτ' hτmark' 0 (by simp) E0
  obtain ⟨D1⟩ := nonempty_marked_resolution_old_end_data τ' hτ' hτmark' 1 (by simp) E1
  have hD0 := marked_old_end_data_original_strip_values f (c false) (c true) τ
    (hc false) (hc true) hsheet0 hsheet1 s0 s1 0 E0 D0
  have hD1 := marked_old_end_data_original_strip_values f (c false) (c true) τ
    (hc false) (hc true) hsheet0 hsheet1 s0 s1 1 E1 D1
  have hane : c false (0, farArmParameter (!s0)) ≠ c false (1, farArmParameter (!s0)) := by
    have hfar : farArmParameter (!s0) ∈ Icc (-1 : ℝ) 1 := by
      cases s0 <;> norm_num [farArmParameter]
    intro he
    have hh := hci false (show (0, farArmParameter (!s0)) ∈ source from ⟨by norm_num, hfar⟩)
      (show (1, farArmParameter (!s0)) ∈ source from ⟨by norm_num, hfar⟩) he
    have := congrArg Prod.fst hh
    norm_num at this
  have hLrange (t : unitInterval) : pL.sourcePath t ∈ M ∩ Q2 :=
    hLRQ.subset (Or.inl (pL.chart t).property)
  have hRrange (t : unitInterval) : pR.sourcePath t ∈ M ∩ Q2 :=
    hLRQ.subset (Or.inr (pR.chart t).property)
  rcases hcases with ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _⟩ |
    ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _⟩
  · let LP := pL.sourcePath.cast rfl hu.symm
    let KP := pC.sourcePath.symm
    let NP := pR.sourcePath.cast hv.symm rfl
    obtain ⟨H, rho, B, hH, hbase, hB, hrho, hhom⟩ :=
      exists_original_rim_traversal_of_exterior_paths hS c hc hcQ hAM hAC hcover s0 s1
        h0A hA1 hAI hane pA.chart pA.chart_finitePL pA.chart_zero pA.chart_one
        0 1 (by simp) (by simp) LP KP NP hLrange
        (fun r ↦ (pC.chart (unitInterval.symm r)).property) hRrange
        f hfQ hfmark a ha
    let T := ((((((D0.AR.trans d.symm).trans D0.CL.symm).trans γ.symm).trans
      D1.CL).trans β.symm).trans D1.AR.symm)
    let P := ((((((originalStripEndPath (c false) (hc false) 0 s0).trans LP).trans
      (originalStripEndPath (c true) (hc true) 0 s1).symm).trans KP).trans
      (originalStripEndPath (c true) (hc true) 1 s1)).trans NP).trans
      (originalStripEndPath (c false) (hc false) 1 s0).symm
    have hTB : T = B := by
      apply Path.ext
      funext r
      apply Subtype.ext
      apply Eq.trans _ (hB r).symm
      have hT : ∀ r, (T r : X) = f (P r) := by
        dsimp only [T, P]
        repeat' apply path_trans_target_values f
        · exact fun s ↦ (hD0 s).1
        · intro s
          simpa [LP, MarkedPLIntervalPath.sourcePath] using hd (unitInterval.symm s)
        · exact fun s ↦ (hD0 (unitInterval.symm s)).2
        · exact fun s ↦ hγ (unitInterval.symm s)
        · exact fun s ↦ (hD1 s).2
        · intro s
          simpa [NP, MarkedPLIntervalPath.sourcePath] using hβ (unitInterval.symm s)
        · exact fun s ↦ (hD1 (unitInterval.symm s)).1
      exact hT r
    have hout (p : Path base E0.z) (q : Path base E1.z) :
        basedPathWord (p.trans E0.ra) (q.trans E1.ra) a *
          basedPathWord (q.trans E1.rr) (q.trans E1.rl) β *
          basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ *
          basedPathWord (p.trans E0.rl) (p.trans E0.rr) d ∉ J := by
      have hex := original_square_rim_excluded_of_values f rim hboundary basepath houtside
        H rho hrho (p.trans E0.ra)
      rw [Path.whiskeredLoopClass_congr _ hhom] at hex
      have he : (a.trans B.symm).Homotopic
          (((((((a.trans D1.AR).trans β).trans D1.CL.symm).trans γ).trans D0.CL).trans d).trans
            D0.AR.symm) := by
        rw [← hTB]
        apply Path.Homotopic.Quotient.eq.mp
        simp only [T, Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.trans_assoc]
      rw [Path.whiskeredLoopClass_congr _ he] at hex
      intro hin
      apply hex
      apply J.inv_mem_iff.mp
      change basedPathWord _ _ _ ∈ J
      rwa [old_resolution_end_word_case_a E0 E1 D0 D1 base p q a β γ d]
    exact ⟨{
      A := A, M := M, C := C, L := L, R := R, s0 := s0, s1 := s1, u := u, v := v
      pA := pA, pC := pC, pL := pL, pR := pR, E0 := E0, E1 := E1, D0 := D0, D1 := D1
      diskA := hA, diskM := hM, diskC := hC
      disjointAM := hAM, disjointMC := hMC, disjointAC := hAC, cover := hcover
      strip0A := h0A, strip0M := h0M, strip1M := h1M, strip1C := h1C
      oppositeA := hA1, oppositeC := hC0, intervalA := hAI, intervalC := hCI
      endpointsDistinct := huv, intervalL := hLI, intervalR := hRI
      disjointLR := hLR, middleRim := hLRQ, leftArm0 := hLW, rightArm0 := hRW
      leftArm1 := hLZ, rightArm1 := hRZ
      H := H, H_finitePL := hH, H_base := hbase, rho := rho, complement := B, rho_val := hrho
      cases := Or.inl ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, hTB.symm, hhom, hout⟩ }⟩
  · let LP := pL.sourcePath.cast rfl hu.symm
    let KP := pC.sourcePath
    let NP := pR.sourcePath.cast hv.symm rfl
    have ha' (r : unitInterval) : (a.symm r : X) = f (pA.chart r) := by
      simpa using ha (unitInterval.symm r)
    obtain ⟨H, rho, B, hH, hbase, hB, hrho, hhom⟩ :=
      exists_original_rim_traversal_of_exterior_paths hS c hc hcQ hAM hAC hcover s0 s1
        h0A hA1 hAI hane pA.chart pA.chart_finitePL pA.chart_zero pA.chart_one
        1 0 (by simp) (by simp) LP KP NP hLrange
        (fun r ↦ (pC.chart r).property) hRrange f hfQ hfmark a.symm ha'
    let T := ((((((D0.AR.trans β).trans D1.CL.symm).trans γ).trans
      D0.CL).trans d).trans D1.AR.symm)
    let P := ((((((originalStripEndPath (c false) (hc false) 0 s0).trans LP).trans
      (originalStripEndPath (c true) (hc true) 1 s1).symm).trans KP).trans
      (originalStripEndPath (c true) (hc true) 0 s1)).trans NP).trans
      (originalStripEndPath (c false) (hc false) 1 s0).symm
    have hTB : T = B := by
      apply Path.ext
      funext r
      apply Subtype.ext
      apply Eq.trans _ (hB r).symm
      have hT : ∀ r, (T r : X) = f (P r) := by
        dsimp only [T, P]
        repeat' apply path_trans_target_values f
        · exact fun s ↦ (hD0 s).1
        · exact hβ
        · exact fun s ↦ (hD1 (unitInterval.symm s)).2
        · exact hγ
        · exact fun s ↦ (hD0 s).2
        · exact hd
        · exact fun s ↦ (hD1 (unitInterval.symm s)).1
      exact hT r
    have hout (p : Path base E0.z) (q : Path base E1.z) :
        basedPathWord (q.trans E1.ra) (p.trans E0.ra) a *
          basedPathWord (p.trans E0.rr) (q.trans E1.rl) β *
          basedPathWord (q.trans E1.rc) (p.trans E0.rc) γ *
          basedPathWord (p.trans E0.rl) (q.trans E1.rr) d ∉ J := by
      have hex := original_square_rim_excluded_of_values f rim hboundary basepath houtside
        H rho hrho (p.trans E0.ra)
      rw [Path.whiskeredLoopClass_congr _ hhom] at hex
      have he : (a.trans B).Homotopic
          (((((((a.trans D0.AR).trans β).trans D1.CL.symm).trans γ).trans D0.CL).trans d).trans
            D1.AR.symm) := by
        rw [← hTB]
        apply Path.Homotopic.Quotient.eq.mp
        simp only [T, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      intro hin
      have hOld : basedPathWord (q.trans E1.ra) (q.trans E1.ra) (a.trans B) ∈ J := by
        rw [basedPathWord_congr _ _ he, old_resolution_end_word_case_b E0 E1 D0 D1 base p q a β γ d]
        exact hin
      have hRot : basedPathWord (p.trans E0.ra) (p.trans E0.ra) (B.trans a) ∈ J :=
        (basedPathWord_cycle_mem_iff J (q.trans E1.ra) (p.trans E0.ra) a B).mpr hOld
      have hInv : basedPathWord (p.trans E0.ra) (p.trans E0.ra) (a.symm.trans B.symm) ∈ J := by
        rw [← Path.trans_symm, basedPathWord_symm]
        exact J.inv_mem hRot
      exact hex (J.inv_mem_iff.mp hInv)
    exact ⟨{
      A := A, M := M, C := C, L := L, R := R, s0 := s0, s1 := s1, u := u, v := v
      pA := pA, pC := pC, pL := pL, pR := pR, E0 := E0, E1 := E1, D0 := D0, D1 := D1
      diskA := hA, diskM := hM, diskC := hC
      disjointAM := hAM, disjointMC := hMC, disjointAC := hAC, cover := hcover
      strip0A := h0A, strip0M := h0M, strip1M := h1M, strip1C := h1C
      oppositeA := hA1, oppositeC := hC0, intervalA := hAI, intervalC := hCI
      endpointsDistinct := huv, intervalL := hLI, intervalR := hRI
      disjointLR := hLR, middleRim := hLRQ, leftArm0 := hLW, rightArm0 := hRW
      leftArm1 := hLZ, rightArm1 := hRZ
      H := H, H_finitePL := hH, H_base := hbase, rho := rho, complement := B, rho_val := hrho
      cases := Or.inr ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, hTB.symm, hhom, hout⟩ }⟩

/-- Both actual center whiskers exist through the retained original rim
and the constructed diagonal radial paths, without connectedness of the mark. -/
theorem OriginalResolutionWordExclusionData.nonempty_center_paths
    {X : Type*} [TopologicalSpace X] {Fmark : Set X}
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)}
    {f : V2 → X}
    {c : Bool → P2 → V2} {τ : C3 → X} {b : ℝ}
    (D : OriginalResolutionWordExclusionData f Fmark base J c τ b)
    (rim : C(Q2, Fmark)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase)) :
    Nonempty (Path base D.E0.z × Path base D.E1.z) := by
  obtain ⟨p⟩ := original_square_rim_nonempty_whisker f rim hboundary basepath D.H D.rho D.rho_val
  exact ⟨p.trans D.E0.ra.symm, (p.trans D.complement).trans D.E1.ra.symm⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.ResolutionPairSelection
section
set_option maxHeartbeats 1200000
/-!
# Selection using the actual normalized candidate rims

The actual upper rim in the second pairing has the inverse orientation of
the printed word. Normality handles that inversion and the C-based cyclic
rotations, retaining the actual candidate whisker in both alternatives.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

variable {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : ((ℝ × ℝ) × ℝ) → X}
  {b : ℝ} (d0 : MarkedResolutionEndData Z τ b 0) (d1 : MarkedResolutionEndData Z τ b 1)
  {base : Z} (J : Subgroup (FundamentalGroup Z base)) [J.Normal]
  (p : Path base d0.z) (q : Path base d1.z)

/-- Both actual C-based candidate rims cannot lie in the original normal
subgroup when the original four-part word is excluded, in the first pairing. -/
theorem actual_resolution_pair_excluded_case_a
    (a : Path d0.a d1.a) (β : Path d1.r d1.l)
    (c : Path d1.c d0.c) (d : Path d0.l d0.r)
    (RU RV : Path d0.c d0.c)
    (hU : RU.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c))
    (hV : RV.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
      d1.L.symm).trans β.symm).trans d1.R).trans c))
    (hout : basedPathWord (p.trans d0.ra) (q.trans d1.ra) a *
      basedPathWord (q.trans d1.rr) (q.trans d1.rl) β *
      basedPathWord (q.trans d1.rc) (p.trans d0.rc) c *
      basedPathWord (p.trans d0.rl) (p.trans d0.rr) d ∉ J) :
    (p.trans d0.rc).whiskeredLoopClass RU ∉ J ∨
      (p.trans d0.rc).whiskeredLoopClass RV ∉ J := by
  obtain ⟨hwordU, hwordV⟩ := rotated_resolution_end_words_case_a p q
    d0.ra d0.rc d0.rl d0.rr d1.ra d1.rc d1.rl d1.rr
    d0.U d0.L d0.R d1.U d1.L d1.R d0.U_homotopic d0.L_homotopic d0.R_homotopic
    d1.U_homotopic d1.L_homotopic d1.R_homotopic a β c d
  by_contra h
  push Not at h
  have hu : basedPathWord (p.trans d0.rc) (p.trans d0.rc) RU ∈ J := J.inv_mem h.1
  have hv : basedPathWord (p.trans d0.rc) (p.trans d0.rc) RV ∈ J := J.inv_mem h.2
  rw [basedPathWord_congr _ _ hU, hwordU] at hu
  rw [basedPathWord_congr _ _ hV, hwordV] at hv
  apply hout
  apply old_word_mem_of_case_a J hu
  have hrot := (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp
    (show (basedPathWord (p.trans d0.rl) (p.trans d0.rr) d)⁻¹ *
      (basedPathWord (p.trans d0.ra) (q.trans d1.ra) a *
        (basedPathWord (q.trans d1.rr) (q.trans d1.rl) β)⁻¹ *
        basedPathWord (q.trans d1.rc) (p.trans d0.rc) c) ∈ J by
      simpa only [mul_assoc] using hv)
  exact hrot

/-- In the second pairing, inversion of the actual upper rim and cyclic
rotation of both words give the same original normal-subgroup selection. -/
theorem actual_resolution_pair_excluded_case_b
    (a : Path d1.a d0.a) (β : Path d0.r d1.l)
    (c : Path d1.c d0.c) (d : Path d0.l d1.r)
    (RU RV : Path d0.c d0.c)
    (hU : RU.Homotopic (((d0.U.symm.trans a.symm).trans d1.U).trans c))
    (hV : RV.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a).trans
      d0.L.symm).trans d).trans d1.R).trans c))
    (hout : basedPathWord (q.trans d1.ra) (p.trans d0.ra) a *
      basedPathWord (p.trans d0.rr) (q.trans d1.rl) β *
      basedPathWord (q.trans d1.rc) (p.trans d0.rc) c *
      basedPathWord (p.trans d0.rl) (q.trans d1.rr) d ∉ J) :
    (p.trans d0.rc).whiskeredLoopClass RU ∉ J ∨
      (p.trans d0.rc).whiskeredLoopClass RV ∉ J := by
  obtain ⟨hwordU, hwordV⟩ := rotated_resolution_end_words_case_b p q
    d0.ra d0.rc d0.rl d0.rr d1.ra d1.rc d1.rl d1.rr
    d0.U d0.L d0.R d1.U d1.L d1.R d0.U_homotopic d0.L_homotopic d0.R_homotopic
    d1.U_homotopic d1.L_homotopic d1.R_homotopic a β c d
  by_contra h
  push Not at h
  have hu : basedPathWord (p.trans d0.rc) (p.trans d0.rc) RU ∈ J := J.inv_mem h.1
  have hv : basedPathWord (p.trans d0.rc) (p.trans d0.rc) RV ∈ J := J.inv_mem h.2
  rw [basedPathWord_congr _ _ hV, hwordV] at hv
  have huInv := J.inv_mem hu
  rw [← basedPathWord_symm] at huInv
  have hUi : RU.symm.Homotopic (((c.symm.trans d1.U.symm).trans a).trans d0.U) := by
    apply hU.symm₂.trans
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
  rw [basedPathWord_congr _ _ hUi, hwordU] at huInv
  apply hout
  apply old_word_mem_of_case_b J
  · exact (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp huInv
  · have hrot := (Subgroup.Normal.mem_comm_iff ‹J.Normal›).mp
      (show basedPathWord (p.trans d0.rr) (q.trans d1.rl) β *
        (basedPathWord (q.trans d1.ra) (p.trans d0.ra) a *
          basedPathWord (p.trans d0.rl) (q.trans d1.rr) d *
          basedPathWord (q.trans d1.rc) (p.trans d0.rc) c) ∈ J by
        simpa only [mul_assoc] using hv)
    exact hrot

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.DisjointIntervalUniqueness
section
set_option maxHeartbeats 1200000
/-!
# Uniqueness of the two disjoint old-rim intervals

Two connected pieces of a union of disjoint closed intervals cannot cross
between the intervals. A retained point in each interval fixes the labels.
This aligns independent middle-rim constructions in Dehn039, section 7.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- A connected part of a disjoint closed union stays in the component
containing one of its actual retained points. -/
theorem subset_of_preconnected_closed_union
    {X : Type*} [TopologicalSpace X] {L R J : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R)
    (hJ : IsPreconnected J) (hsub : J ⊆ L ∪ R) (hJL : (J ∩ L).Nonempty) : J ⊆ L := by
  intro x hx
  rcases hsub hx with hxL | hxR
  · exact hxL
  · obtain ⟨z, _, hzL, hzR⟩ :=
      isPreconnected_closed_iff.mp hJ L R hL hR hsub hJL ⟨x, hx, hxR⟩
    exact (Set.disjoint_left.mp hLR hzL hzR).elim

/-- A second connected decomposition of the same disjoint closed union
agrees with the first once both retained component points are fixed. -/
theorem disjoint_closed_components_unique
    {X : Type*} [TopologicalSpace X] {L R J K : Set X}
    (hL : IsClosed L) (hR : IsClosed R) (hLR : Disjoint L R)
    (hJ : IsPreconnected J) (hK : IsPreconnected K) (hcover : J ∪ K = L ∪ R)
    (hJL : (J ∩ L).Nonempty) (hKR : (K ∩ R).Nonempty) : J = L ∧ K = R := by
  have hJLsub := subset_of_preconnected_closed_union hL hR hLR hJ
    (subset_union_left.trans hcover.subset) hJL
  have hKRsub := subset_of_preconnected_closed_union hR hL hLR.symm hK
    (by simpa only [union_comm R L] using subset_union_right.trans hcover.subset) hKR
  constructor
  · apply Subset.antisymm hJLsub
    intro x hxL
    rcases hcover.symm.subset (Or.inl hxL) with hxJ | hxK
    · exact hxJ
    · exact (Set.disjoint_left.mp hLR hxL (hKRsub hxK)).elim
  · apply Subset.antisymm hKRsub
    intro x hxR
    rcases hcover.symm.subset (Or.inr hxR) with hxJ | hxK
    · exact (Set.disjoint_left.mp hLR (hJLsub hxJ) hxR).elim
    · exact hxK

/-- Independently constructed pairs of actual finite PL intervals have
the same carriers when their union and retained component points agree. -/
theorem disjoint_finitePL_intervals_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L R J K PL PR PJ PK : Set E}
    (hL : IsFinitePLBallPair ℝ L PL) (hR : IsFinitePLBallPair ℝ R PR)
    (hJ : IsFinitePLBallPair ℝ J PJ) (hK : IsFinitePLBallPair ℝ K PK)
    (hLR : Disjoint L R) (hcover : J ∪ K = L ∪ R)
    (hJL : (J ∩ L).Nonempty) (hKR : (K ∩ R).Nonempty) : J = L ∧ K = R :=
  disjoint_closed_components_unique hL.isCompact.isClosed hR.isCompact.isClosed hLR
    hJ.isConnected.isPreconnected hK.isConnected.isPreconnected hcover hJL hKR

/-- An actual whole interval chart makes its ambient carrier connected. -/
theorem isPreconnected_of_interval_chart
    {X : Type*} [TopologicalSpace X] {J : Set X}
    (q : Icc (0 : ℝ) 1 ≃ₜ J) : IsPreconnected J := by
  have h := isPreconnected_range (continuous_subtype_val.comp q.continuous)
  have hrange : range (fun t : Icc (0 : ℝ) 1 ↦ (q t : X)) = J := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (q t).property
    · intro hx
      obtain ⟨t, ht⟩ := q.surjective ⟨x, hx⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  simpa only [Function.comp_def, hrange] using h

/-- Two newly chosen interval charts of the same old-rim union retain
the original interval carriers when their prescribed endpoints fix the sides. -/
theorem disjoint_interval_charts_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L R J K PL PR : Set E} {a b : E}
    (hL : IsFinitePLBallPair ℝ L PL) (hR : IsFinitePLBallPair ℝ R PR)
    (hLR : Disjoint L R) (hcover : J ∪ K = L ∪ R)
    (qJ : Icc (0 : ℝ) 1 ≃ₜ J) (qK : Icc (0 : ℝ) 1 ≃ₜ K)
    (hqJ : (qJ (0 : unitInterval) : E) = a)
    (hqK : (qK (1 : unitInterval) : E) = b)
    (ha : a ∈ L) (hb : b ∈ R) : J = L ∧ K = R := by
  apply disjoint_closed_components_unique hL.isCompact.isClosed hR.isCompact.isClosed hLR
    (isPreconnected_of_interval_chart qJ) (isPreconnected_of_interval_chart qK) hcover
  · exact ⟨a, hqJ ▸ (qJ 0).property, ha⟩
  · exact ⟨b, hqK ▸ (qK 1).property, hb⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalResolutionPairAlignment
section
set_option maxHeartbeats 1200000
/-! # Aligning actual candidate rims with the retained original exterior intervals -/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Independent candidate charts on the exact retained exterior geometry
give the same marked path classes, so one of the two full rims is excluded. -/
theorem original_resolution_pair_excluded
    {X : Type*} [TopologicalSpace X] {Z : Set X} {base : Z}
    {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    {f : V2 → X} {c : Bool → P2 → V2} {τ : C3 → X}
    (D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4))
    (hf : ContinuousOn f D2) (hfZ : MapsTo f Q2 Z)
    {J K : Set V2}
    (qA : I01 ≃ₜ (D.A ∩ Q2 : Set V2)) (qC : I01 ≃ₜ (D.C ∩ Q2 : Set V2))
    (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
    (hqA0 : (qA 0 : V2) = c false (0, farArmParameter (!D.s0)))
    (hqA1 : (qA 1 : V2) = c false (1, farArmParameter (!D.s0)))
    (hqC0 : (qC 0 : V2) = c true (0, farArmParameter (!D.s1)))
    (hqC1 : (qC 1 : V2) = c true (1, farArmParameter (!D.s1)))
    (hqD0 : (qD 0 : V2) = c true (0, farArmParameter D.s1))
    (hqB1 : (qB 1 : V2) = c true (1, farArmParameter D.s1))
    (hJK : J ∪ K = D.M ∩ Q2)
    (aNew : Path D.E0.a D.E1.a) (cNew : Path D.E1.c D.E0.c)
    (haNew : ∀ t, (aNew t : X) = f (qA t))
    (hcNew : ∀ t, (cNew.symm t : X) = f (qC t))
    (RU RV : Path D.E0.c D.E0.c)
    (hU : RU.Homotopic (((D.E0.U.symm.trans aNew).trans D.E1.U).trans cNew))
    (hcases :
      (∃ (dNew : Path D.E0.l D.E0.r) (bNew : Path D.E1.r D.E1.l),
        (qD 1 : V2) = c false (0, farArmParameter D.s0) ∧
        (qB 0 : V2) = c false (1, farArmParameter D.s0) ∧
        (∀ t, (dNew t : X) = f (qD t)) ∧ (∀ t, (bNew t : X) = f (qB t)) ∧
        RV.Homotopic (((((((D.E0.R.symm.trans dNew.symm).trans D.E0.L).trans aNew).trans
          D.E1.L.symm).trans bNew.symm).trans D.E1.R).trans cNew)) ∨
      (∃ (dNew : Path D.E0.l D.E1.r) (bNew : Path D.E0.r D.E1.l),
        (qD 1 : V2) = c false (1, farArmParameter D.s0) ∧
        (qB 0 : V2) = c false (0, farArmParameter D.s0) ∧
        (∀ t, (dNew t : X) = f (qD t)) ∧ (∀ t, (bNew t : X) = f (qB t)) ∧
        RV.Homotopic (((((((D.E0.R.symm.trans bNew).trans D.E1.L).trans aNew.symm).trans
          D.E0.L.symm).trans dNew).trans D.E1.R).trans cNew)))
    (p : Path base D.E0.z) (q : Path base D.E1.z) :
    (p.trans D.E0.rc).whiskeredLoopClass RU ∉ G ∨
      (p.trans D.E0.rc).whiskeredLoopClass RV ∉ G := by
  have hQD : Q2 ⊆ D2 := sphere_subset_closedBall
  have hLQ : D.L ⊆ Q2 := (subset_union_left.trans D.middleRim.subset).trans inter_subset_right
  have hRQ : D.R ⊆ Q2 := (subset_union_right.trans D.middleRim.subset).trans inter_subset_right
  have hl0 : c false (0, farArmParameter D.s0) ∈ D.L := D.intervalL.1 (by simp)
  have hr1 : c false (1, farArmParameter D.s0) ∈ D.R := D.intervalR.1 (by simp)
  have huL : D.u ∈ D.L := D.intervalL.1 (by simp)
  have hvR : D.v ∈ D.R := D.intervalR.1 (by simp)
  have hC (cOld : Path D.E1.c D.E0.c)
      (hcOld : ∀ t, (cOld t : X) = f (D.pC.chart t)) : cNew.Homotopic cOld := by
    have h := marked_interval_chart_paths_homotopic qC
      (unitInterval.symmHomeomorph.trans D.pC.chart) hqC0 hqC1
      (by simpa using D.pC.chart_one) (by simpa using D.pC.chart_zero)
      f (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2)
      cNew.symm cOld.symm hcNew (fun t ↦ hcOld (unitInterval.symm t))
    simpa only [Path.symm_symm] using h.symm₂
  rcases D.cases with ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _, _, hout⟩ |
    ⟨⟨hu, hv⟩, a, β, γ, d, ha, hβ, hγ, hd, _, _, hout⟩
  · obtain ⟨hJ, hK⟩ := disjoint_interval_charts_unique D.intervalL D.intervalR D.disjointLR
      (hJK.trans D.middleRim.symm) qD qB hqD0 hqB1 (hu ▸ huL) (hv ▸ hvR)
    subst J K
    have hA : aNew.Homotopic a := marked_interval_chart_paths_homotopic qA D.pA.chart
      hqA0 hqA1 D.pA.chart_zero D.pA.chart_one f
      (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2) aNew a haNew ha
    have hC' := hC γ hγ
    rcases hcases with ⟨dNew, bNew, hqD1, hqB0, hdNew, hbNew, hV⟩ |
      ⟨dNew, bNew, hqD1, hqB0, hdNew, hbNew, hV⟩
    · have hD : dNew.Homotopic d := marked_interval_chart_paths_homotopic qD
        (unitInterval.symmHomeomorph.trans D.pL.chart) hqD0 hqD1
        (by simpa using D.pL.chart_one.trans hu) (by simpa using D.pL.chart_zero)
        f (hf.mono (hLQ.trans hQD)) (fun _ hx ↦ hfZ (hLQ hx))
        dNew d hdNew hd
      have hB : bNew.Homotopic β := marked_interval_chart_paths_homotopic qB
        (unitInterval.symmHomeomorph.trans D.pR.chart) hqB0 hqB1
        (by simpa using D.pR.chart_one) (by simpa using D.pR.chart_zero.trans hv)
        f (hf.mono (hRQ.trans hQD)) (fun _ hx ↦ hfZ (hRQ hx))
        bNew β hbNew hβ
      apply actual_resolution_pair_excluded_case_a D.E0 D.E1 G p q a β γ d RU RV
      · exact hU.trans ((((Path.Homotopic.refl _).hcomp hA).hcomp (.refl _)).hcomp hC')
      · exact hV.trans ((((((((Path.Homotopic.refl _).hcomp hD.symm₂).hcomp (.refl _)).hcomp
          hA).hcomp (.refl _)).hcomp hB.symm₂).hcomp (.refl _)).hcomp hC')
      · exact hout p q
    · exact (Set.disjoint_left.mp D.disjointLR (hqD1 ▸ (qD 1).property) hr1).elim
  · obtain ⟨hJ, hK⟩ := disjoint_interval_charts_unique D.intervalR D.intervalL D.disjointLR.symm
      (hJK.trans (D.middleRim.symm.trans (union_comm D.L D.R))) qD qB hqD0 hqB1
      (hv ▸ hvR) (hu ▸ huL)
    subst J K
    have hA : aNew.Homotopic a.symm := marked_interval_chart_paths_homotopic qA D.pA.chart
      hqA0 hqA1 D.pA.chart_zero D.pA.chart_one f
      (hf.mono (inter_subset_right.trans hQD)) (fun _ hx ↦ hfZ hx.2) aNew a.symm haNew
      (fun t ↦ by simpa using ha (unitInterval.symm t))
    have hC' := hC γ hγ
    rcases hcases with ⟨dNew, bNew, hqD1, hqB0, hdNew, hbNew, hV⟩ |
      ⟨dNew, bNew, hqD1, hqB0, hdNew, hbNew, hV⟩
    · exact (Set.disjoint_left.mp D.disjointLR hl0 (hqD1 ▸ (qD 1).property)).elim
    · have hD : dNew.Homotopic d := marked_interval_chart_paths_homotopic qD D.pR.chart
        hqD0 hqD1 (D.pR.chart_zero.trans hv) D.pR.chart_one f
        (hf.mono (hRQ.trans hQD)) (fun _ hx ↦ hfZ (hRQ hx)) dNew d hdNew hd
      have hB : bNew.Homotopic β := marked_interval_chart_paths_homotopic qB D.pL.chart
        hqB0 hqB1 D.pL.chart_zero (D.pL.chart_one.trans hu) f
        (hf.mono (hLQ.trans hQD)) (fun _ hx ↦ hfZ (hLQ hx)) bNew β hbNew hβ
      apply actual_resolution_pair_excluded_case_b D.E0 D.E1 G p q a β γ d RU RV
      · exact hU.trans ((((Path.Homotopic.refl _).hcomp hA).hcomp (.refl _)).hcomp hC')
      · have hAi : aNew.symm.Homotopic a := by simpa only [Path.symm_symm] using hA.symm₂
        exact hV.trans ((((((((Path.Homotopic.refl _).hcomp hB).hcomp (.refl _)).hcomp
          hAi).hcomp (.refl _)).hcomp hD).hcomp (.refl _)).hcomp hC')
      · exact hout p q

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalNormalizedResolutionPair
section
set_option maxHeartbeats 1200000
/-!
# Actual normalized candidates from the retained original exterior geometry

Both maps retain their full source-copy records, literal marked rims and
properness. The original excluded rim selects at least one of these maps.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- The two constructed maps on the original source-selected exterior
pieces, with one actual whisker and their excluded-rim disjunction. -/
structure OriginalNormalizedResolutionPairData
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)) where
  gU : V2 → X
  gV : V2 → X
  sourceU : UpperResolutionSources D.A D.C source
    (fun t ↦ c false ((t : ℝ), farArmParameter (!D.s0)))
    (fun t ↦ c true ((t : ℝ), farArmParameter (!D.s1)))
    (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
    (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
    f ((τ ∘ tubeArmOrientation D.s0 D.s1) ∘ strip (1 / 4) true) f gU
  sourceV : AlternateResolutionSources D.A D.M D.C source
    (fun t ↦ c false ((t : ℝ), farArmParameter (!D.s0)))
    (fun t ↦ c true ((t : ℝ), farArmParameter D.s1))
    (fun t ↦ c false ((t : ℝ), farArmParameter D.s0))
    (fun t ↦ c true ((t : ℝ), farArmParameter (!D.s1)))
    (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
    (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
    f ((τ ∘ tubeArmOrientation D.s0 D.s1) ∘ alternate (1 / 4) false)
    f ((τ ∘ tubeArmOrientation D.s0 D.s1) ∘ alternate (1 / 4) true) f gV
  plU : PolyhedralPLInCharts e gU D2
  plV : PolyhedralPLInCharts e gV D2
  imageU : gU '' D2 = (f '' D.A ∪ (τ ∘ tubeArmOrientation D.s0 D.s1) ''
    (strip (1 / 4) true '' source)) ∪ f '' D.C
  imageV : gV '' D2 = (((f '' D.A ∪ (τ ∘ tubeArmOrientation D.s0 D.s1) ''
    (alternate (1 / 4) false '' source)) ∪ f '' D.M) ∪
    (τ ∘ tubeArmOrientation D.s0 D.s1) '' (alternate (1 / 4) true '' source)) ∪ f '' D.C
  properU : ∀ x ∈ D2, gU x ∈ Z ↔ x ∈ Q2
  properV : ∀ x ∈ D2, gV x ∈ Z ↔ x ∈ Q2
  RU : Path D.E0.c D.E0.c
  RV : Path D.E0.c D.E0.c
  rimU : ∀ t : I01, (RU t : X) = gU (squareRimLoop t)
  rimV : ∀ t : I01, (RV t : X) = gV (squareRimLoop t)
  whisker : Path base D.E0.c
  outside : whisker.whiskeredLoopClass RU ∉ G ∨ whisker.whiskeredLoopClass RV ∉ G

/-- Feed the exact retained original exterior disks into both attachment
constructions and align their actual rims with the original excluded word. -/
theorem nonempty_original_normalized_resolution_pair_data
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    {c : Bool → P2 → V2} {τ : C3 → X}
    (D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4))
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hf : PolyhedralPLInCharts e f D2) (hτ : PolyhedralPLInCharts e τ tube)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (rim : C(Q2, Z)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase)) :
    Nonempty (OriginalNormalizedResolutionPairData e D) := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have hfA := polyhedralPL_restrict_disk hf D.diskA hAS
  have hfM := polyhedralPL_restrict_disk hf D.diskM hMS
  have hfC := polyhedralPL_restrict_disk hf D.diskC hCS
  have hfar (s : Bool) : farArmParameter s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [farArmParameter]
  obtain ⟨hWA, habA, pA, hpA, hpAval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter (!D.s0)) (hfar (!D.s0))
  obtain ⟨hLM, habL, pL, hpL, hpLval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter D.s1) (hfar D.s1)
  obtain ⟨hRM, _, pR, hpR, hpRval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter D.s0) (hfar D.s0)
  obtain ⟨hWC, habC, pC, hpC, hpCval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter (!D.s1)) (hfar (!D.s1))
  have hLMRM := hdisj.symm.mono (image_mono (arm_far_subset_source D.s1))
    (image_mono (arm_far_subset_source D.s0))
  let τ' := τ ∘ tubeArmOrientation D.s0 D.s1
  have hτ' : PolyhedralPLInCharts e τ' tube := reoriented_tube_polyhedralPL e hτ D.s0 D.s1
  have hτ'Z := reoriented_tube_frontier_iff τ hτZ D.s0 D.s1
  have hcorners := reoriented_tube_old_arm_equations f (c false) (c true) τ h0 h1 D.s0 D.s1
  have hAeq (t : I01) : f (pA t) = τ' ((-1, 1), t) := by
    rw [hpAval]
    exact (hcorners t).1
  have hLeq (t : I01) : f (pL t) = τ' ((-1, -1), t) := by
    rw [hpLval]
    exact (hcorners t).2.1
  have hReq (t : I01) : f (pR t) = τ' ((1, -1), t) := by
    rw [hpRval]
    exact (hcorners t).2.2.1
  have hCeq (t : I01) : f (pC t) = τ' ((1, 1), t) := by
    rw [hpCval]
    exact (hcorners t).2.2.2
  have hAQ := retained_piece_frontier_preimage f hfZ hAS
  have hMQ := retained_piece_frontier_preimage f hfZ hMS
  have hCQ := retained_piece_frontier_preimage f hfZ hCS
  have hmark (i s : Bool) := original_strip_arm_frontier_inter f (c i) hfZ
    (hcS i) (hcQ i) (farArmParameter s) (hfar s)
  have hpair := exists_normalized_resolution_pair e hcompat D.diskA D.diskM D.diskC
    hWA hLM hRM hWC subset_union_right subset_union_right
    (subset_union_right.trans subset_union_left) subset_union_right hLMRM habA habL habC
    pA pL pR pC hpA hpL hpR hpC (hpAval 0) (hpAval 1) (hpLval 0) (hpLval 1)
    (hpRval 0) (hpRval 1) (hpCval 0) (hpCval 1) hfA hfM hfC hτ' hAeq hLeq hReq hCeq
    Z hτ'Z (by rw [hAQ]) (by rw [hMQ]) (by rw [hCQ])
    (hmark false (!D.s0)) (hmark true D.s1) (hmark false D.s0) (hmark true (!D.s1))
  simp only [hMQ] at hpair
  obtain ⟨d0, d1, J, K, qA, qC, qD, qB, a, γ, gU, gV, RU, RV, sourcesU, sourcesV,
    _, _, _, _, hqA0, hqA1, hqC0, hqC1, hqD0, hqB1, _, hJK,
    haval, hcval, hgU, hgV, himU, himV, hproperU, hproperV, hRU, hRV, hRUhom, hcases⟩ := hpair
  have hd0 : d0 = D.E0 := d0.eq D.E0
  have hd1 : d1 = D.E1 := d1.eq D.E1
  subst d0 d1
  obtain ⟨p, q⟩ := D.nonempty_center_paths rim hboundary basepath
  let qA' := qA.trans (Homeomorph.setCongr hAQ)
  let qC' := qC.trans (Homeomorph.setCongr hCQ)
  have hmarkQ : MapsTo f Q2 Z := fun x hx ↦ (hfZ x (sphere_subset_closedBall hx)).mpr hx
  have hout := original_resolution_pair_excluded D hf.continuousOn hmarkQ
    qA' qC' qD qB hqA0 hqA1 hqC0 hqC1 hqD0 hqB1 hJK a γ haval hcval
    RU RV hRUhom hcases p q
  have hpAfun : (fun t : I01 ↦ (pA t : V2)) =
      (fun t : I01 ↦ c false ((t : ℝ), farArmParameter (!D.s0))) := funext hpAval
  have hpLfun : (fun t : I01 ↦ (pL t : V2)) =
      (fun t : I01 ↦ c true ((t : ℝ), farArmParameter D.s1)) := funext hpLval
  have hpRfun : (fun t : I01 ↦ (pR t : V2)) =
      (fun t : I01 ↦ c false ((t : ℝ), farArmParameter D.s0)) := funext hpRval
  have hpCfun : (fun t : I01 ↦ (pC t : V2)) =
      (fun t : I01 ↦ c true ((t : ℝ), farArmParameter (!D.s1))) := funext hpCval
  rw [hpAfun, hpCfun] at sourcesU
  rw [hpAfun, hpLfun, hpRfun, hpCfun] at sourcesV
  exact ⟨{
    gU := gU, gV := gV, sourceU := sourcesU.some, sourceV := sourcesV.some
    plU := hgU, plV := hgV, imageU := himU, imageV := himV
    properU := hproperU, properV := hproperV, RU := RU, RV := RV, rimU := hRU, rimV := hRV
    whisker := p.trans D.E0.rc, outside := hout }⟩

/-- Choose an actual constructed map and its literal entire rim outside
the original subgroup. The source-copy record is retained by the exact
upper-or-alternate equality with the constructed pair. -/
theorem OriginalNormalizedResolutionPairData.exists_selected
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4)}
    (P : OriginalNormalizedResolutionPairData e D) :
    ∃ (g : V2 → X) (rho : Path D.E0.c D.E0.c),
      PolyhedralPLInCharts e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (squareRimLoop t)) ∧
      P.whisker.whiskeredLoopClass rho ∉ G ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  rcases P.outside with hU | hV
  · exact ⟨P.gU, P.RU, P.plU, P.properU, P.rimU, hU, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨P.gV, P.RV, P.plV, P.properV, P.rimV, hV, Or.inr ⟨rfl, rfl⟩⟩

/-- The original raw square map, its excluded marked rim and the original
two strips construct both normalized candidates and an actual selected map.
No embedding of the old map or additional path comparison is assumed. -/
theorem exists_original_selected_normalized_resolution
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (FundamentalGroup Z base)} [G.Normal]
    (hf : PolyhedralPLInCharts e f D2)
    (rim : C(Q2, Z)) (hboundary : ∀ x : Q2, f x = (rim x : X))
    (basepath : Path base (rim squareRimBase))
    (houtside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ G)
    (c : Bool → P2 → V2)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q2 ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ (D : OriginalResolutionWordExclusionData f Z base G c τ (1 / 4))
      (P : OriginalNormalizedResolutionPairData e D) (g : V2 → X)
      (rho : Path D.E0.c D.E0.c),
      PolyhedralPLInCharts e g D2 ∧ (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
      (∀ t : I01, (rho t : X) = g (squareRimLoop t)) ∧
      P.whisker.whiskeredLoopClass rho ∉ G ∧
      ((g = P.gU ∧ rho = P.RU) ∨ (g = P.gV ∧ rho = P.RV)) := by
  obtain ⟨D⟩ := nonempty_original_resolution_word_exclusion_data f hf.continuousOn
    rim hboundary basepath houtside c hcPL hci hcS hcQ hdisj τ hτ.continuousOn
    (fun z hz ht ↦ (hτZ z hz).mpr ht) h0 h1 (by norm_num : (1 / 4 : ℝ) < 1)
  obtain ⟨P⟩ := nonempty_original_normalized_resolution_pair_data e hcompat D
    hcPL hci hcS hcQ hdisj hf hτ h0 h1 hfZ hτZ rim hboundary basepath
  obtain ⟨g, rho, hg, hproper, hrim, hout, hchoice⟩ := P.exists_selected
  exact ⟨D, P, g, rho, hg, hproper, hrim, hout, hchoice⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end
