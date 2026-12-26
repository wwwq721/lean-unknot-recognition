-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0. See NOTICE.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL047

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Topology.SquareRimFilling
section
set_option maxHeartbeats 1200000
/-!
# Actual marked rim maps and cut-side disk fillings

The literal square rim is the endpoint quotient of its once-around path.
Descent of a kernel loop and its actual based nullhomotopy constructs a
continuous disk with exact boundary values. This supplies the initial
disk-map alternative needed before the marked PL loop theorem, without
asserting that every surface is compressible. See Hatcher, Notes on Basic
3-Manifold Topology, Theorem 3.1, pp. 45--48, and Waldhausen 1968, p. 60.
-/

set_option autoImplicit false
open Set Metric
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- Only the two endpoint parameters coincide on the literal rim. -/
theorem squareRimLoop_fibers (s t : unitInterval)
    (h : squareRimLoop s = squareRimLoop t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have hxy := congrArg Subtype.val h
  rw [Wall.squareRimLoop_coordinates, Wall.squareRimLoop_coordinates] at hxy
  have hs0 := s.property.1
  have hs1 := s.property.2
  have ht0 := t.property.1
  have ht1 := t.property.2
  split_ifs at hxy <;>
    have hx := congrFun hxy 0 <;>
    have hy := congrFun hxy 1 <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  all_goals
    first
    | exact Or.inl (Subtype.ext (by linarith))
    | exact Or.inr (Or.inl ⟨Subtype.ext (by change (s : ℝ) = 0; linarith),
        Subtype.ext (by change (t : ℝ) = 1; linarith)⟩)
    | exact Or.inr (Or.inr ⟨Subtype.ext (by change (s : ℝ) = 1; linarith),
        Subtype.ext (by change (t : ℝ) = 0; linarith)⟩)

/-- The fixed loop covers every point of the whole square rim. -/
theorem surjective_squareRimLoop : Function.Surjective squareRimLoop := by
  intro x
  have hn : ‖(x : V2)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hx0 : -1 ≤ x.val 0 ∧ x.val 0 ≤ 1 := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x.val 0)
  have hx1 : -1 ≤ x.val 1 ∧ x.val 1 ≤ 1 := by
    exact abs_le.mp (by simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x.val 1)
  have hside : x.val 1 = -1 ∨ x.val 0 = 1 ∨ x.val 1 = 1 ∨ x.val 0 = -1 := by
    by_contra! hside
    have hlt : ‖x.val‖ < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).mpr (by
      intro i
      fin_cases i
      · exact abs_lt.mpr ⟨lt_of_le_of_ne hx0.1 hside.2.2.2.symm,
          lt_of_le_of_ne hx0.2 hside.2.1⟩
      · exact abs_lt.mpr ⟨lt_of_le_of_ne hx1.1 hside.1.symm,
          lt_of_le_of_ne hx1.2 hside.2.2.1⟩)
    linarith
  rcases hside with h | h | h | h
  · let t : unitInterval := ⟨(x.val 0 + 1) / 8, ⟨by linarith, by linarith⟩⟩
    refine ⟨t, Subtype.ext ?_⟩
    rw [Wall.squareRimLoop_coordinates, if_pos (show (t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith)]
    ext i
    fin_cases i <;> simp [t, h]
    all_goals ring
  · by_cases hbottom : x.val 1 = -1
    · let t : unitInterval := ⟨1 / 4, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates]
      ext i
      fin_cases i <;> norm_num [t, h, hbottom]
    · let t : unitInterval := ⟨(x.val 1 + 3) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; intro ht; apply hbottom; linarith),
        if_pos (show (t : ℝ) ≤ 1 / 2 by dsimp [t]; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring
  · by_cases hright : x.val 0 = 1
    · let t : unitInterval := ⟨1 / 2, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates]
      ext i
      fin_cases i <;> norm_num [t, h, hright]
    · let t : unitInterval := ⟨(5 - x.val 0) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 1 / 2 by dsimp [t]; intro ht; apply hright; linarith),
        if_pos (show (t : ℝ) ≤ 3 / 4 by dsimp [t]; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring
  · by_cases htop : x.val 1 = 1
    · let t : unitInterval := ⟨3 / 4, by norm_num⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates]
      ext i
      fin_cases i <;> norm_num [t, h, htop]
    · let t : unitInterval := ⟨(7 - x.val 1) / 8, ⟨by linarith, by linarith⟩⟩
      refine ⟨t, Subtype.ext ?_⟩
      rw [Wall.squareRimLoop_coordinates,
        if_neg (show ¬(t : ℝ) ≤ 1 / 4 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 1 / 2 by dsimp [t]; linarith),
        if_neg (show ¬(t : ℝ) ≤ 3 / 4 by dsimp [t]; intro ht; apply htop; linarith)]
      ext i
      fin_cases i <;> simp [t, h]
      all_goals ring

/-- The actual fixed parameter is a quotient map onto the whole rim. -/
theorem isQuotientMap_squareRimLoop : Topology.IsQuotientMap squareRimLoop :=
  .of_surjective_continuous surjective_squareRimLoop squareRimLoop.continuous

variable {Y : Type*} [TopologicalSpace Y]

/-- Every based loop descends to the literal square rim with its exact
original parameter values. -/
theorem exists_squareRimMap {y : Y} (p : Path y y) :
    ∃ gamma : C(Q, Y), ∀ t : unitInterval, gamma (squareRimLoop t) = p t := by
  have hfactor : Function.FactorsThrough p.toContinuousMap squareRimLoop := by
    intro s t h
    rcases squareRimLoop_fibers s t h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact p.source.trans p.target.symm
    · exact p.target.trans p.source.symm
  refine ⟨isQuotientMap_squareRimLoop.lift p.toContinuousMap hfactor, ?_⟩
  intro t
  exact congrArg (fun f : C(unitInterval, Y) => f t)
    (isQuotientMap_squareRimLoop.lift_comp p.toContinuousMap hfactor)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.EssentialSquareRim
section
set_option maxHeartbeats 1200000
/-!
# Essentiality of the literal once-around square rim

Its class is nontrivial: the real lift of the once-around circle path
ends one unit above its starting point, whereas a nullhomotopic loop
has equal lift endpoints. The square's actual endpoint quotient then
transfers this obstruction to its fixed four-edge traversal.
See Hatcher, section 3.1, Corollary 3.2, printed p.57 (2014 edition).
-/

set_option autoImplicit false
open Set Metric Topology
open scoped unitInterval

namespace PoincareMT.M76.Dehn

open PoincareMT Poincare.Manifold.Schoenflies

local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1

/-- The literal four-edge loop represents a nonidentity class in the
fundamental group of the complete square rim. -/
theorem squareRimLoop_class_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk squareRimLoop) ≠ 1 := by
  intro hclass
  have hnull : squareRimLoop.Homotopic (Path.refl squareRimBase) :=
    Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hclass)
  let p : Path (unitCircleExp 0) (unitCircleExp 0) := {
    toFun := fun t ↦ unitCircleExp (t : ℝ)
    continuous_toFun := contMDiff_unitCircleExp.continuous.comp continuous_subtype_val
    source' := rfl
    target' := by simpa using unitCircleExp_periodic 0 }
  obtain ⟨gamma, hgamma⟩ := exists_squareRimMap p
  have hbase : gamma squareRimBase = unitCircleExp 0 := by
    simpa using hgamma 0
  have hmapped := hnull.map gamma
  have hleft : (squareRimLoop.map gamma.continuous).toContinuousMap = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact hgamma t
  have hright : ((Path.refl squareRimBase).map gamma.continuous).toContinuousMap =
      ContinuousMap.const unitInterval (unitCircleExp 0) := by
    apply ContinuousMap.ext
    intro t
    exact hbase
  change (squareRimLoop.map gamma.continuous).toContinuousMap.HomotopicRel
    ((Path.refl squareRimBase).map gamma.continuous).toContinuousMap {0, 1} at hmapped
  rw [hleft, hright] at hmapped
  have hlift := isCoveringMap_unitCircleExp.liftPath_apply_one_eq_of_homotopicRel
    hmapped 0 rfl rfl
  have hpLift : (fun t : unitInterval ↦ (t : ℝ)) =
      isCoveringMap_unitCircleExp.liftPath p.toContinuousMap 0 rfl :=
    (isCoveringMap_unitCircleExp.eq_liftPath_iff rfl).mpr
      ⟨continuous_subtype_val, rfl, rfl⟩
  have hcLift : isCoveringMap_unitCircleExp.liftPath
      (ContinuousMap.const unitInterval (unitCircleExp 0)) 0 rfl =
        ContinuousMap.const unitInterval (0 : ℝ) :=
    isCoveringMap_unitCircleExp.liftPath_const rfl
  rw [← hpLift, hcLift] at hlift
  exact one_ne_zero hlift

/-- An actual left inverse onto the original rim proves that the
prescribed rim remains essential in its boundary neighborhood. -/
theorem squareRimLoop_map_class_ne_one_of_retraction
    {Y : Type*} [TopologicalSpace Y]
    (gamma : C(Q2, Y)) (retract : C(Y, Q2))
    (hleft : ∀ x, retract (gamma x) = x) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ≠ 1 := by
  intro hclass
  have hnull : (squareRimLoop.map gamma.continuous).Homotopic
      (Path.refl (gamma squareRimBase)) := Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hclass)
  have h := hnull.map retract
  have hpath : ((squareRimLoop.map gamma.continuous).map retract.continuous).toContinuousMap =
      squareRimLoop.toContinuousMap := ContinuousMap.ext (fun t ↦ hleft (squareRimLoop t))
  have hconst : ((Path.refl (gamma squareRimBase)).map retract.continuous).toContinuousMap =
      (Path.refl squareRimBase).toContinuousMap :=
    ContinuousMap.ext (fun _ ↦ hleft squareRimBase)
  change ((squareRimLoop.map gamma.continuous).map retract.continuous).toContinuousMap.HomotopicRel
    ((Path.refl (gamma squareRimBase)).map retract.continuous).toContinuousMap {0, 1} at h
  rw [hpath, hconst] at h
  exact squareRimLoop_class_ne_one (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h))

end PoincareMT.M76.Dehn
end
