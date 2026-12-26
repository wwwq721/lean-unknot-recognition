import MyMathProject.TopologyPilot.HKDiskClassify
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Winding of a torus curve with two compatible phases

The argument uses the covering of the circle by the real line. For the
more general relative-degree statement compare the theorem `degree` in
Topology by Example, Opit1GeneralContinuaAlgCpPart02. Here an ordinary
circle map is enough, so a single periodic lift correction suffices.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Real

/-- Removing an integral winding from a circle map leaves a continuous
    real argument on the circle. -/
theorem argument_after_power (f : C(Circle,Circle)) :
    ∃ (p : ℤ) (a : C(Circle,ℝ)), ∀ z, Circle.exp (a z) = f z / z ^ p := by
  let F : C(ℝ,Circle) := ⟨fun t => f (Circle.exp t), f.continuous.comp Circle.exp.continuous⟩
  obtain ⟨b, hb⟩ := Circle.exp_surjective (F 0)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 b hb
  have lift (t : ℝ) : Circle.exp (L t) = f (Circle.exp t) := congrFun hL t
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.mp (show Circle.exp (L (2 * π)) = Circle.exp (L 0) by
    rw [lift, lift, Circle.exp_two_pi, Circle.exp_zero])
  have jump : (fun t : ℝ => L (t + 2 * π)) = (fun t => L t + p * (2 * π)) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (L.continuous.comp (continuous_id.add continuous_const))
      (L.continuous.add continuous_const) _ 0
    · simpa using hp
    · funext t
      change Circle.exp (L (t + 2 * π)) = Circle.exp (L t + p * (2 * π))
      simp only [Circle.exp_add, lift, Circle.exp_two_pi,
        Circle.exp_int_mul_two_pi, mul_one]
  let g : C(ℝ,ℝ) := ⟨fun t => L t - p * t, L.continuous.sub (continuous_const.mul continuous_id)⟩
  have periodic : Function.Periodic g (2 * π) := by
    intro t
    change L (t + 2 * π) - p * (t + 2 * π) = L t - p * t
    rw [show L (t + 2 * π) = _ from congrFun jump t]
    ring
  have through : Function.FactorsThrough g (Circle.exp : ℝ → Circle) := by
    intro x y h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h
    rw [hn]
    exact periodic.int_mul n y
  have quotient : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  let a := Topology.IsQuotientMap.lift (f := Circle.exp) quotient g through
  refine ⟨p, a, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have ha : a (Circle.exp t) = g t := congrArg (fun k : C(ℝ,ℝ) => k t)
    (Topology.IsQuotientMap.lift_comp (f := Circle.exp) quotient g through)
  rw [ha]
  change Circle.exp (L t - p * t) = _
  rw [Circle.exp_sub, lift, Circle.exp_intCast_mul]

def power (n : ℤ) : C(Circle,Circle) := ⟨fun z => z ^ n, by fun_prop⟩

theorem power_homotopy (f : C(Circle,Circle)) :
    ∃ p : ℤ, ContinuousMap.Homotopic f (power p) := by
  obtain ⟨p, a, ha⟩ := argument_after_power f
  refine ⟨p, ⟨{
    toFun := fun q => Circle.exp ((1 - (q.1 : ℝ)) * a q.2) * q.2 ^ p
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    simp [ha]
  · intro x
    simp [power]

/-- A torus map whose second coordinate is a function of the first has
    slope (p, p*k), with no injectivity assumption. -/
theorem factored_winding (g h : C(Circle,Circle)) :
    ∃ p k : ℤ, ContinuousMap.Homotopic
      (⟨fun z => (g z, h (g z)), g.continuous.prodMk (h.continuous.comp g.continuous)⟩ :
        C(Circle,T)) (model p (p * k)) := by
  obtain ⟨p, ⟨G⟩⟩ := power_homotopy g
  obtain ⟨k, ⟨H⟩⟩ := power_homotopy h
  refine ⟨p, k, ⟨{
    toFun := fun q => (G q, H (q.1, G q))
    continuous_toFun := G.continuous.prodMk
      (H.continuous.comp (continuous_fst.prodMk G.continuous))
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    simp
  · intro z
    change (G (1,z), H (1,G (1,z))) = (z ^ p,z ^ (p * k))
    rw [show G (1,z) = z ^ p from G.map_one_left z,
      show H (1,z ^ p) = (z ^ p) ^ k from H.map_one_left (z ^ p), zpow_mul]

/-- The first phase starts on the core and the second starts at a point.
    At the common boundary, their ratio is the meridional coordinate. -/
theorem phase_winding (γ : C(Circle,T)) (A B : C(unitInterval × Circle,Circle))
    (a : C(Circle,Circle)) (b : Circle)
    (core : ∀ z, A (0,z) = a (γ z).1) (base : ∀ z, B (0,z) = b)
    (edge : ∀ z, B (1,z) / A (1,z) = (γ z).2) :
    ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p * k)) := by
  let g : C(Circle,Circle) := ⟨fun z => (γ z).1, γ.continuous.fst⟩
  let h : C(Circle,Circle) := ⟨fun z => b / a z, continuous_const.div' a.continuous⟩
  let δ : C(Circle,T) :=
    ⟨fun z => (g z, h (g z)), g.continuous.prodMk (h.continuous.comp g.continuous)⟩
  have t : ContinuousMap.Homotopic δ γ := by
    refine ⟨{ toFun := fun q => ((γ q.2).1, B q / A q)
              continuous_toFun := (γ.continuous.fst.comp continuous_snd).prodMk
                (B.continuous.div' A.continuous)
              map_zero_left := fun z => Prod.ext rfl (by rw [base, core]; rfl)
              map_one_left := fun z => Prod.ext rfl (edge z) }⟩
  obtain ⟨p, k, w⟩ := factored_winding g h
  exact ⟨p, k, t.symm.trans w⟩

end HKDisk.Tube

