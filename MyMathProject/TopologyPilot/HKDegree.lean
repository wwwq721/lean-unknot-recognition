import MyMathProject.TopologyPilot.HKDiskWinding
import MyMathProject.TopologyPilot.HKWitness

/-!
# The longitude of the filling cannot be nullhomotopic

A real logarithm of a circle power forces the exponent to vanish.
Consequently the two boundary conditions on the cap are genuinely
different from merely bounding a small ball in the boundary torus.
-/
noncomputable section
namespace HKDegree
open HKDisk.Tube HKExterior Real Topology

theorem log_power (n : ℤ) (a : C(Circle,ℝ))
    (h : ∀ z : Circle, Circle.exp (a z) = z ^ n) : n = 0 := by
  have eq : (fun t : ℝ => a (Circle.exp t)) = fun t => (n:ℝ)*t + a 1 := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq
      (a.continuous.comp Circle.exp.continuous)
      ((continuous_const.mul continuous_id).add continuous_const) _ 0
    · simp
    · funext t
      change Circle.exp (a (Circle.exp t)) = Circle.exp ((n:ℝ)*t + a 1)
      rw [h,Circle.exp_add,h,Circle.exp_intCast_mul,one_zpow,mul_one]
  have e := congrFun eq (2*π)
  simp only [Circle.exp_two_pi] at e
  have he : (n:ℝ) * (2*π) = 0 := by linarith
  exact_mod_cast (mul_eq_zero.mp he).resolve_right (by positivity)

theorem unique {p q : ℤ} (h : ContinuousMap.Homotopic (power p) (power q)) :
    p = q := by
  obtain ⟨D⟩ := h
  let H : C(unitInterval × Circle,Circle) := ⟨fun x => D x / x.2 ^ p,
    by fun_prop⟩
  let k : C(Circle,ℝ) := ContinuousMap.const Circle 0
  have hz (z : Circle) : H (0,z) = Circle.exp (k z) := by
    change D (0,z) / z ^ p = Circle.exp 0
    rw [D.apply_zero,Circle.exp_zero]
    exact div_self' _
  let L := Circle.isCoveringMap_exp.liftHomotopy H k hz
  let A : C(Circle,ℝ) := ⟨fun z => L (1,z), L.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  suffices q - p = 0 by exact (sub_eq_zero.mp this).symm
  apply log_power _ A
  intro z
  have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H k hz) (1,z)
  change Circle.exp (A z) = H (1,z) at h
  rw [h]
  change D (1,z) / z ^ p = z ^ (q-p)
  rw [D.apply_one,zpow_sub]
  exact div_eq_mul_inv _ _

variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M} {r : ℝ}

def longitude (d : Filling e r) : C(Circle,Circle) :=
  ⟨fun z => (e.symm (d.cap (d.link z))).1, by
    simp_rw [← d.start]
    exact d.ct.comp (continuous_const.prodMk continuous_id)⟩

theorem one (d : Filling e r) : ContinuousMap.Homotopic (longitude d) (power 1) := by
  exact ⟨⟨⟨d.trace,d.ct⟩,d.start,fun z => by simp [d.stop,power]⟩⟩

theorem degree (d : Filling e r) (n : ℤ)
    (h : ContinuousMap.Homotopic (longitude d) (power n)) : n = 1 :=
  unique (h.symm.trans (one d))

theorem essential (d : Filling e r) : ¬ ContinuousMap.Homotopic (longitude d) (power 0) :=
  fun h => zero_ne_one (degree d 0 h)

end HKDegree