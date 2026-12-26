import MyMathProject.TopologyPilot.HKMarkedHaken

/-! A real correction to the first coordinate of a simple torus curve.
The degree is prescribed by the given homotopy. As in HKCrossings.global_lift,
divide out this degree before lifting. Here the correction is needed on the
whole torus, so apply Tietze extension along the closed embedding γ. -/

noncomputable section
namespace HKShear
open HKDisk.Tube

theorem angle {γ : C(Circle,T)} {p q : ℤ} (hi : Function.Injective γ)
    (w : γ.Homotopic (model p q)) :
    ∃ a : C(T,ℝ), ∀ z : Circle, (γ z).1 = z ^ p * Circle.exp (a (γ z)) := by
  obtain ⟨D⟩ := w.symm
  let H : C(unitInterval × Circle,Circle) := ⟨fun x => (D x).1 / x.2 ^ p, by fun_prop⟩
  let k : C(Circle,ℝ) := ContinuousMap.const Circle 0
  have hz (z : Circle) : H (0,z) = Circle.exp (k z) := by
    change (D (0,z)).1 / z ^ p = Circle.exp 0
    rw [D.apply_zero, Circle.exp_zero]
    exact div_self' _
  let L := Circle.isCoveringMap_exp.liftHomotopy H k hz
  let b : C(Circle,ℝ) := ⟨fun z => L (1,z),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨a,ha⟩ := b.exists_extension' (γ.continuous.isClosedEmbedding hi)
  refine ⟨a, fun z => ?_⟩
  have h := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H k hz) (1,z)
  change Circle.exp (b z) = (D (1,z)).1 / z ^ p at h
  rw [show a (γ z) = b z from congrFun ha z, h, D.apply_one, mul_comm, div_mul_cancel]

end HKShear
