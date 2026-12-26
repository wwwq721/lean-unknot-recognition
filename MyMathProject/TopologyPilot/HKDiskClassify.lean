import MyMathProject.TopologyPilot.HKDiskPolar
import Mathlib.Topology.Homotopy.Basic

/-! Isolate the surface classification input. No part of the three-dimensional
    ambient-isotopy conclusion occurs in this two-dimensional hypothesis. -/

noncomputable section
namespace HKDisk.Tube

open Set

def model (p q : ℤ) : C(Circle, T) := ⟨fun z => (z ^ p, z ^ q), by fun_prop⟩

/-- The only surface classification theorem used by `classified_ambient`.
    It includes both primitivity and straightening of an essential embedded
    curve in the abstract two-torus. This declaration states a proposition,
    and does not postulate a proof of it. -/
def TorusClassification : Prop :=
  ∀ (γ : C(Circle, T)) (p q : ℤ), Function.Injective γ → (p ≠ 0 ∨ q ≠ 0) →
    ContinuousMap.Homotopic γ (model p q) →
    IsCoprime p q ∧ ∃ m : Motion T, m.run 1 '' range γ = straight p q

variable {e : OpenPartialHomeomorph X E} {r : ℝ} {γ : C(Circle, T)} {p q : ℤ}

/-- The slope calculation is separated from the topological classification.
    The divisibility is invariant under an integral change of framing. -/
theorem classified_ambient (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source) (simple : Function.Injective γ)
    (essential : p ≠ 0 ∨ q ≠ 0) (winding : ContinuousMap.Homotopic γ (model p q))
    (frame : p ∣ q) : Ambient (e '' core) (shell e r (range γ)) := by
  obtain ⟨prim, m, hm⟩ := classification γ p q simple essential winding
  exact straighten_ambient hr sub prim frame m hm

/-- In a preferred framing the second coordinate of the class is zero. -/
theorem longitude_ambient (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source) (simple : Function.Injective γ)
    (nonzero : p ≠ 0) (winding : ContinuousMap.Homotopic γ (model p 0)) :
    Ambient (e '' core) (shell e r (range γ)) :=
  classified_ambient classification hr sub simple (Or.inl nonzero) winding (dvd_zero p)

end HKDisk.Tube

