import MyMathProject.TopologyPilot.HKDiskBand
import MyMathProject.TopologyPilot.HKDiskTube
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Int.Order.Units

/-! The radial logarithm gives a collar around every positive-radius torus.
    Surface isotopies on the torus therefore transport its curves by
    ambient isotopies of Euclidean three-space. -/

noncomputable section
namespace HKDisk.Tube

open Set Metric Topology

def toPunctured : (T × ℝ) ≃ₜ Circle × ({0}ᶜ : Set ℂ) :=
  (Homeomorph.prodAssoc Circle Circle ℝ).trans
    ((Homeomorph.refl Circle).prodCongr
      (((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
        (homeomorphUnitSphereProd ℂ).symm))

def polar : OpenPartialHomeomorph (T × ℝ) X :=
  let h : IsOpenEmbedding (fun x : Circle × ({0}ᶜ : Set ℂ) => (x.1, x.2.val)) :=
    IsOpenEmbedding.id.prodMap isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal
  toPunctured.transOpenPartialHomeomorph (h.toOpenPartialHomeomorph _)

theorem polar_level {r : ℝ} (hr : 0 < r) (p : T) :
    polar (p, Real.log r) = atRadius r p := by
  change (p.1, Real.exp (Real.log r) • (p.2 : ℂ)) = (p.1, r • (p.2 : ℂ))
  rw [Real.exp_log hr]

variable {e : OpenPartialHomeomorph X E} {r : ℝ}

/-- The ambient lift needs only a neighborhood of the boundary torus.
    Each point of the surface follows the given torus motion at the endpoint. -/
theorem shell_ambient (hr : 0 < r) (level : ∀ p, atRadius r p ∈ e.source)
    (m : Motion T) (S : Set T) :
    Ambient (shell e r S) (shell e r (m.run 1 '' S)) := by
  let f := polar.trans e
  have sub (p : T) : (p, Real.log r) ∈ f.source := by
    refine ⟨show (p, Real.log r) ∈ polar.source from trivial, ?_⟩
    change polar (p, Real.log r) ∈ e.source
    rw [polar_level hr]
    exact level p
  have eq (K : Set T) : (fun x => f (x, Real.log r)) '' K = shell e r K := by
    rw [shell, image_image]
    exact image_congr fun p _ => congrArg e (polar_level hr p)
  have result := m.ambient_level (Real.log r) f sub S
  rw [eq, eq] at result
  exact result

/-- The parametrized linear representative, in longitude-meridian order. -/
def straight (p q : ℤ) : Set T := range (fun z : Circle => (z ^ p, z ^ q))

theorem reverse_slope (q : ℤ) : straight (-1) q = slope (-q) := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp⟩

/-- If the meridional coordinate vanishes after an integral change of
    longitude, a primitive pair has longitudinal coefficient ±1. -/
theorem longitudinal_unit {p q : ℤ} (prim : IsCoprime p q) (frame : p ∣ q) :
    p = 1 ∨ p = -1 :=
  Int.isUnit_iff.mp (prim.isUnit_of_dvd frame)

theorem straight_ambient (hr : 0 < r) (sub : solid r ⊆ e.source)
    {p q : ℤ} (prim : IsCoprime p q) (frame : p ∣ q) :
    Ambient (e '' core) (shell e r (straight p q)) := by
  rcases longitudinal_unit prim frame with h | h
  · rw [h]
    simpa [straight, slope] using slope_ambient hr.le sub q
  · rw [h, reverse_slope]
    exact slope_ambient hr.le sub (-q)

/-- The sole isotopy datum is on the abstract two-torus. The extension
    to the tube and the motion of its core are both constructed above. -/
theorem straighten_ambient (hr : 0 < r) (sub : solid r ⊆ e.source)
    {S : Set T} {p q : ℤ} (prim : IsCoprime p q) (frame : p ∣ q)
    (m : Motion T) (hm : m.run 1 '' S = straight p q) :
    Ambient (e '' core) (shell e r S) := by
  have lift := shell_ambient hr (fun z => sub (level_mem hr.le z)) m S
  rw [hm] at lift
  exact (straight_ambient hr sub prim frame).trans lift.symm

end HKDisk.Tube

