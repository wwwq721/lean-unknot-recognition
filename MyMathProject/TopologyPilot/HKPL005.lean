-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLPositivePart
section
/-!
# Positive parts of finite PL functions

Align the zero hyperplanes of all affine formulas. On every new
simplex the positive part is either the same formula or zero.
This preserves the sign needed in Alexander's collar deformation,
pp. 7--8; see M76 derivation 154.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive part of a finite piecewise-affine scalar
function is finite piecewise-affine on its original exact domain.
See Hudson pp. 12--17 and M76 derivation 154. -/
theorem FinitePiecewiseAffineOn.positivePart {f : E → ℝ} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) :
    FinitePiecewiseAffineOn (fun x => max 0 (f x)) S := by
  classical
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  let : Fintype K.faces := hK.fintype
  choose A hA using fun s : K.faces => hfaces s.val s.property
  let H : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.image fun s : K.faces => (A s).toAffineMap
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLH⟩ := K.exists_subdivision_respectsAffineHyperplanes hK hN H
  refine ⟨L, hL, hLK.space_eq, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := hLK.face_subset s hs
  let i : K.faces := ⟨t, ht⟩
  have hmem : (A i).toAffineMap ∈ H := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases hLH _ hmem s hs with hnonpos | hnonneg
  · refine ⟨ContinuousAffineMap.const ℝ E (0 : ℝ), fun x hx => ?_⟩
    change max 0 (f x) = 0
    rw [hA i (hst hx)]
    exact max_eq_left (hnonpos x hx)
  · refine ⟨A i, fun x hx => ?_⟩
    change max 0 (f x) = A i x
    rw [hA i (hst hx)]
    exact max_eq_right (hnonneg x hx)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLArithmetic
section
/-!
# Arithmetic on actual finite PL carriers

One common subdivision supports products and affine combinations
of two finite PL maps. These formulas are used for the annular
strip in Hatcher's punctured-torus immersion, p. 7, as required
by Hamilton 1976, p. 66. See Hudson 1969, pp. 12--19 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [FiniteDimensional ℝ E]

/-- Two finite PL maps on the same actual carrier have a
finite PL product. No target injectivity is required.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.prod_mk {f : E → F} {g : E → G} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) (hg : FinitePiecewiseAffineOn g S) :
    FinitePiecewiseAffineOn (fun x => (f x, g x)) S := by
  obtain ⟨K, hK, hKS, hfK⟩ := hf
  obtain ⟨L, hL, hLS, hgL⟩ := hg
  obtain ⟨R, hR, hRK, hRL⟩ :=
    SimplicialComplex.exists_common_finite_subdivision K L hK hL (hKS.trans hLS.symm)
  refine ⟨R, hR, hRK.space_eq.trans hKS, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := hRK.affineOnFaces hfK s hs
  obtain ⟨b, hb⟩ := hRL.affineOnFaces hgL s hs
  exact ⟨a.prod b, fun x hx => Prod.ext (ha hx) (hb hx)⟩

/-- Sums use a common finite source subdivision, so the
original carrier is unchanged. See Hudson pp. 12--19 and
M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.add {f g : E → F} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) (hg : FinitePiecewiseAffineOn g S) :
    FinitePiecewiseAffineOn (fun x => f x + g x) S :=
  (hf.prod_mk hg).postcomp
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap

/-- Differences use a common finite source subdivision, so
the original carrier is unchanged. See Hudson pp. 12--19 and
M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.sub {f g : E → F} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) (hg : FinitePiecewiseAffineOn g S) :
    FinitePiecewiseAffineOn (fun x => f x - g x) S :=
  (hf.prod_mk hg).postcomp
    (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLMinimum
section
/-!
# Minimum of two finite PL scalar maps

The minimum is the first map minus the positive part of their
difference. The existing common-refinement and zero-hyperplane
constructions retain the exact finite carrier. See Hudson
pp. 15--19 and the square-shell construction in M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The pointwise minimum of two finite PL scalar maps is
finite PL on their common exact source. See Hudson pp. 15--19
and M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.min {f g : E → ℝ} {S : Set E}
    (hf : FinitePiecewiseAffineOn f S) (hg : FinitePiecewiseAffineOn g S) :
    FinitePiecewiseAffineOn (fun x => min (f x) (g x)) S := by
  apply (hf.sub (hf.sub hg).positivePart).congr
  intro x _
  change f x - max 0 (f x - g x) = Min.min (f x) (g x)
  by_cases h : f x ≤ g x
  · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
  · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]
    ring

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.SmallLipschitzHomeomorph
section
/-!
# Adding a small Lipschitz displacement to the identity

The linear-approximation theorem gives an ambient homeomorphism
on a complete real normed space. This supplies the quantitative
homeomorphism test in M76 derivation 143, for the deformations
of Alexander 1924, p. 7.
-/

set_option autoImplicit false

open Set
open scoped NNReal

/-- A displacement with Lipschitz constant strictly below one
can be added to the identity to give an ambient homeomorphism.
The zero-dimensional case is included. See M76 derivation 143. -/
theorem LipschitzWith.exists_homeomorph_add {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : E → E} {L : ℝ≥0} (hu : LipschitzWith L u) (hL : L < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + u x := by
  let e := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn (fun x => x + u x) (e : E →L[ℝ] E) univ L := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x - y)‖ ≤ (L : ℝ) * ‖x - y‖
    rw [show x + u x - (y + u y) - (x - y) = u x - u y by abel]
    exact hu.norm_sub_le x y
  have hsmall : Subsingleton E ∨ L < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [e] using hL)
  exact ⟨ha.toHomeomorph (fun x => x + u x) hsmall, fun _ => rfl⟩

/-- A displacement with Lipschitz error at most one half gives
an inverse distance bound of two for its identity perturbation.
See M76 derivation 143. -/
theorem LipschitzWith.antilipschitzWith_id_add_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → E} {L : ℝ≥0} (hu : LipschitzWith L u) {t : ℝ}
    (ht : |t| * (L : ℝ) ≤ 1 / 2) :
    AntilipschitzWith 2 (fun x => x + t • u x) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have herror : ‖t • (u x - u y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hu.norm_sub_le x y) (abs_nonneg t)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have htri : ‖x - y‖ ≤ ‖(x + t • u x) - (y + t • u y)‖ + ‖t • (u x - u y)‖ := by
    calc
      _ = ‖((x + t • u x) - (y + t • u y)) - t • (u x - u y)‖ := by
        congr 1
        simp only [smul_sub]
        abel
      _ ≤ _ := _root_.norm_sub_le _ _
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  linarith
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.LocallyPiecewiseAffineInverse
section
/-!+# Inverse local PL coordinate formulas

An open partial homeomorphism locally affine on finite polyhedra
has an inverse with the same property. Hence the PL groupoid
agrees with the usual forward-map definition. See Hudson 1969,
pp. 15--17, Hamilton 1976, pp. 64, 68--69 and M76 derivation 82.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace OpenPartialHomeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Inverting a local PL coordinate homeomorphism retains
local finite affine formulas. See Hudson pp. 15--17, Hamilton
p. 64 and M76 derivation 82. -/
theorem locallyPiecewiseAffineOn_symm (e : OpenPartialHomeomorph E F)
    (he : LocallyPiecewiseAffineOn e e.source) :
    LocallyPiecewiseAffineOn e.symm e.target := by
  intro y hy
  have hx := e.map_target hy
  obtain ⟨K, hK, hxK, hKU, hf⟩ := he (e.symm y) hx
  have hinj : InjOn e K.space := e.injOn.mono hKU
  refine ⟨hf.embeddedImage hinj, hf.embeddedImage_finite hinj hK, ?_, ?_,
    hf.inverse_on_embeddedImage hinj (e.leftInvOn.mono hKU)⟩
  · rw [hf.embeddedImage_space, mem_interior_iff_mem_nhds]
    simpa only [e.right_inv hy] using
      e.image_mem_nhds hx (mem_interior_iff_mem_nhds.mp hxK)
  · rw [hf.embeddedImage_space]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKU hx)

end OpenPartialHomeomorph

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- For an open partial homeomorphism, forward local PL formulas
already characterize membership in the PL coordinate groupoid.
See Hudson pp. 15--17 and M76 derivation 82. -/
theorem mem_piecewiseAffineGroupoid_iff_forward (e : OpenPartialHomeomorph E E) :
    e ∈ piecewiseAffineGroupoid E ↔ LocallyPiecewiseAffineOn e e.source := by
  rw [mem_piecewiseAffineGroupoid_iff]
  exact ⟨And.left, fun he => ⟨he, e.locallyPiecewiseAffineOn_symm he⟩⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SupportedPlanarShear
section
/-!
# Supported planar PL shears

A coordinate clipped by the distance to the exterior of a
square is 1-Lipschitz and has actual finite PL formulas.
Adding a sufficiently small multiple of it to the other
coordinate gives a global PL homeomorphism with exact inner
shear and exterior identity formulas. See Hudson pp. 15--19
and the supported quarter-turn in M76 derivation 270, for
Hamilton's punctured-torus immersion input, p. 66.
-/

set_option autoImplicit false

open Set Geometry
open scoped NNReal

namespace Geometry

/-- Taking a scalar maximum preserves the original finite
PL carrier. See Hudson pp. 15--19 and M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hg : FinitePiecewiseAffineOn g S) :
    FinitePiecewiseAffineOn (fun x => max (f x) (g x)) S := by
  apply (hf.add (hg.sub hf).positivePart).congr
  intro x _
  change f x + Max.max 0 (g x - f x) = Max.max (f x) (g x)
  by_cases h : f x ≤ g x
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith)]
    ring

end Geometry

namespace SupportedPlanarShear

/-- A nonnegative PL margin that vanishes on the exterior
of the square of radius R. See M76 derivation 270. -/
noncomputable def margin (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (R - ‖z‖)

/-- The second coordinate clipped by the square margin.
It equals that coordinate on the half-radius square and
vanishes outside the full square. See M76 derivation 270. -/
noncomputable def clippedCoordinate (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (-margin R z) (min z.2 (margin R z))

/-- The margin has Lipschitz constant one, independently
of R, including nonpositive R. See M76 derivation 270. -/
theorem lipschitzWith_margin (R : ℝ) : LipschitzWith 1 (margin R) := by
  have h : LipschitzWith 1 (fun z : ℝ × ℝ => R - ‖z‖) := by
    simpa using (LipschitzWith.const R).sub
      (lipschitzWith_one_norm : LipschitzWith 1 (norm : (ℝ × ℝ) → ℝ))
  exact h.const_max 0

/-- Clipping retains Lipschitz constant one in the actual
max product norm. See M76 derivation 270. -/
theorem lipschitzWith_clippedCoordinate (R : ℝ) :
    LipschitzWith 1 (clippedCoordinate R) := by
  have h := lipschitzWith_margin R
  change LipschitzWith 1 (fun z => max (-margin R z) (min z.2 (margin R z)))
  simpa only [Pi.neg_apply, max_self] using h.neg.max (LipschitzWith.prod_snd.min h)

/-- The clipped coordinate vanishes on the whole closed
exterior, including the square frontier. See M76 derivation 270. -/
theorem clippedCoordinate_eq_zero {R : ℝ} {z : ℝ × ℝ} (hz : R ≤ ‖z‖) :
    clippedCoordinate R z = 0 := by
  have hw : margin R z = 0 := max_eq_left (sub_nonpos.mpr hz)
  simp only [clippedCoordinate, hw, neg_zero]
  exact max_eq_left (min_le_right _ _)

/-- On the closed half-radius square clipping is inactive.
See M76 derivation 270. -/
theorem clippedCoordinate_eq_snd {R : ℝ} {z : ℝ × ℝ} (hz : 2 * ‖z‖ ≤ R) :
    clippedCoordinate R z = z.2 := by
  have hy : |z.2| ≤ ‖z‖ := norm_snd_le z
  have hw : |z.2| ≤ margin R z := by
    exact (show |z.2| ≤ R - ‖z‖ by linarith).trans (le_max_right _ _)
  rw [clippedCoordinate, min_eq_left (le_abs_self z.2 |>.trans hw),
    max_eq_right (by linarith [(abs_le.mp hw).1])]

/-- Every finite carrier admits finite PL formulas for the
actual clipped coordinate. See Hudson pp. 15--19 and
M76 derivation 270. -/
theorem finitePiecewiseAffineOn_clippedCoordinate (R : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn (clippedCoordinate R) K.space := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have ha := (K.affineOnFaces_affine a).finitePiecewiseAffineOn hK
  have hb := (K.affineOnFaces_affine b).finitePiecewiseAffineOn hK
  have hna := (K.affineOnFaces_affine (-a)).finitePiecewiseAffineOn hK
  have hnb := (K.affineOnFaces_affine (-b)).finitePiecewiseAffineOn hK
  have hnorm : FinitePiecewiseAffineOn (norm : (ℝ × ℝ) → ℝ) K.space := by
    apply ((ha.max hna).max (hb.max hnb)).congr
    intro z _
    change max (max z.1 (-z.1)) (max z.2 (-z.2)) = ‖z‖
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]
  have hR := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) R)).finitePiecewiseAffineOn hK
  have hw : FinitePiecewiseAffineOn (margin R) K.space := (hR.sub hnorm).positivePart
  have hnw : FinitePiecewiseAffineOn (fun z => -margin R z) K.space := by
    exact (hw.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact hnw.max (hb.min hw)

/-- The actual horizontal shear before packaging it as a
homeomorphism. See M76 derivation 270. -/
noncomputable def shearMap (R c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + c * clippedCoordinate R z, z.2)

/-- The shear formula is finite PL on every finite carrier.
See Hudson pp. 15--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_shearMap (R c : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn (shearMap R c) K.space := by
  have ha := (K.affineOnFaces_affine
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hb := (K.affineOnFaces_affine
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hv : FinitePiecewiseAffineOn (fun z => c * clippedCoordinate R z) K.space := by
    exact ((finitePiecewiseAffineOn_clippedCoordinate R K hK).postcomp
      (c • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact (ha.add hv).prod_mk hb

/-- A shear of coefficient strictly smaller than one in
absolute value is a global PL homeomorphism. Its exact
inner and exterior values are retained, including all
boundary points. See M76 derivation 270. -/
theorem exists_shear_homeomorph (R c : ℝ) (hc : |c| < 1) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid (ℝ × ℝ) ∧
      (∀ z, H z = shearMap R c z) ∧
      (∀ z, R ≤ ‖z‖ → H z = z) ∧
      ∀ z, 2 * ‖z‖ ≤ R → H z = (z.1 + c * z.2, z.2) := by
  let L : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  let u : (ℝ × ℝ) → ℝ × ℝ := fun z => (c * clippedCoordinate R z, 0)
  have hu : LipschitzWith L u := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have hv : |clippedCoordinate R x - clippedCoordinate R y| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        (lipschitzWith_clippedCoordinate R).norm_sub_le x y
    change ‖(c * clippedCoordinate R x - c * clippedCoordinate R y, (0 : ℝ) - 0)‖ ≤
      |c| * ‖x - y‖
    simp only [sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, ← mul_sub, abs_mul]
    rw [max_eq_left (mul_nonneg (abs_nonneg c) (abs_nonneg _))]
    simpa only [Prod.norm_def, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hv (abs_nonneg c)
  obtain ⟨H, hH⟩ := hu.exists_homeomorph_add (show L < 1 from hc)
  have hval (z : ℝ × ℝ) : H z = shearMap R c z := by
    rw [hH]
    exact Prod.ext rfl (add_zero z.2)
  refine ⟨H, ?_, hval, ?_, ?_⟩
  · apply (mem_piecewiseAffineGroupoid_iff_forward H.toOpenPartialHomeomorph).mpr
    intro z _
    obtain ⟨K, hK, hzK, hKU⟩ :=
      SimplicialComplex.exists_finite_neighborhood_subset_normed
        isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ z))
    obtain ⟨J, hJ, hJK, hPL⟩ := finitePiecewiseAffineOn_shearMap R c K hK
    refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, ?_⟩
    · rw [hJK]
      exact hzK (mem_singleton z)
    · exact hPL.congr (fun x _ => (hval x).symm)
  · intro z hz
    rw [hval, shearMap, clippedCoordinate_eq_zero hz, mul_zero, add_zero]
  · intro z hz
    rw [hval, shearMap, clippedCoordinate_eq_snd hz]

end SupportedPlanarShear
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PiecewiseAffineProd
section
/-!
# Binary products of local PL maps

Two local finite certificates restrict to one finite common
neighborhood before their actual product is formed. Coordinate
projections then give binary product maps and PL groupoid
products. See Hudson pp. 15--19, Hamilton 1976, p. 66 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E]

/-- Two local PL maps on the same open source have a local
PL product on that exact source. See Hudson pp. 15--19 and
M76 derivation 270. -/
theorem LocallyPiecewiseAffineOn.prod_mk {f : E → F} {g : E → G} {U : Set E}
    (hf : LocallyPiecewiseAffineOn f U) (hg : LocallyPiecewiseAffineOn g U) :
    LocallyPiecewiseAffineOn (fun x => (f x, g x)) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hxL, _, hgL⟩ := hg x hx
  obtain ⟨R, hR, hxR, hRKL⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed isCompact_singleton
      (isOpen_interior.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hxK, hxL⟩)
  have hRf := (hfK.finitePiecewiseAffineOn hK).restrict R hR
    (fun _ hp => interior_subset (hRKL hp).1)
  have hRg := (hgL.finitePiecewiseAffineOn hL).restrict R hR
    (fun _ hp => interior_subset (hRKL hp).2)
  obtain ⟨T, hT, hTR, hfg⟩ := hRf.prod_mk hRg
  refine ⟨T, hT, ?_, ?_, hfg⟩
  · rw [hTR]
    exact hxR (mem_singleton x)
  · rw [hTR]
    exact fun _ hp => hKU (interior_subset (hRKL hp).1)

variable [FiniteDimensional ℝ F]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Binary products of local PL maps retain the exact
product of their open sources. See M76 derivation 270. -/
theorem LocallyPiecewiseAffineOn.prodMap {f : E → G} {g : F → H}
    {U : Set E} {V : Set F}
    (hf : LocallyPiecewiseAffineOn f U) (hg : LocallyPiecewiseAffineOn g V) :
    LocallyPiecewiseAffineOn (Prod.map f g) (U ×ˢ V) := by
  have hUV : IsOpen (U ×ˢ V) := hf.isOpen.prod hg.isOpen
  let a := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have ha := (hf.comp (locallyPiecewiseAffineOn_affine a isOpen_univ)).mono hUV
    (fun p hp => ⟨mem_univ _, hp.1⟩)
  have hb := (hg.comp (locallyPiecewiseAffineOn_affine b isOpen_univ)).mono hUV
    (fun p hp => ⟨mem_univ _, hp.2⟩)
  exact ha.prod_mk hb

/-- The binary product of two PL coordinate changes has both
local PL directions on its actual source and target. See
Hamilton p. 66 and M76 derivation 270. -/
theorem piecewiseAffineGroupoid_prod
    (e : OpenPartialHomeomorph E E) (f : OpenPartialHomeomorph F F)
    (he : e ∈ piecewiseAffineGroupoid E) (hf : f ∈ piecewiseAffineGroupoid F) :
    e.prod f ∈ piecewiseAffineGroupoid (E × F) := by
  have he' := (mem_piecewiseAffineGroupoid_iff E e).mp he
  have hf' := (mem_piecewiseAffineGroupoid_iff F f).mp hf
  exact ⟨he'.1.prodMap hf'.1, he'.2.prodMap hf'.2⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.PLFiberCompression
section
/-!
# Exact PL compression of varying fibers

For fixed positive outer slope, a fiber map fixes the closed
interval of prescribed nonnegative width and is affine on
each complementary ray. Its inverse has the reciprocal slope.
The formula is jointly finite PL in the width and fiber
coordinate. See Hudson pp. 15--19 and the stable product
construction in M76 derivation 270, for Hamilton 1976, p. 66.
-/

set_option autoImplicit false

open Set Geometry

namespace PLFiberCompression

/-- A scalar map with outer slope `delta` and a fixed interval
of radius `w`. Positivity hypotheses belong to its later
homeomorphism statements. See M76 derivation 270. -/
noncomputable def value (delta w t : ℝ) : ℝ :=
  delta * t + (1 - delta) * max (-w) (min t w)

/-- The literal lower-ray formula, including its endpoint.
See M76 derivation 270. -/
theorem value_of_le_neg {delta w t : ℝ} (hw : 0 ≤ w) (ht : t ≤ -w) :
    value delta w t = delta * t - (1 - delta) * w := by
  rw [value, min_eq_left (by linarith), max_eq_left ht]
  ring

/-- The whole closed central interval is fixed, for every
outer slope. See M76 derivation 270. -/
theorem value_of_mem {delta w t : ℝ} (ht : t ∈ Icc (-w) w) :
    value delta w t = t := by
  rw [value, min_eq_left ht.2, max_eq_right ht.1]
  ring

/-- The literal upper-ray formula, including its endpoint.
See M76 derivation 270. -/
theorem value_of_width_le {delta w t : ℝ} (hw : 0 ≤ w) (ht : w ≤ t) :
    value delta w t = delta * t + (1 - delta) * w := by
  rw [value, min_eq_right ht, max_eq_right (by linarith)]

/-- A zero-width fiber has the exact linear formula. No
positivity of the slope is needed. See M76 derivation 270. -/
theorem value_zero_width (delta t : ℝ) : value delta 0 t = delta * t := by
  simp only [value, neg_zero, max_eq_left (min_le_right t 0), mul_zero, add_zero]

/-- The fiber formula is jointly continuous in width and
height for a fixed slope. See M76 derivation 270. -/
theorem continuous_value (delta : ℝ) :
    Continuous (fun z : ℝ × ℝ => value delta z.1 z.2) := by
  unfold value
  fun_prop

/-- Positive slope makes every fiber strictly increasing,
including when its fixed interval is a singleton. See
M76 derivation 270. -/
theorem strictMono_value {delta w : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) :
    StrictMono (value delta w) := by
  intro a b hab
  by_cases ha : a ≤ -w
  · rw [value_of_le_neg hw ha]
    by_cases hb : b ≤ -w
    · rw [value_of_le_neg hw hb]
      nlinarith [mul_pos hd (sub_pos.mpr hab)]
    · by_cases hb' : b ≤ w
      · rw [value_of_mem ⟨le_of_not_ge hb, hb'⟩]
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (show a + w ≤ 0 by linarith)]
      · rw [value_of_width_le hw (le_of_not_ge hb')]
        nlinarith [mul_pos hd (sub_pos.mpr hab),
          mul_nonpos_of_nonneg_of_nonpos hd.le (show a + w ≤ 0 by linarith),
          mul_nonneg hd.le (show 0 ≤ b - w by linarith)]
  · by_cases ha' : a ≤ w
    · rw [value_of_mem ⟨le_of_not_ge ha, ha'⟩]
      by_cases hb : b ≤ w
      · rw [value_of_mem ⟨by linarith, hb⟩]
        exact hab
      · rw [value_of_width_le hw (le_of_not_ge hb)]
        nlinarith [mul_pos hd (show 0 < b - w by linarith)]
    · rw [value_of_width_le hw (le_of_not_ge ha'),
        value_of_width_le hw (by linarith)]
      nlinarith [mul_pos hd (sub_pos.mpr hab)]

/-- The inverse has the same fixed interval and reciprocal
outer slope. The positive-slope premise excludes division
by zero. See M76 derivation 270. -/
theorem inverse_value {delta w : ℝ} (hd : 0 < delta) (hw : 0 ≤ w) (t : ℝ) :
    value delta⁻¹ w (value delta w t) = t := by
  by_cases ht : t ≤ -w
  · have hv : value delta w t ≤ -w := by
      rw [value_of_le_neg hw ht]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le (show t + w ≤ 0 by linarith)]
    rw [value_of_le_neg hw hv, value_of_le_neg hw ht]
    field_simp
    ring
  · by_cases ht' : t ≤ w
    · rw [value_of_mem ⟨le_of_not_ge ht, ht'⟩,
        value_of_mem ⟨le_of_not_ge ht, ht'⟩]
    · have hv : w ≤ value delta w t := by
        rw [value_of_width_le hw (le_of_not_ge ht')]
        nlinarith [mul_nonneg hd.le (show 0 ≤ t - w by linarith)]
      rw [value_of_width_le hw hv, value_of_width_le hw (le_of_not_ge ht')]
      field_simp
      ring

/-- The image of the open unit interval retains its exact
endpoint formula whenever the fixed width lies in the closed
unit interval. See M76 derivation 270. -/
theorem image_unit_interval {delta w : ℝ} (hd : 0 < delta)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    value delta w '' Ioo (-1) 1 =
      Ioo (-(delta + (1 - delta) * w)) (delta + (1 - delta) * w) := by
  have hc : Continuous (value delta w) :=
    (continuous_value delta).comp (continuous_const.prodMk continuous_id)
  rw [hc.image_Ioo_of_strictMono (strictMono_value hd hw),
    value_of_le_neg hw (by linarith), value_of_width_le hw hw1]
  congr 1 <;> ring

/-- Compression with slope at most one preserves the open
unit-height interval. See M76 derivation 270. -/
theorem value_mem_unit_interval {delta w t : ℝ} (hd : 0 < delta)
    (hd1 : delta ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (ht : t ∈ Ioo (-1) 1) : value delta w t ∈ Ioo (-1) 1 := by
  have h := image_unit_interval hd hw hw1 ▸ mem_image_of_mem (value delta w) ht
  have htop : delta + (1 - delta) * w ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hw1)]
  exact ⟨lt_of_le_of_lt (by linarith) h.1, lt_of_lt_of_le h.2 htop⟩

/-- Expansion with slope at least one has the corresponding
absolute-height bound, uniformly in nonnegative width. See
M76 derivation 270. -/
theorem abs_value_le {delta w t : ℝ} (hd : 1 ≤ delta) (hw : 0 ≤ w) :
    |value delta w t| ≤ delta * |t| := by
  by_cases ht : t ≤ -w
  · rw [value_of_le_neg hw ht, abs_of_nonpos (show t ≤ 0 by linarith)]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hw,
      mul_nonneg (show 0 ≤ delta by linarith) (show 0 ≤ -t - w by linarith)]
  · by_cases ht' : t ≤ w
    · rw [value_of_mem ⟨le_of_not_ge ht, ht'⟩]
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) (abs_nonneg t)]
    · rw [value_of_width_le hw (le_of_not_ge ht'),
        abs_of_nonneg (show 0 ≤ t by linarith)]
      apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hd) hw,
        mul_nonneg (show 0 ≤ delta by linarith) (show 0 ≤ t - w by linarith)]

/-- An arbitrary continuous nonnegative width gives an actual
global product homeomorphism with the displayed reciprocal
inverse. No separation or compactness assumption on the base
is required. See M76 derivation 270. -/
noncomputable def homeomorph {X : Type*} [TopologicalSpace X]
    (delta : ℝ) (hd : 0 < delta) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Continuous w) : (X × ℝ) ≃ₜ (X × ℝ) where
  toFun z := (z.1, value delta (w z.1) z.2)
  invFun z := (z.1, value delta⁻¹ (w z.1) z.2)
  left_inv z := Prod.ext rfl (inverse_value hd (hw z.1) z.2)
  right_inv z := Prod.ext rfl (by
    simpa only [inv_inv] using inverse_value (inv_pos.mpr hd) (hw z.1) z.2)
  continuous_toFun := continuous_fst.prodMk ((continuous_value delta).comp
    ((hc.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((continuous_value delta⁻¹).comp
    ((hc.comp continuous_fst).prodMk continuous_snd))

/-- The joint scalar formula is finite PL whenever its width
and height inputs are finite PL on the same carrier. The slope
is fixed, so no product of varying inputs occurs. See Hudson
pp. 15--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_value {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w t : E → ℝ} {S : Set E} (delta : ℝ)
    (hw : FinitePiecewiseAffineOn w S) (ht : FinitePiecewiseAffineOn t S) :
    FinitePiecewiseAffineOn (fun x => value delta (w x) (t x)) S := by
  have hn : FinitePiecewiseAffineOn (fun x => -w x) S :=
    (hw.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  have hm := hn.max (ht.min hw)
  have hdt : FinitePiecewiseAffineOn (fun x => delta * t x) S :=
    (ht.postcomp (delta • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  have hdm : FinitePiecewiseAffineOn
      (fun x => (1 - delta) * max (-w x) (min (t x) (w x))) S :=
    (hm.postcomp ((1 - delta) • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact hdt.add hdm

/-- The joint width-height expression is locally PL on the
whole plane for every fixed slope. See M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_value_pair (delta : ℝ) :
    LocallyPiecewiseAffineOn (fun z : ℝ × ℝ => value delta z.1 z.2) univ := by
  intro z _
  obtain ⟨K, hK, hzK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ z))
  have hw := (K.affineOnFaces_affine
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have ht := (K.affineOnFaces_affine
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  obtain ⟨J, hJ, hJK, hf⟩ := finitePiecewiseAffineOn_value delta hw ht
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hf⟩
  rw [hJK]
  exact hzK (mem_singleton z)

/-- Local PL width and height functions give a local PL
fiber value on their exact common open domain. See Hudson
pp. 15--19 and M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_value {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w t : E → ℝ} {U : Set E} (delta : ℝ)
    (hw : LocallyPiecewiseAffineOn w U) (ht : LocallyPiecewiseAffineOn t U) :
    LocallyPiecewiseAffineOn (fun x => value delta (w x) (t x)) U := by
  exact ((locallyPiecewiseAffineOn_value_pair delta).comp
    (hw.prod_mk ht)).mono hw.isOpen (fun _ hx => ⟨hx, mem_univ _⟩)

/-- For a globally PL width on a real model, the actual
product homeomorphism belongs to the PL groupoid in both
directions. See M76 derivation 270. -/
theorem homeomorph_mem_piecewiseAffineGroupoid {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (delta : ℝ) (hd : 0 < delta) (w : E → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hc : Continuous w) (hPL : LocallyPiecewiseAffineOn w univ) :
    (homeomorph delta hd w hw hc).toOpenPartialHomeomorph ∈
      piecewiseAffineGroupoid (E × ℝ) := by
  have hfst := locallyPiecewiseAffineOn_affine
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap isOpen_univ
  have hsnd := locallyPiecewiseAffineOn_affine
    (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap isOpen_univ
  have hw' := (hPL.comp hfst).mono isOpen_univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  apply (mem_piecewiseAffineGroupoid_iff_forward
    (homeomorph delta hd w hw hc).toOpenPartialHomeomorph).mpr
  exact hfst.prod_mk (locallyPiecewiseAffineOn_value delta hw' hsnd)

end PLFiberCompression
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PLScalarTent
section
/-!
# Scalar PL tents with exact closed core and support

A clipped affine function of absolute value equals one on
the prescribed inner interval and zero on the outer closed
exterior. It supplies actual periodic cutoffs in the stable
torus construction. See Hudson pp. 15--19 and M76 derivation
270, for Hamilton 1976, p. 66.
-/

set_option autoImplicit false

open Set Geometry

namespace PLScalarTent

/-- The actual clipped scalar tent. Its totalized denominator
is used geometrically only under the later strict radius
inequality. See M76 derivation 270. -/
noncomputable def value (r R s : ℝ) : ℝ :=
  min 1 (max 0 ((R - |s|) / (R - r)))

/-- Every scalar tent value lies in the unit interval, even
for totalized degenerate parameters. See M76 derivation 270. -/
theorem value_mem_unit (r R s : ℝ) : value r R s ∈ Icc 0 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- The entire closed inner interval is fixed at one when
the outer radius is strictly larger. See derivation 270. -/
theorem value_eq_one {r R s : ℝ} (hrR : r < R) (hs : |s| ≤ r) :
    value r R s = 1 := by
  have h : 1 ≤ (R - |s|) / (R - r) :=
    (one_le_div (sub_pos.mpr hrR)).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))

/-- The whole closed outer exterior has literal zero value.
See M76 derivation 270. -/
theorem value_eq_zero {r R s : ℝ} (hrR : r < R) (hs : R ≤ |s|) :
    value r R s = 0 := by
  unfold value
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hrR).le)]
  norm_num

/-- The fixed-parameter scalar tent is continuous on the
entire real line. See M76 derivation 270. -/
theorem continuous_value (r R : ℝ) : Continuous (value r R) := by
  unfold value
  fun_prop

/-- The tent has actual finite PL formulas on every finite
real carrier. The reciprocal denominator is a fixed scalar.
See Hudson pp. 15--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_value (r R : ℝ)
    (K : SimplicialComplex ℝ ℝ) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn (value r R) K.space := by
  have hi := (K.affineOnFaces_affine (ContinuousAffineMap.id ℝ ℝ)).finitePiecewiseAffineOn hK
  have hn := (K.affineOnFaces_affine (-ContinuousAffineMap.id ℝ ℝ)).finitePiecewiseAffineOn hK
  have habs : FinitePiecewiseAffineOn (abs : ℝ → ℝ) K.space :=
    (hi.max hn).congr (fun _ _ => abs_eq_max_neg.symm)
  have hR := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ ℝ R)).finitePiecewiseAffineOn hK
  have hone := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ ℝ (1 : ℝ))).finitePiecewiseAffineOn hK
  have hdiv : FinitePiecewiseAffineOn (fun s => (R - |s|) / (R - r)) K.space := by
    apply ((hR.sub habs).postcomp ((R - r)⁻¹ • ContinuousAffineMap.id ℝ ℝ)).congr
    intro s _
    change (R - r)⁻¹ * (R - |s|) = (R - |s|) / (R - r)
    rw [div_eq_mul_inv, mul_comm]
  exact hone.min hdiv.positivePart

/-- The tent is locally PL everywhere, including all its
breakpoints. See M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_value (r R : ℝ) :
    LocallyPiecewiseAffineOn (value r R) univ := by
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  obtain ⟨J, hJ, hJK, hv⟩ := finitePiecewiseAffineOn_value r R K hK
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hv⟩
  rw [hJK]
  exact hxK (mem_singleton x)

end PLScalarTent
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.AddCirclePLCharts
section
/-!
# Actual PL quotient charts on the additive circle

Away from a quotient seam, reduction to a half-open interval
is locally a translation by an integer multiple of the period.
Thus the actual quotient charts have PL coordinate changes.
The reversed puncture chart is Hamilton's one-dimensional
punctured-torus immersion and fixes its prescribed core in
quotient coordinates. See Hamilton 1976, pp. 64, 66 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set Filter Geometry
open scoped Topology

/-- Reduction modulo a positive real period is locally affine
away from its seam. The finite polyhedral neighborhoods stay
inside the specified open source. See Hamilton pp. 64, 66
and M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_toIcoMod {p : ℝ} (hp : 0 < p) (a : ℝ)
    {U : Set ℝ} (hU : IsOpen U)
    (hne : ∀ x ∈ U, (x : AddCircle p) ≠ (a : AddCircle p)) :
    LocallyPiecewiseAffineOn (toIcoMod hp a) U := by
  intro x hx
  have hdiv := eventuallyEq_toIcoDiv_nhds hp a (x := x)
    (AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr (hne x hx))
  obtain ⟨W, hWsub, hW, hxW⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hdiv)
  obtain ⟨K, hK, hxK, hKW⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed
      isCompact_singleton hW (singleton_subset_iff.mpr hxW)
  let b : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ -
    ContinuousAffineMap.const ℝ ℝ (toIcoDiv hp a x • p)
  refine ⟨K, hK, hxK (mem_singleton x), fun y hy => (hWsub (hKW hy)).1, ?_⟩
  apply (K.affineOnFaces_affine b).congr
  intro y hy
  change y - toIcoDiv hp a x • p = y - toIcoDiv hp a y • p
  rw [(hWsub (hKW hy)).2]

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)]

/-- The coordinate transition between two actual additive
circle quotient charts is locally piecewise affine. See
Hamilton pp. 64, 66 and M76 derivation 270. -/
theorem quotient_chart_transition_locallyPiecewiseAffine (a b : ℝ) :
    LocallyPiecewiseAffineOn
      ((openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm)
      ((openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm).source := by
  let e := (openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm
  change LocallyPiecewiseAffineOn (toIcoMod (Fact.out : 0 < p) b) e.source
  apply locallyPiecewiseAffineOn_toIcoMod _ _ e.open_source
  intro x hx
  exact hx.2

/-- Both directions of the actual quotient-chart transition
belong to the established PL structure groupoid. See Hamilton
pp. 64, 66 and M76 derivation 270. -/
theorem quotient_chart_transition_mem_piecewiseAffineGroupoid (a b : ℝ) :
    (openPartialHomeomorphCoe p a).trans (openPartialHomeomorphCoe p b).symm ∈
      piecewiseAffineGroupoid ℝ :=
  ⟨quotient_chart_transition_locallyPiecewiseAffine p a b,
    quotient_chart_transition_locallyPiecewiseAffine p b a⟩

/-- The punctured one-torus has an actual PL immersion into
the line whose coordinate expression is exactly the identity
on a prescribed centered core of radius smaller than half the
period. This is the transverse immersion for Hamilton's
index-two handle, not its subsequent straightening. See
Hamilton p. 66 and M76 derivation 270. -/
theorem exists_core_fixed_puncturedCircle_chart (r : ℝ) (hr : r < p / 2) :
    ∃ e : OpenPartialHomeomorph (AddCircle p) ℝ,
      e.source = {((-p / 2 : ℝ) : AddCircle p)}ᶜ ∧
      e.target = Ioo (-p / 2) (p / 2) ∧
      (∀ x ∈ Icc (-r) r, (x : AddCircle p) ∈ e.source ∧ e x = x) ∧
      ∀ a : ℝ, (openPartialHomeomorphCoe p a).trans e ∈ piecewiseAffineGroupoid ℝ := by
  let e := (openPartialHomeomorphCoe p (-p / 2)).symm
  refine ⟨e, rfl, ?_, ?_, fun a =>
    quotient_chart_transition_mem_piecewiseAffineGroupoid p a (-p / 2)⟩
  · change Ioo (-p / 2) (-p / 2 + p) = Ioo (-p / 2) (p / 2)
    congr 1
    ring
  · intro x hx
    have hxsource : x ∈ (openPartialHomeomorphCoe p (-p / 2)).source := by
      change -p / 2 < x ∧ x < -p / 2 + p
      constructor <;> linarith [hx.1, hx.2]
    exact ⟨(openPartialHomeomorphCoe p (-p / 2)).mapsTo hxsource,
      (openPartialHomeomorphCoe p (-p / 2)).left_inv hxsource⟩

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.AddCircleShortArcCharts
section
/-!
# Actual short quotient arcs around the circle origin

Restricting the centered quotient chart gives the literal
small real interval and its exact circle image. The inverse
returns the original interval coordinate and retains standard
PL quotient transitions. See Hatcher p. 7, Hamilton 1976,
p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)]

/-- The actual quotient map restricted to the prescribed
short interval around zero. Its inverse will be the transverse
coordinate of a torus band. See M76 derivation 270. -/
noncomputable def shortArcQuotient (d : ℝ) : OpenPartialHomeomorph ℝ (AddCircle p) :=
  (openPartialHomeomorphCoe p (-p / 2)).restr (Ioo (-d) d)

/-- A radius below half the period gives exactly the stated
open interval as the short quotient-chart source. Empty
intervals are permitted. See M76 derivation 270. -/
theorem shortArcQuotient_source {d : ℝ} (hd : d < p / 2) :
    (shortArcQuotient p d).source = Ioo (-d) d := by
  ext x
  change (x ∈ Ioo (-p / 2) (-p / 2 + p) ∧ x ∈ interior (Ioo (-d) d)) ↔
    x ∈ Ioo (-d) d
  rw [isOpen_Ioo.interior_eq]
  constructor
  · exact And.right
  · intro hx
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hx⟩

/-- The short quotient-chart target is its actual circle
arc, including no endpoint classes. See M76 derivation 270. -/
theorem shortArcQuotient_target {d : ℝ} (hd : d < p / 2) :
    (shortArcQuotient p d).target = ((↑) : ℝ → AddCircle p) '' Ioo (-d) d := by
  rw [← (shortArcQuotient p d).image_source_eq_target, shortArcQuotient_source p hd]
  rfl

/-- Inverse short-arc coordinates recover every actual real
representative in the specified interval. See M76 derivation 270. -/
theorem shortArcQuotient_symm_coe {d x : ℝ} (hd : d < p / 2)
    (hx : x ∈ Ioo (-d) d) :
    (shortArcQuotient p d).symm (x : AddCircle p) = x := by
  exact (shortArcQuotient p d).left_inv (by rwa [shortArcQuotient_source p hd])

/-- Every standard quotient chart has PL coordinates in the
short-arc chart, with inverse regularity supplied by the
established local inverse theorem. See Hamilton p. 66 and
M76 derivation 270. -/
theorem shortArcQuotient_transition_mem_piecewiseAffineGroupoid (d a : ℝ) :
    (openPartialHomeomorphCoe p a).trans (shortArcQuotient p d).symm ∈
      piecewiseAffineGroupoid ℝ := by
  let Q := (openPartialHomeomorphCoe p a).trans (shortArcQuotient p d).symm
  apply (mem_piecewiseAffineGroupoid_iff_forward Q).mpr
  have hPL := quotient_chart_transition_locallyPiecewiseAffine p a (-p / 2)
  exact hPL.mono Q.open_source (fun _ hx => ⟨hx.1, hx.2.1⟩)

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.AddCirclePLCutoff
section
/-!
# Actual periodic PL cutoffs on short circle arcs

A real PL tent descends through a larger short quotient
chart. Its support lies in a compact subset of that chart,
and it pastes with zero on the whole open exterior. See
the cutoff reconstruction in M76 derivation 270, using
Hudson pp. 15--19 for Hamilton 1976, p. 66.
-/

set_option autoImplicit false

open Set Geometry

namespace AddCircle

/-- A short circle arc admits a genuine continuous PL
cutoff with value one on the closed inner arc and zero on
the entire complement of the outer open arc. Standard chart
PL regularity includes all support endpoints and quotient
seams. See M76 derivation 270. -/
theorem exists_shortArc_PL_cutoff (p : ℝ) [Fact (0 < p)] {r R : ℝ}
    (_hr : 0 < r) (hrR : r < R) (hRp : R < p / 2) :
    ∃ w : AddCircle p → ℝ,
      Continuous w ∧ (∀ z, w z ∈ Icc 0 1) ∧
      (∀ s : ℝ, |s| ≤ r → w (s : AddCircle p) = 1) ∧
      (∀ z, z ∉ ((↑) : ℝ → AddCircle p) '' Ioo (-R) R → w z = 0) ∧
      ∀ a : ℝ, LocallyPiecewiseAffineOn (w ∘ openPartialHomeomorphCoe p a)
        (openPartialHomeomorphCoe p a).source := by
  classical
  let S := (R + p / 2) / 2
  have hRS : R < S := by dsimp only [S]; linarith
  have hSp : S < p / 2 := by dsimp only [S]; linarith
  let Q := shortArcQuotient p S
  let K : Set ℝ := Icc (-R) R
  let O := (Q '' K)ᶜ
  have hQS : Q.source = Ioo (-S) S := shortArcQuotient_source p hSp
  have hKS : K ⊆ Q.source := by
    rw [hQS]
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have hO : IsOpen O :=
    (isCompact_Icc.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)).isClosed.isOpen_compl
  let w : AddCircle p → ℝ := fun z =>
    if z ∈ Q.target then PLScalarTent.value r R (Q.symm z) else 0
  have hwQ : EqOn w (PLScalarTent.value r R ∘ Q.symm) Q.target := by
    intro z hz
    simp only [w, if_pos hz, Function.comp_apply]
  have hwO : EqOn w (fun _ => 0) O := by
    intro z hz
    by_cases hzQ : z ∈ Q.target
    · rw [hwQ hzQ]
      apply PLScalarTent.value_eq_zero hrR
      by_contra hn
      have hs : |Q.symm z| < R := lt_of_not_ge hn
      exact hz ⟨Q.symm z, ⟨(abs_lt.mp hs).1.le, (abs_lt.mp hs).2.le⟩, Q.right_inv hzQ⟩
    · simp only [w, if_neg hzQ]
  have hcover : Q.target ∪ O = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hzQ : z ∈ Q.target
    · exact Or.inl hzQ
    · refine Or.inr ?_
      rintro ⟨s, hs, rfl⟩
      exact hzQ (Q.map_source (hKS hs))
  have hwcontQ : ContinuousOn w Q.target := by
    have h := (PLScalarTent.continuous_value r R).continuousOn.comp
      Q.continuousOn_invFun (fun _ _ => mem_univ _)
    exact h.congr hwQ
  have hwcontO : ContinuousOn w O := continuousOn_const.congr hwO
  have hwcont : Continuous w := by
    apply continuousOn_univ.mp
    rw [← hcover]
    exact hwcontQ.union_of_isOpen hwcontO Q.open_target hO
  refine ⟨w, hwcont, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ Q.target
    · rw [hwQ hz]
      exact PLScalarTent.value_mem_unit r R (Q.symm z)
    · simp only [w, if_neg hz, mem_Icc]
      norm_num
  · intro s hs
    have hsQ : s ∈ Q.source := by
      rw [hQS]
      constructor <;> linarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
    change w (Q s) = 1
    rw [hwQ (Q.map_source hsQ), Function.comp_apply, Q.left_inv hsQ]
    exact PLScalarTent.value_eq_one hrR hs
  · intro z hz
    by_cases hzQ : z ∈ Q.target
    · rw [hwQ hzQ]
      apply PLScalarTent.value_eq_zero hrR
      by_contra hn
      have hs : |Q.symm z| < R := lt_of_not_ge hn
      exact hz ⟨Q.symm z, abs_lt.mp hs, Q.right_inv hzQ⟩
    · simp only [w, if_neg hzQ]
  · intro a
    let A := openPartialHomeomorphCoe p a
    let D := A.trans Q.symm
    have hD := (mem_piecewiseAffineGroupoid_iff ℝ D).mp
      (shortArcQuotient_transition_mem_piecewiseAffineGroupoid p S a) |>.1
    have hinside := ((PLScalarTent.locallyPiecewiseAffineOn_value r R).comp hD).mono
      D.open_source (fun _ hx => ⟨hx, mem_univ _⟩)
    apply LocallyPiecewiseAffineOn.locality
    intro x hx
    by_cases hxQ : A x ∈ Q.target
    · refine ⟨D.source, ⟨hx, hxQ⟩, ?_⟩
      apply (hinside.mono (A.open_source.inter D.open_source) inter_subset_right).congr
      intro y hy
      exact (hwQ hy.2.2).symm
    · have hxO : A x ∈ O := by
        rintro ⟨s, hs, he⟩
        exact hxQ (he ▸ Q.map_source (hKS hs))
      let V := A.source ∩ A ⁻¹' O
      have hV : IsOpen V := A.continuousOn_toFun.isOpen_inter_preimage A.open_source hO
      refine ⟨V, ⟨hx, hxO⟩, ?_⟩
      apply (locallyPiecewiseAffineOn_affine
        (ContinuousAffineMap.const ℝ ℝ (0 : ℝ)) (A.open_source.inter hV)).congr
      intro y hy
      exact (hwO hy.2.2).symm

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.PLBandCutoff
section
/-!
# Actual cutoffs on unions of product bands

The maximum of two coordinate cutoffs retains their whole
unit core and vanishes outside the actual union of their
support bands. One common finite subdivision proves local
PL regularity. See M76 derivation270 and Hudson pp. 15--19.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- A maximum of local PL scalars is locally PL on its
exact common source, including their equality locus.
See Hudson pp. 15--19 and M76 derivation270. -/
theorem LocallyPiecewiseAffineOn.max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {U : Set E}
    (hf : LocallyPiecewiseAffineOn f U) (hg : LocallyPiecewiseAffineOn g U) :
    LocallyPiecewiseAffineOn (fun x => max (f x) (g x)) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  obtain ⟨L, hL, hxL, _, hgL⟩ := hg x hx
  obtain ⟨R, hR, hxR, hRKL⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed isCompact_singleton
      (isOpen_interior.inter isOpen_interior) (singleton_subset_iff.mpr ⟨hxK, hxL⟩)
  have hRf := (hfK.finitePiecewiseAffineOn hK).restrict R hR
    (fun _ hp => interior_subset (hRKL hp).1)
  have hRg := (hgL.finitePiecewiseAffineOn hL).restrict R hR
    (fun _ hp => interior_subset (hRKL hp).2)
  obtain ⟨T, hT, hTR, hfg⟩ := hRf.max hRg
  refine ⟨T, hT, ?_, ?_, hfg⟩
  · rw [hTR]
    exact hxR (mem_singleton x)
  · rw [hTR]
    exact fun _ hp => hKU (interior_subset (hRKL hp).1)

end Geometry

namespace PLBandCutoff

/-- The literal maximum of two coordinate widths.
See M76 derivation270. -/
noncomputable def unionWidth {X Y : Type*} (w : X → ℝ) (v : Y → ℝ) (z : X × Y) : ℝ :=
  max (w z.1) (v z.2)

/-- The actual product-band width is continuous, stays in
the unit interval, vanishes off the full open support union,
and equals one on the full prescribed core union. See
M76 derivation270, periodic PL cutoffs. -/
theorem unionWidth_properties {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (w : X → ℝ) (v : Y → ℝ) (hcw : Continuous w) (hcv : Continuous v)
    (hw : ∀ x, w x ∈ Icc 0 1) (hv : ∀ y, v y ∈ Icc 0 1)
    (U K : Set X) (V L : Set Y)
    (hwo : ∀ x, x ∉ U → w x = 0) (hvo : ∀ y, y ∉ V → v y = 0)
    (hwk : ∀ x ∈ K, w x = 1) (hvl : ∀ y ∈ L, v y = 1) :
    Continuous (unionWidth w v) ∧
      (∀ z, unionWidth w v z ∈ Icc 0 1) ∧
      (∀ z, z ∉ (U ×ˢ univ) ∪ (univ ×ˢ V) → unionWidth w v z = 0) ∧
      ∀ z ∈ (K ×ˢ univ) ∪ (univ ×ˢ L), unionWidth w v z = 1 := by
  refine ⟨(hcw.comp continuous_fst).max (hcv.comp continuous_snd), ?_, ?_, ?_⟩
  · intro z
    exact ⟨(hw z.1).1.trans (le_max_left _ _), max_le (hw z.1).2 (hv z.2).2⟩
  · intro z hz
    have hx : z.1 ∉ U := fun h => hz (Or.inl ⟨h, mem_univ _⟩)
    have hy : z.2 ∉ V := fun h => hz (Or.inr ⟨mem_univ _, h⟩)
    simp only [unionWidth, hwo z.1 hx, hvo z.2 hy, max_self]
  · intro z hz
    rcases hz with hx | hy
    · exact (show max (w z.1) (v z.2) = 1 from
        (congrArg (fun r => max r (v z.2)) (hwk z.1 hx.1)).trans (max_eq_left (hv z.2).2))
    · exact (show max (w z.1) (v z.2) = 1 from
        (congrArg (max (w z.1)) (hvl z.2 hy.2)).trans (max_eq_right (hw z.1).2))

/-- Local PL coordinate widths give local PL coordinates
for their actual union width on the full product source.
See Hudson pp. 15--19 and M76 derivation270. -/
theorem locallyPiecewiseAffineOn_unionWidth
    {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (w : X → ℝ) (v : Y → ℝ)
    (q : E → X) (d : F → Y) {U : Set E} {V : Set F}
    (hw : LocallyPiecewiseAffineOn (w ∘ q) U)
    (hv : LocallyPiecewiseAffineOn (v ∘ d) V) :
    LocallyPiecewiseAffineOn (unionWidth w v ∘ Prod.map q d) (U ×ˢ V) := by
  let a := (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap
  have hUV := hw.isOpen.prod hv.isOpen
  have ha := (hw.comp (locallyPiecewiseAffineOn_affine a isOpen_univ)).mono hUV
    (fun z hz => ⟨mem_univ _, hz.1⟩)
  have hb := (hv.comp (locallyPiecewiseAffineOn_affine b isOpen_univ)).mono hUV
    (fun z hz => ⟨mem_univ _, hz.2⟩)
  exact ha.max hb

end PLBandCutoff
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.LocalPLScalarArithmetic
section
/-!
# Local PL scalar operations for the original defining cut

Affine postcomposition, finite common refinements and finite sums
preserve the actual open coordinate domains. See Hudson 1969,
pp. 12--17, and M76 Dehn derivation 006.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {f g : E → ℝ} {U : Set E}

/-- Negation retains the full local PL source.
See Hudson pp. 15--17 and Dehn derivation 006. -/
theorem LocallyPiecewiseAffineOn.neg (hf : LocallyPiecewiseAffineOn f U) :
    LocallyPiecewiseAffineOn (fun x => -f x) U := by
  let a := (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have h := (locallyPiecewiseAffineOn_affine a isOpen_univ).comp hf
  rw [preimage_univ, inter_univ] at h
  exact h.congr (fun _ _ => rfl)

/-- Addition uses the actual common source and finite refinements.
See Hudson pp. 12--17 and Dehn derivation 006. -/
theorem LocallyPiecewiseAffineOn.add (hf : LocallyPiecewiseAffineOn f U)
    (hg : LocallyPiecewiseAffineOn g U) :
    LocallyPiecewiseAffineOn (fun x => f x + g x) U := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ +
    ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have h := (locallyPiecewiseAffineOn_affine a isOpen_univ).comp (hf.prod_mk hg)
  rw [preimage_univ, inter_univ] at h
  exact h.congr (fun _ _ => rfl)

/-- Minimum retains the equality locus and the complete open source.
See Hudson pp. 12--17 and Dehn derivation 006. -/
theorem LocallyPiecewiseAffineOn.min (hf : LocallyPiecewiseAffineOn f U)
    (hg : LocallyPiecewiseAffineOn g U) :
    LocallyPiecewiseAffineOn (fun x => min (f x) (g x)) U := by
  apply (hf.neg.max hg.neg).neg.congr
  intro x _
  change -Max.max (-f x) (-g x) = Min.min (f x) (g x)
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_left (neg_le_neg h), neg_neg, min_eq_left h]
  · rw [max_eq_right (neg_le_neg h), neg_neg, min_eq_right h]

/-- The actual finite sum of original local PL scalars is local PL
on the same open coordinate domain, including the empty sum.
See Hudson pp. 12--17 and Dehn derivation 006. -/
theorem locallyPiecewiseAffineOn_finset_sum {ι : Type*} (s : Finset ι)
    (hU : IsOpen U) (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, LocallyPiecewiseAffineOn (f i) U) :
    LocallyPiecewiseAffineOn (fun x => ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (locallyPiecewiseAffineOn_affine
      (ContinuousAffineMap.const ℝ E (0 : ℝ)) hU).congr (fun _ _ => rfl)
  | @insert i s hi ih =>
    have hiPL := hf i (Finset.mem_insert_self i s)
    have hsPL := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hiPL.add hsPL

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.SupportedFinitePLExtension
section
/-!
# Supported extension of finite PL data

Fine subdivisions aligned with the prescribed simplices allow
affine vertex interpolation to retain the original values and
vanish outside a specified open neighborhood. See Hudson 1969,
pp. 12--19, Alexander 1924, p. 7 and M76 derivation 144.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The supported extension retains its actual finite subdivision
and interpolated vertex values. The whole prescribed domain need
not lie in the support neighborhood. See Hudson pp. 15--17 and
M76 derivations 144 and 258. -/
theorem FinitePiecewiseAffineOn.exists_supported_extension_of_eq_zero_off_with_vertices
    {f : E → F} {S T U : Set E} (hf : FinitePiecewiseAffineOn f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hT : IsCompact T) (hfzero : ∀ x ∈ S, x ∉ T → f x = 0)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ (g : E → F) (R : SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.space = K.space ∧ R.AffineOnFaces g ∧
      EqOn g (S.indicator f) R.vertices ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) := by
  classical
  obtain ⟨J, hJ, hJS, hfJ⟩ := hf
  obtain ⟨δ, hδ, hδU⟩ := hT.exists_cthickening_subset_open hU hTU
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, hLN, hLd⟩ := K.exists_finite_subdivision_mesh hK hN hδ
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.exists_affine_halfspaces_convexHull (J.indep t.property)
  let Htotal := Finset.univ.biUnion H
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.exists_subdivision_respectsAffineHyperplanes hL hLN Htotal
  have hRK : R.space = K.space := hRL.space_eq.trans hLK.space_eq
  have hRd (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ δ := by
    obtain ⟨t, ht, hst⟩ := hRL.face_subset s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hLd t ht)
  obtain ⟨g, hg, hgv⟩ := R.exists_affineOnFaces_eqOn_vertices (S.indicator f)
  let G : E → F := K.space.indicator g
  have hG (x : E) (hx : x ∈ R.space) : G x = g x :=
    indicator_of_mem (hRK ▸ hx) g
  have hverts (s : Finset E) (hs : s ∈ R.faces) : (s : Set E) ⊆ R.vertices := by
    rw [SimplicialComplex.vertices_eq]
    exact subset_biUnion_of_mem hs
  refine ⟨G, R, hR, hRK, hg.congr (fun x hx => (hG x hx).symm), ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact (hG v (R.vertices_subset_space hv)).trans (hgv hv)
  · intro x hx
    have hxR : x ∈ R.space := hRK.symm ▸ hSK hx
    rw [hG x hxR]
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp (hJS.symm ▸ hx)
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.RespectsAffineHyperplane A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.exists_face_in_halfspaces (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    have hsS : (s : Set E) ⊆ S :=
      hst.trans (fun _ hy => hJS ▸ J.convexHull_subset_space ht hy)
    obtain ⟨a, ha⟩ := hg s hs
    obtain ⟨b, hb⟩ := hfJ t ht
    have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ hv)).symm.trans
        ((hgv (hverts s hs hv)).trans
          ((indicator_of_mem (hsS hv) f).trans (hb (hst hv))))
    have hxold : x ∈ convexHull ℝ (t : Set E) :=
      convexHull_min hst (convex_convexHull ℝ _) hxs
    exact (ha hxs).trans
      ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans
        (hb hxold).symm)
  · intro x hxU
    by_cases hxK : x ∈ K.space
    · have hxR : x ∈ R.space := hRK.symm ▸ hxK
      rw [hG x hxR]
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hxR
      have hzero : g '' (s : Set E) ⊆ {0} := by
        rintro _ ⟨v, hv, rfl⟩
        have hvT : v ∉ T := by
          intro hvT
          have hdist : dist x v ≤ δ :=
            (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
              hxs (subset_convexHull ℝ _ hv)).trans (hRd s hs)
          exact hxU (hδU (mem_cthickening_of_dist_le x v δ T hvT hdist))
        change g v = 0
        rw [hgv (hverts s hs hv)]
        by_cases hvS : v ∈ S
        · rw [indicator_of_mem hvS, hfzero v hvS hvT]
        · exact indicator_of_notMem hvS f
      simpa only [convexHull_singleton, mem_singleton_iff] using
        hg.mapsTo_convexHull hs hzero hxs
    · exact indicator_of_notMem hxK g
  · intro x hx
    exact indicator_of_notMem hx g

/-- Finite PL data zero outside a compact support core extend
over a finite carrier with support in any neighborhood of that
core. The whole prescribed domain need not lie in the support
neighborhood. See the relative construction in derivation 144. -/
theorem FinitePiecewiseAffineOn.exists_supported_extension_of_eq_zero_off
    {f : E → F} {S T U : Set E} (hf : FinitePiecewiseAffineOn f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hT : IsCompact T) (hfzero : ∀ x ∈ S, x ∉ T → f x = 0)
    (hU : IsOpen U) (hTU : T ⊆ U) :
    ∃ g : E → F, FinitePiecewiseAffineOn g K.space ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) := by
  obtain ⟨g, R, hR, hRK, hg, _, heq, hzeroU, hzeroK⟩ :=
    hf.exists_supported_extension_of_eq_zero_off_with_vertices K hK hSK hT hfzero hU hTU
  exact ⟨g, ⟨R, hR, hRK, hg⟩, heq, hzeroU, hzeroK⟩

/-- Finite PL data on a subpolyhedron extend over a finite
carrier, retaining their exact values and vanishing outside any
specified open neighborhood. No interior containment or full
dimension is required for this extension. See derivation 144. -/
theorem FinitePiecewiseAffineOn.exists_supported_extension
    {f : E → F} {S U : Set E} (hf : FinitePiecewiseAffineOn f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hSK : S ⊆ K.space)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ g : E → F, FinitePiecewiseAffineOn g K.space ∧ EqOn g f S ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) :=
  hf.exists_supported_extension_of_eq_zero_off K hK hSK hf.isCompact
    (fun _ hx hn => False.elim (hn hx)) hU hSU

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.SupportedPLGraphCoordinates
section
/-!
# Supported PL graph coordinates

Interpolate the affine graph at prescribed vertices and zero at
the other vertices. The first coordinate lies between zero and
one; value one forces recovery of the original point in the
second coordinate. See Hudson 1969, pp. 15--17, Hamilton 1976,
p. 69 and the compact PL embedding argument in M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine interpolation of graph-or-zero vertex values has
first coordinate in the unit interval and recovers its source
point whenever that coordinate is one. The source point need
not lie in the prescribed graph core. See Hudson pp. 15--17
and M76 derivation 258. -/
theorem AffineOnFaces.graph_vertex_bounds
    {K : SimplicialComplex ℝ E} {g : E → ℝ × E} (hg : K.AffineOnFaces g)
    (hvertices : ∀ v ∈ K.vertices, g v = 0 ∨ g v = (1, v))
    {x : E} (hx : x ∈ K.space) :
    0 ≤ (g x).1 ∧ (g x).1 ≤ 1 ∧ ((g x).1 = 1 → (g x).2 = x) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hg s hs
  obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
  have hv (v : E) (hvs : v ∈ s) : g v = 0 ∨ g v = (1, v) := by
    apply hvertices v
    rw [vertices_eq]
    exact mem_biUnion hs hvs
  have hformula : g x = ∑ v ∈ s, w v • g v := by
    calc
      g x = a x := ha hxs
      _ = ∑ v ∈ s, w v • a v := by
        change a.toAffineMap x = ∑ v ∈ s, w v • a.toAffineMap v
        have hmap := s.map_affineCombination id w hw1 a.toAffineMap
        simpa only [Finset.affineCombination_eq_linear_combination _ _ _ hw1,
          Function.comp_apply, id_eq, hwx] using hmap
      _ = ∑ v ∈ s, w v • g v := by
        apply Finset.sum_congr rfl
        intro v hvs
        rw [ha (subset_convexHull ℝ _ hvs)]
  have hfst : (g x).1 = ∑ v ∈ s, w v * (g v).1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using
      congrArg Prod.fst hformula
  have hunit (v : E) (hvs : v ∈ s) : 0 ≤ (g v).1 ∧ (g v).1 ≤ 1 := by
    rcases hv v hvs with hzero | hgraph
    · simp [hzero]
    · simp [hgraph]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfst]
    exact Finset.sum_nonneg (fun v hvs => mul_nonneg (hw v hvs) (hunit v hvs).1)
  · rw [hfst, ← hw1]
    apply Finset.sum_le_sum
    intro v hvs
    exact (mul_le_mul_of_nonneg_left (hunit v hvs).2 (hw v hvs)).trans_eq (mul_one _)
  · intro hone
    have hsum : ∑ v ∈ s, w v * (1 - (g v).1) = 0 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hw1, ← hfst, hone, sub_self]
    have hweight (v : E) (hvs : v ∈ s) (hzero : g v = 0) : w v = 0 := by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v hvs => mul_nonneg (hw v hvs) (sub_nonneg.mpr (hunit v hvs).2))).mp
          hsum v hvs
      simpa [hzero] using hterm
    have hsnd : (g x).2 = ∑ v ∈ s, w v • (g v).2 := by
      simpa only [Prod.snd_sum, Prod.smul_snd] using congrArg Prod.snd hformula
    rw [hsnd, ← hwx]
    apply Finset.sum_congr rfl
    intro v hvs
    rcases hv v hvs with hzero | hgraph
    · simp [hweight v hvs hzero]
    · simp [hgraph]

variable [FiniteDimensional ℝ E]

/-- A finite polyhedral graph core has a supported PL extension
whose first coordinate remains in the unit interval and whose
unit-level points retain their exact source coordinate. The
same extension is zero off both prescribed carriers. See
Hudson pp. 15--17 and M76 derivation 258. -/
theorem exists_supported_graph_extension (J K : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hK : K.faces.Finite) (hJK : J.space ⊆ K.space)
    {U : Set E} (hU : IsOpen U) (hJU : J.space ⊆ U) :
    ∃ g : E → ℝ × E, FinitePiecewiseAffineOn g K.space ∧
      EqOn g (fun x => (1, x)) J.space ∧
      (∀ x, x ∉ U → g x = 0) ∧ (∀ x, x ∉ K.space → g x = 0) ∧
      (∀ x, 0 ≤ (g x).1 ∧ (g x).1 ≤ 1) ∧
      (∀ x, (g x).1 = 1 → (g x).2 = x) := by
  classical
  let a : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have ha : FinitePiecewiseAffineOn (fun x : E => ((1 : ℝ), x)) J.space :=
    ⟨J, hJ, rfl, J.affineOnFaces_affine a⟩
  obtain ⟨g, R, hR, hRK, hg, hgv, heq, hzeroU, hzeroK⟩ :=
    ha.exists_supported_extension_of_eq_zero_off_with_vertices K hK hJK ha.isCompact
      (fun _ hx hn => False.elim (hn hx)) hU hJU
  have hvertices (v : E) (hv : v ∈ R.vertices) : g v = 0 ∨ g v = (1, v) := by
    rw [hgv hv]
    by_cases hvJ : v ∈ J.space
    · exact Or.inr (indicator_of_mem hvJ _)
    · exact Or.inl (indicator_of_notMem hvJ _)
  refine ⟨g, ⟨R, hR, hRK, hg⟩, heq, hzeroU, hzeroK, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K.space
    · have hbounds := hg.graph_vertex_bounds hvertices (hRK.symm ▸ hx)
      exact ⟨hbounds.1, hbounds.2.1⟩
    · simp [hzeroK x hx]
  · intro x hxone
    by_cases hx : x ∈ K.space
    · exact (hg.graph_vertex_bounds hvertices (hRK.symm ▸ hx)).2.2 hxone
    · simp [hzeroK x hx] at hxone

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexBoundaryRadial
section
/-!
# Radial geometry of convex-body boundaries

Boundary simplices have independent position vectors when zero
is interior to the convex body. The gauge gives radial uniqueness
and the exact segment representation of body points. See Hudson
1969, pp. 5, 15--19, Cairns pp. 799, 802 and M76 derivation 120.
-/

set_option autoImplicit false

open Set NormedSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine independence on a nonzero linear level set implies
linear independence. See the coning calculation in M76
derivation 120. -/
theorem AffineIndependent.linearIndependent_of_linear_level {ι : Type*} {v : ι → E}
    (hv : AffineIndependent ℝ v) (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ i, L (v i) = c) : LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s w hw
  have hsum : ∑ i ∈ s, w i = 0 := by
    have h := congrArg L hw
    simp only [map_sum, map_smul, hL, smul_eq_mul, map_zero, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hc
  exact hv s w hsum (by rw [Finset.weightedVSub_eq_linear_combination _ hsum]; exact hw)

/-- A convex subset of a convex body's frontier lies on a
positive supporting linear level when zero is interior.
See the separation argument in M76 derivation 120. -/
theorem Convex.exists_positive_linear_level_of_subset_frontier {s t : Set E}
    (hs : Convex ℝ s) (hzero : (0 : E) ∈ interior s) (ht : Convex ℝ t)
    (hts : t ⊆ frontier s) :
    ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), 0 < c ∧ ∀ x ∈ t, L x = c := by
  have hdisj : Disjoint (interior s) t := disjoint_left.mpr fun x hx hxt =>
    (hts hxt).2 hx
  obtain ⟨L, c, hLi, hLt⟩ := geometric_hahn_banach_open hs.interior isOpen_interior ht hdisj
  have hcl : ∀ x ∈ closure (interior s), L x ≤ c :=
    fun x hx => le_on_closure (fun y hy => (hLi y hy).le)
      L.continuous.continuousOn continuousOn_const hx
  have heq : closure (interior s) = closure s :=
    hs.closure_interior_eq_closure_of_nonempty_interior ⟨0, hzero⟩
  refine ⟨L.toLinearMap, c, by simpa using hLi 0 hzero, ?_⟩
  intro x hx
  exact le_antisymm (hcl x (heq.symm ▸ (hts hx).1)) (hLt x hx)

/-- An independent simplex contained in a convex body's frontier
has independent position vectors about an interior origin.
See Hudson pp. 5, 15--19 and M76 derivation 120. -/
theorem AffineIndependent.linearIndependent_of_hull_subset_frontier {s t : Set E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) (hs : Convex ℝ s)
    (hzero : (0 : E) ∈ interior s) (hts : convexHull ℝ t ⊆ frontier s) :
    LinearIndependent ℝ ((↑) : t → E) := by
  obtain ⟨L, c, hc, hL⟩ := hs.exists_positive_linear_level_of_subset_frontier
    hzero (convex_convexHull ℝ t) hts
  exact ht.linearIndependent_of_linear_level L hc.ne'
    (fun x => hL x (subset_convexHull ℝ t x.property))

/-- Normalization is injective on the frontier of a convex
neighborhood of zero. See Cairns p. 802 and M76 derivation 120. -/
theorem Convex.injOn_normalize_frontier {s : Set E} (hs : Convex ℝ s)
    (hzero : (0 : E) ∈ interior s) : InjOn (normalize : E → E) (frontier s) := by
  intro x hx y hy hxy
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hgx := (gauge_eq_one_iff_mem_frontier hs hnhds).mpr hx
  have hgy := (gauge_eq_one_iff_mem_frontier hs hnhds).mpr hy
  have hnorm : ‖x‖ = ‖y‖ := by
    have h := congrArg (gauge s) hxy
    simp only [NormedSpace.normalize, gauge_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      smul_eq_mul, hgx, hgy, mul_one] at h
    exact inv_injective h
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y

/-- Each nonzero point of a compact convex body lies on a
positive segment from zero to its frontier, with parameter at
most one. See Hudson p. 5 and M76 derivation 120. -/
theorem IsCompact.exists_frontier_pos_smul {s : Set E} (hs : IsCompact s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E}
    (hx : x ∈ s) (hx0 : x ≠ 0) :
    ∃ y ∈ frontier s, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hpos : 0 < gauge s x := (gauge_pos (absorbent_nhds_zero hnhds)
    (isVonNBounded_of_isBounded ℝ hs.isBounded)).mpr hx0
  have hle : gauge s x ≤ 1 := (gauge_le_one_iff_mem_closure hcv hnhds).mpr (subset_closure hx)
  refine ⟨(gauge s x)⁻¹ • x, ?_, gauge s x, ⟨hpos, hle⟩, ?_⟩
  · apply (gauge_eq_one_iff_mem_frontier hcv hnhds).mp
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul,
      inv_mul_cancel₀ hpos.ne']
  · rw [smul_inv_smul₀ hpos.ne']
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexBoundaryCone
section
/-!
# Cones of convex-boundary triangulations fill the body

Every triangulation of the whole frontier of a compact convex
neighborhood of zero cones to a triangulation of the whole body.
See Hudson 1969, pp. 5, 15--19, Cairns pp. 799, 802 and
M76 derivation 120.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {s : Set E}

/-- Faces of a boundary triangulation have independent position
vectors about an interior origin. See M76 derivation 120. -/
theorem linearIndependent_faces_of_space_subset_frontier
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) (hK : K.space ⊆ frontier s) :
    ∀ r ∈ K.faces, LinearIndependent ℝ ((↑) : r → E) := by
  intro r hr
  exact (K.indep hr).linearIndependent_of_hull_subset_frontier hcv hzero
    ((K.convexHull_subset_space hr).trans hK)

/-- Coning any exact boundary triangulation of a compact convex
body about an interior origin gives exactly the entire body.
See Hudson p. 5 and M76 derivation 120. -/
theorem coneAtZero_space_of_frontier [DecidableEq E]
    (hlin : ∀ r ∈ K.faces, LinearIndependent ℝ ((↑) : r → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (hs : IsCompact s) (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s)
    (hspace : K.space = frontier s) : (K.coneAtZero hlin hinj).space = s := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp hx
    apply convexHull_min (t := s) ?_ hcv hxr
    intro y hy
    by_cases hy0 : y = 0
    · exact hy0.symm ▸ interior_subset hzero
    have hy' : y ∈ r.erase 0 := Finset.mem_erase.mpr ⟨hy0, hy⟩
    have hrK : r.erase 0 ∈ K.faces := hr.2.resolve_left fun he => by simp [he] at hy'
    exact hs.isClosed.frontier_subset
      (hspace ▸ K.subset_space hrK hy')
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact vertices_subset_space (zero_mem_coneAtZero_vertices hlin hinj)
    obtain ⟨y, hy, a, ha, hxy⟩ := hs.exists_frontier_pos_smul hcv hzero hx hx0
    obtain ⟨r, hr, hyr⟩ := mem_space_iff.mp (hspace.symm ▸ hy)
    apply convexHull_subset_space (insert_zero_mem_coneAtZero_faces hlin hinj hr)
    rw [Finset.coe_insert, hxy]
    exact smul_mem_convexHull_insert_zero hyr ⟨ha.1.le, ha.2⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConicalAffineExtension
section
/-!
# Coning a face-affine embedding with its prescribed base values

An embedded image of a radial base complex gives matching cone
vertices. Affine uniqueness on the base proves exact extension of
the original map, while cone formulas give finite PL regularity.
See Hudson 1969, pp. 15--19, Cairns pp. 799, 802 and M76 derivation 120.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- A face-affine embedding between radial complexes extends
over their geometric cones, retaining its actual affine formulas,
zero center and complete base values. The hypotheses on the
actual image ensure both cones are embedded. See Cairns
pp. 799, 802 and M76 derivations 120 and 248. -/
theorem AffineOnFaces.exists_cone_extension_affine (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite)
    (hlinK : ∀ r ∈ K.faces, LinearIndependent ℝ ((↑) : r → E))
    (hradK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ r ∈ (hf.embeddedImage hinj).faces, LinearIndependent ℝ ((↑) : r → F))
    (hradL : InjOn (NormedSpace.normalize : F → F) (hf.embeddedImage hinj).space) :
    ∃ g : E → F, ∃ e : (K.coneAtZero hlinK hradK).space ≃ₜ
        ((hf.embeddedImage hinj).coneAtZero hlinL hradL).space,
      (K.coneAtZero hlinK hradK).AffineOnFaces g ∧ g 0 = 0 ∧
        EqOn g f K.space ∧ ∀ x, (e x : F) = g x := by
  classical
  let L := hf.embeddedImage hinj
  have hzeroK : (0 : E) ∉ K.space := by
    intro h
    obtain ⟨r, hr, h0⟩ := mem_space_iff.mp h
    exact (hlinK r hr).zero_notMem_convexHull h0
  have hzeroL : (0 : F) ∉ L.space := by
    intro h
    obtain ⟨r, hr, h0⟩ := mem_space_iff.mp h
    exact (hlinL r hr).zero_notMem_convexHull h0
  let g := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  let v : E → F := fun x => if x = 0 then 0 else f x
  let w : F → E := fun y => if y = 0 then 0 else g y
  have hv (x : E) (hx : x ∈ K.space) : v x = f x := by
    dsimp only [v]
    rw [if_neg (fun h : x = 0 => hzeroK (h ▸ hx))]
  have hw (y : F) (hy : y ∈ L.space) : w y = g y := by
    dsimp only [w]
    rw [if_neg (fun h : y = 0 => hzeroL (h ▸ hy))]
  have hfv (x : E) (hx : x ∈ K.space) : f x ∈ L.space := by
    rw [hf.embeddedImage_space]
    exact mem_image_of_mem f hx
  have hvfaces : ∀ r ∈ K.faces, ∃ t ∈ L.faces, v '' (r : Set E) ⊆ (t : Set F) := by
    intro r hr
    refine ⟨r.image f, ?_, ?_⟩
    · rw [hf.embeddedImage_faces]
      exact mem_image_of_mem _ hr
    · rintro _ ⟨x, hx, rfl⟩
      rw [hv x (K.subset_space hr hx)]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hwfaces : ∀ t ∈ L.faces, ∃ r ∈ K.faces, w '' (t : Set F) ⊆ (r : Set E) := by
    intro t ht
    rw [hf.embeddedImage_faces] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    refine ⟨r, hr, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hw _ (hfv x (K.subset_space hr hx)), hleft (K.subset_space hr hx)]
    exact hx
  have hvw : LeftInvOn w v K.vertices := by
    intro x hx
    have hxK := vertices_subset_space hx
    rw [hv x hxK, hw _ (hfv x hxK), hleft hxK]
  have hwv : RightInvOn w v L.vertices := by
    intro y hy
    have hyL := vertices_subset_space hy
    have hyimage : y ∈ f '' K.space := (hf.embeddedImage_space hinj) ▸ hyL
    obtain ⟨x, hx, rfl⟩ := hyimage
    rw [hw _ hyL, hleft hx, hv x hx]
  obtain ⟨F, G, e, hF, _, hFv, _, he, _⟩ := K.exists_cone_homeomorph_of_vertex_maps L
    hK hlinK hradK hlinL hradL v w (by simp [v]) (by simp [w]) hvfaces hwfaces hvw hwv
  have hFbase : K.AffineOnFaces F := fun r hr => hF r (le_coneAtZero hlinK hradK hr)
  have heq : EqOn F f K.space := hFbase.eqOn_of_eqOn_vertices hf fun x hx =>
    (hFv (le_coneAtZero hlinK hradK hx)).trans (hv x (vertices_subset_space hx))
  refine ⟨F, e, hF, ?_, heq, he⟩
  exact (hFv (zero_mem_coneAtZero_vertices hlinK hradK)).trans (by simp [v])

/-- A face-affine embedding between radial complexes extends
exactly over their geometric cones by a finite PL homeomorphism.
This preserves the original extension interface. See Cairns
pp. 799, 802 and M76 derivation 120. -/
theorem AffineOnFaces.exists_cone_extension (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite)
    (hlinK : ∀ r ∈ K.faces, LinearIndependent ℝ ((↑) : r → E))
    (hradK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ r ∈ (hf.embeddedImage hinj).faces, LinearIndependent ℝ ((↑) : r → F))
    (hradL : InjOn (NormedSpace.normalize : F → F) (hf.embeddedImage hinj).space) :
    ∃ e : (K.coneAtZero hlinK hradK).space ≃ₜ
        ((hf.embeddedImage hinj).coneAtZero hlinL hradL).space,
      e.IsFinitePL ∧ ∀ x : K.space,
        (e ⟨x, space_subset_of_le (le_coneAtZero hlinK hradK) x.property⟩ : F) = f x := by
  obtain ⟨g, e, hg, _, hbase, he⟩ :=
    hf.exists_cone_extension_affine hinj hK hlinK hradK hlinL hradL
  refine ⟨e, ⟨g, hg.finitePiecewiseAffineOn (finite_coneAtZero_faces hK hlinK hradK), he⟩, ?_⟩
  intro x
  exact (he ⟨x, space_subset_of_le (le_coneAtZero hlinK hradK) x.property⟩).trans
    (hbase x.property)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexFinitePLExtension
section
/-!
# Extending prescribed finite PL maps of convex frontiers

Cone the source triangulation and its actual image about the
interior origins. The resulting finite PL homeomorphism retains
the entire prescribed boundary map. See Hudson 1969, pp. 15--19,
Hamilton pp. 66--68 and M76 derivation 120.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

/-- A prescribed finite PL homeomorphism of convex frontiers
extends to a finite PL homeomorphism of the compact bodies when
both origins are interior. See M76 derivation 120. -/
theorem IsFinitePL.exists_convex_extension_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} {t : Set F} {e : frontier s ≃ₜ frontier t} (he : e.IsFinitePL)
    (hs : IsCompact s) (ht : IsCompact t) (hscv : Convex ℝ s) (htcv : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : F) ∈ interior t) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧ ∀ x : frontier s,
      H ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨e x, ht.isClosed.frontier_subset (e x).property⟩ := by
  classical
  obtain ⟨f, ⟨K, hK, hspaceK, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hspaceK ▸ hx⟩ = e ⟨y, hspaceK ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hf.embeddedImage hinj
  have hspaceL : L.space = frontier t := by
    rw [hf.embeddedImage_space, hspaceK]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have hlinK := K.linearIndependent_faces_of_space_subset_frontier hscv hs0 hspaceK.subset
  have hradK : InjOn (NormedSpace.normalize : E → E) K.space := by
    rw [hspaceK]
    exact hscv.injOn_normalize_frontier hs0
  have hlinL := L.linearIndependent_faces_of_space_subset_frontier htcv ht0 hspaceL.subset
  have hradL : InjOn (NormedSpace.normalize : F → F) L.space := by
    rw [hspaceL]
    exact htcv.injOn_normalize_frontier ht0
  have hconeK := K.coneAtZero_space_of_frontier hlinK hradK hs hscv hs0 hspaceK
  have hconeL := L.coneAtZero_space_of_frontier hlinL hradL ht htcv ht0 hspaceL
  obtain ⟨H, ⟨p, hp, hHp⟩, hbase⟩ := hf.exists_cone_extension hinj hK hlinK hradK hlinL hradL
  let G := (Homeomorph.setCongr hconeK.symm).trans (H.trans (Homeomorph.setCongr hconeL))
  have hG (x : s) : (G x : F) =
      (H ⟨x, hconeK.symm ▸ x.property⟩ : F) := rfl
  refine ⟨G, ⟨p, ?_, fun x => (hG x).trans (hHp _)⟩, ?_⟩
  · rwa [hconeK] at hp
  · intro x
    apply Subtype.ext
    rw [hG]
    exact (hbase ⟨x, hspaceK.symm ▸ x.property⟩).trans (hef x).symm

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLSubsets
section
/-!
# Restricting finite PL homeomorphisms to polyhedral subsets

Exact carrier reidentification and restriction to a finite
polyhedron preserve PL regularity. See Hudson 1969, pp. 12--19
and M76 derivations 119--120.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s s' b : Set E} {t t' c : Set F} {e : s ≃ₜ t}

/-- Reidentifying the source and target by exact set equalities
retains finite PL regularity. See M76 derivation 119. -/
theorem IsFinitePL.setCongr (he : e.IsFinitePL) (hs : s = s') (ht : t = t') :
    ((Homeomorph.setCongr hs.symm).trans (e.trans (Homeomorph.setCongr ht))).IsFinitePL := by
  obtain ⟨f, hf, he⟩ := he
  exact ⟨f, hs ▸ hf, fun x => he ⟨x, hs.symm ▸ x.property⟩⟩

/-- Restriction to an explicitly triangulated subset is finite
PL, with the ambient subspace topologies retained.
See Hudson pp. 12--19 and M76 derivation 119. -/
theorem IsFinitePL.restrictSubsets [FiniteDimensional ℝ E]
    (he : e.IsFinitePL) (hb : b ⊆ s) (hc : c ⊆ t)
    (hmem : ∀ x : s, (x : E) ∈ b ↔ (e x : F) ∈ c)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hspace : J.space = b) :
    (e.restrictSubsets hb hc hmem).IsFinitePL := by
  obtain ⟨f, hf, he⟩ := he
  refine ⟨f, ?_, fun x => he ⟨x, hb x.property⟩⟩
  rw [← hspace]
  exact hf.restrict J hJ (hspace.subset.trans hb)

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexFinitePLBoundary
section
/-!
# Finite PL extension across arbitrary compact convex bodies

Affine translations move chosen interior points to the origins.
Coning extends the entire prescribed boundary map, and translating
back retains PL regularity. See Hudson 1969, pp. 15--19,
Hamilton pp. 66--68 and M76 derivation 120.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

/-- Every finite PL homeomorphism between the frontiers of
compact convex bodies with nonempty interior extends over the
bodies as a finite PL homeomorphism. No strict convexity or
chosen boundary triangulation is assumed. See derivation 120. -/
theorem IsFinitePL.exists_convex_extension {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s : Set E} {t : Set F} {e : frontier s ≃ₜ frontier t} (he : e.IsFinitePL)
    (hs : IsCompact s) (ht : IsCompact t) (hscv : Convex ℝ s) (htcv : Convex ℝ t)
    (hsne : (interior s).Nonempty) (htne : (interior t).Nonempty) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ x : frontier s, H ⟨x, hs.isClosed.frontier_subset x.property⟩ =
        ⟨e x, ht.isClosed.frontier_subset (e x).property⟩) ∧
      (∀ x : s, (x : E) ∈ frontier s ↔ (H x : F) ∈ frontier t) := by
  obtain ⟨p, hp⟩ := hsne
  obtain ⟨q, hq⟩ := htne
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  let b : F ≃ᴬ[ℝ] F := ContinuousAffineEquiv.constVAdd ℝ F (-q)
  have ha0 : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have hb0 : b q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hsa : IsCompact (a '' s) := hs.image a.continuous
  have htb : IsCompact (b '' t) := ht.image b.continuous
  have hcva : Convex ℝ (a '' s) := hscv.affine_image a.toAffineEquiv.toAffineMap
  have hcvb : Convex ℝ (b '' t) := htcv.affine_image b.toAffineEquiv.toAffineMap
  have hza : (0 : E) ∈ interior (a '' s) := by
    change (0 : E) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hp, ha0⟩
  have hzb : (0 : F) ∈ interior (b '' t) := by
    change (0 : F) ∈ interior (b.toHomeomorph '' t)
    rw [← b.toHomeomorph.image_interior]
    exact ⟨q, hq, hb0⟩
  have hfa : a '' frontier s = frontier (a '' s) := a.toHomeomorph.image_frontier s
  have hfb : b '' frontier t = frontier (b '' t) := b.toHomeomorph.image_frontier t
  let d := (a.toHomeomorph.image (frontier s)).symm.trans
    (e.trans (b.toHomeomorph.image (frontier t)))
  let d' := (Homeomorph.setCongr hfa.symm).trans (d.trans (Homeomorph.setCongr hfb))
  have hd : d'.IsFinitePL := (he.affine_conjugate a b).setCongr hfa hfb
  obtain ⟨H, hH, hHe⟩ := hd.exists_convex_extension_zero hsa htb hcva hcvb hza hzb
  let G := (a.toHomeomorph.image s).trans (H.trans (b.toHomeomorph.image t).symm)
  have hG (x : s) : (G x : F) = b.symm (H ⟨a x, mem_image_of_mem a x.property⟩) := rfl
  obtain ⟨f, hf, hHf⟩ := hH
  have hdomain : a.symm '' (a '' s) = s := by simp
  have hPL : G.IsFinitePL := by
    refine ⟨b.symm ∘ (f ∘ a), ?_, ?_⟩
    · have h := (hf.precomp_affineEquiv a).postcomp b.symm.toContinuousAffineMap
      rwa [hdomain] at h
    · intro x
      rw [hG, hHf]
      rfl
  have hboundary (x : frontier s) : G ⟨x, hs.isClosed.frontier_subset x.property⟩ =
      ⟨e x, ht.isClosed.frontier_subset (e x).property⟩ := by
    have hx : a x ∈ frontier (a '' s) := hfa ▸ mem_image_of_mem a x.property
    have h := congrArg (fun y : b '' t => (y : F)) (hHe ⟨a x, hx⟩)
    have hdval : (d' ⟨a x, hx⟩ : F) = b (e x) := by
      change b (e ⟨a.symm (a x), _⟩) = b (e x)
      apply congrArg b
      apply congrArg (fun z : frontier s => (e z : F))
      exact Subtype.ext (a.symm_apply_apply x)
    apply Subtype.ext
    rw [hG, h, hdval, b.symm_apply_apply]
  exact ⟨G, hPL, hboundary, G.mem_subset_iff_of_extension e
    hs.isClosed.frontier_subset ht.isClosed.frontier_subset hboundary⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialGenerators
section
/-!
# Simplicial complexes generated by compatible simplices

A family of independent simplices satisfying the geometric intersection
law generates a complex by adjoining all nonempty subfaces. Its carrier
is the union of the generating simplices. This is used for the straight
planar links in Cairns 1940, Section 6, p. 802; see M76 derivation 22.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {F : Set (Finset E)}

private theorem subface_inter_subset
    (hind : ∀ S ∈ F, AffineIndependent 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T))
    {s t S T : Finset E} (hS : S ∈ F) (hs : s ⊆ S) (hT : T ∈ F) (ht : t ⊆ T) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hxST := hinter S hS T hT ⟨convexHull_mono hs hxs, convexHull_mono ht hxt⟩
  have hxsST : x ∈ convexHull 𝕜 (s ∩ (S ∩ T) : Set E) := by
    have he := (hind S hS).convexHull_inter hs (t₂ := S ∩ T) Finset.inter_subset_left
    simp only [Finset.coe_inter] at he
    rw [he]
    exact ⟨hxs, hxST⟩
  have hxsT : s ∩ (S ∩ T) ⊆ T :=
    Finset.inter_subset_right.trans Finset.inter_subset_right
  have hxst : x ∈ convexHull 𝕜 ((s ∩ (S ∩ T)) ∩ t : Set E) := by
    have he := (hind T hT).convexHull_inter hxsT ht
    simp only [Finset.coe_inter] at he
    rw [he]
    exact ⟨hxsST, hxt⟩
  have hsub : ((s : Set E) ∩ ((S : Set E) ∩ T)) ∩ t ⊆ (s : Set E) ∩ t :=
    fun _ hx => ⟨hx.1.1, hx.2⟩
  exact convexHull_mono hsub hxst

/-- Adjoin all nonempty subfaces of a compatible family of simplices.
The generators need not be maximal, nonempty, or distinct. See Cairns
p. 802 and M76 derivation 22. -/
def ofGenerators (F : Set (Finset E))
    (hind : ∀ S ∈ F, AffineIndependent 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) : SimplicialComplex 𝕜 E where
  faces := {s | s.Nonempty ∧ ∃ S ∈ F, s ⊆ S}
  isRelLowerSet_faces := by
    rintro s ⟨hs, S, hS, hsS⟩
    exact ⟨hs, fun t hts ht => ⟨ht, S, hS, hts.trans hsS⟩⟩
  indep := by
    rintro s ⟨_, S, hS, hsS⟩
    exact (hind S hS).mono hsS
  inter_subset_convexHull := by
    rintro s t ⟨_, S, hS, hsS⟩ ⟨_, T, hT, htT⟩
    exact subface_inter_subset hind hinter hS hsS hT htT

/-- The generated faces are exactly the nonempty subfaces of generators.
See Cairns p. 802 and M76 derivation 22. -/
theorem mem_ofGenerators_faces
    (hind : ∀ S ∈ F, AffineIndependent 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) (s : Finset E) :
    s ∈ (ofGenerators F hind hinter).faces ↔ s.Nonempty ∧ ∃ S ∈ F, s ⊆ S := Iff.rfl

/-- Adding subfaces does not change the union of the generating convex
hulls, even for an empty family or empty generators.
See Cairns p. 802 and M76 derivation 22. -/
theorem space_ofGenerators
    (hind : ∀ S ∈ F, AffineIndependent 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) :
    (ofGenerators F hind hinter).space = ⋃ S ∈ F, convexHull 𝕜 (S : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨_, S, hS, hsS⟩, hxs⟩ := mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨S, hS, convexHull_mono hsS hxs⟩
  · intro hx
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx
    have hne : S.Nonempty := by
      by_contra h
      simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty,
        convexHull_empty, notMem_empty] at hxS
    exact mem_space_iff.mpr ⟨S, ⟨hne, S, hS, Finset.Subset.refl _⟩, hxS⟩

/-- Finitely many generating simplices produce finitely many faces.
See the finite planar links of Cairns p. 802 and M76 derivation 22. -/
theorem finite_ofGenerators_faces (hF : F.Finite)
    (hind : ∀ S ∈ F, AffineIndependent 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) :
    (ofGenerators F hind hinter).faces.Finite := by
  classical
  apply (hF.biUnion (fun S _ => S.powerset.finite_toSet)).subset
  rintro s ⟨_, S, hS, hsS⟩
  exact mem_iUnion₂.mpr ⟨S, hS, Finset.mem_powerset.mpr hsS⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallPairs
section
/-!
# Finite PL ball models with explicit boundaries

Convex polyhedral models retain a carrier's specified boundary
and extend prescribed finite PL maps of boundaries. See Hudson
1969, pp. 15--19, Hamilton pp. 66--68 and M76 derivation 121.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite PL ball pair is modeled on a compact convex body
with nonempty interior, identifying the explicit boundary exactly
with the body's frontier. See Hudson pp. 15--19 and derivation 121. -/
def IsFinitePLBallPair (s b : Set X) : Prop :=
  b ⊆ s ∧ ∃ c : Set E, IsCompact c ∧ Convex ℝ c ∧ (interior c).Nonempty ∧
    ∃ e : s ≃ₜ c, e.IsFinitePL ∧
      ∀ x : s, (x : X) ∈ b ↔ (e x : E) ∈ frontier c

variable {E}

/-- Transport a finite PL ball model by a finite PL homeomorphism
identifying the two explicit boundaries. See derivation 121. -/
theorem IsFinitePLBallPair.of_homeomorph {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t c : Set Y} (ht : IsFinitePLBallPair E t c)
    (hb : b ⊆ s) (H : s ≃ₜ t) (hH : H.IsFinitePL)
    (hmem : ∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) : IsFinitePLBallPair E s b := by
  obtain ⟨_, C, hC, hcv, hne, e, he, heb⟩ := ht
  exact ⟨hb, C, hC, hcv, hne, H.trans e, hH.trans he, fun x => (hmem x).trans (heb (H x))⟩

/-- An explicitly triangulated compact convex body is its own
finite PL ball model. See Hudson p. 5 and derivation 121. -/
theorem isFinitePLBallPair_of_compact_convex {s : Set E}
    (hs : IsCompact s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hspace : K.space = s) :
    IsFinitePLBallPair E s (frontier s) := by
  refine ⟨hs.isClosed.frontier_subset, s, hs, hcv, hne, Homeomorph.refl s, ?_, fun _ => Iff.rfl⟩
  exact ⟨id, ⟨K, hK, hspace, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)⟩, fun _ => rfl⟩

/-- An independent finite simplex with nonempty ambient interior
is a finite PL ball pair with its entire frontier.
See Hudson p. 5 and M76 derivation 121. -/
theorem isFinitePLBallPair_convexHull_finset (s : Finset E)
    (hind : AffineIndependent ℝ ((↑) : s → E))
    (hne : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    IsFinitePLBallPair E (convexHull ℝ (s : Set E)) (frontier (convexHull ℝ (s : Set E))) := by
  have hi : ∀ r ∈ ({s} : Set (Finset E)), AffineIndependent ℝ ((↑) : r → E) := by
    rintro r rfl
    exact hind
  have hx : ∀ r ∈ ({s} : Set (Finset E)), ∀ t ∈ ({s} : Set (Finset E)),
      convexHull ℝ (r : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((r : Set E) ∩ t) := by
    rintro r rfl t rfl
    simp
  exact isFinitePLBallPair_of_compact_convex (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) hne (SimplicialComplex.ofGenerators {s} hi hx)
    (SimplicialComplex.finite_ofGenerators_faces (finite_singleton s) hi hx)
    (by rw [SimplicialComplex.space_ofGenerators]; simp)

/-- A finite PL homeomorphism between boundaries of finite PL
ball pairs extends over their carriers, retaining exact boundary
membership. See Hudson pp. 15--19 and M76 derivation 121. -/
theorem IsFinitePLBallPair.exists_extension [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t c : Set Y} (hs : IsFinitePLBallPair E s b)
    (ht : IsFinitePLBallPair F t c) (eb : b ≃ₜ c) (heb : eb.IsFinitePL) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ x : b, H ⟨x, hs.1 x.property⟩ = ⟨eb x, ht.1 (eb x).property⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) := by
  obtain ⟨hb, S, hS, hScv, hSne, eX, heX, heXb⟩ := hs
  obtain ⟨hc, T, hT, hTcv, hTne, eY, heY, heYc⟩ := ht
  have htri := heb
  have htri' := heb.symm
  obtain ⟨_, ⟨K, hK, hKb, _⟩, _⟩ := htri
  obtain ⟨_, ⟨L, hL, hLc, _⟩, _⟩ := htri'
  let a := eX.restrictSubsets hb hS.isClosed.frontier_subset heXb
  let b' := eY.restrictSubsets hc hT.isClosed.frontier_subset heYc
  have ha : a.IsFinitePL := heX.restrictSubsets hb hS.isClosed.frontier_subset heXb K hK hKb
  have hb' : b'.IsFinitePL := heY.restrictSubsets hc hT.isClosed.frontier_subset heYc L hL hLc
  let d := a.symm.trans (eb.trans b')
  have hd : d.IsFinitePL := ha.symm.trans (heb.trans hb')
  obtain ⟨H, hH, hHd, _⟩ := hd.exists_convex_extension hS hT hScv hTcv hSne hTne
  let G := eX.trans (H.trans eY.symm)
  have hG : G.IsFinitePL := heX.trans (hH.trans heY.symm)
  have hGb (x : b) : G ⟨x, hb x.property⟩ = ⟨eb x, hc (eb x).property⟩ := by
    change eY.symm (H (eX ⟨x, hb x.property⟩)) = _
    have hxa : eX ⟨x, hb x.property⟩ = ⟨a x, hS.isClosed.frontier_subset (a x).property⟩ :=
      Subtype.ext rfl
    rw [hxa, hHd]
    apply eY.injective
    rw [eY.apply_symm_apply]
    apply Subtype.ext
    change (b' (eb (a.symm (a x))) : F) = (eY ⟨eb x, hc (eb x).property⟩ : F)
    rw [a.symm_apply_apply]
    rfl
  exact ⟨G, hG, hGb, G.mem_subset_iff_of_extension eb hb hc hGb⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallImages
section
/-!
# Embedded images of finite PL ball pairs

An injective finite piecewise-affine map transports a ball pair to
its exact image, including its specified boundary. This applies to
the affine slice inclusion in Alexander 1924, p. 7. See Hudson 1969,
pp. 15--19 and M76 derivation 123.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An injective finite PL map gives a finite PL homeomorphism
onto its exact image. See Hudson pp. 15--19 and derivation 123. -/
theorem FinitePiecewiseAffineOn.exists_homeomorph_image {f : E → F} {s : Set E}
    (hf : FinitePiecewiseAffineOn f s) (hinj : InjOn f s) :
    ∃ e : s ≃ₜ f '' s, e.IsFinitePL ∧ ∀ x : s, (e x : F) = f x := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact ⟨hfaces.homeomorphImage hK hinj,
    ⟨f, hfaces.finitePiecewiseAffineOn hK, fun _ => rfl⟩, fun _ => rfl⟩

end Geometry

namespace Set

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Finite PL embeddings transport ball pairs with the exact image
boundary. The model dimension is unchanged. See Alexander p. 7,
Hudson pp. 15--19 and M76 derivation 123. -/
theorem IsFinitePLBallPair.image {s b : Set X} (hs : IsFinitePLBallPair E s b)
    {f : X → Y} (hf : FinitePiecewiseAffineOn f s) (hinj : InjOn f s) :
    IsFinitePLBallPair E (f '' s) (f '' b) := by
  obtain ⟨e, he, heval⟩ := hf.exists_homeomorph_image hinj
  apply hs.of_homeomorph (image_mono hs.1) e.symm he.symm
  intro y
  have hy : f (e.symm y) = (y : Y) := by
    rw [← heval, e.apply_symm_apply]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have hxe : x = (e.symm y : X) := hinj (hs.1 hx) (e.symm y).property (hxy.trans hy.symm)
    rwa [← hxe]
  · intro hx
    exact ⟨e.symm y, hx, hy⟩

/-- Restrict a finite PL embedding of a larger carrier to an
existing ball pair before transporting that pair. Its triangulation
is supplied by the ball model. See M76 derivation 142. -/
theorem IsFinitePLBallPair.image_of_subset {s b t : Set X}
    (hs : IsFinitePLBallPair E s b) {f : X → Y}
    (hf : FinitePiecewiseAffineOn f t) (hst : s ⊆ t) (hinj : InjOn f t) :
    IsFinitePLBallPair E (f '' s) (f '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfs : FinitePiecewiseAffineOn f s := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hst)
  exact hs.image hfs (hinj.mono hst)

/-- An injective continuous affine map transports a finite PL
ball pair to a finite PL ball pair. See Alexander p. 7 and
M76 derivation 123. -/
theorem IsFinitePLBallPair.affine_image {s b : Set X}
    (hs : IsFinitePLBallPair E s b) (a : X →ᴬ[ℝ] Y) (ha : InjOn a s) :
    IsFinitePLBallPair E (a '' s) (a '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, e, ⟨f, ⟨K, hK, hspace, _⟩, _⟩, _⟩ := hcopy
  exact hs.image ⟨K, hK, hspace, K.affineOnFaces_affine a⟩ ha

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ConnectedBallExterior
section
/-!
# Connected complements of norm balls

The complement of a closed ball in dimension greater than one
is a continuous image of a ray times the unit sphere. This
identifies the unbounded polygon region in Erickson, Simple
Polygons, pp. 1--4; see M76 derivation 100.
-/

set_option autoImplicit false

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exterior of a closed norm ball centered at zero is
connected in dimension greater than one, for every real radius.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isConnected_compl_closedBall_zero (hdim : 1 < Module.rank ℝ E) (r : ℝ) :
    IsConnected (closedBall (0 : E) r)ᶜ := by
  by_cases hr : 0 ≤ r
  · let f : ℝ × E → E := fun p => p.1 • p.2
    have hconn : IsConnected (Ioi r ×ˢ sphere (0 : E) 1) :=
      isConnected_Ioi.prod (isConnected_sphere hdim 0 zero_le_one)
    have himage : f '' (Ioi r ×ˢ sphere (0 : E) 1) = (closedBall (0 : E) r)ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
        have hnorm : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right]
        change ¬ ‖t • u‖ ≤ r
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.trans ht.le), hnorm, mul_one]
        exact not_le.mpr ht
      · intro hy
        have hynorm : r < ‖y‖ := by
          simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hy
        have hpos : 0 < ‖y‖ := hr.trans_lt hynorm
        refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hynorm, ?_⟩, ?_⟩
        · simp only [mem_sphere, dist_zero_right]
          change ‖‖y‖⁻¹ • y‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        · change ‖y‖ • (‖y‖⁻¹ • y) = y
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← himage]
    exact hconn.image f (continuous_fst.smul continuous_snd).continuousOn
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr), compl_empty]
    exact isConnected_univ
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.UnboundedComplementComponent
section
/-!
# The unique unbounded complementary component of a bounded set

The connected exterior of a containing ball lies in one component;
all other components lie inside the ball. See Erickson, Simple
Polygons, pp. 1--4 and M76 derivation 100.
-/

set_option autoImplicit false

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded subset of a real normed space of dimension greater
than one has exactly one unbounded complementary component.
Closedness of the set is not required. See M76 derivation 100. -/
theorem Bornology.IsBounded.exists_unique_unbounded_complement_component
    {A : Set E} (hA : Bornology.IsBounded A) (hdim : 1 < Module.rank ℝ E) :
    ∃ x ∈ Aᶜ, ¬ Bornology.IsBounded (connectedComponentIn Aᶜ x) ∧
      ∀ y, connectedComponentIn Aᶜ y ≠ connectedComponentIn Aᶜ x →
        Bornology.IsBounded (connectedComponentIn Aᶜ y) := by
  let : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hdim)
  obtain ⟨r, hAr⟩ := hA.subset_closedBall (0 : E)
  have hext := isConnected_compl_closedBall_zero (E := E) hdim r
  obtain ⟨x, hx⟩ := hext.nonempty
  have hsub : (closedBall (0 : E) r)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr hAr
  have hcomp := hext.isPreconnected.subset_connectedComponentIn hx hsub
  have hunbounded : ¬ Bornology.IsBounded (closedBall (0 : E) r)ᶜ := by
    intro h
    apply NormedSpace.unbounded_univ ℝ E
    simpa only [union_compl_self] using (isBounded_closedBall (x := (0 : E)) (r := r)).union h
  refine ⟨x, hsub hx, fun h => hunbounded (h.subset hcomp), ?_⟩
  intro y hne
  apply (isBounded_closedBall (x := (0 : E)) (r := r)).subset
  intro q hq
  by_contra hqr
  have hqx := hcomp hqr
  exact hne ((connectedComponentIn_eq hq).trans (connectedComponentIn_eq hqx).symm)
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionHomeomorph
section
/-!
# Ambient homeomorphisms preserve bounded complementary regions

Bounded components of a complement are defined without a
separation assumption. Proper metric spaces let an ambient
homeomorphism preserve their boundedness, closures and frontiers.
See Alexander 1924, pp. 7--8 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Metric

namespace Set

/-- The union of bounded connected components of a complement.
No nonemptiness or connectedness is built into this definition.
See Alexander p. 7 and M76 derivation 247. -/
def boundedComplement {X : Type*} [MetricSpace X] (s : Set X) : Set X :=
  {x | x ∈ sᶜ ∧ Bornology.IsBounded (connectedComponentIn sᶜ x)}

/-- For a closed set in a locally connected metric space, the
union of its bounded complementary components is open.
See Alexander p. 7 and M76 derivation 247. -/
theorem isOpen_boundedComplement {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {s : Set X} (hs : IsClosed s) :
    IsOpen (boundedComplement s) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨connectedComponentIn sᶜ x, ?_, hs.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx.1⟩
  intro y hy
  refine ⟨connectedComponentIn_subset _ _ hy, ?_⟩
  rw [← connectedComponentIn_eq hy]
  exact hx.2

/-- The bounded components of the complement of a bounded set
are uniformly bounded in real dimension greater than one.
The connected exterior of one containing ball lies in the
unbounded component. See Alexander p. 7 and derivation 247. -/
theorem isBounded_boundedComplement {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Bornology.IsBounded s)
    (hdim : 1 < Module.rank ℝ E) : Bornology.IsBounded (boundedComplement s) := by
  let : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_trans zero_lt_one hdim)
  obtain ⟨r, hsr⟩ := hs.subset_closedBall (0 : E)
  have hext := isConnected_compl_closedBall_zero (E := E) hdim r
  have hextsub : (closedBall (0 : E) r)ᶜ ⊆ sᶜ := compl_subset_compl.mpr hsr
  have hextunb : ¬ Bornology.IsBounded (closedBall (0 : E) r)ᶜ := by
    intro h
    apply NormedSpace.unbounded_univ ℝ E
    simpa only [union_compl_self] using
      (isBounded_closedBall (x := (0 : E)) (r := r)).union h
  apply (isBounded_closedBall (x := (0 : E)) (r := r)).subset
  intro x hx
  by_contra hxr
  exact hextunb (hx.2.subset
    (hext.isPreconnected.subset_connectedComponentIn hxr hextsub))

end Set

namespace Homeomorph

variable {X Y : Type*} [MetricSpace X] [ProperSpace X]
  [MetricSpace Y] [ProperSpace Y]

/-- Homeomorphisms between proper metric spaces preserve and
reflect boundedness, using the compact closure of each bounded
set. No Lipschitz assumption is needed. See Alexander pp. 7--8
and M76 derivation 247. -/
theorem isBounded_image_iff_of_proper (e : X ≃ₜ Y) (s : Set X) :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have hb : Bornology.IsBounded (e.symm '' (e '' s)) :=
      (h.isCompact_closure.image e.symm.continuous).isBounded.subset (image_mono subset_closure)
    simpa only [image_image, e.symm_apply_apply, image_id'] using hb
  · intro h
    exact (h.isCompact_closure.image e.continuous).isBounded.subset (image_mono subset_closure)

/-- An ambient homeomorphism identifies the exact union of
bounded complementary components before and after deformation.
See Alexander pp. 7--8 and M76 derivation 247. -/
theorem image_boundedComplement (e : X ≃ₜ Y) (s : Set X) :
    e '' boundedComplement s = boundedComplement (e '' s) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change (x ∈ sᶜ ∧ Bornology.IsBounded (connectedComponentIn sᶜ x)) ↔
    (e x ∈ (e '' s)ᶜ ∧ Bornology.IsBounded (connectedComponentIn (e '' s)ᶜ (e x)))
  rw [← e.image_compl s, e.injective.mem_set_image]
  by_cases hx : x ∈ sᶜ
  · rw [← e.image_connectedComponentIn hx, e.isBounded_image_iff_of_proper]
  · simp only [hx, false_and]

/-- Closed bounded-region carriers commute with the ambient
deformation. The two separate cap deformations may be applied
to this statement separately. See Alexander pp. 7--8 and
M76 derivation 247. -/
theorem image_closure_boundedComplement (e : X ≃ₜ Y) (s : Set X) :
    e '' closure (boundedComplement s) = closure (boundedComplement (e '' s)) := by
  rw [e.image_closure, e.image_boundedComplement]

/-- The frontier of the bounded complementary carrier is
transported by an ambient homeomorphism. See Alexander
pp. 7--8 and M76 derivation 247. -/
theorem image_frontier_boundedComplement (e : X ≃ₜ Y) (s : Set X) :
    e '' frontier (boundedComplement s) = frontier (boundedComplement (e '' s)) := by
  rw [e.image_frontier, e.image_boundedComplement]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionPLTransport
section
/-!
# Whole-region PL regularity of supported ambient deformations

A continuous map finite PL on a finite carrier and affine off
that carrier is finite PL on every finite polyhedron. This
retains control of an induction ball chosen after the isotope.
See Alexander 1924, pp. 7--8, Hudson 1969, pp. 12--19 and
M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map continuous on a finite target carrier, finite PL
on one source carrier and affine on the rest of the target is
finite PL on the target. Continuity is required only where
the endpoint limits are taken. See Hudson pp. 12--19,
60--61 and M76 derivation 247. -/
theorem FinitePiecewiseAffineOn.on_finite_polyhedron_of_continuousOn_eq_affine_off
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hcont : ContinuousOn f L.space) (a : E →ᴬ[ℝ] F)
    (hoff : ∀ x ∈ L.space, x ∉ S → f x = a x) :
    FinitePiecewiseAffineOn f L.space := by
  classical
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  let : Fintype K.faces := hK.fintype
  choose H hH using fun i : K.faces =>
    i.val.exists_affine_halfspaces_convexHull (K.indep i.property)
  let Htotal := Finset.univ.biUnion H
  let N := hL.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.exists_subdivision_respectsAffineHyperplanes hL hN Htotal
  refine ⟨R, hR, hRL.space_eq, fun s hs => ?_⟩
  have hsne := R.nonempty_of_mem_faces hs
  let p := s.centroid ℝ id
  have hp : p ∈ convexHull ℝ (s : Set E) := s.centroid_mem_convexHull hsne
  by_cases hpK : p ∈ K.space
  · obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.mp hpK
    let i : K.faces := ⟨t, ht⟩
    have hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro x hx
      have hptH : ∀ A ∈ H i, A p ≤ 0 := by rwa [hH i] at hpt
      rw [hH i]
      intro A hA
      have hAtotal : A ∈ Htotal :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
      have hside := (hRH A hAtotal s hs).imp
        (fun h z hz => h z (subset_convexHull ℝ _ hz))
        (fun h z hz => h z (subset_convexHull ℝ _ hz))
      exact s.affine_nonpos_on_hull_of_centroid hsne A hside (hptH A hA) x hx
    obtain ⟨b, hb⟩ := hfK t ht
    exact ⟨b, fun x hx => hb (hsub hx)⟩
  · refine ⟨a, fun x hx => ?_⟩
    have hsegment : openSegment ℝ p x ⊆ K.spaceᶜ := by
      intro y hy hyK
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hyK
      let i : K.faces := ⟨t, ht⟩
      have hpnot : p ∉ convexHull ℝ (t : Set E) :=
        fun h => hpK (K.convexHull_subset_space ht h)
      have hpnotH : ¬ ∀ A ∈ H i, A p ≤ 0 := by rwa [hH i] at hpnot
      push Not at hpnotH
      obtain ⟨A, hA, hAp⟩ := hpnotH
      have hAtotal : A ∈ Htotal :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
      have hAx : 0 ≤ A x := by
        rcases hRH A hAtotal s hs with hnonpos | hnonneg
        · exact (not_le_of_gt hAp (hnonpos p hp)).elim
        · exact hnonneg x hx
      have hyH : ∀ B ∈ H i, B y ≤ 0 := by rwa [hH i] at hyt
      have hAy := hyH A hA
      rw [openSegment_eq_image_lineMap] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hAy
      have hpositive := mul_pos (sub_pos.mpr hr.2) hAp
      have hnonneg := mul_nonneg hr.1.le hAx
      nlinarith
    have hsegL : segment ℝ p x ⊆ L.space := by
      intro y hy
      rw [← hRL.space_eq]
      exact R.convexHull_subset_space hs ((convex_convexHull ℝ _).segment_subset hp hx hy)
    have hfixed : EqOn f a (openSegment ℝ p x) := fun z hz =>
      hoff z (hsegL (openSegment_subset_segment ℝ p x hz)) (hsegment hz)
    exact hfixed.of_subset_closure (hcont.mono hsegL) a.continuous.continuousOn
      (openSegment_subset_segment ℝ p x) segment_subset_closure_openSegment
      (right_mem_segment ℝ p x)

/-- A continuous map with one finite PL carrier and an affine
formula outside it is finite PL on every finite polyhedron.
Hyperplane alignment and continuity handle simplex faces that
touch the original carrier. No convexity is required of that
carrier. See Hudson pp. 12--19 and derivation 247. -/
theorem FinitePiecewiseAffineOn.on_finite_polyhedron_of_eq_affine_off
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hcont : Continuous f) (a : E →ᴬ[ℝ] F)
    (hoff : ∀ x, x ∉ S → f x = a x)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    FinitePiecewiseAffineOn f L.space :=
  hf.on_finite_polyhedron_of_continuousOn_eq_affine_off L hL hcont.continuousOn a
    (fun x _ hx => hoff x hx)

/-- A supported ambient homeomorphism with a retained finite PL
carrier is finite PL on every finite polyhedron. In particular,
the polyhedron need not be chosen before the deformation.
See Alexander pp. 7--8 and M76 derivation 247. -/
theorem FinitePiecewiseAffineOn.homeomorph_on_finite_polyhedron_of_eq_id_off
    {H : E ≃ₜ E} {S : Set E} (hH : FinitePiecewiseAffineOn (H : E → E) S)
    (hoff : ∀ x, x ∉ S → H x = x)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    FinitePiecewiseAffineOn (H : E → E) L.space :=
  hH.on_finite_polyhedron_of_eq_affine_off H.continuous
    (ContinuousAffineMap.id ℝ E) hoff L hL

end Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An ambient homeomorphism PL on every finite polyhedron
has an inverse with the same property. The compact preimage
of a target polyhedron lies in a finite ambient neighborhood;
invert the certificate there and restrict. See Hudson
pp. 15--19 and M76 derivation 247. -/
theorem finitePiecewiseAffineOn_symm_of_forall_finite_polyhedron (H : E ≃ₜ F)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → F) K.space)
    (L : SimplicialComplex ℝ F) (hL : L.faces.Finite) :
    FinitePiecewiseAffineOn (H.symm : F → E) L.space := by
  have hcompact : IsCompact (H ⁻¹' L.space) :=
    H.isCompact_preimage.mpr (L.isCompact_space_of_finite hL)
  obtain ⟨K, hK, hpreK, _⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed hcompact
      isOpen_univ (subset_univ _)
  have hinv : FinitePiecewiseAffineOn (H.symm : F → E) (H '' K.space) :=
    (hH K hK).inverse (fun x _ => H.symm_apply_apply x)
  apply hinv.restrict L hL
  intro y hy
  refine ⟨H.symm y, interior_subset (hpreK ?_), H.apply_symm_apply y⟩
  change H (H.symm y) ∈ L.space
  rwa [H.apply_symm_apply]

end Homeomorph

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Universal PL regularity on finite polyhedra transports
every complete finite PL ball pair through an ambient
homeomorphism. See Alexander pp. 7--8 and derivation 247. -/
theorem IsFinitePLBallPair.image_of_finitePL_on_finite_polyhedra
    {s b : Set E} (hs : IsFinitePLBallPair F s b) (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space) :
    IsFinitePLBallPair F (H '' s) (H '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hHs := hH K hK
  rw [hKs] at hHs
  exact hs.image hHs H.injective.injOn

/-- The universal finite-polyhedron certificate also transports
complete ball pairs by the inverse ambient homeomorphism.
See Alexander pp. 7--8 and M76 derivation 247. -/
theorem IsFinitePLBallPair.preimage_of_finitePL_on_finite_polyhedra
    {s b : Set E} (hs : IsFinitePLBallPair F s b) (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space) :
    IsFinitePLBallPair F (H ⁻¹' s) (H ⁻¹' b) := by
  simpa only [H.image_symm] using hs.image_of_finitePL_on_finite_polyhedra H.symm
    (H.finitePiecewiseAffineOn_symm_of_forall_finite_polyhedron hH)

/-- A homeomorphism finite PL on one finite carrier and fixed
outside it carries every finite PL ball pair to a finite PL
ball pair. This applies to the complete induction ball, not
only its boundary. See Alexander pp. 7--8 and derivation 247. -/
theorem IsFinitePLBallPair.image_of_finitePL_eq_id_off
    {s b S : Set E} (hs : IsFinitePLBallPair F s b) (H : E ≃ₜ E)
    (hH : FinitePiecewiseAffineOn (H : E → E) S)
    (hoff : ∀ x, x ∉ S → H x = x) :
    IsFinitePLBallPair F (H '' s) (H '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hHs := hH.homeomorph_on_finite_polyhedron_of_eq_id_off hoff K hK
  rw [hKs] at hHs
  exact hs.image hHs H.injective.injOn

/-- The inverse of the same supported ambient deformation
also preserves arbitrary finite PL ball pairs, using its PL
certificate on the exact image of the retained carrier.
See Alexander pp. 7--8 and derivation 247. -/
theorem IsFinitePLBallPair.preimage_of_finitePL_eq_id_off
    {s b S : Set E} (hs : IsFinitePLBallPair F s b) (H : E ≃ₜ E)
    (hH : FinitePiecewiseAffineOn (H : E → E) S)
    (hoff : ∀ x, x ∉ S → H x = x) :
    IsFinitePLBallPair F (H ⁻¹' s) (H ⁻¹' b) := by
  have hinv : FinitePiecewiseAffineOn (H.symm : E → E) (H '' S) :=
    hH.inverse (fun x _ => H.symm_apply_apply x)
  have hinvoff (x : E) (hx : x ∉ H '' S) : H.symm x = x := by
    have hxS : H.symm x ∉ S := by
      intro h
      exact hx ⟨H.symm x, h, H.apply_symm_apply x⟩
    exact (hoff (H.symm x) hxS).symm.trans (H.apply_symm_apply x)
  simpa only [H.image_symm] using hs.image_of_finitePL_eq_id_off H.symm hinv hinvoff

end Set

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Universal finite PL control of the ambient deformation
preserves the exact ball-pair assertion for the closure of
the canonical bounded complementary region. This transports
an inductive ball from a deformed capped sphere back to its
original sphere. See Alexander pp. 7--8 and derivation 247. -/
theorem isFinitePLBallPair_boundedComplement_image_iff (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      FinitePiecewiseAffineOn (H : E → E) K.space) (S : Set E) :
    IsFinitePLBallPair F (closure (boundedComplement (H '' S))) (H '' S) ↔
      IsFinitePLBallPair F (closure (boundedComplement S)) S := by
  constructor
  · intro hball
    have hpre := hball.preimage_of_finitePL_on_finite_polyhedra H hH
    rw [← H.image_closure_boundedComplement S, H.preimage_image, H.preimage_image] at hpre
    exact hpre
  · intro hball
    have himage := hball.image_of_finitePL_on_finite_polyhedra H hH
    rw [H.image_closure_boundedComplement] at himage
    exact himage

end Homeomorph
end
