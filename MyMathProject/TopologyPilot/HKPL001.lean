-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.LocallyFinite
import MyMathProject.TopologyPilot.HKPL000

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TangentSecantSaturation
section
/-!
# Secants of a star and its tangent saturation

A star containing a relative neighborhood of its central face has
the same secant directions after adding the face's tangent subspace.
Consequently its geometric transverse-plane condition is unchanged.
See Cairns 1940, pp. 799--800, and M76 derivation 34.
-/

set_option autoImplicit false

open Set
open scoped Pointwise Topology

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A neighborhood of zero relative to a subspace contains a
positive multiple of every vector in that subspace.
See Cairns pp. 799--800 and M76 derivation 34. -/
theorem exists_pos_smul_mem_of_submodule_nhds (L : Submodule ℝ E) {C : Set E}
    (hC : L.subtype ⁻¹' C ∈ 𝓝 (0 : L)) {v : E} (hv : v ∈ L) :
    ∃ r : ℝ, 0 < r ∧ r • v ∈ C := by
  have hcont : Continuous (fun r : ℝ => r • (⟨v, hv⟩ : L)) :=
    continuous_id.smul continuous_const
  have hpre : {r : ℝ | r • (⟨v, hv⟩ : L) ∈ L.subtype ⁻¹' C} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa only [zero_smul] using hC)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r / 2, half_pos hr, hb ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    using half_lt_self hr

/-- Every tangent-saturated secant has a positive rescaling that is
an actual secant of the bounded star.
See Cairns Section 3(B), p. 799, Section 4(C), p. 800, and M76 derivation 34. -/
theorem exists_pos_secant_of_mem_add_submodule (L : Submodule ℝ E) {C S : Set E}
    (hzero : (0 : E) ∈ C) (hstar : ∀ p ∈ C, StarConvex ℝ p S)
    (habsorb : ∀ l ∈ L, ∃ r : ℝ, 0 < r ∧ r • l ∈ C)
    {x y : E} (hx : x ∈ S + (L : Set E)) (hy : y ∈ S + (L : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y) := by
  obtain ⟨x, hx, l, hl, rfl⟩ := hx
  obtain ⟨y, hy, m, hm, rfl⟩ := hy
  obtain ⟨t, ht, htc⟩ := habsorb (l - m) (L.sub_mem hl hm)
  have hden : 0 < 1 + t := by linarith
  let a : ℝ := 1 / (1 + t)
  let r : ℝ := t / (1 + t)
  have ha : 0 < a := div_pos one_pos hden
  have hr : 0 < r := div_pos ht hden
  have hsum : a + r = 1 := by
    dsimp only [a, r]
    rw [← add_div, div_self hden.ne']
  have har : a * t = r := by dsimp only [a, r]; ring
  refine ⟨r, hr, a • (t • (l - m)) + r • x,
    hstar _ htc hx ha.le hr.le hsum, a • (0 : E) + r • y,
    hstar _ hzero hy ha.le hr.le hsum, ?_⟩
  rw [smul_smul, har, smul_zero, zero_add]
  simp only [smul_add, smul_sub]
  abel

/-- Linear injectivity on the star is equivalent to injectivity on
its entire tangent saturation.
See Cairns pp. 799--800 and M76 derivation 34. -/
theorem injOn_add_submodule_iff (L : Submodule ℝ E) {C S : Set E}
    (hzero : (0 : E) ∈ C) (hstar : ∀ p ∈ C, StarConvex ℝ p S)
    (habsorb : ∀ l ∈ L, ∃ r : ℝ, 0 < r ∧ r • l ∈ C) (Q : E →L[ℝ] F) :
    InjOn Q (S + (L : Set E)) ↔ InjOn Q S := by
  constructor
  · intro h
    apply h.mono
    intro x hx
    exact ⟨x, hx, 0, L.zero_mem, add_zero x⟩
  · intro h x hx y hy he
    obtain ⟨r, hr, u, hu, v, hv, huv⟩ :=
      exists_pos_secant_of_mem_add_submodule L hzero hstar habsorb hx hy
    have hQ : Q (u - v) = 0 := by rw [huv, map_smul, map_sub, he, sub_self, smul_zero]
    have hsame : u = v := h hu hv (sub_eq_zero.mp (by simpa only [map_sub] using hQ))
    have hscaled : r • (x - y) = 0 := by rw [← huv, hsame, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hr.ne')

end Set

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The geometric secant-angle condition is unchanged by tangent
saturation of a star. The same positive constant works on both sets.
See Cairns pp. 799--800 and M76 derivation 34. -/
theorem isSecantTransverse_add_submodule_iff (K L : Submodule ℝ E) {C S : Set E}
    (hzero : (0 : E) ∈ C) (hstar : ∀ p ∈ C, StarConvex ℝ p S)
    (habsorb : ∀ l ∈ L, ∃ r : ℝ, 0 < r ∧ r • l ∈ C) :
    K.IsSecantTransverse (S + (L : Set E)) ↔ K.IsSecantTransverse S := by
  constructor
  · intro h
    exact h.mono (fun x hx => ⟨x, hx, 0, L.zero_mem, add_zero x⟩)
  · rintro ⟨c, hc, hb⟩
    refine ⟨c, hc, fun x hx y hy => ?_⟩
    obtain ⟨r, hr, u, hu, v, hv, huv⟩ :=
      Set.exists_pos_secant_of_mem_add_submodule L hzero hstar habsorb hx hy
    have h := hb u hu v hv
    rw [huv, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hr.le] at h
    have hscaled : r * (c * ‖x - y‖) ≤ r * ‖(x - y) - K.starProjection (x - y)‖ := by
      nlinarith only [h]
    exact (mul_le_mul_iff_right₀ hr).mp (by nlinarith only [hscaled])

end Submodule
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceStarSaturation
section
/-!
# Closed face stars and tangent saturation

The closed star of a face is star-convex at every point of that
face. If its translated central face contains a relative neighborhood
of zero, the full star and its tangent saturation have exactly the
same transverse planes. See Cairns 1940, pp. 799--800, and
M76 derivation 34.
-/

set_option autoImplicit false

open Set
open scoped Pointwise Topology

namespace Geometry.SimplicialComplex

section Algebraic

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- The closed star contains the faces which can be joined to the
entire specified central face.
See Cairns pp. 799--800 and M76 derivation 34. -/
def closedFaceStar (K : SimplicialComplex 𝕜 E) (s : Finset E) : SimplicialComplex 𝕜 E where
  faces := {t | t ∈ K.faces ∧ s ∪ t ∈ K.faces}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro u hut hu
    exact ⟨K.down_closed ht.1 hut hu,
      K.down_closed ht.2 (Finset.union_subset_union Subset.rfl hut)
        (Finset.union_nonempty.mpr (Or.inr hu))⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

/-- Closed face stars are subcomplexes of the original complex.
See Cairns p. 799 and M76 derivation 34. -/
theorem closedFaceStar_le (K : SimplicialComplex 𝕜 E) (s : Finset E) :
    K.closedFaceStar s ≤ K := fun _ ht => ht.1

/-- Enlarging the central face shrinks its closed star.
See Cairns Section 4(B), p. 800 and M76 derivation 49. -/
theorem closedFaceStar_antitone (K : SimplicialComplex 𝕜 E) : Antitone K.closedFaceStar := by
  intro s t hst r hr
  refine ⟨hr.1, K.down_closed hr.2 (Finset.union_subset_union hst Finset.Subset.rfl) ?_⟩
  exact Finset.union_nonempty.mpr (Or.inr (K.nonempty_of_mem_faces hr.1))

/-- Taking the closed star of a face preserves finiteness.
See Cairns p. 799 and M76 derivation 34. -/
theorem finite_closedFaceStar_faces {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) (s : Finset E) : (K.closedFaceStar s).faces.Finite :=
  hK.subset (K.closedFaceStar_le s)

end Algebraic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- Every point of the central convex face is a star center of its
closed geometric star. See Cairns p. 799 and M76 derivation 34. -/
theorem starConvex_closedFaceStar (K : SimplicialComplex ℝ E) (s : Finset E)
    {p : E} (hp : p ∈ convexHull ℝ (s : Set E)) : StarConvex ℝ p (K.closedFaceStar s).space := by
  intro x hx a b ha hb hab
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
  have hst : s ∪ t ∈ (K.closedFaceStar s).faces :=
    ⟨ht.2, by simpa only [← Finset.union_assoc, Finset.union_self] using ht.2⟩
  apply convexHull_subset_space hst
  exact (convex_convexHull ℝ _)
    (convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_left) hp)
    (convexHull_mono (by simp only [Finset.coe_union]; exact subset_union_right) hxt) ha hb hab

end Geometry.SimplicialComplex

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- For an actual closed face star with a relative central
neighborhood, tangent saturation preserves the geometric plane
condition. See Cairns pp. 799--800 and M76 derivation 34. -/
theorem isSecantTransverse_closedFaceStar_add_iff
    (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) (P L : Submodule ℝ E)
    (hzero : (0 : E) ∈ convexHull ℝ (s : Set E))
    (hface : L.subtype ⁻¹' convexHull ℝ (s : Set E) ∈ 𝓝 (0 : L)) :
    P.IsSecantTransverse ((K.closedFaceStar s).space + (L : Set E)) ↔
      P.IsSecantTransverse (K.closedFaceStar s).space :=
  P.isSecantTransverse_add_submodule_iff L hzero
    (fun _ hp => K.starConvex_closedFaceStar s hp)
    (fun _ hl => Set.exists_pos_smul_mem_of_submodule_nhds L hface hl)

end Submodule
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.IntrinsicFaceSaturation
section
/-!
# Intrinsic face centers supply tangent saturation

An intrinsic-interior point of a central convex face absorbs every
tangent direction. The rescaled secant calculation therefore applies
to actual closed face stars without a separate neighborhood premise.
See Cairns 1940, pp. 799--800, and M76 derivation 35.
-/

set_option autoImplicit false

open Set
open scoped Pointwise Topology

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An intrinsic-interior center can move a positive amount in any
direction of its affine span while staying in the set.
See Cairns pp. 799--800 and M76 derivation 35. -/
theorem exists_pos_smul_add_mem_of_intrinsicInterior {C : Set E} {p l : E}
    (hp : p ∈ intrinsicInterior ℝ C) (hl : l ∈ (affineSpan ℝ C).direction) :
    ∃ r : ℝ, 0 < r ∧ r • l + p ∈ C := by
  obtain ⟨q, hq, rfl⟩ := mem_intrinsicInterior.mp hp
  let f : ℝ → affineSpan ℝ C := fun r =>
    ⟨r • l + (q : E), (affineSpan ℝ C).vadd_mem_of_mem_direction
      ((affineSpan ℝ C).direction.smul_mem r hl) q.property⟩
  have hf : Continuous f :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have hzero : f 0 = q := by apply Subtype.ext; simp [f]
  have hpre : f ⁻¹' ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.preimage_mem_nhds (hzero ▸ mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r / 2, half_pos hr, hb ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    using half_lt_self hr

/-- A star at every point of a central set absorbs tangent-saturated
secants whenever that central set has an intrinsic-interior point.
See Cairns pp. 799--800 and M76 derivation 35. -/
theorem exists_pos_secant_of_mem_add_direction {C S : Set E} {p : E}
    (hp : p ∈ intrinsicInterior ℝ C) (hstar : ∀ q ∈ C, StarConvex ℝ q S)
    {x y : E} (hx : x ∈ S + ((affineSpan ℝ C).direction : Set E))
    (hy : y ∈ S + ((affineSpan ℝ C).direction : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y) := by
  obtain ⟨x, hx, l, hl, rfl⟩ := hx
  obtain ⟨y, hy, m, hm, rfl⟩ := hy
  obtain ⟨t, ht, htc⟩ := exists_pos_smul_add_mem_of_intrinsicInterior hp
    ((affineSpan ℝ C).direction.sub_mem hl hm)
  have hden : 0 < 1 + t := by linarith
  let a : ℝ := 1 / (1 + t)
  let r : ℝ := t / (1 + t)
  have ha : 0 < a := div_pos one_pos hden
  have hr : 0 < r := div_pos ht hden
  have hsum : a + r = 1 := by
    dsimp only [a, r]
    rw [← add_div, div_self hden.ne']
  have har : a * t = r := by dsimp only [a, r]; ring
  refine ⟨r, hr, a • (t • (l - m) + p) + r • x,
    hstar _ htc hx ha.le hr.le hsum, a • p + r • y,
    hstar _ (intrinsicInterior_subset hp) hy ha.le hr.le hsum, ?_⟩
  rw [smul_add, smul_smul, har]
  simp only [smul_add, smul_sub]
  abel

end Set

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A secant-angle bound transfers whenever every target secant can
be positively rescaled into a source secant.
See Cairns p. 799 and M76 derivation 35. -/
theorem IsSecantTransverse.of_secant_rescaling {K : Submodule ℝ E} {S T : Set E}
    (hK : K.IsSecantTransverse S)
    (hscale : ∀ x ∈ T, ∀ y ∈ T,
      ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y)) :
    K.IsSecantTransverse T := by
  obtain ⟨c, hc, hb⟩ := hK
  refine ⟨c, hc, fun x hx y hy => ?_⟩
  obtain ⟨r, hr, u, hu, v, hv, huv⟩ := hscale x hx y hy
  have h := hb u hu v hv
  rw [huv, map_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hr.le] at h
  exact (mul_le_mul_iff_right₀ hr).mp (by nlinarith only [h])

/-- Intrinsic interior of the central set suffices for geometric
transversality to be invariant under its full tangent saturation.
See Cairns pp. 799--800 and M76 derivation 35. -/
theorem isSecantTransverse_add_direction_iff (K : Submodule ℝ E) {C S : Set E} {p : E}
    (hp : p ∈ intrinsicInterior ℝ C) (hstar : ∀ q ∈ C, StarConvex ℝ q S) :
    K.IsSecantTransverse (S + ((affineSpan ℝ C).direction : Set E)) ↔
      K.IsSecantTransverse S := by
  constructor
  · intro h
    exact h.mono (fun x hx => ⟨x, hx, 0, (affineSpan ℝ C).direction.zero_mem, add_zero x⟩)
  · intro h
    exact h.of_secant_rescaling (fun _ hx _ hy =>
      Set.exists_pos_secant_of_mem_add_direction hp hstar hx hy)

/-- For every actual nonempty geometric face, the closed star and
its saturation by the face directions have the same transverse planes.
No relative-neighborhood assumption remains.
See Cairns pp. 799--800 and M76 derivation 35. -/
theorem isSecantTransverse_closedFaceStar_tangent_iff [DecidableEq E]
    (K : Geometry.SimplicialComplex ℝ E) {s : Finset E} (hs : s ∈ K.faces)
    (P : Submodule ℝ E) :
    P.IsSecantTransverse ((K.closedFaceStar s).space +
      ((affineSpan ℝ (s : Set E)).direction : Set E)) ↔
      P.IsSecantTransverse (K.closedFaceStar s).space := by
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
  simpa only [affineSpan_convexHull] using P.isSecantTransverse_add_direction_iff hp
    (fun _ hq => K.starConvex_closedFaceStar s hq)

end Submodule
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceStarInjectivity
section
/-!
# Linear injectivity on an actual face star and its saturation

The common positive rescaling of saturated secants transfers
injectivity of arbitrary linear maps. Intrinsic interior supplies
this comparison for every nonempty face. See Cairns 1940,
pp. 799--800, and M76 derivations 35 and 38.
-/

set_option autoImplicit false

open Set
open scoped Pointwise

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Linear injectivity transfers when every target secant can be
positively rescaled to a source secant.
See Cairns p. 799 and M76 derivation 38. -/
theorem injOn_of_secant_rescaling (Q : E →ₗ[ℝ] F) {S T : Set E}
    (hQ : InjOn Q S)
    (hscale : ∀ x ∈ T, ∀ y ∈ T,
      ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y)) :
    InjOn Q T := by
  intro x hx y hy he
  obtain ⟨r, hr, u, hu, v, hv, huv⟩ := hscale x hx y hy
  have hzero : Q (u - v) = 0 := by
    rw [huv, map_smul, map_sub, he, sub_self, smul_zero]
  have huv' : u = v := hQ hu hv (sub_eq_zero.mp (by simpa only [map_sub] using hzero))
  have hscaled : r • (x - y) = 0 := by rw [← huv, huv', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hscaled).resolve_left hr.ne')

end LinearMap

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- Intrinsic interior of the central face makes linear injectivity
equivalent on a star and its full tangent saturation.
See Cairns pp. 799--800 and M76 derivation 38. -/
theorem injOn_add_direction_iff {C S : Set E} {p : E}
    (hp : p ∈ intrinsicInterior ℝ C) (hstar : ∀ q ∈ C, StarConvex ℝ q S)
    (Q : E →ₗ[ℝ] F) :
    InjOn Q (S + ((affineSpan ℝ C).direction : Set E)) ↔ InjOn Q S := by
  constructor
  · intro h
    apply h.mono
    intro x hx
    exact ⟨x, hx, 0, (affineSpan ℝ C).direction.zero_mem, add_zero x⟩
  · intro h
    exact Q.injOn_of_secant_rescaling h (fun _ hx _ hy =>
      exists_pos_secant_of_mem_add_direction hp hstar hx hy)

end Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [AddCommGroup F] [Module ℝ F]

/-- Every nonempty face star and its tangent saturation have the
same injective linear maps. No separate relative-neighborhood premise
is needed. See Cairns pp. 799--800 and M76 derivation 38. -/
theorem injOn_closedFaceStar_tangent_iff (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (Q : E →ₗ[ℝ] F) :
    InjOn Q ((K.closedFaceStar s).space +
      ((affineSpan ℝ (s : Set E)).direction : Set E)) ↔
      InjOn Q (K.closedFaceStar s).space := by
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
  simpa only [affineSpan_convexHull] using Set.injOn_add_direction_iff hp
    (fun _ hq => K.starConvex_closedFaceStar s hq) Q

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexLinearInjectivity
section
/-!
# Linear injectivity extends across the affine span of a convex set

Intrinsic interior and tangent saturation extend linear injectivity
from a nonempty convex set to its affine span. See Cairns 1940,
pp. 804--806 and M76 derivation 70.
-/

set_option autoImplicit false

open Set
open scoped Pointwise

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A linear map injective on a nonempty convex set is injective
on its whole affine span. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem injOn_affineSpan_of_injOn_convex (Q : E →ₗ[ℝ] F) {C : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (hQ : InjOn Q C) :
    InjOn Q (affineSpan ℝ C) := by
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior hC hne
  have hpC := intrinsicInterior_subset hp
  have hsaturated := (Set.injOn_add_direction_iff hp
    (fun q hq => hC.starConvex hq) Q).mpr hQ
  apply hsaturated.mono
  intro x hx
  refine ⟨p, hpC, x - p,
    (affineSpan ℝ C).vsub_mem_direction hx (subset_affineSpan ℝ C hpC), ?_⟩
  abel_nf

/-- Injectivity on a family's convex hull preserves its affine
independence under a linear map. See Cairns pp. 804--806 and
M76 derivation 70. -/
theorem affineIndependent_comp_of_injOn_convexHull {ι : Type*} (Q : E →ₗ[ℝ] F)
    {p : ι → E} (hp : AffineIndependent ℝ p)
    (hQ : InjOn Q (convexHull ℝ (Set.range p))) : AffineIndependent ℝ (Q ∘ p) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact affineIndependent_of_subsingleton ℝ _
  | inr h =>
    have hspan := Q.injOn_affineSpan_of_injOn_convex (convex_convexHull ℝ _)
      (Set.range_nonempty p).convexHull hQ
    rw [affineSpan_convexHull] at hspan
    exact hp.map_of_injOn_affineSpan Q.toAffineMap hspan

end LinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexAffineInjectivity
section
/-!
# Affine injectivity on convex hulls and affine spans

Translation reduces affine injectivity to the checked linear case.
In particular a simplex embedding preserves affine independence.
See Hudson 1969, pp. 15--17 and M76 derivation 77.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]

/-- An affine map injective on a nonempty convex set is injective
on its affine span. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem injOn_affineSpan_of_injOn_convex (a : E →ᵃ[ℝ] F) {C : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (ha : InjOn a C) :
    InjOn a (affineSpan ℝ C) := by
  have heq (x y : E) : a x = a y ↔ a.linear x = a.linear y := by
    have hd (z : E) : a z = a.linear z + a 0 := congrFun a.decomp z
    rw [hd x, hd y, add_right_cancel_iff]
  have hl : InjOn a.linear C := fun x hx y hy h => ha hx hy ((heq x y).mpr h)
  have hspan := a.linear.injOn_affineSpan_of_injOn_convex hC hne hl
  exact fun x hx y hy h => hspan hx hy ((heq x y).mp h)

/-- An affine map injective on a family's convex hull preserves
its affine independence. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem affineIndependent_comp_of_injOn_convexHull {ι : Type*} (a : E →ᵃ[ℝ] F)
    {p : ι → E} (hp : AffineIndependent ℝ p)
    (ha : InjOn a (convexHull ℝ (range p))) : AffineIndependent ℝ (a ∘ p) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact affineIndependent_of_subsingleton ℝ _
  | inr h =>
    have hspan := a.injOn_affineSpan_of_injOn_convex (convex_convexHull ℝ _)
      (range_nonempty p).convexHull ha
    rw [affineSpan_convexHull] at hspan
    exact hp.map_of_injOn_affineSpan a hspan

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AffineOnFaces
section
/-!
# Maps affine on simplicial faces

The elementary piecewise-affine map data used in Hamilton 1976, p. 64,
and Cairns 1940, pp. 797--798. Continuity follows by locally finite pasting
on closed simplices. See M76 derivation 07. No smoothness across faces and
no existence of a subdivision is asserted.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map is affine on each face of a specified complex, with an explicit
continuous affine extension for each face. See Cairns pp. 797--798 and
M76 derivation 07; this property depends on the specified triangulation. -/
def AffineOnFaces (K : SimplicialComplex ℝ E) (f : E → F) : Prop :=
  ∀ s ∈ K.faces, ∃ a : E →ᴬ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E))

variable {K L : SimplicialComplex ℝ E} {f g : E → F}

/-- A globally affine map is affine on every face of every complex.
See M76 derivation 07. -/
theorem affineOnFaces_affine (K : SimplicialComplex ℝ E) (a : E →ᴬ[ℝ] F) :
    K.AffineOnFaces a :=
  fun _ _ => ⟨a, fun _ _ => rfl⟩

/-- The property depends only on values on the carrier.
See M76 derivation 07, including the total-function semantics. -/
theorem AffineOnFaces.congr (hf : K.AffineOnFaces f) (hfg : EqOn f g K.space) :
    K.AffineOnFaces g := by
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs
  exact ⟨a, fun _ hx => (hfg (convexHull_subset_space hs hx)).symm.trans (ha hx)⟩

/-- Affine behavior is preserved when every new face lies in an old one.
This includes restriction and subdivision; see M76 derivation 07. -/
theorem AffineOnFaces.of_face_containment (hf : K.AffineOnFaces f)
    (hLK : ∀ s ∈ L.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) : L.AffineOnFaces f := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hLK s hs
  obtain ⟨a, ha⟩ := hf t ht
  exact ⟨a, fun _ hx => ha (hst hx)⟩

/-- Postcomposition with a globally affine map preserves affine behavior on
the same faces. See M76 derivation 07. -/
theorem AffineOnFaces.postcomp (hf : K.AffineOnFaces f) (b : F →ᴬ[ℝ] G) :
    K.AffineOnFaces (b ∘ f) := by
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs
  exact ⟨b.comp a, fun _ hx => congrArg b (ha hx)⟩

/-- A map affine on the faces of a locally finite complex is continuous on
its carrier. See Hamilton's locally finite triangulations and M76 derivation 07. -/
theorem AffineOnFaces.continuousOn_of_locallyFinite (hf : K.AffineOnFaces f)
    (hlocal : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    ContinuousOn f K.space := by
  have hcont : ContinuousOn f (⋃ s : K.faces, convexHull ℝ (s.val : Set E)) := by
    apply hlocal.continuousOn_iUnion
    · intro s
      exact s.val.finite_toSet.isClosed_convexHull ℝ
    · intro s
      obtain ⟨a, ha⟩ := hf s.val s.property
      exact a.continuous.continuousOn.congr ha
  simpa only [space, iUnion_subtype] using hcont

/-- A map affine on the faces of a finite complex is continuous on its carrier.
See Cairns' finite polyhedral pieces and M76 derivation 07. -/
theorem AffineOnFaces.continuousOn (hf : K.AffineOnFaces f) (hfinite : K.faces.Finite) :
    ContinuousOn f K.space := by
  let := hfinite.fintype
  exact hf.continuousOn_of_locallyFinite (locallyFinite_of_finite _)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AffineFaceMaps
section
/-!
# Images and aligned compositions of face-affine maps

A map affine on each face takes that face onto the convex hull of the vertex
images. When the source and target faces align, face-affine maps compose on
the same source complex. These are the elementary PL calculations used in
Hamilton 1976, p. 64, and Cairns 1940, pp. 797--798. See M76 derivation 08.
Existence of a subdivision for unaligned maps is a separate obligation.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
  {f : E → F} {g : F → G}

/-- The image of a simplex under a face-affine map is the convex hull of its
vertex images. See Cairns pp. 797--798 and M76 derivation 08. -/
theorem AffineOnFaces.image_convexHull (hf : K.AffineOnFaces f)
    {s : Finset E} (hs : s ∈ K.faces) :
    f '' convexHull ℝ (s : Set E) = convexHull ℝ (f '' (s : Set E)) := by
  obtain ⟨a, ha⟩ := hf s hs
  have hav : EqOn f a (s : Set E) := ha.mono (subset_convexHull ℝ _)
  calc
    f '' convexHull ℝ (s : Set E) = a '' convexHull ℝ (s : Set E) := ha.image_eq
    _ = convexHull ℝ (a '' (s : Set E)) := a.toAffineMap.image_convexHull _
    _ = convexHull ℝ (f '' (s : Set E)) := congrArg (convexHull ℝ) hav.image_eq.symm

/-- Containment of vertex images implies containment of the whole simplex
image in the corresponding convex hull. See M76 derivation 08. -/
theorem AffineOnFaces.mapsTo_convexHull (hf : K.AffineOnFaces f)
    {s : Finset E} (hs : s ∈ K.faces) {t : Set F} (hst : f '' (s : Set E) ⊆ t) :
    MapsTo f (convexHull ℝ (s : Set E)) (convexHull ℝ t) := by
  intro x hx
  apply convexHull_mono hst
  rw [← hf.image_convexHull hs]
  exact mem_image_of_mem f hx

/-- A face-affine map sending each set of vertices into a target face maps
the entire source carrier into the target carrier. See M76 derivation 08. -/
theorem AffineOnFaces.mapsTo_space (hf : K.AffineOnFaces f)
    (hfaces : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    MapsTo f K.space L.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := hfaces s hs
  exact convexHull_subset_space ht (hf.mapsTo_convexHull hs hst hxs)

/-- Face-affine maps compose on the same source faces when each source face
maps into one target face. The alignment premise is explicit; see M76
derivation 08 and the PL maps of Hamilton p. 64. -/
theorem AffineOnFaces.comp_of_face_images (hf : K.AffineOnFaces f)
    (hg : L.AffineOnFaces g)
    (hfaces : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    K.AffineOnFaces (g ∘ f) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hfaces s hs
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg t ht
  refine ⟨b.comp a, fun x hx => ?_⟩
  exact (hb (hf.mapsTo_convexHull hs hst hx)).trans (congrArg b (ha hx))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialEmbeddedAffineImage
section
/-!
# Geometric images of carrier-injective face-affine maps

Facewise affine embeddings and carrier injectivity preserve the
geometric simplicial intersection law. See Hudson 1969,
pp. 15--17 and M76 derivation 77.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- Carrier injectivity and facewise affineness preserve independent
image faces. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem AffineOnFaces.affineIndependent_image_face (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ ((↑) : ↥(f '' (s : Set E)) → F) := by
  obtain ⟨a, ha⟩ := hf s hs
  have hinja : InjOn a.toAffineMap (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hinj (K.convexHull_subset_space hs hx) (K.convexHull_subset_space hs hy)
      ((ha hx).trans (hxy.trans (ha hy).symm))
  have hrange : range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have h := a.toAffineMap.affineIndependent_comp_of_injOn_convexHull
    (p := ((↑) : s → E)) (K.indep hs) (by rwa [hrange])
  have he : a.toAffineMap ∘ ((↑) : s → E) = f ∘ ((↑) : s → E) := by
    funext v
    exact (ha (subset_convexHull ℝ _ v.property)).symm
  rw [he] at h
  have hr : range (f ∘ ((↑) : s → E)) = f '' (s : Set E) := by ext y; simp
  have h' := h.range
  change AffineIndependent ℝ ((↑) : range (f ∘ ((↑) : s → E)) → F) at h'
  rwa [hr] at h'

/-- The geometric image complex of a map affine on faces and
injective on the carrier. See Hudson pp. 15--17 and M76 derivation 77. -/
noncomputable def AffineOnFaces.embeddedImage (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map f with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    change AffineIndependent ℝ ((↑) : ↥((s.image f : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact hf.affineIndependent_image_face hinj hs
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ y ⟨hys, hyt⟩
    simp only [Finset.coe_image] at hys hyt ⊢
    rw [← hf.image_convexHull hs] at hys
    rw [← hf.image_convexHull ht] at hyt
    obtain ⟨x, hx, hxy⟩ := hys
    obtain ⟨z, hz, hzy⟩ := hyt
    have he : x = z := hinj (K.convexHull_subset_space hs hx)
      (K.convexHull_subset_space ht hz) (hxy.trans hzy.symm)
    have hxi := K.inter_subset_convexHull hs ht ⟨hx, he.symm ▸ hz⟩
    have hsint : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, by simpa using hxi⟩))
    have hyi : y ∈ convexHull ℝ (f '' ((s : Set E) ∩ t)) := by
      rw [← Finset.coe_inter, ← hf.image_convexHull hsint]
      exact ⟨x, by simpa using hxi, hxy⟩
    exact convexHull_mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨mem_image_of_mem f hv.1, mem_image_of_mem f hv.2⟩) hyi

/-- Embedded image faces are exactly the finite vertex images.
See Hudson pp. 15--17 and M76 derivation 77. -/
theorem AffineOnFaces.embeddedImage_faces [DecidableEq F] (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) :
    (hf.embeddedImage hinj).faces = (fun s : Finset E => s.image f) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) f s) '' K.faces = _
  congr 1
  funext s
  ext y
  simp only [Finset.mem_image]

/-- The embedded image complex has exactly the function's carrier
image. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem AffineOnFaces.embeddedImage_space (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) : (hf.embeddedImage hinj).space = f '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [hf.embeddedImage_faces hinj] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← hf.image_convexHull hs] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image f)
      (show s.image f ∈ (hf.embeddedImage hinj).faces from
        (hf.embeddedImage_faces hinj) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← hf.image_convexHull hs]
    exact mem_image_of_mem f hxs

/-- The geometric image of a finite face-affine embedding is
finite. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem AffineOnFaces.embeddedImage_finite (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) : (hf.embeddedImage hinj).faces.Finite := by
  classical
  rw [hf.embeddedImage_faces hinj]
  exact hK.image _

/-- Actual image vertices are exactly the images of actual source
vertices. See Hudson pp. 15--17 and M76 derivations 77--78. -/
theorem AffineOnFaces.embeddedImage_vertices (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) : (hf.embeddedImage hinj).vertices = f '' K.vertices := by
  classical
  ext y
  constructor
  · intro hy
    have hface : {y} ∈ (hf.embeddedImage hinj).faces := hy
    rw [hf.embeddedImage_faces hinj] at hface
    obtain ⟨s, hs, he⟩ := hface
    have heSet : f '' (s : Set E) = {y} := by
      simpa only [Finset.coe_image, Finset.coe_singleton] using
        congrArg (fun t : Finset F => (t : Set F)) he
    have hymem : y ∈ f '' (s : Set E) := by rw [heSet]; simp
    obtain ⟨x, hx, hxy⟩ := hymem
    exact ⟨x, K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty x), hxy⟩
  · rintro ⟨x, hx, rfl⟩
    change {f x} ∈ (hf.embeddedImage hinj).faces
    rw [hf.embeddedImage_faces hinj]
    exact ⟨{x}, hx, by simp⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineInterpolation
section
/-!
# Continuous affine interpolation at independent points

Prescribed values on an affinely independent set in a finite-dimensional
normed vector space extend to a continuous affine map. This supplies the
simplex inverse maps used in Hamilton 1976, pp. 64, 69, and Cairns 1940,
pp. 797--798. See M76 derivation 09 for the argument and hypotheses.
-/

set_option autoImplicit false

open Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Values on an affinely independent set have a continuous affine extension
over a complete field when the domain is finite-dimensional. See M76 derivation 09, the simplex
maps of Hamilton p. 64, and Cairns pp. 797--798. -/
theorem AffineIndependent.exists_continuousAffineMap_eqOn {s : Set E}
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (f : E → F) :
    ∃ a : E →ᴬ[𝕜] F, EqOn a f s := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t 𝕜 E := ⟨Subtype.val, ht, by simpa using hspan⟩
  let : Finite t := b.finite
  let : Fintype t := Fintype.ofFinite t
  let a : E →ᵃ[𝕜] F :=
    (Fintype.linearCombination 𝕜 (fun i : t => f i)).toAffineMap.comp b.coords
  refine ⟨⟨a, a.continuous_of_finiteDimensional⟩, ?_⟩
  intro x hx
  have hbx : b ⟨x, hst hx⟩ = x := rfl
  change (Fintype.linearCombination 𝕜 (fun i : t => f i)) (b.coords x) = f x
  rw [← hbx, Fintype.linearCombination_apply]
  simp [AffineBasis.coords_apply, AffineBasis.coord_apply]
  rfl
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AffineFaceInverse
section
/-!
# Affine inverses on matching simplicial faces

A left inverse of a face-affine map is affine on target faces that are
exactly images of source faces. This is the algebraic inverse step for the
PL homeomorphisms in Hamilton 1976, pp. 64, 69, and Cairns 1940,
pp. 797--798. See M76 derivation 09.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
  {f : E → F} {g : F → E}

/-- A left inverse is affine on matching target faces. Exact vertex images
ensure coverage of each target simplex; see M76 derivation 09 and the
PL homeomorphisms of Hamilton p. 64 and Cairns pp. 797--798. -/
theorem AffineOnFaces.inverse_of_face_images (hf : K.AffineOnFaces f)
    (hleft : LeftInvOn g f K.space)
    (hfaces : ∀ t ∈ L.faces, ∃ s ∈ K.faces, f '' (s : Set E) = (t : Set F)) :
    L.AffineOnFaces g := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := hfaces t ht
  obtain ⟨a, ha⟩ := (L.indep ht).exists_continuousAffineMap_eqOn g
  obtain ⟨b, hb⟩ := hf s hs
  have hab : EqOn (a.toAffineMap.comp b.toAffineMap) (AffineMap.id ℝ E) (s : Set E) := by
    intro x hx
    change a (b x) = x
    rw [← hb (subset_convexHull ℝ _ hx)]
    exact (ha (hst ▸ mem_image_of_mem f hx)).trans (hleft (K.subset_space hs hx))
  have hab' := AffineMap.eqOn_affineSpan hab
  refine ⟨a, fun y hy => ?_⟩
  have hy' : y ∈ f '' convexHull ℝ (s : Set E) := by
    rw [hf.image_convexHull hs, hst]
    exact hy
  obtain ⟨x, hx, rfl⟩ := hy'
  have heq : a (f x) = x := by
    rw [hb hx]
    exact hab' (convexHull_subset_affineSpan _ hx)
  exact (hleft (convexHull_subset_space hs hx)).trans heq.symm

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedronMaps
section
/-!
# Homeomorphisms from finite polyhedron maps

A finite complex has compact carrier. An injective map affine on its faces
therefore identifies that carrier homeomorphically with its image. This is
the topological component of the PL maps in Hamilton 1976, pp. 64, 69, and
Cairns 1940, pp. 797--798. See M76 derivation 08. No claim about an affine
or PL inverse is made here.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The carrier of a finite geometric complex is compact.
See Hamilton p. 69 and M76 derivation 08. -/
theorem isCompact_space_of_finite (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

variable {K : SimplicialComplex ℝ E} {f : E → F}

/-- An injective map affine on the faces of a finite complex is a homeomorphism
onto its image, with the subspace topologies. See M76 derivation 08. -/
noncomputable def AffineOnFaces.homeomorphImage (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) (hinj : InjOn f K.space) : K.space ≃ₜ f '' K.space := by
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp (isCompact_space_of_finite K hK)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn f K.space hinj)
    ((hf.continuousOn hK).domRestrict.subtype_mk _)

/-- The induced homeomorphism has the original function as its forward map.
See M76 derivation 08. -/
theorem AffineOnFaces.homeomorphImage_apply (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) (hinj : InjOn f K.space) (x : K.space) :
    (hf.homeomorphImage hK hinj x : F) = f x := rfl

/-- A face-affine bijection from a finite complex to a prescribed subset is
a homeomorphism for the subspace topology. See M76 derivation 08. -/
noncomputable def AffineOnFaces.homeomorphOfBijOn (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) {S : Set F} (hbij : BijOn f K.space S) : K.space ≃ₜ S :=
  (hf.homeomorphImage hK hbij.injOn).trans (Homeomorph.setCongr hbij.image_eq)

/-- The homeomorphism onto a prescribed target agrees with the original map.
See M76 derivation 08. -/
theorem AffineOnFaces.homeomorphOfBijOn_apply (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) {S : Set F} (hbij : BijOn f K.space S) (x : K.space) :
    (hf.homeomorphOfBijOn hK hbij x : F) = f x := rfl

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.EmbeddedAffineHomeomorph
section
/-!
# Polyhedral homeomorphisms to geometric embedding images

The carrier-image homeomorphism takes values in the actual image
complex, and its inverse has affine formulas on the image faces.
See Hudson 1969, pp. 15--17 and M76 derivation 77.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- A finite face-affine embedding identifies the original carrier
with the carrier of its geometric image complex. See Hudson
pp. 15--17 and M76 derivation 77. -/
noncomputable def AffineOnFaces.embeddedHomeomorph (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) :
    K.space ≃ₜ (hf.embeddedImage hinj).space :=
  (hf.homeomorphImage hK hinj).trans (Homeomorph.setCongr (hf.embeddedImage_space hinj).symm)

/-- The embedded carrier homeomorphism evaluates by the given
face-affine map. See Hudson pp. 15--17 and M76 derivation 77. -/
theorem AffineOnFaces.embeddedHomeomorph_apply (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) (x : K.space) :
    (hf.embeddedHomeomorph hinj hK x : F) = f x := rfl

/-- The inverse carrier homeomorphism agrees with the inverse
restricted to the original carrier. See Hudson pp. 15--17 and
M76 derivation 77. -/
theorem AffineOnFaces.embeddedHomeomorph_symm_apply (hf : K.AffineOnFaces f)
    (hinj : InjOn f K.space) (hK : K.faces.Finite) (y : (hf.embeddedImage hinj).space) :
    ((hf.embeddedHomeomorph hinj hK).symm y : E) = Function.invFunOn f K.space (y : F) := by
  let e := hf.embeddedHomeomorph hinj hK
  have he : f (e.symm y) = (y : F) := congrArg Subtype.val (e.apply_symm_apply y)
  have hleft := hinj.leftInvOn_invFunOn (e.symm y).property
  rw [he] at hleft
  exact hleft.symm

/-- Any carrier left inverse is affine on the image faces.
See Hudson pp. 15--17 and M76 derivations 09, 77. -/
theorem AffineOnFaces.inverse_on_embeddedImage [FiniteDimensional ℝ F]
    (hf : K.AffineOnFaces f) (hinj : InjOn f K.space) {g : F → E}
    (hleft : LeftInvOn g f K.space) : (hf.embeddedImage hinj).AffineOnFaces g := by
  classical
  apply hf.inverse_of_face_images hleft
  intro t ht
  rw [hf.embeddedImage_faces hinj] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact ⟨s, hs, Finset.coe_image.symm⟩

/-- The carrier inverse of a face-affine embedding is face-affine
on its actual image complex. See Hudson pp. 15--17 and
M76 derivation 77. -/
theorem AffineOnFaces.invFunOn_embeddedImage [FiniteDimensional ℝ F]
    (hf : K.AffineOnFaces f) (hinj : InjOn f K.space) :
    (hf.embeddedImage hinj).AffineOnFaces (Function.invFunOn f K.space) :=
  hf.inverse_on_embeddedImage hinj hinj.leftInvOn_invFunOn

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.SimplicialSubdivision
section
/-!
# Subdivisions of geometric simplicial complexes

A subdivision has the same carrier and every fine simplex lies
inside a coarse simplex. See Hudson 1969, Chapter 1, Section 2,
p. 5, Hamilton 1976, pp. 68--69 and M76 derivation 73.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first complex subdivides the second when their carriers
agree and its simplices refine the latter's simplices. This is
Hudson's definition, p. 5; see M76 derivation 73. -/
structure IsSubdivision (K L : SimplicialComplex ℝ E) : Prop where
  /-- Subdivision preserves the carrier; Hudson p. 5. -/
  space_eq : K.space = L.space
  /-- Every fine simplex is contained in a coarse simplex; Hudson p. 5. -/
  face_subset : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)

/-- A complex is a subdivision of itself. See Hudson p. 5
and M76 derivation 73. -/
theorem IsSubdivision.refl (K : SimplicialComplex ℝ E) : K.IsSubdivision K :=
  ⟨rfl, fun s hs => ⟨s, hs, Subset.rfl⟩⟩

/-- Successive subdivisions compose. See Hudson p. 5 and
M76 derivation 73. -/
theorem IsSubdivision.trans {K L N : SimplicialComplex ℝ E}
    (hKL : K.IsSubdivision L) (hLN : L.IsSubdivision N) : K.IsSubdivision N := by
  refine ⟨hKL.space_eq.trans hLN.space_eq, fun s hs => ?_⟩
  obtain ⟨t, ht, hst⟩ := hKL.face_subset s hs
  obtain ⟨u, hu, htu⟩ := hLN.face_subset t ht
  exact ⟨u, hu, hst.trans htu⟩

/-- A subdivision preserves every coarse face-affine formula.
See Hudson p. 5, Hamilton pp. 68--69 and M76 derivation 73. -/
theorem IsSubdivision.affineOnFaces {K L : SimplicialComplex ℝ E}
    (hKL : K.IsSubdivision L) {f : E → F} (hf : L.AffineOnFaces f) : K.AffineOnFaces f :=
  hf.of_face_containment hKL.face_subset

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialEmbeddedLinearImage
section
/-!
# Geometric images under carrier-injective linear maps

Carrier injectivity suffices to preserve affine independence of each
simplex and the exact intersection law. The image carrier and faces
are exactly their geometric linear images. See Cairns 1940,
pp. 804--806 and M76 derivation 70.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
private theorem image_convexHull_linear (Q : E →L[ℝ] F) (s : Set E) :
    Q '' convexHull ℝ s = convexHull ℝ (Q '' s) := by
  simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
    Q.toLinearMap.toAffineMap.image_convexHull s

/-- A linear map injective on the carrier sends each face to
an affine-independent face. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem affineIndependent_image_face (Q : E →L[ℝ] F) (hinj : InjOn Q K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ ((↑) : ↥(Q '' (s : Set E)) → F) := by
  have hrange : range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have h := Q.toLinearMap.affineIndependent_comp_of_injOn_convexHull (K.indep hs)
    (by simpa only [hrange, ContinuousLinearMap.coe_coe] using
      hinj.mono (K.convexHull_subset_space hs))
  have he : range (Q ∘ ((↑) : s → E)) = Q '' (s : Set E) := by
    ext y
    simp
  have h' := h.range
  change AffineIndependent ℝ ((↑) : range (Q ∘ ((↑) : s → E)) → F) at h'
  rw [he] at h'
  exact h'

/-- The geometric linear image of a complex embedded on its
carrier. No global independence of position vectors or ambient
injectivity is assumed. See Cairns pp. 804--806 and M76 derivation 70. -/
noncomputable def embeddedLinearImage (K : SimplicialComplex ℝ E)
    (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map Q with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    change AffineIndependent ℝ ((↑) : ↥((s.image Q : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact K.affineIndependent_image_face Q hinj hs
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hxs, hxt⟩
    simp only [Finset.coe_image] at hxs hxt ⊢
    rw [← image_convexHull_linear] at hxs hxt
    obtain ⟨y, hy, hyx⟩ := hxs
    obtain ⟨z, hz, hzx⟩ := hxt
    have he : y = z := hinj (K.convexHull_subset_space hs hy)
      (K.convexHull_subset_space ht hz) (hyx.trans hzx.symm)
    have hyinter := K.inter_subset_convexHull hs ht ⟨hy, he.symm ▸ hz⟩
    have hximage : x ∈ convexHull ℝ (Q '' ((s : Set E) ∩ t)) := by
      rw [← image_convexHull_linear]
      exact ⟨y, hyinter, hyx⟩
    apply convexHull_mono (s := Q '' ((s : Set E) ∩ t)) ?_ hximage
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem Q hv.1, mem_image_of_mem Q hv.2⟩

/-- Image faces are precisely the images of original finite
faces. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem embeddedLinearImage_faces [DecidableEq F]
    (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) :
    (K.embeddedLinearImage Q hinj).faces =
      (fun s : Finset E => s.image Q) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) Q s) '' K.faces = _
  congr 1
  funext s
  ext y
  simp only [Finset.mem_image]

/-- The image-complex carrier is exactly the original carrier's
linear image. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem embeddedLinearImage_space (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) :
    (K.embeddedLinearImage Q hinj).space = Q '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [embeddedLinearImage_faces] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← image_convexHull_linear] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image Q)
      (show s.image Q ∈ (K.embeddedLinearImage Q hinj).faces from
        (embeddedLinearImage_faces Q hinj) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← image_convexHull_linear]
    exact mem_image_of_mem Q hxs

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Polyhedral.FiniteOrderComplex
section
/-!
The standard-coordinate realization of finite chains in a partial order,
with its literal weighted evaluation in a real normed space.
-/

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace Poincare.Topology

noncomputable def finiteOrderComplex (I : Type u) [PartialOrder I] [Fintype I] :
    Geometry.SimplicialComplex Real (I -> Real) := by
  classical
  let A : PreAbstractSimplicialComplex I :=
    { faces := {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        exact ⟨ht, fun i hi j hj => hs.2 i (hts hi) j (hts hj)⟩ }
  refine Geometry.SimplicialComplex.ofAffineIndependent
    (A.map (fun i => Pi.single i (1 : Real))) ?_
  apply (Pi.linearIndependent_single_one I Real).affineIndependent.range.mono
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_coe] at hz
  obtain ⟨t, ⟨s, hs, rfl⟩, hz⟩ := hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨i, rfl⟩

open scoped Classical in
theorem finiteOrderComplex_faces
    (I : Type u) [PartialOrder I] [Fintype I] (t : Finset (I -> Real)) :
    t ∈ (finiteOrderComplex I).faces ↔
      Exists fun s : Finset I => s.Nonempty ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧
        t = s.image (fun i => Pi.single i (1 : Real)) := by
  classical
  change (∃ s : Finset I,
    (s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧
      s.image (fun i => Pi.single i (1 : Real)) = t) ↔ _
  constructor
  · rintro ⟨s, ⟨hs, hc⟩, hst⟩
    exact ⟨s, hs, hc, hst.symm⟩
  · rintro ⟨s, hs, hc, hts⟩
    exact ⟨s, ⟨hs, hc⟩, hts.symm⟩

theorem finiteOrderComplex_finite
    (I : Type u) [PartialOrder I] [Fintype I] :
    (finiteOrderComplex I).faces.Finite := by
  classical
  refine (Set.finite_range (fun s : Finset I =>
    s.image (fun i => Pi.single i (1 : Real)))).subset ?_
  intro t ht
  obtain ⟨s, hs, hc, rfl⟩ := (finiteOrderComplex_faces I t).mp ht
  exact Set.mem_range_self s

theorem finiteOrderComplex_space
    (I : Type u) [PartialOrder I] [Fintype I] (z : I -> Real) :
    z ∈ (finiteOrderComplex I).space ↔
      (forall i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
        (forall i j, z i ≠ 0 -> z j ≠ 0 -> i ≤ j ∨ j ≤ i) := by
  classical
  constructor
  · intro hz
    obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨s, hs, hc, rfl⟩ := (finiteOrderComplex_faces I t).mp ht
    have hsimplex : z ∈ stdSimplex Real I := by
      apply convexHull_min _ (convex_stdSimplex Real I) hzt
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact single_mem_stdSimplex Real i
    have hsupport (i : I) (hi : z i ≠ 0) : i ∈ s := by
      by_contra his
      apply hi
      have hzero : Convex Real {q : I -> Real | q i = 0} := by
        intro a ha b hb c d hc hd hcd
        change c * a i + d * b i = 0
        rw [ha, hb]
        simp
      apply convexHull_min _ hzero hzt
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h => his (h ▸ hj)
      simp only [Set.mem_ofPred_eq, Pi.single_apply, if_neg hij]
    exact ⟨hsimplex.1, hsimplex.2,
      fun i j hi hj => hc i (hsupport i hi) j (hsupport j hj)⟩
  · rintro ⟨hz, hsum, hc⟩
    let s : Finset I := Finset.univ.filter (fun i => z i ≠ 0)
    have hs : s.Nonempty := by
      by_contra hn
      have hz0 : ∀ i, z i = 0 := by
        intro i
        by_contra hi
        exact hn ⟨i, by simp [s, hi]⟩
      simp only [hz0, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    have hsSum : ∑ i ∈ s, z i = 1 := by
      calc
        ∑ i ∈ s, z i = ∑ i, z i := by
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i hi his
          simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using his
        _ = 1 := hsum
    have hvector : ∑ i ∈ s, z i • Pi.single i (1 : Real) = z := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hj : z j = 0
      · simp [s, hj]
      · simp [s, hj]
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.image (fun i => Pi.single i (1 : Real)), ?_, ?_⟩
    · apply (finiteOrderComplex_faces I _).mpr
      refine ⟨s, hs, ?_, rfl⟩
      intro i hi j hj
      exact hc i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    · rw [← hvector, ← Finset.centerMass_eq_of_sum_1 _ _ hsSum]
      apply Finset.centerMass_mem_convexHull
      · exact fun i hi => hz i
      · rw [hsSum]
        exact zero_lt_one
      · intro i hi
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem finiteOrderComplex_dimension
    (I : Type u) [PartialOrder I] [Fintype I]
    (r : I -> Nat) (hr : StrictMono r) (a b : Nat)
    (hb : forall i, a ≤ r i ∧ r i ≤ b) :
    ∀ t ∈ (finiteOrderComplex I).faces, t.card ≤ b + 1 - a := by
  classical
  intro t ht
  obtain ⟨s, hs, hc, rfl⟩ := (finiteOrderComplex_faces I t).mp ht
  have hinj : Set.InjOn r (s : Set I) := by
    intro i hi j hj hij
    rcases hc i hi j hj with hle | hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exact ((ne_of_lt (hr hlt)) hij).elim
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq.symm
      · exact ((ne_of_lt (hr hlt)) hij.symm).elim
  calc
    (s.image (fun i => Pi.single i (1 : Real))).card = s.card :=
      Finset.card_image_of_injective s (Pi.linearIndependent_single_one I Real).injective
    _ = (s.image r).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (Finset.Icc a b).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr (hb i)
    _ = b + 1 - a := Nat.card_Icc a b

noncomputable def finiteOrderComplexMap
    (I : Type u) [PartialOrder I] [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace Real E] (c : I -> E) :
    C((finiteOrderComplex I).space, E) where
  toFun z := ∑ i, z.val i • c i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

theorem finiteOrderComplexMap_apply
    (I : Type u) [PartialOrder I] [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace Real E] (c : I -> E)
    (z : (finiteOrderComplex I).space) :
    finiteOrderComplexMap I c z = ∑ i, z.val i • c i := rfl

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Polyhedral.FiniteGeometricCoordinates
section
set_option autoImplicit false

open scoped BigOperators

universe u

namespace Poincare.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]

noncomputable local instance (K : Geometry.SimplicialComplex Real E) :
    DecidableEq (K.vertices → Real) := fun _ _ => Classical.propDecidable _

theorem simplicialComplex_convex_weights_unique
    (K : Geometry.SimplicialComplex Real E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (w w' : E → Real)
    (hw : ∀ v ∈ s, 0 ≤ w v) (hw' : ∀ v ∈ t, 0 ≤ w' v)
    (hwsum : ∑ v ∈ s, w v = 1) (hw'sum : ∑ v ∈ t, w' v = 1)
    (hwzero : ∀ v, v ∉ s → w v = 0) (hw'zero : ∀ v, v ∉ t → w' v = 0)
    (heq : (∑ v ∈ s, w v • v) = ∑ v ∈ t, w' v • v) : w = w' := by
  classical
  let x := ∑ v ∈ s, w v • v
  have hxs : x ∈ convexHull Real (s : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w, hw, hwsum, rfl⟩
  have hxt : x ∈ convexHull Real (t : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w', hw', hw'sum, heq.symm⟩
  have hxi : x ∈ convexHull Real ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  obtain ⟨u, _, husum, hux⟩ := Finset.mem_convexHull'.mp hxi
  let z : E → Real := fun v => if v ∈ s ∩ t then u v else 0
  have hzsum (a : Finset E) (ha : s ∩ t ⊆ a) : ∑ v ∈ a, z v = 1 := by
    calc
      ∑ v ∈ a, z v = ∑ v ∈ s ∩ t, z v := by
        apply (Finset.sum_subset ha _).symm
        intro v _ hv
        simp only [z, if_neg hv]
      _ = ∑ v ∈ s ∩ t, u v := Finset.sum_congr rfl
        (fun v hv => by simp only [z, if_pos hv])
      _ = 1 := husum
  have hzval (a : Finset E) (ha : s ∩ t ⊆ a) : (∑ v ∈ a, z v • v) = x := by
    calc
      ∑ v ∈ a, z v • v = ∑ v ∈ s ∩ t, z v • v := by
        apply (Finset.sum_subset ha _).symm
        intro v _ hv
        simp only [z, if_neg hv, zero_smul]
      _ = ∑ v ∈ s ∩ t, u v • v := Finset.sum_congr rfl
        (fun v hv => by simp only [z, if_pos hv])
      _ = x := hux
  have hsz : ∀ v ∈ s, w v = z v :=
    (K.indep hs).eq_of_sum_eq_sum_subtype
      (hwsum.trans (hzsum s Finset.inter_subset_left).symm)
      (hzval s Finset.inter_subset_left).symm
  have htz : ∀ v ∈ t, w' v = z v :=
    (K.indep ht).eq_of_sum_eq_sum_subtype
      (hw'sum.trans (hzsum t Finset.inter_subset_right).symm)
      (heq.symm.trans (hzval t Finset.inter_subset_right).symm)
  funext v
  have hzoff (a : Finset E) (ha : s ∩ t ⊆ a) (hv : v ∉ a) : z v = 0 := by
    simp only [z, if_neg (fun h => hv (ha h))]
  have hvw : w v = z v := by
    by_cases hv : v ∈ s
    · exact hsz v hv
    · exact (hwzero v hv).trans (hzoff s Finset.inter_subset_left hv).symm
  have hvw' : w' v = z v := by
    by_cases hv : v ∈ t
    · exact htz v hv
    · exact (hw'zero v hv).trans (hzoff t Finset.inter_subset_right hv).symm
  exact hvw.trans hvw'.symm

theorem finite_simplicialComplex_vertices
    (K : Geometry.SimplicialComplex Real E) (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [K.vertices_eq]
  exact hK.biUnion (fun s _ => s.finite_toSet)

noncomputable def finiteGeometricCoordinates (K : Geometry.SimplicialComplex Real E) :
    Geometry.SimplicialComplex Real (K.vertices → Real) := by
  classical
  let A : PreAbstractSimplicialComplex K.vertices :=
    { faces := {s | s.image Subtype.val ∈ K.faces}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨Finset.image_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
        intro t hts ht
        exact K.down_closed hs (Finset.image_subset_image hts) (Finset.image_nonempty.mpr ht) }
  refine Geometry.SimplicialComplex.ofAffineIndependent
    (A.map (fun v => Pi.single v (1 : Real))) ?_
  apply (Pi.linearIndependent_single_one K.vertices Real).affineIndependent.range.mono
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_coe] at hz
  obtain ⟨t, ⟨s, hs, rfl⟩, hz⟩ := hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨v, rfl⟩

open scoped Classical in
theorem finiteGeometricCoordinates_faces
    (K : Geometry.SimplicialComplex Real E) (t : Finset (K.vertices → Real)) :
    t ∈ (finiteGeometricCoordinates K).faces ↔
      ∃ s : Finset K.vertices, s.image Subtype.val ∈ K.faces ∧
        t = s.image (fun v => Pi.single v (1 : Real)) := by
  classical
  change (∃ s : Finset K.vertices, s.image Subtype.val ∈ K.faces ∧
    s.image (fun v => Pi.single v (1 : Real)) = t) ↔ _
  exact ⟨fun ⟨s, hs, hst⟩ => ⟨s, hs, hst.symm⟩,
    fun ⟨s, hs, hts⟩ => ⟨s, hs, hts.symm⟩⟩

theorem finiteGeometricCoordinates_finite
    (K : Geometry.SimplicialComplex Real E) [Finite K.vertices] :
    (finiteGeometricCoordinates K).faces.Finite := by
  classical
  let := Fintype.ofFinite K.vertices
  refine (Set.finite_range (fun s : Finset K.vertices =>
    s.image (fun v => Pi.single v (1 : Real)))).subset ?_
  intro t ht
  obtain ⟨s, hs, rfl⟩ := (finiteGeometricCoordinates_faces K t).mp ht
  exact Set.mem_range_self s

open scoped Classical in
theorem finiteGeometricCoordinates_space
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices]
    (z : K.vertices → Real) :
    z ∈ (finiteGeometricCoordinates K).space ↔
      (∀ v, 0 ≤ z v) ∧ (∑ v, z v) = 1 ∧
        ∃ s : Finset K.vertices, s.image Subtype.val ∈ K.faces ∧
          ∀ v, z v ≠ 0 → v ∈ s := by
  classical
  constructor
  · intro hz
    obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨s, hs, rfl⟩ := (finiteGeometricCoordinates_faces K t).mp ht
    have hsimplex : z ∈ stdSimplex Real K.vertices := by
      apply convexHull_min _ (convex_stdSimplex Real K.vertices) hzt
      intro q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
      exact single_mem_stdSimplex Real v
    refine ⟨hsimplex.1, hsimplex.2, s, hs, ?_⟩
    intro v hv
    by_contra hvs
    apply hv
    have hzero : Convex Real {q : K.vertices → Real | q v = 0} := by
      intro a ha b hb c d hc hd hcd
      change c * a v + d * b v = 0
      rw [ha, hb]
      simp
    apply convexHull_min _ hzero hzt
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have hvw : v ≠ w := fun h => hvs (h ▸ hw)
    simp only [Set.mem_ofPred_eq, Pi.single_apply, if_neg hvw]
  · rintro ⟨hz, hsum, s, hs, hsupport⟩
    have hszero (v : K.vertices) (hv : v ∉ s) : z v = 0 :=
      by_contra fun h => hv (hsupport v h)
    have hsSum : ∑ v ∈ s, z v = 1 := by
      calc
        ∑ v ∈ s, z v = ∑ v, z v :=
          Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hszero v hv)
        _ = 1 := hsum
    have hvector : ∑ v ∈ s, z v • Pi.single v (1 : Real) = z := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hw : w ∈ s
      · simp [hw]
      · simp [hw, hszero w hw]
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.image (fun v => Pi.single v (1 : Real)),
      (finiteGeometricCoordinates_faces K _).mpr ⟨s, hs, rfl⟩, ?_⟩
    rw [← hvector, ← Finset.centerMass_eq_of_sum_1 _ _ hsSum]
    apply Finset.centerMass_mem_convexHull
    · exact fun v _ => hz v
    · rw [hsSum]
      exact zero_lt_one
    · intro v hv
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

noncomputable def geometricVertexWeights
    (K : Geometry.SimplicialComplex Real E) (z : K.vertices → Real) (x : E) : Real := by
  classical
  exact if hx : x ∈ K.vertices then z ⟨x, hx⟩ else 0

theorem geometricVertexWeights_apply
    (K : Geometry.SimplicialComplex Real E) (z : K.vertices → Real) (v : K.vertices) :
    geometricVertexWeights K z v.val = z v := by
  simp only [geometricVertexWeights, dif_pos v.property]

open scoped Classical in
theorem geometricVertexWeights_sum
    (K : Geometry.SimplicialComplex Real E) (z : K.vertices → Real)
    (s : Finset K.vertices) :
    (∑ x ∈ s.image Subtype.val, geometricVertexWeights K z x) = ∑ v ∈ s, z v := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
  exact Finset.sum_congr rfl (fun v _ => geometricVertexWeights_apply K z v)

open scoped Classical in
theorem geometricVertexWeights_sum_smul
    (K : Geometry.SimplicialComplex Real E) (z : K.vertices → Real)
    (s : Finset K.vertices) :
    (∑ x ∈ s.image Subtype.val, geometricVertexWeights K z x • x) =
      ∑ v ∈ s, z v • v.val := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
  exact Finset.sum_congr rfl (fun v _ => by rw [geometricVertexWeights_apply])

open scoped Classical in
theorem geometricVertexWeights_support
    (K : Geometry.SimplicialComplex Real E) (z : K.vertices → Real)
    (s : Finset K.vertices) (hs : ∀ v, z v ≠ 0 → v ∈ s) :
    ∀ x, x ∉ s.image Subtype.val → geometricVertexWeights K z x = 0 := by
  classical
  intro x hx
  unfold geometricVertexWeights
  split_ifs with hv
  · by_contra hz
    exact hx (Finset.mem_image.mpr ⟨⟨x, hv⟩, hs ⟨x, hv⟩ hz, rfl⟩)
  · rfl

noncomputable def finiteGeometricEvaluation
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices] :
    C((finiteGeometricCoordinates K).space, E) where
  toFun z := ∑ v, z.val v • v.val
  continuous_toFun := continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const

theorem finiteGeometricEvaluation_injective
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices] :
    Function.Injective (finiteGeometricEvaluation K) := by
  classical
  intro z z' heq
  obtain ⟨hz, hzsum, s, hs, hsz⟩ := (finiteGeometricCoordinates_space K z.val).mp z.property
  obtain ⟨hz', hz'sum, t, ht, htz⟩ := (finiteGeometricCoordinates_space K z'.val).mp z'.property
  have hsum (a : Finset K.vertices) (y : K.vertices → Real)
      (hy : ∀ v, y v ≠ 0 → v ∈ a) : ∑ v ∈ a, y v = ∑ v, y v :=
    Finset.sum_subset (Finset.subset_univ a) (fun v _ hv =>
      by_contra fun hn => hv (hy v hn))
  have hval (a : Finset K.vertices) (y : K.vertices → Real)
      (hy : ∀ v, y v ≠ 0 → v ∈ a) : (∑ v ∈ a, y v • v.val) = ∑ v, y v • v.val := by
    apply Finset.sum_subset (Finset.subset_univ a)
    intro v _ hv
    have hzero : y v = 0 := by_contra fun hn => hv (hy v hn)
    rw [hzero, zero_smul]
  have hweights := simplicialComplex_convex_weights_unique K hs ht
    (geometricVertexWeights K z.val) (geometricVertexWeights K z'.val)
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [geometricVertexWeights_apply]
      exact hz v)
    (by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      rw [geometricVertexWeights_apply]
      exact hz' v)
    (by rw [geometricVertexWeights_sum, hsum s z.val hsz, hzsum])
    (by rw [geometricVertexWeights_sum, hsum t z'.val htz, hz'sum])
    (geometricVertexWeights_support K z.val s hsz)
    (geometricVertexWeights_support K z'.val t htz)
    (by
      rw [geometricVertexWeights_sum_smul, geometricVertexWeights_sum_smul,
        hval s z.val hsz, hval t z'.val htz]
      exact heq)
  apply Subtype.ext
  funext v
  have h := congrArg (fun w : E → Real => w v.val) hweights
  simpa only [geometricVertexWeights_apply] using h

theorem finiteGeometricEvaluation_mem
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices]
    (z : (finiteGeometricCoordinates K).space) : finiteGeometricEvaluation K z ∈ K.space := by
  classical
  obtain ⟨hz, hsum, s, hs, hsupport⟩ :=
    (finiteGeometricCoordinates_space K z.val).mp z.property
  apply Geometry.SimplicialComplex.mem_space_iff.mpr
  refine ⟨s.image Subtype.val, hs, ?_⟩
  apply Finset.mem_convexHull'.mpr
  refine ⟨geometricVertexWeights K z.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [geometricVertexWeights_apply]
    exact hz v
  · rw [geometricVertexWeights_sum]
    calc
      ∑ v ∈ s, z.val v = ∑ v, z.val v :=
        Finset.sum_subset (Finset.subset_univ s) (fun v _ hv =>
          by_contra fun hn => hv (hsupport v hn))
      _ = 1 := hsum
  · rw [geometricVertexWeights_sum_smul]
    apply Finset.sum_subset (Finset.subset_univ s)
    intro v _ hv
    have hzero : z.val v = 0 := by_contra fun hn => hv (hsupport v hn)
    rw [hzero, zero_smul]

theorem finiteGeometricEvaluation_surjective
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices]
    (x : E) (hx : x ∈ K.space) : ∃ z, finiteGeometricEvaluation K z = x := by
  classical
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨w, hw, hwsum, hwx⟩ := Finset.mem_convexHull'.mp hxs
  have hsvertices (y : E) (hy : y ∈ s) : y ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr hy) (Finset.singleton_nonempty y)
  let t : Finset K.vertices := Finset.univ.filter (fun v => v.val ∈ s)
  have htv (v : K.vertices) : v ∈ t ↔ v.val ∈ s := by simp [t]
  have htimage : t.image Subtype.val = s := by
    ext y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact (htv v).mp hv
    · intro hy
      exact Finset.mem_image.mpr ⟨⟨y, hsvertices y hy⟩, (htv _).mpr hy, rfl⟩
  let z : K.vertices → Real := fun v => if v.val ∈ s then w v.val else 0
  have hzsupport (v : K.vertices) (hv : z v ≠ 0) : v ∈ t := by
    apply (htv v).mpr
    by_contra hvs
    exact hv (if_neg hvs)
  have hzval (v : K.vertices) (hv : v ∈ t) : z v = w v.val := if_pos ((htv v).mp hv)
  have hsum : ∑ v, z v = 1 := by
    calc
      ∑ v, z v = ∑ v ∈ t, z v := by
        apply (Finset.sum_subset (Finset.subset_univ t) _).symm
        intro v _ hv
        exact by_contra fun hn => hv (hzsupport v hn)
      _ = ∑ v ∈ t, w v.val := Finset.sum_congr rfl hzval
      _ = ∑ y ∈ s, w y := by
        rw [← htimage, Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
      _ = 1 := hwsum
  have hz : z ∈ (finiteGeometricCoordinates K).space := by
    apply (finiteGeometricCoordinates_space K z).mpr
    refine ⟨?_, hsum, t, ?_, hzsupport⟩
    · intro v
      dsimp [z]
      split_ifs with hv
      · exact hw v.val hv
      · exact le_refl _
    · rw [htimage]
      exact hs
  refine ⟨⟨z, hz⟩, ?_⟩
  change (∑ v, z v • v.val) = x
  calc
    ∑ v, z v • v.val = ∑ v ∈ t, z v • v.val := by
      apply (Finset.sum_subset (Finset.subset_univ t) _).symm
      intro v _ hv
      have hzero : z v = 0 := by_contra fun hn => hv (hzsupport v hn)
      rw [hzero, zero_smul]
    _ = ∑ v ∈ t, w v.val • v.val :=
      Finset.sum_congr rfl (fun v hv => by rw [hzval v hv])
    _ = ∑ y ∈ s, w y • y := by
      rw [← htimage, Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)]
    _ = x := hwx

theorem finiteGeometricCoordinates_isCompact
    (K : Geometry.SimplicialComplex Real E) [Finite K.vertices] :
    IsCompact (finiteGeometricCoordinates K).space := by
  let L := finiteGeometricCoordinates K
  let : Finite L.faces := (finiteGeometricCoordinates_finite K).to_subtype
  have hspace : L.space = ⋃ s : L.faces, convexHull Real (s.val : Set (K.vertices → Real)) := by
    ext x
    simp [Geometry.SimplicialComplex.space]
  rw [hspace]
  apply isCompact_iUnion
  intro s
  exact s.val.finite_toSet.isCompact_convexHull Real

noncomputable def finiteGeometricHomeomorph
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices] :
    (finiteGeometricCoordinates K).space ≃ₜ K.space := by
  letI : CompactSpace (finiteGeometricCoordinates K).space :=
    isCompact_iff_compactSpace.mp (finiteGeometricCoordinates_isCompact K)
  let f : (finiteGeometricCoordinates K).space → K.space :=
    fun z => ⟨finiteGeometricEvaluation K z, finiteGeometricEvaluation_mem K z⟩
  have hf : Function.Bijective f := by
    constructor
    · intro z z' h
      exact finiteGeometricEvaluation_injective K (congrArg Subtype.val h)
    · intro x
      obtain ⟨z, hz⟩ := finiteGeometricEvaluation_surjective K x.val x.property
      exact ⟨z, Subtype.ext hz⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((finiteGeometricEvaluation K).continuous.subtype_mk _)

theorem finiteGeometricHomeomorph_apply
    (K : Geometry.SimplicialComplex Real E) [Fintype K.vertices]
    (z : (finiteGeometricCoordinates K).space) :
    (finiteGeometricHomeomorph K z).val = ∑ v, z.val v • v.val := rfl

end Poincare.Topology
end
