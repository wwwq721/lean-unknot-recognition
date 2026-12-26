-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Join
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Maps.Proper.Basic
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedralUnions
section
/-!
# Finite triangulations of unions of polyhedra

Subdivide a surrounding polyhedral neighborhood along the affine
inequalities of all supplied simplices. The faces lying in those
simplices form the exact union triangulation. See Hudson 1969,
pp. 12--14, Alexander 1924, p. 7 and M76 derivation 125.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite union of independent simplices has a finite
triangulation subordinate to the original simplices. They need
not form a complex. See Hudson pp. 12--14 and derivation 125. -/
theorem exists_finite_triangulation_iUnion_convexHull {ι : Type*} [Finite ι]
    (T : ι → Finset E) (hT : ∀ i, AffineIndependent ℝ ((↑) : T i → E)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = ⋃ i, convexHull ℝ (T i : Set E) ∧
      ∀ s ∈ L.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hcompact : IsCompact (⋃ i, convexHull ℝ (T i : Set E)) :=
    isCompact_iUnion fun i => (T i).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨K, hK, hUK, _⟩ := exists_finite_neighborhood_subset_normed
    hcompact isOpen_univ (subset_univ _)
  choose H hH using fun i => (T i).exists_affine_halfspaces_convexHull (hT i)
  let Htotal := Finset.univ.biUnion H
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hK hN Htotal
  let L : SimplicialComplex ℝ E := {
    faces := {s | s ∈ R.faces ∧
      ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E)}
    indep := fun hs => R.indep hs.1
    isRelLowerSet_faces := by
      intro s hs
      refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
      intro t hts ht
      obtain ⟨i, hi⟩ := hs.2
      exact ⟨R.down_closed hs.1 hts ht, i, (convexHull_mono hts).trans hi⟩
    inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨L, hR.subset (fun _ hs => hs.1), ?_, fun _ hs => hs.2⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := hs.2
    exact mem_iUnion.mpr ⟨i, hi hxs⟩
  · intro hx
    have hxR : x ∈ R.space := by
      rw [hRK.space_eq]
      exact interior_subset (hUK hx)
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hHi : ∀ A ∈ H i, R.RespectsAffineHyperplane A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxiH : ∀ A ∈ H i, A x ≤ 0 := by rwa [hH i] at hxi
    obtain ⟨s, hs, hxs, hverts⟩ := R.exists_face_in_halfspaces (H i) hHi hxR hxiH
    have hsT : (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
      intro v hv
      rw [hH i]
      exact hverts v hv
    exact mem_space_iff.mpr ⟨s,
      ⟨hs, i, convexHull_min hsT (convex_convexHull ℝ _)⟩, hxs⟩

/-- A finite union of finite geometric complexes has an actual
finite triangulation, subordinate to their original faces.
See Hudson pp. 12--14 and M76 derivation 125. -/
theorem exists_finite_triangulation_iUnion {ι : Type*} [Finite ι]
    (K : ι → SimplicialComplex ℝ E) (hK : ∀ i, (K i).faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = ⋃ i, (K i).space ∧
      ∀ s ∈ L.faces, ∃ i, ∃ t ∈ (K i).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let : ∀ i, Finite (K i).faces := fun i => (hK i).to_subtype
  let T : (Σ i, (K i).faces) → Finset E := fun p => p.2.val
  obtain ⟨L, hL, hspace, hfaces⟩ := exists_finite_triangulation_iUnion_convexHull T
    (fun p => (K p.1).indep p.2.property)
  refine ⟨L, hL, hspace.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.1, (K p.1).convexHull_subset_space p.2.property hp⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
      exact mem_iUnion.mpr ⟨⟨i, s, hs⟩, hxs⟩
  · intro s hs
    obtain ⟨p, hp⟩ := hfaces s hs
    exact ⟨p.1, p.2.val, p.2.property, hp⟩

/-- Two finite geometric carriers allow a finite triangulation
of their union even when their original faces are incompatible.
See Hudson pp. 12--14 and M76 derivation 125. -/
theorem exists_finite_triangulation_union (K J : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∪ J.space := by
  let C : Bool → SimplicialComplex ℝ E := fun b => if b then K else J
  have hC (b : Bool) : (C b).faces.Finite := by cases b <;> assumption
  obtain ⟨L, hL, hspace, _⟩ := exists_finite_triangulation_iUnion C hC
  refine ⟨L, hL, hspace.trans ?_⟩
  ext x
  simp only [mem_iUnion, Bool.exists_bool, C, Bool.false_eq_true, if_false, if_true,
    mem_union]
  exact or_comm

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FinitePiecewiseAffine
section
/-!
# Finite piecewise-affine maps on polyhedra

Closed polyhedral domains carry finite triangulations on which the
map has continuous affine formulas. Composition and inversion use
the checked subdivision and image-complex constructions. See Hudson
1969, pp. 5, 12--19, Hamilton pp. 64, 66--68 and M76 derivation 119.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A finite triangulation of the exact domain supports affine
formulas for the map. Values outside the domain are immaterial.
See Hudson pp. 5, 15--19 and M76 derivation 119. -/
def FinitePiecewiseAffineOn (f : E → F) (s : Set E) : Prop :=
  ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s ∧ K.AffineOnFaces f

variable {f f' : E → F} {g : F → G} {s : Set E} {t : Set F}

/-- A finite face-affine certificate gives the corresponding
domain property. See M76 derivation 119. -/
theorem SimplicialComplex.AffineOnFaces.finitePiecewiseAffineOn
    {K : SimplicialComplex ℝ E} (hf : K.AffineOnFaces f) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn f K.space := ⟨K, hK, rfl, hf⟩

/-- The finite PL property depends only on the values in its
stated domain. See Hudson p. 15 and M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.congr (hf : FinitePiecewiseAffineOn f s)
    (heq : EqOn f f' s) : FinitePiecewiseAffineOn f' s := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact ⟨K, hK, rfl, hfaces.congr heq⟩

/-- A finite PL domain is compact. See Hudson p. 5 and
M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.isCompact (hf : FinitePiecewiseAffineOn f s) :
    IsCompact s := by
  obtain ⟨K, hK, rfl, _⟩ := hf
  exact K.isCompact_space_of_finite hK

/-- Finite piecewise-affine maps are continuous on their exact
domains. See Hudson pp. 15--17 and M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.continuousOn (hf : FinitePiecewiseAffineOn f s) :
    ContinuousOn f s := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact hfaces.continuousOn hK

/-- Finite PL maps compose after a finite source subdivision.
See Hudson pp. 15--17 and M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.comp [FiniteDimensional ℝ F]
    (hg : FinitePiecewiseAffineOn g t) (hf : FinitePiecewiseAffineOn f s)
    (hmap : MapsTo f s t) : FinitePiecewiseAffineOn (g ∘ f) s := by
  classical
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  obtain ⟨L, hL, rfl, hgfaces⟩ := hg
  let N := hK.toFinset.sup Finset.card
  have hN (r : Finset E) (hr : r ∈ K.faces) : r.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hr)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hcomp⟩ :=
    hfaces.exists_subdivision_comp hgfaces hK hL hmap hN
  exact ⟨R, hR, hRK.space_eq, hcomp⟩

/-- Restricting to a finite polyhedron preserves finite PL
regularity after refinement. See Hudson pp. 12--17 and
M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.restrict [FiniteDimensional ℝ E]
    (hf : FinitePiecewiseAffineOn f s) (J : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hJs : J.space ⊆ s) :
    FinitePiecewiseAffineOn f J.space := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  obtain ⟨R, hR, hRJ, href⟩ :=
    J.exists_finite_refinement_of_space_subset K hJ hK hJs
  exact ⟨R, hR, hRJ.space_eq, hfaces.of_face_containment href⟩

/-- Every carrier left inverse of an injective finite PL map
is finite PL on the exact image. See Hudson pp. 15--19 and
M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.inverse [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (hf : FinitePiecewiseAffineOn f s)
    {g : F → E} (hleft : LeftInvOn g f s) :
    FinitePiecewiseAffineOn g (f '' s) := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  exact ⟨hfaces.embeddedImage hleft.injOn,
    hfaces.embeddedImage_finite _ hK, hfaces.embeddedImage_space _,
    hfaces.inverse_on_embeddedImage hleft.injOn hleft⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.FinitePLHomeomorph
section
/-!
# Finite PL homeomorphisms of subsets

A homeomorphism is finite PL when its forward map has a finite
piecewise-affine ambient representative. Its inverse inherits this
property from the geometric image complex. See Hudson 1969,
pp. 15--19, Hamilton pp. 64, 66--68 and M76 derivation 119.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {s : Set E} {t : Set F} {u : Set G}

/-- The forward map is affine on a finite triangulation of its
exact source. An affine inverse is derived separately, rather
than included as an unproved consequence of topology.
See Hudson pp. 15--19 and M76 derivation 119. -/
def IsFinitePL (e : s ≃ₜ t) : Prop :=
  ∃ f : E → F, FinitePiecewiseAffineOn f s ∧ ∀ x : s, (e x : F) = f x

/-- Inverting a finite PL homeomorphism preserves the property.
See Hudson pp. 15--19 and M76 derivation 119. -/
theorem IsFinitePL.symm [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : s ≃ₜ t} (he : e.IsFinitePL) : e.symm.IsFinitePL := by
  classical
  obtain ⟨f, hf, he⟩ := he
  let g : F → E := fun y => if hy : y ∈ t then e.symm ⟨y, hy⟩ else 0
  have hg (y : t) : g y = (e.symm y : E) := by simp [g, y.property]
  have hleft : LeftInvOn g f s := by
    intro x hx
    rw [← he ⟨x, hx⟩, hg, e.symm_apply_apply]
  have himage : f '' s = t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← he ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← he, e.apply_symm_apply]
  refine ⟨g, ?_, fun y => (hg y).symm⟩
  rw [← himage]
  exact hf.inverse hleft

/-- Finite PL homeomorphisms compose, with refinement when the
intermediate triangulations differ. See Hudson pp. 15--19 and
M76 derivation 119. -/
theorem IsFinitePL.trans [FiniteDimensional ℝ F]
    {e : s ≃ₜ t} {d : t ≃ₜ u} (he : e.IsFinitePL) (hd : d.IsFinitePL) :
    (e.trans d).IsFinitePL := by
  obtain ⟨f, hf, he⟩ := he
  obtain ⟨g, hg, hd⟩ := hd
  have hmap : MapsTo f s t := by
    intro x hx
    rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  refine ⟨g ∘ f, hg.comp hf hmap, ?_⟩
  intro x
  change (d (e x) : G) = g (f x)
  rw [hd, he]

/-- Reidentifying the carrier of a finite complex by set equality
is a finite PL homeomorphism. See M76 derivation 119. -/
theorem isFinitePL_setCongr {s t : Set E} (h : s = t)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hs : K.space = s) :
    (Homeomorph.setCongr h).IsFinitePL := by
  refine ⟨id, ⟨K, hK, hs, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)⟩, ?_⟩
  exact fun _ => rfl

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.CompactHomeomorphGluing
section
/-!
# Gluing homeomorphisms of compact pieces

Agreement on the overlap gives continuity by closed-set pasting.
An exact overlap condition prevents cross-piece collisions, and
compactness then gives a homeomorphism. This is the pasting step
for polygon disk fillings in Erickson pp. 8--10; see derivation 116.
-/

set_option autoImplicit false

open Set

namespace Homeomorph

/-- Homeomorphisms on two compact pieces glue when they agree
on their overlap and the first map identifies that overlap with
the target overlap. Both exact restrictions are retained.
See M76 derivation 116. -/
theorem exists_union_of_compact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {s u : Set X} {t v : Set Y}
    (hs : IsCompact s) (hu : IsCompact u) (e : s ≃ₜ t) (f : u ≃ₜ v)
    (hoverlap : ∀ x : s, (x : X) ∈ u ↔ (e x : Y) ∈ v)
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : Y) = (f ⟨x, hxu⟩ : Y)) :
    ∃ H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set Y),
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : Y) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : Y) = f x) := by
  classical
  let F : (s ∪ u : Set X) → (t ∪ v : Set Y) := fun x =>
    if hx : (x : X) ∈ s then ⟨e ⟨x, hx⟩, Or.inl (e ⟨x, hx⟩).property⟩
    else ⟨f ⟨x, x.property.resolve_left hx⟩,
      Or.inr (f ⟨x, x.property.resolve_left hx⟩).property⟩
  have hFs (x : s) : F ⟨x, Or.inl x.property⟩ =
      ⟨e x, Or.inl (e x).property⟩ := by
    simp only [F, dif_pos x.property]
  have hFu (x : u) : F ⟨x, Or.inr x.property⟩ =
      ⟨f x, Or.inr (f x).property⟩ := by
    by_cases hx : (x : X) ∈ s
    · apply Subtype.ext
      simpa only [F, dif_pos hx] using hagree x hx x.property
    · simp only [F, dif_neg hx]
  let S : Set (s ∪ u : Set X) := {x | (x : X) ∈ s}
  let U : Set (s ∪ u : Set X) := {x | (x : X) ∈ u}
  have hcS : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : S =>
        (⟨e ⟨x.val.val, x.property⟩, Or.inl (e ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFs ⟨x.val.val, x.property⟩
  have hcU : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun x : U =>
        (⟨f ⟨x.val.val, x.property⟩, Or.inr (f ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFu ⟨x.val.val, x.property⟩
  have hcover : S ∪ U = univ := by
    apply eq_univ_of_forall
    intro x
    exact x.property
  have hc : Continuous F := by
    have h := hcS.union_of_isClosed hcU
      (hs.isClosed.preimage continuous_subtype_val) (hu.isClosed.preimage continuous_subtype_val)
    rw [hcover] at h
    exact continuousOn_univ.mp h
  have hcross (x : s) (y : u) (hxy : (e x : Y) = f y) : (x : X) = y := by
    have hxu : (x : X) ∈ u := (hoverlap x).mpr (hxy.symm ▸ (f y).property)
    have heq : f ⟨x, hxu⟩ = f y := Subtype.ext ((hagree x x.property hxu).symm.trans hxy)
    exact congrArg Subtype.val (f.injective heq)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact congrArg (fun z : s => (z : X)) (e.injective (Subtype.ext heq))
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact hcross ⟨x, hx⟩ ⟨y, hy⟩ heq
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact (hcross ⟨y, hy⟩ ⟨x, hx⟩ heq.symm).symm
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact congrArg (fun z : u => (z : X)) (f.injective (Subtype.ext heq))
  have hsurj : Function.Surjective F := by
    intro y
    rcases y.property with hy | hy
    · let x := e.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inl x.property⟩, ?_⟩
      rw [hFs]
      apply Subtype.ext
      exact congrArg (fun z : t => (z : Y)) (e.apply_symm_apply ⟨y, hy⟩)
    · let x := f.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inr x.property⟩, ?_⟩
      rw [hFu]
      apply Subtype.ext
      exact congrArg (fun z : v => (z : Y)) (f.apply_symm_apply ⟨y, hy⟩)
  let : CompactSpace (s ∪ u : Set X) := isCompact_iff_compactSpace.mp (hs.union hu)
  let H := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)
  exact ⟨H, fun x => congrArg Subtype.val (hFs x), fun x => congrArg Subtype.val (hFu x)⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLGluing
section
/-!
# Finite PL pasting on polyhedra

Refine a triangulated domain to the finite collection of all piece
faces, retaining the affine formulas on the resulting subdivision.
This certifies PL regularity of compact homeomorphism gluing. See
Hudson 1969, pp. 12--19, Erickson pp. 8--10 and M76 derivation 119.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine formulas on a finite simplicial cover become affine
on a subdivision of a given finite domain complex. The cover
complexes need not be mutually compatible. See Hudson pp. 12--17
and M76 derivation 119. -/
theorem finitePiecewiseAffineOn_of_finite_cover (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {ι : Type*} [Finite ι]
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    {f : E → F} (hf : ∀ i, (J i).AffineOnFaces f)
    (hcover : K.space ⊆ ⋃ i, (J i).space) : FinitePiecewiseAffineOn f K.space := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ i, Fintype (J i).faces := fun i => (hJ i).fintype
  let T : (Σ i, (J i).faces) → Finset E := fun p => p.2.val
  let N := hK.toFinset.sup Finset.card
  have hN (r : Finset E) (hr : r ∈ K.faces) : r.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hr)).trans (Nat.le_succ N)
  have hT (p : Σ i, (J i).faces) : AffineIndependent ℝ ((↑) : T p → E) :=
    (J p.1).indep p.2.property
  have hcov (x : E) (hx : x ∈ K.space) : ∃ p, x ∈ convexHull ℝ (T p : Set E) := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨r, hr, hxr⟩ := SimplicialComplex.mem_space_iff.mp hxi
    exact ⟨⟨i, r, hr⟩, hxr⟩
  obtain ⟨R, hR, hRK, _, href⟩ :=
    K.exists_subdivision_refines_finite_cover hK hN T hT hcov
  refine ⟨R, hR, hRK.space_eq, ?_⟩
  intro r hr
  obtain ⟨p, hp⟩ := href r hr
  obtain ⟨a, ha⟩ := hf p.1 p.2.val p.2.property
  exact ⟨a, ha.mono hp⟩

/-- Finite PL formulas paste on a union with an explicit finite
triangulation. See Hudson pp. 12--19 and M76 derivation 119. -/
theorem FinitePiecewiseAffineOn.union {f : E → F} {s u : Set E}
    (hs : FinitePiecewiseAffineOn f s) (hu : FinitePiecewiseAffineOn f u)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hspace : K.space = s ∪ u) :
    FinitePiecewiseAffineOn f (s ∪ u) := by
  obtain ⟨S, hS, rfl, hfS⟩ := hs
  obtain ⟨U, hU, rfl, hfU⟩ := hu
  let J : Bool → SimplicialComplex ℝ E := fun b => if b then S else U
  have hJ (b : Bool) : (J b).faces.Finite := by cases b <;> assumption
  have hfJ (b : Bool) : (J b).AffineOnFaces f := by cases b <;> assumption
  have hcover : K.space ⊆ ⋃ b, (J b).space := by
    intro x hx
    rw [hspace] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨true, hx⟩
    · exact mem_iUnion.mpr ⟨false, hx⟩
  rw [← hspace]
  exact finitePiecewiseAffineOn_of_finite_cover K hK J hJ hfJ hcover

end Geometry

namespace Homeomorph

/-- Compatible finite PL homeomorphisms glue to a finite PL
homeomorphism of the unions when the source union has a finite
triangulation. Exact restrictions to both pieces are retained.
See Erickson pp. 8--10, Hudson pp. 12--19 and M76 derivation 119. -/
theorem exists_union_of_isFinitePL {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s u : Set E} {t v : Set F} (e : s ≃ₜ t) (d : u ≃ₜ v)
    (he : e.IsFinitePL) (hd : d.IsFinitePL)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hspace : K.space = s ∪ u)
    (hoverlap : ∀ x : s, (x : E) ∈ u ↔ (e x : F) ∈ v)
    (hagree : ∀ (x : E) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : F) = (d ⟨x, hxu⟩ : F)) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set F), H.IsFinitePL ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : F) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : F) = d x) := by
  classical
  obtain ⟨f, hf, hef⟩ := he
  obtain ⟨g, hg, hdg⟩ := hd
  obtain ⟨H, hHs, hHu⟩ := exists_union_of_compact hf.isCompact hg.isCompact e d hoverlap hagree
  let h : E → F := fun x => if hx : x ∈ s ∪ u then H ⟨x, hx⟩ else 0
  have hh (x : (s ∪ u : Set E)) : h x = (H x : F) := by
    dsimp only [h]
    rw [dif_pos x.property]
  have hfs : EqOn f h s := by
    intro x hx
    exact (hef ⟨x, hx⟩).symm.trans ((hHs ⟨x, hx⟩).symm.trans (hh ⟨x, Or.inl hx⟩).symm)
  have hgu : EqOn g h u := by
    intro x hx
    exact (hdg ⟨x, hx⟩).symm.trans ((hHu ⟨x, hx⟩).symm.trans (hh ⟨x, Or.inr hx⟩).symm)
  exact ⟨H, ⟨h, (hf.congr hfs).union (hg.congr hgu) K hK hspace,
    fun x => (hh x).symm⟩, hHs, hHu⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.FinitePLUnionMaps
section
/-!
# Finite PL maps on unions without a supplied triangulation

The exact finite union triangulation supplies the domain needed
by PL pasting. Compatible homeomorphisms therefore glue with only
their actual overlap hypotheses. See Hudson 1969, pp. 12--19,
Alexander 1924, p. 7 and M76 derivation 125.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map finite PL on each member of a finite family is finite
PL on their exact union. The piece triangulations need not be
compatible. See Hudson pp. 12--19 and M76 derivation 125. -/
theorem FinitePiecewiseAffineOn.iUnion {ι : Type*} [Finite ι]
    {f : E → F} {s : ι → Set E} (hs : ∀ i, FinitePiecewiseAffineOn f (s i)) :
    FinitePiecewiseAffineOn f (⋃ i, s i) := by
  choose J hJ hspace hfaces using hs
  obtain ⟨K, hK, hKspace, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion J hJ
  have hfK := finitePiecewiseAffineOn_of_finite_cover K hK J hJ hfaces
    (fun _ hx => hKspace ▸ hx)
  simpa only [hKspace, hspace] using hfK

/-- Finite PL formulas paste on two finite PL domains, with
their union triangulation constructed internally. See Hudson
pp. 12--19 and M76 derivation 125. -/
theorem finitePiecewiseAffineOn_union {f : E → F} {s u : Set E}
    (hs : FinitePiecewiseAffineOn f s) (hu : FinitePiecewiseAffineOn f u) :
    FinitePiecewiseAffineOn f (s ∪ u) := by
  let S : Bool → Set E := fun b => if b then s else u
  have hS (b : Bool) : FinitePiecewiseAffineOn f (S b) := by cases b <;> assumption
  have hcover : (⋃ b, S b) = s ∪ u := by
    ext x
    simp only [mem_iUnion, Bool.exists_bool, S, Bool.false_eq_true, if_false, if_true,
      mem_union]
    exact or_comm
  rw [← hcover]
  exact FinitePiecewiseAffineOn.iUnion hS

end Geometry

namespace Homeomorph

/-- Agreeing finite PL homeomorphisms with exact overlap
incidence glue to a finite PL homeomorphism of their unions.
No triangulation of the union is a hypothesis. See Alexander
p. 7, Hudson pp. 12--19 and M76 derivation 125. -/
theorem exists_union_finitePL {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s u : Set E} {t v : Set F} (e : s ≃ₜ t) (d : u ≃ₜ v)
    (he : e.IsFinitePL) (hd : d.IsFinitePL)
    (hoverlap : ∀ x : s, (x : E) ∈ u ↔ (e x : F) ∈ v)
    (hagree : ∀ (x : E) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : F) = (d ⟨x, hxu⟩ : F)) :
    ∃ H : (s ∪ u : Set E) ≃ₜ (t ∪ v : Set F), H.IsFinitePL ∧
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : F) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : F) = d x) := by
  have hecopy := he
  have hdcopy := hd
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hecopy
  obtain ⟨_, ⟨J, hJ, hJu, _⟩, _⟩ := hdcopy
  obtain ⟨L, hL, hspace⟩ := K.exists_finite_triangulation_union J hK hJ
  rw [hKs, hJu] at hspace
  exact exists_union_of_isFinitePL e d he hd L hL hspace hoverlap hagree

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactLocallyPLComposition
section
/-!
# Finite formulas on compact subsets of local PL domains

An actual finite union of local affine neighborhoods covers
any compact subset of an open PL domain. Refining that exact
union retains all original formulas and permits composition
with maps from closed finite polyhedra. See Hudson 1969,
pp. 12--19 and M76 derivation 270, closed polyhedral sources.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A compact subset of the actual domain of a locally PL
map lies in one finite affine neighborhood inside that same
domain. No triangulation of the compact subset is assumed.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem LocallyPiecewiseAffineOn.exists_compact_affine_neighborhood
    {f : E → F} {U A : Set E} (hf : LocallyPiecewiseAffineOn f U)
    (hA : IsCompact A) (hAU : A ⊆ U) :
    ∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧
      A ⊆ interior J.space ∧ J.space ⊆ U ∧ J.AffineOnFaces f := by
  classical
  choose L hL hxL hLU hfL using fun x : A => hf x (hAU x.property)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun x : A => interior (L x).space)
    (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxL ⟨x, hx⟩⟩)
  obtain ⟨J, hJ, hJs, hfaces⟩ := SimplicialComplex.exists_finite_triangulation_iUnion
    (fun x : t => L x) (fun x => hL x)
  refine ⟨J, hJ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht hx)
    apply interior_mono (s := (L a).space) ?_ hxa
    intro y hy
    rw [hJs]
    exact mem_iUnion.mpr ⟨⟨a, hat⟩, hy⟩
  · intro x hx
    rw [hJs] at hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact hLU a hxa
  · intro s hs
    obtain ⟨a, r, hr, hsr⟩ := hfaces s hs
    obtain ⟨b, hb⟩ := hfL a r hr
    exact ⟨b, hb.mono hsr⟩

/-- Local PL regularity restricts to every finite polyhedron
contained in its original open domain, including all source
boundary points. See Hudson pp. 15--19 and derivation 270. -/
theorem LocallyPiecewiseAffineOn.finitePiecewiseAffineOn
    {f : E → F} {U : Set E} (hf : LocallyPiecewiseAffineOn f U)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKU : K.space ⊆ U) :
    FinitePiecewiseAffineOn f K.space := by
  obtain ⟨J, hJ, hKJ, _, hfJ⟩ :=
    hf.exists_compact_affine_neighborhood (K.isCompact_space_of_finite hK) hKU
  exact (hfJ.finitePiecewiseAffineOn hJ).restrict K hK
    (fun x hx => interior_subset (hKJ hx))

/-- A locally PL map composes with a finite PL map on its
whole closed source carrier. Compactness supplies a finite
target neighborhood, allowing collapsed source images.
See Hudson pp. 15--19 and M76 derivation 270. -/
theorem LocallyPiecewiseAffineOn.comp_finitePiecewiseAffineOn
    {f : F → E} {g : E → G} {S : Set F} {U : Set E}
    (hg : LocallyPiecewiseAffineOn g U) (hf : FinitePiecewiseAffineOn f S)
    (hfU : MapsTo f S U) : FinitePiecewiseAffineOn (g ∘ f) S := by
  have hA : IsCompact (f '' S) := hf.isCompact.image_of_continuousOn hf.continuousOn
  obtain ⟨J, hJ, hAJ, _, hgJ⟩ := hg.exists_compact_affine_neighborhood hA
    (by rintro _ ⟨x, hx, rfl⟩; exact hfU hx)
  exact (hgJ.finitePiecewiseAffineOn hJ).comp hf
    (fun x hx => interior_subset (hAJ (mem_image_of_mem f hx)))

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricSubdivision
section
/-!
# Barycentric subdivision and its mesh estimate

Specializing positive face centers to centroids gives a finite
subdivision, preserving dimension and contracting mesh by
`N / (N + 1)` in dimension at most `N`. See Hudson 1969,
p. 9 and M76 derivation 74.
-/

set_option autoImplicit false

open Set Metric
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [Fintype K.faces] in
private theorem centroid_positive_weights (s : K.faces) :
    ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧ (∑ v ∈ s.val, w v) = 1 ∧
      (∑ v ∈ s.val, w v • v) = s.val.centroid ℝ id := by
  have hs := K.nonempty_of_mem_faces s.property
  refine ⟨s.val.centroidWeights ℝ, ?_,
    s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩
  · intro v _
    simp only [Finset.centroidWeights_apply, inv_pos]
    exact_mod_cast hs.card_pos
  · rw [Finset.centroid_eq_inv_card_smul_sum _ hs]
    simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]

/-- The barycentric first derived subdivision of a finite complex.
See Hudson p. 9 and M76 derivation 74. -/
noncomputable def barycentricSubdivision : SimplicialComplex ℝ E :=
  K.derivedSubdivision (fun s => s.val.centroid ℝ id) K.centroid_positive_weights

/-- Barycentric subdivision has finitely many faces.
See Hudson p. 9 and M76 derivation 74. -/
theorem barycentricSubdivision_finite : K.barycentricSubdivision.faces.Finite :=
  K.derivedSubdivision_finite _ _

/-- Barycentric subdivision refines the original complex and has
exactly its carrier. See Hudson pp. 5, 9 and M76 derivation 74. -/
theorem barycentricSubdivision_isSubdivision : K.barycentricSubdivision.IsSubdivision K :=
  K.derivedSubdivision_isSubdivision _ _

/-- The face cardinality bound survives barycentric subdivision.
See Hudson p. 9 and M76 derivation 74. -/
theorem barycentricSubdivision_card_le {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ s ∈ K.barycentricSubdivision.faces, s.card ≤ N + 1 :=
  K.derivedSubdivision_card_le _ _ hN

/-- The mesh of barycentric subdivision contracts by the usual
dimension factor. See Hudson p. 9 and M76 derivation 74. -/
theorem barycentricSubdivision_diam_le {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ s ∈ K.faces, diam (convexHull ℝ (s : Set E)) ≤ D) :
    ∀ s ∈ K.barycentricSubdivision.faces,
      diam (convexHull ℝ (s : Set E)) ≤ (N : ℝ) / ((N : ℝ) + 1) * D := by
  classical
  intro t ht
  obtain ⟨s, _, hchain, rfl⟩ :=
    (K.derivedSubdivision_faces _ K.centroid_positive_weights t).mp ht
  rw [convexHull_diam]
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rcases hchain i hi j hj with hij | hji
  · exact Finset.dist_centroid_le_mesh_factor (K.nonempty_of_mem_faces i.property) hij
      (hN j.val j.property) hD (hdiam j.val j.property)
  · rw [dist_comm]
    exact Finset.dist_centroid_le_mesh_factor (K.nonempty_of_mem_faces j.property) hji
      (hN i.val i.property) hD (hdiam i.val i.property)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.RadialConvexHull
section
/-!
# Positive vertex rescaling and spherical convex hulls

Positive rescaling of individual vertices preserves their cone hull and,
when the convex hull avoids zero, its central projection to the sphere.
This is the radial invariance in Cairns 1940, Lemma 5.3, pp. 801--802.
See M76 derivation 16.
-/

set_option autoImplicit false

open Set NormedSpace

namespace ConvexCone

section Algebra

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

omit [IsStrictOrderedRing 𝕜] in
/-- Taking the convex hull before the cone hull does not change the
cone. See Cairns pp. 801--802 and M76 derivation 16. -/
theorem hull_convexHull (s : Set E) : hull 𝕜 (convexHull 𝕜 s) = hull 𝕜 s := by
  apply le_antisymm
  · exact hull_min (convexHull_min subset_hull (hull 𝕜 s).convex)
  · exact hull_min ((subset_convexHull 𝕜 s).trans subset_hull)

/-- Positive rescaling of each generator preserves a cone hull.
See Cairns Lemma 5.3, pp. 801--802 and M76 derivation 16. -/
theorem hull_image_pos_smul (s : Set E) (r : E → 𝕜) (hr : ∀ x ∈ s, 0 < r x) :
    hull 𝕜 ((fun x => r x • x) '' s) = hull 𝕜 s := by
  apply le_antisymm
  · apply hull_min
    rintro _ ⟨x, hx, rfl⟩
    exact (hull 𝕜 s).smul_mem (hr x hx) (subset_hull hx)
  · apply hull_min
    intro x hx
    have hmem : r x • x ∈ hull 𝕜 ((fun y => r y • y) '' s) :=
      subset_hull ⟨x, hx, rfl⟩
    have h := (hull 𝕜 ((fun y => r y • y) '' s)).smul_mem (inv_pos.mpr (hr x hx)) hmem
    rw [inv_smul_smul₀ (hr x hx).ne'] at h
    exact h

/-- A cone hull contains zero exactly when the convex hull does.
See M76 derivation 16. -/
theorem zero_notMem_hull_iff (s : Set E) : (0 : E) ∉ hull 𝕜 s ↔ 0 ∉ convexHull 𝕜 s := by
  constructor
  · intro h hzero
    apply h
    rw [← hull_convexHull s]
    exact subset_hull hzero
  · intro h hzero
    rw [← hull_convexHull s] at hzero
    obtain ⟨r, hr, y, hy, hry⟩ := (mem_hull_of_convex (convex_convexHull 𝕜 s)).mp hzero
    have hy0 : y = 0 := (smul_eq_zero.mp hry).resolve_left hr.ne'
    exact h (hy0 ▸ hy)

end Algebra

end ConvexCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spherical image of a convex hull avoiding zero is precisely
its cone's unit section. See Cairns p. 802 and M76 derivation 16. -/
theorem normalize_image_convexHull_eq_sphere_inter_cone {s : Set E}
    (hs : (0 : E) ∉ convexHull ℝ s) :
    NormedSpace.normalize '' convexHull ℝ s =
      Metric.sphere (0 : E) 1 ∩ (ConvexCone.hull ℝ s : Set E) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h => hs (h ▸ hx)
    refine ⟨by simpa [Metric.mem_sphere] using norm_normalize hx0, ?_⟩
    have hxc : x ∈ ConvexCone.hull ℝ s := by
      rw [← ConvexCone.hull_convexHull s]
      exact ConvexCone.subset_hull hx
    exact (ConvexCone.hull ℝ s).smul_mem (inv_pos.mpr (norm_pos_iff.mpr hx0)) hxc
  · rintro x ⟨hxsphere, hxcone⟩
    rw [← ConvexCone.hull_convexHull s] at hxcone
    obtain ⟨r, hr, y, hy, hry⟩ :=
      (ConvexCone.mem_hull_of_convex (convex_convexHull ℝ s)).mp hxcone
    refine ⟨y, hy, ?_⟩
    calc
      NormedSpace.normalize y = NormedSpace.normalize (r • y) :=
        (normalize_smul_of_pos hr y).symm
      _ = NormedSpace.normalize x := congrArg NormedSpace.normalize hry
      _ = x := normalize_eq_self_of_norm_eq_one (by simpa [Metric.mem_sphere] using hxsphere)

/-- Positive rescaling of vertices preserves the full spherical image
of their convex hull. See Cairns Lemma 5.3, pp. 801--802 and M76 derivation 16. -/
theorem normalize_image_convexHull_pos_smul {s : Set E} (hs : (0 : E) ∉ convexHull ℝ s)
    (r : E → ℝ) (hr : ∀ x ∈ s, 0 < r x) :
    NormedSpace.normalize '' convexHull ℝ ((fun x => r x • x) '' s) =
      NormedSpace.normalize '' convexHull ℝ s := by
  have hs' : (0 : E) ∉ convexHull ℝ ((fun x => r x • x) '' s) := by
    rw [← ConvexCone.zero_notMem_hull_iff, ConvexCone.hull_image_pos_smul s r hr]
    exact (ConvexCone.zero_notMem_hull_iff s).mpr hs
  rw [normalize_image_convexHull_eq_sphere_inter_cone hs',
    normalize_image_convexHull_eq_sphere_inter_cone hs, ConvexCone.hull_image_pos_smul s r hr]
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialStar
section
/-!
# Central projection of the link of a straight star

The simplicial intersection law makes radial projection injective on the
link of the origin. For a finite star this gives a homeomorphism onto its
spherical image. See Cairns 1940, Section 6, p. 802 and M76 derivation 16.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- Position vectors of a face in the link of zero are linearly
independent. See Cairns p. 802 and M76 derivation 16. -/
theorem linearIndependent_of_mem_link_zero {s : Finset E} (hs : s ∈ (K.link 0).faces) :
    LinearIndependent ℝ ((↑) : s → E) := by
  have hnonzero : ∀ v ∈ (s : Set E), v ≠ (0 : E) := fun v hv h => hs.2.1 (h ▸ hv)
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton
    ℝ hnonzero (0 : E)).mpr
  apply h
  let f : ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' (s : Set E)) →
      ↥(insert (0 : E) s) := fun v => ⟨v.val, by simpa [vadd_eq_add] using v.property⟩
  exact (K.indep hs.2.2).comp_embedding
    ⟨f, fun x y hxy => Subtype.ext
      (congrArg (fun z : ↥(insert (0 : E) s) => (z : E)) hxy)⟩

/-- The link of zero does not contain zero. See M76 derivation 16. -/
theorem zero_notMem_link_space (K : SimplicialComplex ℝ E) : (0 : E) ∉ (K.link 0).space := by
  intro hzero
  obtain ⟨s, hs, hx⟩ := mem_space_iff.mp hzero
  exact (linearIndependent_of_mem_link_zero hs).zero_notMem_convexHull hx

/-- If two link points have the same direction and the first is nearer
the origin, the simplicial intersection law puts them in one common face.
See M76 derivation 16. -/
theorem eq_of_normalize_eq_of_norm_le_on_link {x y : E}
    (hx : x ∈ (K.link 0).space) (hy : y ∈ (K.link 0).space)
    (hxy : NormedSpace.normalize x = NormedSpace.normalize y) (hnorm : ‖x‖ ≤ ‖y‖) : x = y := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
  have hy0 : y ≠ 0 := fun h =>
    (linearIndependent_of_mem_link_zero ht).zero_notMem_convexHull (h ▸ hyt)
  have hys : y ∈ convexHull ℝ ((insert 0 t : Finset E) : Set E) :=
    convexHull_mono (by intro z hz; exact Finset.mem_insert_of_mem hz) hyt
  have hratio : ‖x‖ / ‖y‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), (div_le_one (norm_pos_iff.mpr hy0)).mpr hnorm⟩
  have hxeq : x = (‖x‖ / ‖y‖) • y := by
    calc
      x = ‖x‖ • NormedSpace.normalize x := (norm_smul_normalize x).symm
      _ = ‖x‖ • NormedSpace.normalize y := by rw [hxy]
      _ = (‖x‖ / ‖y‖) • y := by rw [NormedSpace.normalize, smul_smul, div_eq_mul_inv]
  have hxcone : x ∈ convexHull ℝ ((insert 0 t : Finset E) : Set E) := by
    rw [hxeq]
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _)) hys hratio
  have hinter := K.inter_subset_convexHull hs.1 ht.2.2 ⟨hxs, hxcone⟩
  rw [Finset.coe_insert, Set.inter_insert_of_notMem hs.2.1] at hinter
  have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono inter_subset_right hinter
  exact (linearIndependent_of_mem_link_zero ht).injOn_normalize_convexHull hxt hyt hxy

/-- Central projection is injective on the entire link, across different
faces as well as within a face. See Cairns p. 802 and M76 derivation 16. -/
theorem injOn_normalize_link (K : SimplicialComplex ℝ E) :
    InjOn (NormedSpace.normalize : E → E) (K.link 0).space := by
  intro x hx y hy hxy
  rcases le_total ‖x‖ ‖y‖ with hle | hle
  · exact eq_of_normalize_eq_of_norm_le_on_link hx hy hxy hle
  · exact (eq_of_normalize_eq_of_norm_le_on_link hy hx hxy.symm hle).symm

/-- A finite star's link is homeomorphic to its image under central
projection. See Cairns p. 802 and M76 derivation 16. -/
noncomputable def radialLinkHomeomorph (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    (K.link 0).space ≃ₜ NormedSpace.normalize '' (K.link 0).space := by
  letI : CompactSpace (K.link 0).space := isCompact_iff_compactSpace.mp
    (isCompact_space_of_finite _ (finite_link_faces hK 0))
  apply Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ (injOn_normalize_link K))
  have hc : ContinuousOn (NormedSpace.normalize : E → E) (K.link 0).space := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => zero_notMem_link_space K (by simpa only [h] using hx)
    exact (continuousAt_normalize_of_ne_zero hx0).continuousWithinAt
  exact hc.domRestrict.subtype_mk _

/-- The link homeomorphism is the geometric central projection.
See M76 derivation 16. -/
theorem radialLinkHomeomorph_apply (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x : (K.link 0).space) :
    (K.radialLinkHomeomorph hK x : E) = NormedSpace.normalize x.val := rfl

/-- Every nonzero point of the closed star lies on a segment from zero
to a link point, with strictly positive parameter. See Cairns p. 802 and
M76 derivation 16. -/
theorem exists_linkPoint_smul {x : E} (hx : x ∈ (K.closedStar 0).space) (hx0 : x ≠ 0) :
    ∃ y ∈ (K.link 0).space, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  have hu : (s.erase 0).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
    · simp [he] at hxs
    · exact hx0 (by simpa [he] using hxs)
  have hulink : s.erase 0 ∈ (K.link 0).faces :=
    ⟨K.down_closed hs.1 (Finset.erase_subset _ _) hu, Finset.notMem_erase _ _,
      K.down_closed hs.2 (Finset.insert_subset_insert _ (Finset.erase_subset _ _))
        (Finset.insert_nonempty _ _)⟩
  have hxcone : x ∈ convexHull ℝ ((insert 0 (s.erase 0) : Finset E) : Set E) :=
    convexHull_mono (Finset.insert_erase_subset _ _) hxs
  rw [Finset.coe_insert, convexHull_insert hu, mem_convexJoin] at hxcone
  obtain ⟨p, hp, y, hy, a, b, ha, hb, hab, heq⟩ := hxcone
  rw [mem_singleton_iff] at hp
  subst p
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul] at heq
    exact hx0 heq.symm
  exact ⟨y, convexHull_subset_space hulink hy, b, ⟨lt_of_le_of_ne hb hb0.symm, by linarith⟩,
    heq.symm⟩

/-- A star containing a neighborhood of its center projects onto every
unit direction. See Cairns p. 802 and M76 derivation 16. -/
theorem normalize_image_link_eq_sphere (K : SimplicialComplex ℝ E)
    (hzero : (0 : E) ∈ interior (K.closedStar 0).space) :
    NormedSpace.normalize '' (K.link 0).space = Metric.sphere (0 : E) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_normalize (fun h => zero_notMem_link_space K (by simpa only [h] using hx))
  · intro z hz
    have hznorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hznorm
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hzero)
    have hx : (r / 2) • z ∈ (K.closedStar 0).space := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hznorm,
        mul_one]
      linarith
    have hx0 : (r / 2) • z ≠ 0 := smul_ne_zero (by positivity) hz0
    obtain ⟨y, hy, c, hc, hcy⟩ := exists_linkPoint_smul hx hx0
    refine ⟨y, hy, ?_⟩
    calc
      NormedSpace.normalize y = NormedSpace.normalize (c • y) :=
        (normalize_smul_of_pos hc.1 y).symm
      _ = NormedSpace.normalize ((r / 2) • z) := congrArg NormedSpace.normalize hcy.symm
      _ = NormedSpace.normalize z := normalize_smul_of_pos (by positivity) z
      _ = z := normalize_eq_self_of_norm_eq_one hznorm

/-- The link of a finite straight star containing a neighborhood of its
center is homeomorphic to the unit sphere by central projection.
See Cairns p. 802 and M76 derivation 16. -/
noncomputable def radialLinkSphereHomeomorph (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hzero : (0 : E) ∈ interior (K.closedStar 0).space) :
    (K.link 0).space ≃ₜ Metric.sphere (0 : E) 1 :=
  (K.radialLinkHomeomorph hK).trans (Homeomorph.setCongr (K.normalize_image_link_eq_sphere hzero))

/-- The link-to-sphere homeomorphism is the central projection itself.
See M76 derivation 16. -/
theorem radialLinkSphereHomeomorph_apply (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hzero : (0 : E) ∈ interior (K.closedStar 0).space)
    (x : (K.link 0).space) :
    (K.radialLinkSphereHomeomorph hK hzero x : E) = NormedSpace.normalize x.val := rfl

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialRescaling
section
/-!
# Positive radial rescaling of simplicial complexes

For a complex with linearly independent faces and radially injective
carrier, positive rescaling of its vertices defines another geometric
complex. Its spherical image is unchanged. Links of straight stars
satisfy these hypotheses. This is the geometric part of Cairns 1940,
Lemma 5.3, pp. 801--802; see M76 derivation 17.
-/

set_option autoImplicit false

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonzero rescaling preserves independence of a set of position
vectors. See Cairns Lemma 5.3, pp. 801--802 and M76 derivation 17. -/
theorem LinearIndependent.image_smul_of_ne_zero {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) (r : E → ℝ)
    (hr : ∀ x ∈ s, r x ≠ 0) :
    LinearIndependent ℝ ((↑) : ((fun x => r x • x) '' s) → E) := by
  have h := hs.units_smul (fun x : s => Units.mk0 (r x) (hr x x.property))
  have hi : LinearIndependent ℝ (fun x : s => r x • (x : E)) := h
  change LinearIndepOn ℝ id ((fun x => r x • x) '' s)
  rw [Set.image_eq_range]
  exact hi.linearIndepOn_id

namespace Geometry.SimplicialComplex

variable {K : SimplicialComplex ℝ E}

/-- Every vertex of a face is a vertex of its complex. This is used in
the radial vertex assignment of Cairns p. 801; see M76 derivation 17. -/
theorem face_subset_vertices {s : Finset E} (hs : s ∈ K.faces) :
    (s : Set E) ⊆ K.vertices := by
  rw [vertices_eq]
  exact subset_biUnion_of_mem hs

private theorem radial_rescale_common_face
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {z w : E}
    (hz : z ∈ convexHull ℝ ((fun x => r x • x) '' (s : Set E)))
    (hw : w ∈ convexHull ℝ ((fun x => r x • x) '' (t : Set E)))
    (hzw : NormedSpace.normalize z = NormedSpace.normalize w) :
    z = w ∧ z ∈ convexHull ℝ ((fun x => r x • x) '' ((s : Set E) ∩ t)) := by
  have hrs : ∀ x ∈ (s : Set E), 0 < r x := fun x hx => hr x (face_subset_vertices hs hx)
  have hrt : ∀ x ∈ (t : Set E), 0 < r x := fun x hx => hr x (face_subset_vertices ht hx)
  have hsnorm := normalize_image_convexHull_pos_smul (hlin s hs).zero_notMem_convexHull r hrs
  have htnorm := normalize_image_convexHull_pos_smul (hlin t ht).zero_notMem_convexHull r hrt
  obtain ⟨x, hxs, hxz⟩ := hsnorm.subset ⟨z, hz, rfl⟩
  obtain ⟨y, hyt, hyw⟩ := htnorm.subset ⟨w, hw, rfl⟩
  have hxy := hinj (convexHull_subset_space hs hxs) (convexHull_subset_space ht hyt)
    (hxz.trans (hzw.trans hyw.symm))
  have hxinter : x ∈ convexHull ℝ ((s : Set E) ∩ t) :=
    K.inter_subset_convexHull hs ht ⟨hxs, hxy ▸ hyt⟩
  have hzero : (0 : E) ∉ convexHull ℝ ((s : Set E) ∩ t) :=
    fun h => (hlin s hs).zero_notMem_convexHull (convexHull_mono inter_subset_left h)
  have hinter := normalize_image_convexHull_pos_smul hzero r (fun x hx => hrs x hx.1)
  obtain ⟨p, hp, hpx⟩ := hinter.symm.subset ⟨x, hxinter, rfl⟩
  have hps : p ∈ convexHull ℝ ((fun x => r x • x) '' (s : Set E)) :=
    convexHull_mono (image_mono inter_subset_left) hp
  have hpt : p ∈ convexHull ℝ ((fun x => r x • x) '' (t : Set E)) :=
    convexHull_mono (image_mono inter_subset_right) hp
  have hsind := (hlin s hs).image_smul_of_ne_zero r (fun x hx => (hrs x hx).ne')
  have htind := (hlin t ht).image_smul_of_ne_zero r (fun x hx => (hrt x hx).ne')
  have hpz := hsind.injOn_normalize_convexHull hps hz (hpx.trans hxz)
  have hpw := htind.injOn_normalize_convexHull hpt hw (hpx.trans (hxz.trans hzw))
  exact ⟨hpz.symm.trans hpw, hpz ▸ hp⟩

variable [DecidableEq E]

/-- Positively rescale every vertex of a radially embedded complex.
The independent-face and radial-injectivity hypotheses hold for the
link of a straight star. See Cairns Lemma 5.3 and M76 derivation 17. -/
def radialRescale (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) : SimplicialComplex ℝ E where
  toPreAbstractSimplicialComplex := K.toPreAbstractSimplicialComplex.map (fun x => r x • x)
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    have h := (hlin s hs).image_smul_of_ne_zero r
      (fun x hx => (hr x (face_subset_vertices hs hx)).ne')
    rw [← Finset.coe_image] at h
    exact h.affineIndependent
  inter_subset_convexHull := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ z ⟨hz, hzt⟩
    simp only [Finset.coe_image] at hz hzt ⊢
    exact convexHull_mono (Set.image_inter_subset _ _ _)
      (radial_rescale_common_face hlin hinj r hr hs ht hz hzt rfl).2

/-- The faces after radial rescaling are exactly the vertex images of
the original faces. See Cairns p. 801 and M76 derivation 17. -/
theorem radialRescale_faces (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    (K.radialRescale hlin hinj r hr).faces =
      (fun s : Finset E => s.image (fun x => r x • x)) '' K.faces := rfl

/-- A finite complex remains finite after radial rescaling.
See Cairns Lemma 5.3 and M76 derivation 17. -/
theorem finite_radialRescale_faces (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    (K.radialRescale hlin hinj r hr).faces.Finite := hK.image _

/-- The rescaled vertices retain linear independence on each face.
See Cairns p. 801 and M76 derivation 17. -/
theorem linearIndependent_radialRescale_face
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    {s : Finset E} (hs : s ∈ (K.radialRescale hlin hinj r hr).faces) :
    LinearIndependent ℝ ((↑) : s → E) := by
  obtain ⟨t, ht, rfl⟩ := hs
  have h := (hlin t ht).image_smul_of_ne_zero r
    (fun x hx => (hr x (face_subset_vertices ht hx)).ne')
  rwa [← Finset.coe_image] at h

/-- The rescaled carrier still meets each positive ray at most once.
See Cairns Lemma 5.3 and M76 derivation 17. -/
theorem injOn_normalize_radialRescale
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    InjOn (NormedSpace.normalize : E → E) (K.radialRescale hlin hinj r hr).space := by
  intro z hz w hw hzw
  obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := mem_space_iff.mp hz
  obtain ⟨_, ⟨t, ht, rfl⟩, hwt⟩ := mem_space_iff.mp hw
  simp only [Finset.coe_image] at hzs hwt
  exact (radial_rescale_common_face hlin hinj r hr hs ht hzs hwt hzw).1

/-- Positive vertex rescaling preserves the entire spherical carrier.
See Cairns Lemma 5.3, pp. 801--802 and M76 derivation 17. -/
theorem normalize_image_radialRescale_space
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    NormedSpace.normalize '' (K.radialRescale hlin hinj r hr).space =
      NormedSpace.normalize '' K.space := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hzs⟩ := mem_space_iff.mp hz
    rw [Finset.coe_image] at hzs
    have h := normalize_image_convexHull_pos_smul (hlin s hs).zero_notMem_convexHull r
      (fun x hx => hr x (face_subset_vertices hs hx))
    obtain ⟨x, hx, he⟩ := h.subset ⟨z, hzs, rfl⟩
    exact ⟨x, convexHull_subset_space hs hx, he⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    have h := normalize_image_convexHull_pos_smul (hlin s hs).zero_notMem_convexHull r
      (fun x hx => hr x (face_subset_vertices hs hx))
    obtain ⟨z, hz, he⟩ := h.symm.subset ⟨x, hxs, rfl⟩
    refine ⟨z, convexHull_subset_space (K := K.radialRescale hlin hinj r hr)
      (show s.image (fun x => r x • x) ∈ _ from ⟨s, hs, rfl⟩) ?_, he⟩
    simpa only [Finset.coe_image] using hz

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineVertexExtension
section
/-!
# Extension and uniqueness of simplicial vertex maps

Vertex values determine a face-affine map on its carrier. In a
finite-dimensional ambient space they always extend to such a map, using
affine interpolation and the common-face intersection postulate. This is the
simplex-map construction used in Hamilton 1976, pp. 64, 69, and Cairns 1940,
pp. 797--798. See M76 derivation 12.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f g : E → F}

/-- Two face-affine maps agreeing on vertices agree on the whole carrier.
See the simplex correspondences of Cairns pp. 797--798 and M76 derivation 12. -/
theorem AffineOnFaces.eqOn_of_eqOn_vertices (hf : K.AffineOnFaces f)
    (hg : K.AffineOnFaces g) (hfg : EqOn f g K.vertices) : EqOn f g K.space := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg s hs
  have hv : (s : Set E) ⊆ K.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
    intro y hy
    exact (ha (subset_convexHull ℝ _ hy)).symm.trans
      ((hfg (hv hy)).trans (hb (subset_convexHull ℝ _ hy)))
  exact (ha hxs).trans
    ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans (hb hxs).symm)

variable [FiniteDimensional ℝ E]

/-- Any vertex assignment extends to a function affine on each face.
Continuity on the carrier follows under local finiteness from
`AffineOnFaces.continuousOn_of_locallyFinite`. See Hamilton p. 64,
Cairns pp. 797--798 and M76 derivation 12. -/
theorem exists_affineOnFaces_eqOn_vertices (K : SimplicialComplex ℝ E) (v : E → F) :
    ∃ f : E → F, K.AffineOnFaces f ∧ EqOn f v K.vertices := by
  classical
  choose a ha using fun s : K.faces => (K.indep s.property).exists_continuousAffineMap_eqOn v
  have hcompat (s t : K.faces) : EqOn (a s) (a t)
      (convexHull ℝ (s.val : Set E) ∩ convexHull ℝ (t.val : Set E)) := by
    have hab : EqOn (a s).toAffineMap (a t).toAffineMap
        ((s.val : Set E) ∩ (t.val : Set E)) := by
      intro x hx
      exact (ha s hx.1).trans (ha t hx.2).symm
    intro x hx
    rw [K.convexHull_inter_convexHull s.property t.property] at hx
    exact AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hx)
  choose s hs hxs using fun x : K.space => mem_space_iff.mp x.property
  let face : K.space → K.faces := fun x => ⟨s x, hs x⟩
  have hface (x : K.space) : (x : E) ∈ convexHull ℝ ((face x).val : Set E) := hxs x
  let f : E → F := fun x => if hx : x ∈ K.space then a (face ⟨x, hx⟩) x else 0
  have hformula (t : K.faces) : EqOn f (a t) (convexHull ℝ (t.val : Set E)) := by
    intro x hx
    have hxK := convexHull_subset_space t.property hx
    dsimp only [f]
    rw [dif_pos hxK]
    exact hcompat _ t ⟨hface ⟨x, hxK⟩, hx⟩
  refine ⟨f, fun t ht => ⟨a ⟨t, ht⟩, hformula ⟨t, ht⟩⟩, ?_⟩
  intro x hx
  exact (hformula ⟨{x}, hx⟩ (by simp)).trans (ha ⟨{x}, hx⟩ (by simp))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialHomeomorph
section
/-!
# Polyhedral homeomorphisms from inverse vertex maps

Mutually inverse vertex maps preserving faces extend to mutually inverse
face-affine maps. For a finite source complex the induced carrier map is
a homeomorphism. This constructs the simplicial correspondences used in
Hamilton 1976, pp. 64, 69, and Cairns 1940, pp. 797--798.
See M76 derivation 12; the affine certificates in both directions are retained.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

private theorem mapsTo_vertices_of_face_images {f : E → F}
    (hfaces : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F)) :
    MapsTo f K.vertices L.vertices := by
  intro x hx
  obtain ⟨t, ht, hst⟩ := hfaces {x} hx
  exact L.down_closed ht
    (Finset.singleton_subset_iff.mpr (hst ⟨x, by simp, rfl⟩)) (Finset.singleton_nonempty _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Inverse face-preserving vertex assignments induce a homeomorphism of
carriers with affine formulas on source and target faces. The inverse
identities are assumed only at vertices; see Hamilton p. 64, Cairns
pp. 797--798 and M76 derivation 12. -/
theorem exists_homeomorph_of_vertex_maps (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite) (v : E → F) (w : F → E)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E) (e : K.space ≃ₜ L.space),
      K.AffineOnFaces f ∧ L.AffineOnFaces g ∧
      EqOn f v K.vertices ∧ EqOn g w L.vertices ∧
      (∀ x : K.space, (e x : F) = f x) ∧
      (∀ y : L.space, (e.symm y : E) = g y) := by
  obtain ⟨f, hf, hfv⟩ := K.exists_affineOnFaces_eqOn_vertices v
  obtain ⟨g, hg, hgw⟩ := L.exists_affineOnFaces_eqOn_vertices w
  have hfacesF : ∀ s ∈ K.faces, ∃ t ∈ L.faces, f '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := hv s hs
    have hvS : (s : Set E) ⊆ K.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem hs
    exact ⟨t, ht, ((hfv.mono hvS).image_eq).subset.trans hst⟩
  have hfacesG : ∀ t ∈ L.faces, ∃ s ∈ K.faces, g '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := hw t ht
    have hwT : (t : Set F) ⊆ L.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem ht
    exact ⟨s, hs, ((hgw.mono hwT).image_eq).subset.trans hts⟩
  have hfv_map := mapsTo_vertices_of_face_images hfacesF
  have hgw_map := mapsTo_vertices_of_face_images hfacesG
  have hgf : LeftInvOn g f K.space :=
    (hf.comp_of_face_images hg hfacesF).eqOn_of_eqOn_vertices
      (K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)) fun x hx => by
        change g (f x) = x
        rw [hgw (hfv_map hx), hfv hx]
        exact hleft hx
  have hfg : RightInvOn g f L.space :=
    (hg.comp_of_face_images hf hfacesG).eqOn_of_eqOn_vertices
      (L.affineOnFaces_affine (ContinuousAffineMap.id ℝ F)) fun y hy => by
        change f (g y) = y
        rw [hfv (hgw_map hy), hgw hy]
        exact hright hy
  have hbij : BijOn f K.space L.space :=
    ⟨hf.mapsTo_space hfacesF, hgf.injOn,
      fun y hy => ⟨g y, hg.mapsTo_space hfacesG hy, hfg hy⟩⟩
  let e := hf.homeomorphOfBijOn hK hbij
  refine ⟨f, g, e, hf, hg, hfv, hgw, fun _ => rfl, ?_⟩
  intro y
  have hval : f (e.symm y) = (y : F) :=
    congrArg Subtype.val (e.apply_symm_apply y)
  exact (hgf (e.symm y).property).symm.trans (congrArg g hval)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.RadialRescalingHomeomorph
section
/-!
# Piecewise affine homeomorphisms for radial vertex rescaling

Positive vertex rescaling gives a face-preserving vertex bijection,
hence a homeomorphism affine on every source and target simplex. This
is the PL correspondence in Cairns 1940, Lemma 5.3, pp. 801--802.
See M76 derivation 17.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E}

/-- Positive radial rescaling is injective on vertices of a complex
whose carrier has injective central projection. See Cairns p. 801 and
M76 derivation 17. -/
theorem injOn_pos_smul_vertices
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    InjOn (fun x => r x • x) K.vertices := by
  intro x hx y hy hxy
  apply hinj (vertices_subset_space hx) (vertices_subset_space hy)
  have h := congrArg NormedSpace.normalize hxy
  simpa only [normalize_smul_of_pos (hr x hx), normalize_smul_of_pos (hr y hy)] using h

variable [DecidableEq E]

/-- The rescaled complex has exactly the rescaled original vertices.
See Cairns Lemma 5.3 and M76 derivation 17. -/
theorem radialRescale_vertices
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    (K.radialRescale hlin hinj r hr).vertices = (fun x => r x • x) '' K.vertices := by
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, he⟩ := hy
    change s.image (fun x => r x • x) = {y} at he
    have hyimage : y ∈ s.image (fun x => r x • x) := by rw [he]; simp
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hyimage
    exact ⟨x, face_subset_vertices hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨{x}, hx, by simp⟩

variable [FiniteDimensional ℝ E]

/-- Radial vertex rescaling extends to a carrier homeomorphism with
affine formulas on every face in both directions. Positivity is required
only on vertices. See Cairns Lemma 5.3 and M76 derivation 17. -/
theorem exists_radialRescale_homeomorph (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    ∃ (f g : E → E) (e : K.space ≃ₜ (K.radialRescale hlin hinj r hr).space),
      K.AffineOnFaces f ∧ (K.radialRescale hlin hinj r hr).AffineOnFaces g ∧
      EqOn f (fun x => r x • x) K.vertices ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      (∀ y : (K.radialRescale hlin hinj r hr).space, (e.symm y : E) = g y) := by
  let v : E → E := fun x => r x • x
  let w : E → E := Function.invFunOn v K.vertices
  have hv := injOn_pos_smul_vertices hinj r hr
  obtain ⟨f, g, e, hf, hg, hfv, _, hef, heg⟩ :=
    K.exists_homeomorph_of_vertex_maps (K.radialRescale hlin hinj r hr) hK v w
      (fun s hs => ⟨s.image v, ⟨s, hs, rfl⟩, by simp⟩)
      (by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨s, hs, ?_⟩
        rw [Finset.coe_image]
        exact (hv.invFunOn_image (face_subset_vertices hs)).subset)
      hv.leftInvOn_invFunOn
      (by
        rw [radialRescale_vertices]
        exact (surjOn_image v K.vertices).rightInvOn_invFunOn)
  exact ⟨f, g, e, hf, hg, hfv, hef, heg⟩

/-- The preceding rescaling construction applies to the link of zero
in any finite straight complex. See Cairns p. 802 and M76 derivation 17. -/
theorem exists_link_radialRescale_homeomorph (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (r : E → ℝ)
    (hr : ∀ x ∈ (K.link 0).vertices, 0 < r x) :
    ∃ (f g : E → E)
      (e : (K.link 0).space ≃ₜ
        ((K.link 0).radialRescale (fun _ hs => linearIndependent_of_mem_link_zero hs)
          (injOn_normalize_link K) r hr).space),
      (K.link 0).AffineOnFaces f ∧
      ((K.link 0).radialRescale (fun _ hs => linearIndependent_of_mem_link_zero hs)
        (injOn_normalize_link K) r hr).AffineOnFaces g ∧
      EqOn f (fun x => r x • x) (K.link 0).vertices ∧
      (∀ x : (K.link 0).space, (e x : E) = f x) ∧
      (∀ y, (e.symm y : E) = g y) :=
  (K.link 0).exists_radialRescale_homeomorph (finite_link_faces hK 0)
    (fun _ hs => linearIndependent_of_mem_link_zero hs) (injOn_normalize_link K) r hr

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.RadialEmbeddingSpace
section
/-!
# Radial embeddings in vertex coordinates

A faithful geometric realization whose faces have independent position
vectors and whose carrier has injective central projection is a radial
embedding. Positive radial rescaling preserves this space. This is the
unquotiented vertex space used in Cairns 1940, Section 5, pp. 801--802.
See M76 derivation 18; the star and coordinate-quotient identifications
are separate assertions.
-/

set_option autoImplicit false

open Set NormedSpace Geometry

namespace AbstractSimplicialComplex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vertex assignment faithfully realizes an abstract complex by
independent position-vector simplices with injective central projection.
See Cairns pp. 801--802 and M76 derivation 18. -/
def IsRadialEmbedding (A : AbstractSimplicialComplex ι) (v : ι → E) : Prop :=
  Function.Injective v ∧ ∃ L : SimplicialComplex ℝ E,
    L.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)} ∧
    (∀ t ∈ L.faces, LinearIndependent ℝ ((↑) : t → E)) ∧
    InjOn (NormedSpace.normalize : E → E) L.space

/-- Radial vertex embeddings with the subspace topology of the product
of vertex positions. See Cairns p. 801 and M76 derivation 18. -/
abbrev RadialEmbedding (A : AbstractSimplicialComplex ι) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] := {v : ι → E // A.IsRadialEmbedding v}

variable {A : AbstractSimplicialComplex ι} {v : ι → E}

private theorem vertices_eq_range_of_faces {L : SimplicialComplex ℝ E}
    (hfaces : L.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)}) :
    L.vertices = range v := by
  ext y
  constructor
  · intro hy
    change {y} ∈ L.faces at hy
    rw [hfaces] at hy
    obtain ⟨s, _, he⟩ := hy
    have hmem : y ∈ v '' (s : Set ι) := he ▸ (by simp : y ∈ ({y} : Finset E))
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    change {v i} ∈ L.faces
    rw [hfaces]
    exact ⟨{i}, A.singleton_mem i, by simp⟩

/-- Every vertex of a radial embedding is nonzero. Requiring every
singleton in the abstract complex makes all coordinates constrained.
See Cairns p. 801 and M76 derivation 18. -/
theorem IsRadialEmbedding.ne_zero (hv : A.IsRadialEmbedding v) (i : ι) : v i ≠ 0 := by
  obtain ⟨L, hfaces, hlin, _⟩ := hv.2
  have hvertex : v i ∈ L.vertices := by
    rw [vertices_eq_range_of_faces hfaces]
    exact mem_range_self i
  intro hi
  apply (hlin {v i} hvertex).zero_notMem_convexHull
  simp [hi]

/-- Positive scaling of each embedded vertex preserves radial
embeddings and their labelled faces. See Cairns Lemma 5.3 and
M76 derivations 17--18. -/
theorem IsRadialEmbedding.pos_smul (hv : A.IsRadialEmbedding v)
    (r : E → ℝ) (hr : ∀ i, 0 < r (v i)) :
    A.IsRadialEmbedding (fun i => r (v i) • v i) := by
  classical
  obtain ⟨L, hfaces, hlin, hinj⟩ := hv.2
  have hvertices := vertices_eq_range_of_faces hfaces
  have hpos : ∀ x ∈ L.vertices, 0 < r x := by
    intro x hx
    rw [hvertices] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hr i
  have hvinj := SimplicialComplex.injOn_pos_smul_vertices hinj r hpos
  refine ⟨fun i j hij => hv.1 (hvinj ?_ ?_ hij), L.radialRescale hlin hinj r hpos, ?_,
    fun _ hs => SimplicialComplex.linearIndependent_radialRescale_face hlin hinj r hpos hs,
    SimplicialComplex.injOn_normalize_radialRescale hlin hinj r hpos⟩
  · rw [hvertices]
    exact mem_range_self i
  · rw [hvertices]
    exact mem_range_self j
  · ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hfaces] at hu
      obtain ⟨s, hs, hus⟩ := hu
      exact ⟨s, hs, by simp only [Finset.coe_image, hus, Set.image_image]⟩
    · rintro ⟨s, hs, hts⟩
      refine ⟨s.image v, ?_, ?_⟩
      · rw [hfaces]
        exact ⟨s, hs, Finset.coe_image⟩
      · apply Finset.coe_injective
        simpa only [Finset.coe_image, Set.image_image] using hts.symm

/-- Vertex normalization preserves the faithful radial realization.
See Cairns Lemma 5.3 and M76 derivation 18. -/
theorem IsRadialEmbedding.normalize (hv : A.IsRadialEmbedding v) :
    A.IsRadialEmbedding (fun i => NormedSpace.normalize (v i)) :=
  hv.pos_smul (fun x => ‖x‖⁻¹) (fun i => inv_pos.mpr (norm_pos_iff.mpr (hv.ne_zero i)))

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.VertexAbstractComplex
section
/-!
# Abstract complexes on the actual vertex type

Restrict a geometric complex's labels to its vertices. This gives an
abstract complex with every singleton present and exactly the original
geometric faces. A straight star's link thereby defines an element of
the radial vertex-embedding space. See Cairns 1940, Section 5, pp. 801--802
and M76 derivation 18.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

section General

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Restrict the abstract vertex type to the actual geometric vertices,
so that every singleton is a face. See Cairns p. 801 and M76 derivation 18. -/
def vertexAbstractComplex (K : SimplicialComplex 𝕜 E) : AbstractSimplicialComplex K.vertices where
  faces := {s | s.map (Function.Embedding.subtype _) ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.map_nonempty.mp (K.nonempty_of_mem_faces hs), ?_⟩
    intro t hts ht
    exact K.down_closed hs (Finset.map_subset_map.mpr hts) (Finset.map_nonempty.mpr ht)
  singleton_mem v := by
    change ({v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    rw [Finset.map_singleton]
    exact v.property

/-- Forgetting subtype labels recovers exactly the original face
collection. See Cairns p. 801 and M76 derivation 18. -/
theorem faces_eq_vertexAbstractComplex_images (K : SimplicialComplex 𝕜 E) :
    K.faces = {t : Finset E | ∃ s ∈ K.vertexAbstractComplex.faces,
      (t : Set E) = Subtype.val '' (s : Set K.vertices)} := by
  classical
  ext t
  constructor
  · intro ht
    have hv : ∀ x ∈ t, x ∈ K.vertices := by
      intro x hx
      rw [vertices_eq]
      exact mem_iUnion₂.mpr ⟨t, ht, hx⟩
    have he := Finset.subtype_map_of_mem hv
    refine ⟨t.subtype (fun x => x ∈ K.vertices), ?_, ?_⟩
    · change (t.subtype (fun x => x ∈ K.vertices)).map (Function.Embedding.subtype _) ∈ K.faces
      rwa [he]
    · simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using
        (congrArg (fun s : Finset E => (s : Set E)) he).symm
  · rintro ⟨s, hs, he⟩
    have heq : s.map (Function.Embedding.subtype _) = t := by
      apply Finset.coe_injective
      simpa only [Finset.coe_map, Function.Embedding.coe_subtype] using he.symm
    change s.map (Function.Embedding.subtype _) ∈ K.faces at hs
    rwa [heq] at hs

/-- Restricting to actual vertex labels preserves finiteness of the
face collection. See Cairns p. 801 and M76 derivation 18. -/
theorem finite_vertexAbstractComplex_faces {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) : K.vertexAbstractComplex.faces.Finite :=
  Set.Finite.preimage (Finset.map_injective (Function.Embedding.subtype _)).injOn hK

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forgetting vertex labels is a radial embedding of an independent,
radially injective geometric complex. See Cairns p. 801 and M76 derivation 18. -/
theorem isRadialEmbedding_vertex_inclusion (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    K.vertexAbstractComplex.IsRadialEmbedding ((↑) : K.vertices → E) :=
  ⟨Subtype.val_injective, K, K.faces_eq_vertexAbstractComplex_images, hlin, hinj⟩

variable [DecidableEq E]

/-- The link of zero in a straight complex is an actual radial vertex
embedding, supplying the input to the normalization deformation.
See Cairns p. 802 and M76 derivation 18. -/
theorem isRadialEmbedding_link_vertex_inclusion (K : SimplicialComplex ℝ E) :
    (K.link 0).vertexAbstractComplex.IsRadialEmbedding ((↑) : (K.link 0).vertices → E) :=
  (K.link 0).isRadialEmbedding_vertex_inclusion
    (fun _ hs => linearIndependent_of_mem_link_zero hs) (injOn_normalize_link K)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.IndependentRealization
section
/-!
# General-position geometric realizations

Independent position vectors realize every abstract simplicial complex
on their labels faithfully and radially. This is the general-position
source of Cairns 1940, Section 3, pp. 798--799, and Lemma 5.1,
p. 801. See M76 derivation 26.
-/

set_option autoImplicit false

open Set Geometry

namespace AbstractSimplicialComplex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : ι → E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem image_face_subset_range {A : AbstractSimplicialComplex ι}
    [DecidableEq E] {t : Finset E}
    (ht : t ∈ (A.toPreAbstractSimplicialComplex.map v).faces) :
    (t : Set E) ⊆ range v := by
  obtain ⟨s, _, rfl⟩ := ht
  simpa only [Finset.coe_image] using image_subset_range v s

/-- The geometric realization whose vertices are an independent
family, with exactly the prescribed labelled faces.
See Cairns pp. 798--799 and M76 derivation 26. -/
noncomputable def independentComplex (A : AbstractSimplicialComplex ι)
    (hv : LinearIndependent ℝ v) : SimplicialComplex ℝ E := by
  classical
  refine { A.toPreAbstractSimplicialComplex.map v with
    indep := fun hs => (hv.linearIndepOn_id.mono (image_face_subset_range hs)).affineIndependent
    inter_subset_convexHull := ?_ }
  intro s t hs ht
  have hsub : ((s ∪ t : Finset E) : Set E) ⊆ range v := by
    simpa only [Finset.coe_union] using
      union_subset (image_face_subset_range hs) (image_face_subset_range ht)
  exact ((hv.linearIndepOn_id.mono hsub).affineIndependent.convexHull_inter').symm.subset

/-- Faces of the independent realization are precisely the labelled
abstract faces. See Cairns p. 799 and M76 derivation 26. -/
theorem independentComplex_faces (A : AbstractSimplicialComplex ι)
    (hv : LinearIndependent ℝ v) :
    (A.independentComplex hv).faces =
      {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)} := by
  classical
  ext t
  change (∃ s ∈ A.faces, s.image v = t) ↔ _
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, Finset.coe_image⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨s, hs, Finset.coe_injective (Finset.coe_image.trans he.symm)⟩

/-- Every abstract complex has a faithful radial realization on any
linearly independent assignment of position vectors.
See Cairns pp. 798--799 and M76 derivation 26. -/
theorem isRadialEmbedding_of_linearIndependent (A : AbstractSimplicialComplex ι)
    (hv : LinearIndependent ℝ v) : A.IsRadialEmbedding v := by
  classical
  refine ⟨hv.injective, A.independentComplex hv, A.independentComplex_faces hv,
    fun _ ht => hv.linearIndepOn_id.mono (image_face_subset_range ht), ?_⟩
  apply hv.linearIndepOn_id.injOn_normalize_convexHull.mono
  intro x hx
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  exact convexHull_mono (image_face_subset_range hs) hxs

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.ConeSimplex
section
/-!
# Simplices coned to the origin

Independent position vectors give an affinely independent simplex after
adjoining zero. Nonzero points of its cone hull lie on positive segments
to the base. See Cairns 1940, pp. 799, 801--802 and M76 derivation 19.
-/

set_option autoImplicit false

open Set NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Adjoining zero to independent position vectors gives an affinely
independent set. See Cairns' conical stars on p. 799 and M76 derivation 19. -/
theorem LinearIndependent.affineIndependent_insert_zero {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    AffineIndependent ℝ ((↑) : ↥(insert (0 : E) s) → E) := by
  have hnonzero : ∀ x ∈ s, x ≠ (0 : E) := fun x hx he =>
    hs.zero_notMem_convexHull (he ▸ subset_convexHull ℝ s hx)
  have h := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton
    ℝ hnonzero (0 : E)).mp hs
  let f : ↥(insert (0 : E) s) →
      ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' s) :=
    fun x => ⟨x.val, by
      rcases x.property with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨x.val, hx, by simp [vadd_eq_add]⟩⟩
  exact h.comp_embedding ⟨f, fun x y hxy => Subtype.ext
    (congrArg (fun z : ↥({(0 : E)} ∪ (fun v : E => v +ᵥ (0 : E)) '' s) => (z : E)) hxy)⟩

/-- A nonzero point in the convex hull with zero adjoined lies on a
positive segment to a base-hull point. The base may initially be empty.
See Cairns pp. 799, 802 and M76 derivation 19. -/
theorem exists_pos_smul_of_mem_convexHull_insert_zero {s : Set E} {x : E}
    (hx : x ∈ convexHull ℝ (insert (0 : E) s)) (hx0 : x ≠ 0) :
    ∃ y ∈ convexHull ℝ s, ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  have hs : s.Nonempty := by
    by_contra hs
    exact hx0 (by simpa [Set.not_nonempty_iff_eq_empty.mp hs] using hx)
  rw [convexHull_insert hs, mem_convexJoin] at hx
  obtain ⟨p, hp, y, hy, a, b, ha, hb, hab, heq⟩ := hx
  rw [mem_singleton_iff] at hp
  subst p
  simp only [smul_zero, zero_add] at heq
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_smul] at heq
    exact hx0 heq.symm
  exact ⟨y, hy, b, ⟨lt_of_le_of_ne hb hb0.symm, by linarith⟩, heq.symm⟩

/-- The segment from zero to a base-hull point lies in the coned hull.
See Cairns pp. 799, 802 and M76 derivation 19. -/
theorem smul_mem_convexHull_insert_zero {s : Set E} {x : E} (hx : x ∈ convexHull ℝ s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r • x ∈ convexHull ℝ (insert (0 : E) s) :=
  (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ _ (Set.mem_insert _ _))
    (convexHull_mono (Set.subset_insert _ _) hx) hr
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialCone
section
/-!
# Geometric cones on radial simplicial complexes

Adjoining the origin to every face of a radially embedded complex gives
a geometric simplicial cone. This reconstructs closed stars from their
links. See Cairns 1940, pp. 799, 801--802 and M76 derivation 19.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

omit [NormedSpace ℝ E] in
private theorem subset_insert_erased (s : Finset E) :
    (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
  intro x hx
  by_cases h : x = 0
  · exact Or.inl h
  · exact Or.inr (Finset.mem_erase.mpr ⟨h, hx⟩)

private theorem cone_face_independent
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    {s : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces) :
    AffineIndependent ℝ ((↑) : s → E) := by
  rcases hs with he | hface
  · apply (affineIndependent_of_subsingleton ℝ ((↑) : ↥({(0 : E)} : Set E) → E)).mono
    intro x hx
    change x = 0
    by_contra hx0
    have hmem : x ∈ s.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
    exact Finset.notMem_empty x (he ▸ hmem)
  · exact (hlin _ hface).affineIndependent_insert_zero.mono (subset_insert_erased s)

private theorem cone_face_zero_mem
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    {s : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)
    (hzero : (0 : E) ∈ convexHull ℝ (s : Set E)) : (0 : E) ∈ s := by
  by_contra hs0
  rw [Finset.erase_eq_of_notMem hs0] at hs
  rcases hs with he | hface
  · simp [he] at hzero
  · exact (hlin _ hface).zero_notMem_convexHull hzero

private theorem cone_face_base_point {s : Finset E}
    (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hx0 : x ≠ 0) :
    s.erase 0 ∈ K.faces ∧
      ∃ y ∈ convexHull ℝ (s.erase 0 : Set E), ∃ r ∈ Ioc (0 : ℝ) 1, x = r • y := by
  obtain ⟨y, hy, r, hr, he⟩ := exists_pos_smul_of_mem_convexHull_insert_zero
    (convexHull_mono (subset_insert_erased s) hx) hx0
  have hsK : s.erase 0 ∈ K.faces := hs.resolve_left (fun hempty => by simp [hempty] at hy)
  exact ⟨hsK, y, hy, r, hr, he⟩

private theorem cone_faces_inter_subset
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    {s t : Finset E} (hs : s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)
    (ht : t.erase 0 = ∅ ∨ t.erase 0 ∈ K.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ t) := by
  rintro x ⟨hxs, hxt⟩
  by_cases hx0 : x = 0
  · subst x
    exact subset_convexHull ℝ _ ⟨cone_face_zero_mem hlin hs hxs, cone_face_zero_mem hlin ht hxt⟩
  obtain ⟨hsK, y, hy, a, ha, hxa⟩ := cone_face_base_point hs hxs hx0
  obtain ⟨htK, z, hz, b, hb, hxb⟩ := cone_face_base_point ht hxt hx0
  have hyx : NormedSpace.normalize y = NormedSpace.normalize x := by
    rw [hxa, normalize_smul_of_pos ha.1]
  have hzx : NormedSpace.normalize z = NormedSpace.normalize x := by
    rw [hxb, normalize_smul_of_pos hb.1]
  have hyz := hinj (convexHull_subset_space hsK hy) (convexHull_subset_space htK hz)
    (hyx.trans hzx.symm)
  have hyinter := K.inter_subset_convexHull hsK htK ⟨hy, hyz ▸ hz⟩
  have hsubset : (s.erase 0 : Set E) ∩ (t.erase 0 : Set E) ⊆ (s : Set E) ∩ t :=
    fun _ hv => ⟨Finset.erase_subset _ _ hv.1, Finset.erase_subset _ _ hv.2⟩
  have hybase : y ∈ convexHull ℝ ((s : Set E) ∩ t) := convexHull_mono hsubset hyinter
  by_cases hs0 : (0 : E) ∈ s
  · by_cases ht0 : (0 : E) ∈ t
    · rw [hxa]
      exact (convex_convexHull ℝ ((s : Set E) ∩ t)).smul_mem_of_zero_mem
        (subset_convexHull ℝ _ ⟨hs0, ht0⟩) hybase ⟨ha.1.le, ha.2⟩
    · have hxt' : x ∈ convexHull ℝ (t.erase 0 : Set E) := by
        simpa only [Finset.erase_eq_of_notMem ht0] using hxt
      have hxy := hinj (convexHull_subset_space htK hxt')
        (convexHull_subset_space hsK hy) hyx.symm
      simpa only [hxy] using hybase
  · have hxs' : x ∈ convexHull ℝ (s.erase 0 : Set E) := by
      simpa only [Finset.erase_eq_of_notMem hs0] using hxs
    have hxy := hinj (convexHull_subset_space hsK hxs')
      (convexHull_subset_space hsK hy) hyx.symm
    simpa only [hxy] using hybase

/-- Cone a complex to zero. Independent faces and injective central
projection ensure the geometric intersection law. The empty base has
the one-point cone. See Cairns pp. 799, 802 and M76 derivation 19. -/
def coneAtZero (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) : SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ (s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces)}
  indep hs := cone_face_independent hlin hs.2
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨ht, ?_⟩
    by_cases he : t.erase 0 = ∅
    · exact Or.inl he
    · right
      rcases hs.2 with hs' | hs'
      · have hsub := Finset.erase_subset_erase (0 : E) hts
        rw [hs'] at hsub
        exact (he (Finset.subset_empty.mp hsub)).elim
      · exact K.down_closed hs' (Finset.erase_subset_erase _ hts)
          (Finset.nonempty_iff_ne_empty.mpr he)
  inter_subset_convexHull hs ht := cone_faces_inter_subset hlin hinj hs.2 ht.2

/-- Face membership in the geometric cone is given by deleting its
center. See Cairns p. 799 and M76 derivation 19. -/
theorem mem_coneAtZero_faces
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) (s : Finset E) :
    s ∈ (K.coneAtZero hlin hinj).faces ↔
      s.Nonempty ∧ (s.erase 0 = ∅ ∨ s.erase 0 ∈ K.faces) := Iff.rfl

/-- The cone contains its center, even for an empty base complex.
See Cairns p. 799 and M76 derivation 19. -/
theorem zero_mem_coneAtZero_vertices
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (0 : E) ∈ (K.coneAtZero hlin hinj).vertices :=
  ⟨Finset.singleton_nonempty _, Or.inl (by simp)⟩

/-- Every base face remains a face of its cone.
See Cairns p. 799 and M76 derivation 19. -/
theorem le_coneAtZero
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) : K ≤ K.coneAtZero hlin hinj := by
  intro s hs
  have hs0 : (0 : E) ∉ s := fun h =>
    (hlin s hs).zero_notMem_convexHull (subset_convexHull ℝ _ h)
  exact ⟨K.nonempty_of_mem_faces hs, Or.inr (by rwa [Finset.erase_eq_of_notMem hs0])⟩

/-- The link of the cone center is exactly the original complex.
See Cairns p. 802 and M76 derivation 19. -/
theorem link_coneAtZero
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.coneAtZero hlin hinj).link 0 = K := by
  ext s
  constructor
  · intro hs
    have hbase := hs.1.2
    rw [Finset.erase_eq_of_notMem hs.2.1] at hbase
    exact hbase.resolve_left hs.1.1.ne_empty
  · intro hs
    have hs0 : (0 : E) ∉ s := fun h =>
      (hlin s hs).zero_notMem_convexHull (subset_convexHull ℝ _ h)
    exact ⟨le_coneAtZero hlin hinj hs, hs0, Finset.insert_nonempty _ _,
      Or.inr (by rwa [Finset.erase_insert hs0])⟩

/-- Every face of a geometric cone belongs to the closed star of its
center. See Cairns p. 799 and M76 derivation 19. -/
theorem closedStar_coneAtZero
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.coneAtZero hlin hinj).closedStar 0 = K.coneAtZero hlin hinj := by
  ext s
  refine ⟨fun hs => hs.1, fun hs => ⟨hs, Finset.insert_nonempty _ _, ?_⟩⟩
  simpa only [Finset.erase_insert_eq_erase] using hs.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.ConicalStar
section
/-!
# Finite cones and reconstruction of closed stars

A geometric cone has precisely its base vertices and its center, remains
finite when its base is finite, and reconstructs the closed star of a
vertex from its link. See Cairns 1940, pp. 799, 801--802 and M76 derivation 19.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- The cone vertices are exactly the base vertices and zero.
See Cairns p. 799 and M76 derivation 19. -/
theorem coneAtZero_vertices
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.coneAtZero hlin hinj).vertices = insert (0 : E) K.vertices := by
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hbase := hx.2
      have hnot : (0 : E) ∉ ({x} : Finset E) := by simpa using Ne.symm hx0
      rw [Finset.erase_eq_of_notMem hnot] at hbase
      exact hbase.resolve_left (Finset.singleton_nonempty x).ne_empty
  · rintro (hx | hx)
    · subst x
      exact zero_mem_coneAtZero_vertices hlin hinj
    · exact le_coneAtZero hlin hinj hx

/-- Inserting the center into a base face gives a cone face.
See Cairns p. 799 and M76 derivation 19. -/
theorem insert_zero_mem_coneAtZero_faces
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    {s : Finset E} (hs : s ∈ K.faces) : insert (0 : E) s ∈ (K.coneAtZero hlin hinj).faces := by
  have hs0 : (0 : E) ∉ s := fun h =>
    (hlin s hs).zero_notMem_convexHull (subset_convexHull ℝ _ h)
  exact ⟨Finset.insert_nonempty _ _, Or.inr (by rwa [Finset.erase_insert hs0])⟩

/-- Coning preserves finiteness of the face collection.
See Cairns p. 799 and M76 derivation 19. -/
theorem finite_coneAtZero_faces (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.coneAtZero hlin hinj).faces.Finite := by
  apply ((hK.union (hK.image (fun s => insert (0 : E) s))).union
    (Set.finite_singleton ({0} : Finset E))).subset
  intro s hs
  rcases hs.2 with he | hface
  · right
    rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
    · exact (hs.1.ne_empty he).elim
    · exact he
  · left
    by_cases hs0 : (0 : E) ∈ s
    · exact Or.inr ⟨s.erase 0, hface, Finset.insert_erase hs0⟩
    · exact Or.inl (by simpa only [Finset.erase_eq_of_notMem hs0] using hface)

/-- A closed star of an actual vertex is exactly the cone on its link.
The vertex hypothesis includes the isolated-center case. See Cairns
pp. 799, 802 and M76 derivation 19. -/
theorem coneAtZero_link_eq_closedStar (K : SimplicialComplex ℝ E)
    (hzero : (0 : E) ∈ K.vertices) :
    (K.link 0).coneAtZero (fun _ hs => linearIndependent_of_mem_link_zero hs)
      (injOn_normalize_link K) = K.closedStar 0 := by
  ext s
  constructor
  · intro hs
    rcases hs.2 with he | hlink
    · rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
      · exact (hs.1.ne_empty he).elim
      · subst s
        refine ⟨hzero, ?_⟩
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self (0 : E))]
        exact hzero
    · have hsubset : s ⊆ insert (0 : E) (s.erase 0) := Finset.insert_erase_subset _ _
      refine ⟨K.down_closed hlink.2.2 hsubset hs.1, ?_⟩
      exact K.down_closed hlink.2.2
        ((Finset.insert_subset_insert 0 hsubset).trans (by simp)) (Finset.insert_nonempty _ _)
  · intro hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    by_cases he : s.erase 0 = ∅
    · exact Or.inl he
    · right
      exact ⟨K.down_closed hs.1 (Finset.erase_subset _ _) (Finset.nonempty_iff_ne_empty.mpr he),
        Finset.notMem_erase _ _,
        K.down_closed hs.2 (Finset.insert_subset_insert 0 (Finset.erase_subset _ _))
          (Finset.insert_nonempty _ _)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.ConicalVertexMaps
section
/-!
# Extending simplicial vertex maps over cones

Inverse face-preserving vertex maps fixing zero induce piecewise affine
homeomorphisms of finite cones. See Cairns 1940, pp. 799, 801--802 and
M76 derivation 20.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- A face-preserving vertex map fixing zero preserves cone faces.
See Cairns pp. 799, 801 and M76 derivation 20. -/
theorem coneAtZero_face_images
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinjK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ s ∈ L.faces, LinearIndependent ℝ ((↑) : s → F))
    (hinjL : InjOn (NormedSpace.normalize : F → F) L.space)
    (v : E → F) (hv0 : v 0 = 0)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F)) :
    ∀ s ∈ (K.coneAtZero hlinK hinjK).faces,
      ∃ t ∈ (L.coneAtZero hlinL hinjL).faces, v '' (s : Set E) ⊆ (t : Set F) := by
  intro s hs
  rcases hs.2 with he | hface
  · refine ⟨{0}, zero_mem_coneAtZero_vertices hlinL hinjL, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      by_contra hx0
      have hmem := Finset.mem_erase.mpr ⟨hx0, hx⟩
      rw [he] at hmem
      exact Finset.notMem_empty x hmem
    simp [hx0, hv0]
  · obtain ⟨t, ht, hst⟩ := hv _ hface
    refine ⟨insert (0 : F) t, insert_zero_mem_coneAtZero_faces hlinL hinjL ht, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simp [hx0, hv0]
    · exact Finset.mem_insert_of_mem (hst ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩, rfl⟩)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Inverse vertex maps preserving base faces and fixing zero induce a
PL homeomorphism of the cones. See Cairns pp. 799, 801--802 and
M76 derivation 20. -/
theorem exists_cone_homeomorph_of_vertex_maps (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinjK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ s ∈ L.faces, LinearIndependent ℝ ((↑) : s → F))
    (hinjL : InjOn (NormedSpace.normalize : F → F) L.space)
    (v : E → F) (w : F → E) (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E)
      (e : (K.coneAtZero hlinK hinjK).space ≃ₜ (L.coneAtZero hlinL hinjL).space),
      (K.coneAtZero hlinK hinjK).AffineOnFaces f ∧
      (L.coneAtZero hlinL hinjL).AffineOnFaces g ∧
      EqOn f v (K.coneAtZero hlinK hinjK).vertices ∧
      EqOn g w (L.coneAtZero hlinL hinjL).vertices ∧
      (∀ x : (K.coneAtZero hlinK hinjK).space, (e x : F) = f x) ∧
      (∀ y : (L.coneAtZero hlinL hinjL).space, (e.symm y : E) = g y) := by
  apply (K.coneAtZero hlinK hinjK).exists_homeomorph_of_vertex_maps
    (L.coneAtZero hlinL hinjL) (finite_coneAtZero_faces hK hlinK hinjK) v w
    (coneAtZero_face_images hlinK hinjK hlinL hinjL v hv0 hv)
    (coneAtZero_face_images hlinL hinjL hlinK hinjK w hw0 hw)
  · intro x hx
    rw [coneAtZero_vertices] at hx
    rcases hx with hx | hx
    · rw [hx, hv0, hw0]
    · exact hleft hx
  · intro y hy
    rw [coneAtZero_vertices] at hy
    rcases hy with hy | hy
    · rw [hy, hw0, hv0]
    · exact hright hy

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConicalLinearProjection
section
/-!
# Linear projections realizing conical homeomorphisms

A linear map inducing a faithful correspondence of radial link faces
restricts to a PL homeomorphism of the entire cones. Its inverse is
affine on target faces. This is the projection construction of Cairns
1940, Section 3, p. 799; see M76 derivation 26.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

omit [DecidableEq E] in
/-- Exact images of all faces give the exact image of the vertex set.
See Cairns p. 799 and M76 derivation 26. -/
theorem vertices_image_of_faces {v : E → F}
    (hfaces : L.faces = (fun s : Finset E => s.image v) '' K.faces) :
    L.vertices = v '' K.vertices := by
  ext y
  constructor
  · intro hy
    change {y} ∈ L.faces at hy
    rw [hfaces] at hy
    obtain ⟨s, hs, he⟩ := hy
    dsimp only at he
    have hmem : y ∈ s.image v := by rw [he]; simp
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hmem
    exact ⟨x, K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _), hxy⟩
  · rintro ⟨x, hx, rfl⟩
    change {v x} ∈ L.faces
    rw [hfaces]
    exact ⟨{x}, hx, by simp⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A linear map with faithful radial face images is a homeomorphism
on the full cone, with a face-affine inverse. The forward map is the
given linear projection itself. See Cairns p. 799 and M76 derivation 26. -/
theorem exists_cone_homeomorph_of_linear_map (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinjK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ s ∈ L.faces, LinearIndependent ℝ ((↑) : s → F))
    (hinjL : InjOn (NormedSpace.normalize : F → F) L.space)
    (Q : E →L[ℝ] F) (hQ : InjOn Q K.vertices)
    (hfaces : L.faces = (fun s : Finset E => s.image Q) '' K.faces) :
    ∃ (g : F → E)
      (e : (K.coneAtZero hlinK hinjK).space ≃ₜ (L.coneAtZero hlinL hinjL).space),
      (L.coneAtZero hlinL hinjL).AffineOnFaces g ∧
      (∀ x : (K.coneAtZero hlinK hinjK).space, (e x : F) = Q x) ∧
      (∀ y : (L.coneAtZero hlinL hinjL).space, (e.symm y : E) = g y) := by
  let w : F → E := fun y => if y = 0 then 0 else Function.invFunOn Q K.vertices y
  have hvertices := vertices_image_of_faces hfaces
  have hleft : LeftInvOn w Q K.vertices := by
    intro x hx
    have hvx : Q x ∈ L.vertices := hvertices ▸ mem_image_of_mem Q hx
    have hne : Q x ≠ 0 := by
      intro he
      apply (hlinL {Q x} hvx).zero_notMem_convexHull
      simp [he]
    dsimp only [w]
    rw [if_neg hne]
    exact hQ.leftInvOn_invFunOn hx
  have hvfaces : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
      Q '' (s : Set E) ⊆ (t : Set F) := by
    intro s hs
    exact ⟨s.image Q, hfaces ▸ mem_image_of_mem _ hs, by simp⟩
  have hwfaces : ∀ t ∈ L.faces, ∃ s ∈ K.faces,
      w '' (t : Set F) ⊆ (s : Set E) := by
    intro t ht
    rw [hfaces] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨s, hs, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hleft (K.down_closed hs (Finset.singleton_subset_iff.mpr hx)
      (Finset.singleton_nonempty _))]
    exact hx
  have hright : RightInvOn w Q L.vertices := by
    intro y hy
    rw [hvertices] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft hx]
  obtain ⟨f, g, e, hf, hg, hfv, _, hef, heg⟩ :=
    K.exists_cone_homeomorph_of_vertex_maps L hK hlinK hinjK hlinL hinjL
      Q w (map_zero Q) (by simp [w]) hvfaces hwfaces hleft hright
  have hfQ : EqOn f Q (K.coneAtZero hlinK hinjK).space :=
    hf.eqOn_of_eqOn_vertices
      ((K.coneAtZero hlinK hinjK).affineOnFaces_affine Q.toContinuousAffineMap) hfv
  exact ⟨g, e, hg, fun x => (hef x).trans (hfQ x.property), heg⟩

/-- The same ambient linear map is injective on the source cone.
See Cairns p. 799 and M76 derivation 26. -/
theorem linear_injOn_cone_of_face_images (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinjK : InjOn (NormedSpace.normalize : E → E) K.space)
    (hlinL : ∀ s ∈ L.faces, LinearIndependent ℝ ((↑) : s → F))
    (hinjL : InjOn (NormedSpace.normalize : F → F) L.space)
    (Q : E →L[ℝ] F) (hQ : InjOn Q K.vertices)
    (hfaces : L.faces = (fun s : Finset E => s.image Q) '' K.faces) :
    InjOn Q (K.coneAtZero hlinK hinjK).space := by
  obtain ⟨_, e, _, he, _⟩ := K.exists_cone_homeomorph_of_linear_map L hK
    hlinK hinjK hlinL hinjL Q hQ hfaces
  intro x hx y hy hxy
  have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
    Subtype.ext ((he ⟨x, hx⟩).trans (hxy.trans (he ⟨y, hy⟩).symm))
  exact congrArg Subtype.val (e.injective hexy)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Isotopy.RadialRescalingHomotopy
section
/-!
# A continuous PL deformation for radial vertex rescaling

Linear interpolation between the identity and a positive radial vertex
map stays an embedding of the carrier at every time. Joint continuity
uses one explicit interpolation formula. See Cairns 1940, Lemma 5.3,
pp. 801--802 and M76 derivation 17. This treats a fixed embedded complex;
dependence on varying original embeddings is a separate assertion.
-/

set_option autoImplicit false

open Set NormedSpace
open scoped unitInterval

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f g : E → F}

/-- Interpolation of two face-affine maps remains affine on each face.
See the vertex deformation in Cairns p. 801 and M76 derivation 17. -/
theorem AffineOnFaces.interpolate (hf : K.AffineOnFaces f) (hg : K.AffineOnFaces g) (t : ℝ) :
    K.AffineOnFaces (fun x => (1 - t) • f x + t • g x) := by
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg s hs
  refine ⟨(1 - t) • a + t • b, fun x hx => ?_⟩
  simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply, ha hx, hb hx]

/-- Interpolation of the positive numbers one and r stays positive
throughout the closed unit interval. See Cairns p. 801 and M76 derivation 17. -/
theorem radial_interpolation_pos {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t + t * r := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hr)

variable [DecidableEq E] [FiniteDimensional ℝ E] {f : E → E}

/-- At each time, the explicit interpolation is the homeomorphism
onto the complex with interpolated vertex radii. The inverse remains
affine on every target face. See Cairns Lemma 5.3 and M76 derivation 17. -/
theorem exists_radial_interpolation_homeomorph
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (hf : K.AffineOnFaces f) (hfv : EqOn f (fun x => r x • x) K.vertices)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ (g : E → E)
      (e : K.space ≃ₜ
        (K.radialRescale hlin hinj (fun x => 1 - t + t * r x)
          (fun x hx => radial_interpolation_pos (hr x hx) ht)).space),
      (K.radialRescale hlin hinj (fun x => 1 - t + t * r x)
        (fun x hx => radial_interpolation_pos (hr x hx) ht)).AffineOnFaces g ∧
      (∀ x : K.space, (e x : E) = (1 - t) • (x : E) + t • f x) ∧
      (∀ y, (e.symm y : E) = g y) := by
  obtain ⟨F, g, e, hF, hg, hFv, heF, heg⟩ :=
    K.exists_radialRescale_homeomorph hK hlin hinj (fun x => 1 - t + t * r x)
      (fun x hx => radial_interpolation_pos (hr x hx) ht)
  have hinterp := (K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)).interpolate hf t
  have heq : EqOn F (fun x => (1 - t) • x + t • f x) K.space :=
    hF.eqOn_of_eqOn_vertices hinterp (fun x hx => by
      simp only [hFv hx, hfv hx, add_smul, mul_smul])
  exact ⟨g, e, hg, fun x => (heF x).trans (heq x.property), heg⟩

/-- The explicit radial vertex interpolation is a homotopy through
embeddings affine on the fixed source faces. See Cairns Lemma 5.3,
pp. 801--802 and M76 derivation 17. -/
noncomputable def radialRescaleHomotopy
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (hf : K.AffineOnFaces f) (hfv : EqOn f (fun x => r x • x) K.vertices) :
    ContinuousMap.HomotopyWith
      (⟨Subtype.val, continuous_subtype_val⟩ : C(K.space, E))
      ⟨fun x => f x, (hf.continuousOn hK).domRestrict⟩
      (fun F => Topology.IsEmbedding F ∧
        ∃ g : E → E, K.AffineOnFaces g ∧ ∀ x : K.space, g x = F x) where
  toFun tx := (1 - (tx.1 : ℝ)) • (tx.2 : E) + (tx.1 : ℝ) • f tx.2
  continuous_toFun := by
    have ht : Continuous (fun tx : I × K.space => (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun tx : I × K.space => (tx.2 : E)) :=
      continuous_subtype_val.comp continuous_snd
    have hfx : Continuous (fun tx : I × K.space => f tx.2) :=
      (hf.continuousOn hK).domRestrict.comp continuous_snd
    exact ((continuous_const.sub ht).smul hx).add (ht.smul hfx)
  map_zero_left x := by simp
  map_one_left x := by
    change (1 - (1 : ℝ)) • (x : E) + (1 : ℝ) • f x = f x
    simp
  prop' t := by
    obtain ⟨g, e, _, he, _⟩ :=
      exists_radial_interpolation_homeomorph hK hlin hinj r hr hf hfv t.property
    refine ⟨?_, fun x => (1 - (t : ℝ)) • x + (t : ℝ) • f x,
      (K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)).interpolate hf t, fun _ => rfl⟩
    have h := (Topology.IsEmbedding.subtypeVal).comp e.isEmbedding
    convert h using 1
    ext x
    exact (he x).symm

/-- A vertex whose target radius is unchanged is fixed for the whole
radial interpolation. See Cairns p. 801 and M76 derivation 17. -/
theorem radialRescaleHomotopy_fixed_vertex
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (hf : K.AffineOnFaces f) (hfv : EqOn f (fun x => r x • x) K.vertices)
    {x : E} (hx : x ∈ K.vertices) (hxr : r x = 1) (t : I) :
    radialRescaleHomotopy hK hlin hinj r hr hf hfv (t, ⟨x, vertices_subset_space hx⟩) = x := by
  change (1 - (t : ℝ)) • x + (t : ℝ) • f x = x
  simp only [hfv hx, hxr, one_smul]
  rw [← add_smul]
  simp

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.RadialEmbeddingNormalization
section
/-!
# Normalization of radial embedding spaces

The vertex-coordinate space of radial embeddings deforms onto its
unit-vertex subspace. The deformation is jointly continuous in time
and the original embedding and fixes that subspace. This is the radial
deformation in Cairns 1940, Lemma 5.3, pp. 801--802 before taking any
coordinate-change quotient. See M76 derivation 18.
-/

set_option autoImplicit false

open Set NormedSpace
open scoped unitInterval

namespace AbstractSimplicialComplex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : AbstractSimplicialComplex ι}

/-- Normalize all vertices of a radial embedding. See Cairns
Lemma 5.3, pp. 801--802 and M76 derivation 18. -/
noncomputable def RadialEmbedding.normalized (v : A.RadialEmbedding E) : A.RadialEmbedding E :=
  ⟨fun i => NormedSpace.normalize (v.val i), v.property.normalize⟩

/-- Vertex normalization is continuous in the actual vertex topology.
See Cairns p. 801 and M76 derivation 18. -/
theorem RadialEmbedding.continuous_normalized :
    Continuous (RadialEmbedding.normalized : A.RadialEmbedding E → A.RadialEmbedding E) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro v
  exact (continuousAt_normalize_of_ne_zero (v.property.ne_zero i)).comp
    (f := fun v : A.RadialEmbedding E => v.val i)
    (((continuous_apply i).comp continuous_subtype_val).continuousAt)

/-- Every vertex of the normalized embedding lies on the unit sphere.
See Cairns p. 801 and M76 derivation 18. -/
theorem RadialEmbedding.norm_normalized (v : A.RadialEmbedding E) (i : ι) :
    ‖v.normalized.val i‖ = 1 := norm_normalize (v.property.ne_zero i)

/-- Normalization fixes an embedding whose vertices are already unit
vectors. See Cairns Lemma 5.3 and M76 derivation 18. -/
theorem RadialEmbedding.normalized_eq_self (v : A.RadialEmbedding E)
    (hv : ∀ i, ‖v.val i‖ = 1) : v.normalized = v :=
  Subtype.ext (funext fun i => normalize_eq_self_of_norm_eq_one (hv i))

/-- Move each vertex along its segment to the unit sphere. Positive
radial scaling keeps the result in the radial embedding space.
See Cairns Lemma 5.3 and M76 derivation 18. -/
noncomputable def RadialEmbedding.interpolate (t : I) (v : A.RadialEmbedding E) :
    A.RadialEmbedding E :=
  ⟨fun i => (1 - (t : ℝ)) • v.val i + (t : ℝ) • NormedSpace.normalize (v.val i), by
    have h := v.property.pos_smul (fun x => 1 - (t : ℝ) + (t : ℝ) * ‖x‖⁻¹)
      (fun i => Geometry.SimplicialComplex.radial_interpolation_pos
        (inv_pos.mpr (norm_pos_iff.mpr (v.property.ne_zero i))) t.property)
    simpa only [add_smul, mul_smul, NormedSpace.normalize] using h⟩

/-- The deformation is continuous simultaneously in time and every
vertex coordinate. See Cairns p. 801 and M76 derivation 18. -/
theorem RadialEmbedding.continuous_interpolate :
    Continuous (fun tv : I × A.RadialEmbedding E => tv.2.interpolate tv.1) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have ht : Continuous (fun tv : I × A.RadialEmbedding E => (tv.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hv : Continuous (fun tv : I × A.RadialEmbedding E => tv.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hn : Continuous (fun tv : I × A.RadialEmbedding E =>
      NormedSpace.normalize (tv.2.val i)) :=
    (continuous_apply i).comp (continuous_subtype_val.comp
      (RadialEmbedding.continuous_normalized.comp continuous_snd))
  exact ((continuous_const.sub ht).smul hv).add (ht.smul hn)

/-- At time zero, every original vertex is unchanged.
See Cairns p. 801 and M76 derivation 18. -/
@[simp] theorem RadialEmbedding.interpolate_zero (v : A.RadialEmbedding E) :
    v.interpolate 0 = v := by
  apply Subtype.ext
  funext i
  change (1 - (0 : ℝ)) • v.val i + (0 : ℝ) • NormedSpace.normalize (v.val i) = v.val i
  simp

/-- At time one, all vertices have been normalized.
See Cairns p. 801 and M76 derivation 18. -/
@[simp] theorem RadialEmbedding.interpolate_one (v : A.RadialEmbedding E) :
    v.interpolate 1 = v.normalized := by
  apply Subtype.ext
  funext i
  change (1 - (1 : ℝ)) • v.val i + (1 : ℝ) • NormedSpace.normalize (v.val i) =
    NormedSpace.normalize (v.val i)
  simp

/-- The entire deformation fixes the unit-vertex subspace.
See Cairns Lemma 5.3 and M76 derivation 18. -/
theorem RadialEmbedding.interpolate_eq_self (v : A.RadialEmbedding E)
    (hv : ∀ i, ‖v.val i‖ = 1) (t : I) : v.interpolate t = v := by
  apply Subtype.ext
  funext i
  change (1 - (t : ℝ)) • v.val i + (t : ℝ) • NormedSpace.normalize (v.val i) = v.val i
  rw [normalize_eq_self_of_norm_eq_one (hv i), ← add_smul]
  simp

/-- The radial normalization as an actual homotopy of vertex spaces.
See Cairns Lemma 5.3 and M76 derivation 18. -/
noncomputable def radialNormalizationHomotopy (A : AbstractSimplicialComplex ι)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.Homotopy (ContinuousMap.id (A.RadialEmbedding E))
      ⟨RadialEmbedding.normalized, RadialEmbedding.continuous_normalized⟩ where
  toFun tv := tv.2.interpolate tv.1
  continuous_toFun := RadialEmbedding.continuous_interpolate
  map_zero_left v := v.interpolate_zero
  map_one_left v := v.interpolate_one

/-- The unit-vertex subspace, with its inherited vertex topology.
See Cairns' normalized mapping space on p. 801 and M76 derivation 18. -/
abbrev UnitRadialEmbedding (A : AbstractSimplicialComplex ι) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  {v : A.RadialEmbedding E // ∀ i, ‖v.val i‖ = 1}

/-- The full radial embedding space and its unit-vertex subspace are
homotopy equivalent via normalization and inclusion. This precedes the
coordinate-change quotient in Cairns Lemma 5.3; see M76 derivation 18. -/
noncomputable def radialNormalizationHomotopyEquiv (A : AbstractSimplicialComplex ι)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousMap.HomotopyEquiv (A.RadialEmbedding E) (A.UnitRadialEmbedding E) where
  toFun := ⟨fun v => ⟨v.normalized, v.norm_normalized⟩,
    RadialEmbedding.continuous_normalized.subtype_mk _⟩
  invFun := ⟨Subtype.val, continuous_subtype_val⟩
  left_inv := ⟨(radialNormalizationHomotopy A E).symm⟩
  right_inv := by
    have heq : (⟨fun v : A.RadialEmbedding E => ⟨v.normalized, v.norm_normalized⟩,
        RadialEmbedding.continuous_normalized.subtype_mk _⟩ :
          C(A.RadialEmbedding E, A.UnitRadialEmbedding E)).comp
        ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id (A.UnitRadialEmbedding E) := by
      apply ContinuousMap.ext
      intro v
      exact Subtype.ext (v.val.normalized_eq_self v.property)
    rw [heq]

/-- Contractibility transfers exactly between a radial vertex space
and its unit-vertex subspace. See Cairns pp. 801, 807 and M76 derivation 18. -/
theorem contractible_radialEmbedding_iff (A : AbstractSimplicialComplex ι)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContractibleSpace (A.RadialEmbedding E) ↔ ContractibleSpace (A.UnitRadialEmbedding E) :=
  (radialNormalizationHomotopyEquiv A E).contractibleSpace_iff

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FixedRadialNormalization
section
/-!
# Radial normalization relative to prescribed unit vertices

The radial deformation restricts to realizations fixing any chosen set
of unit vertex positions. It gives a homotopy equivalence with their
unit-vertex subspace. This is the fixed-simplex version of Cairns 1940,
Lemma 5.3, pp. 801--802; see M76 derivation 24.
-/

set_option autoImplicit false

open Set NormedSpace
open scoped unitInterval

namespace AbstractSimplicialComplex

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial realizations with prescribed values on selected labels.
See Cairns p. 801 and M76 derivation 24. -/
abbrev FixedRadialEmbedding (A : AbstractSimplicialComplex ι) (s : Set ι) (w : ι → E) :=
  {v : A.RadialEmbedding E // EqOn v.val w s}

/-- Unit radial realizations with the same selected vertex values.
See Cairns p. 801 and M76 derivation 24. -/
abbrev FixedUnitRadialEmbedding (A : AbstractSimplicialComplex ι) (s : Set ι) (w : ι → E) :=
  {v : A.UnitRadialEmbedding E // EqOn v.val.val w s}

variable {A : AbstractSimplicialComplex ι} {s : Set ι} {w : ι → E}

/-- Normalize a constrained realization while retaining each prescribed
unit coordinate. See Cairns Lemma 5.3 and M76 derivation 24. -/
noncomputable def FixedRadialEmbedding.normalized (hw : ∀ i ∈ s, ‖w i‖ = 1)
    (v : A.FixedRadialEmbedding s w) : A.FixedUnitRadialEmbedding s w :=
  ⟨⟨v.val.normalized, v.val.norm_normalized⟩, by
    intro i hi
    change NormedSpace.normalize (v.val.val i) = w i
    rw [v.property hi, normalize_eq_self_of_norm_eq_one (hw i hi)]⟩

/-- Forget the unit condition while preserving the prescribed values.
See Cairns Lemma 5.3 and M76 derivation 24. -/
def FixedUnitRadialEmbedding.toFixedRadial (v : A.FixedUnitRadialEmbedding s w) :
    A.FixedRadialEmbedding s w := ⟨v.val.val, v.property⟩

/-- Constrained vertex normalization is continuous in vertex topology.
See Cairns p. 801 and M76 derivation 24. -/
theorem FixedRadialEmbedding.continuous_normalized (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    Continuous (FixedRadialEmbedding.normalized hw :
      A.FixedRadialEmbedding s w → A.FixedUnitRadialEmbedding s w) :=
  ((RadialEmbedding.continuous_normalized.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Forgetting the unit condition is continuous.
See Cairns p. 801 and M76 derivation 24. -/
theorem FixedUnitRadialEmbedding.continuous_toFixedRadial :
    Continuous (FixedUnitRadialEmbedding.toFixedRadial :
      A.FixedUnitRadialEmbedding s w → A.FixedRadialEmbedding s w) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The straight radial deformation preserves all prescribed unit
vertices at every time. See Cairns Lemma 5.3 and M76 derivation 24. -/
noncomputable def FixedRadialEmbedding.interpolate (hw : ∀ i ∈ s, ‖w i‖ = 1)
    (t : I) (v : A.FixedRadialEmbedding s w) : A.FixedRadialEmbedding s w :=
  ⟨v.val.interpolate t, by
    intro i hi
    change (1 - (t : ℝ)) • v.val.val i + (t : ℝ) • NormedSpace.normalize (v.val.val i) = w i
    rw [v.property hi, normalize_eq_self_of_norm_eq_one (hw i hi), ← add_smul]
    simp⟩

/-- The constrained deformation is jointly continuous in time and the
original realization. See Cairns p. 801 and M76 derivation 24. -/
theorem FixedRadialEmbedding.continuous_interpolate (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    Continuous (fun tv : I × A.FixedRadialEmbedding s w => tv.2.interpolate hw tv.1) :=
  (RadialEmbedding.continuous_interpolate.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Radial normalization is a homotopy equivalence relative to any
prescribed collection of unit vertices, including an empty collection.
See Cairns Lemma 5.3 and M76 derivation 24. -/
noncomputable def fixedRadialNormalizationHomotopyEquiv (A : AbstractSimplicialComplex ι)
    (s : Set ι) (w : ι → E) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    ContinuousMap.HomotopyEquiv (A.FixedRadialEmbedding s w) (A.FixedUnitRadialEmbedding s w) := by
  let f : C(A.FixedRadialEmbedding s w, A.FixedUnitRadialEmbedding s w) :=
    ⟨FixedRadialEmbedding.normalized hw, FixedRadialEmbedding.continuous_normalized hw⟩
  let g : C(A.FixedUnitRadialEmbedding s w, A.FixedRadialEmbedding s w) :=
    ⟨FixedUnitRadialEmbedding.toFixedRadial, FixedUnitRadialEmbedding.continuous_toFixedRadial⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id (A.FixedRadialEmbedding s w)) (g.comp f) :=
    { toFun := fun tv => tv.2.interpolate hw tv.1
      continuous_toFun := FixedRadialEmbedding.continuous_interpolate hw
      map_zero_left := fun v => Subtype.ext v.val.interpolate_zero
      map_one_left := fun v => Subtype.ext v.val.interpolate_one }
  refine ⟨f, g, ⟨H.symm⟩, ?_⟩
  have heq : f.comp g = ContinuousMap.id (A.FixedUnitRadialEmbedding s w) := by
    apply ContinuousMap.ext
    intro v
    exact Subtype.ext (Subtype.ext (v.val.val.normalized_eq_self v.val.property))
  rw [heq]

/-- Contractibility transfers between radial realizations with fixed
unit coordinates and their unit-vertex subspace.
See Cairns pp. 801, 807 and M76 derivation 24. -/
theorem contractible_fixedRadialEmbedding_iff (A : AbstractSimplicialComplex ι)
    (s : Set ι) (w : ι → E) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    ContractibleSpace (A.FixedRadialEmbedding s w) ↔
      ContractibleSpace (A.FixedUnitRadialEmbedding s w) :=
  (fixedRadialNormalizationHomotopyEquiv A s w hw).contractibleSpace_iff

end AbstractSimplicialComplex
end
