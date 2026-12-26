-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL016

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalStageTopChains
section
/-!
# Top chains in the actual original terminal stage

The retained endpoint and compact-region deformation produce actual
connectedness. The original rim point produces a point of the same
whole frontier, so neither connectivity nor a boundary triangle is
an extra input to the chain calculation. See Dehn derivation 014.
-/

set_option autoImplicit false

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U G M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The actual endpoint has exactly the retained source image, and
the actual region deforms onto that same image. This constructs
connectedness of the whole region. See Dehn derivations 011 and 014. -/
theorem Stage.connectedSpace_relative_region (st : Stage e S f r C)
    {N : Set st.Carrier} (hDN : st.sourceMap '' S.space ⊆ N)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space)) : ConnectedSpace N := by
  let b : C(st.Carrier, N) := ⟨fun x =>
    ⟨st.endpoint x, hDN (st.endpoint_range.subset (mem_range_self x))⟩,
    st.endpoint.continuous.subtype_mk _⟩
  have hb : range b = Subtype.val ⁻¹' (st.sourceMap '' S.space) := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact st.endpoint_range.subset (mem_range_self x)
    · intro hn
      obtain ⟨x, hx⟩ := st.endpoint_range.symm.subset hn
      exact ⟨x, Subtype.ext hx⟩
  exact H.toHomotopy.connectedSpace_of_range
    ((ha.trans hb.symm).symm ▸ isConnected_range b.continuous)

open Classical in
/-- The retained original stage and an actual original rim point
produce the complete relative top-chain conclusions on its same
marked finite model. See Dehn derivation 014. -/
theorem Stage.relative_region_top_chains (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
    (L : SimplicialComplex ℝ G) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ L.vertices) → s ∈ L.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hLs : L.space = F '' frontier N)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) :
    let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
    let B : Triangle A → Prop := fun t =>
      t.val.map (Function.Embedding.subtype _) ∈ L.faces
    (tetrahedronGraph A).Connected ∧
      (∀ c : Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2),
        (∀ t : Triangle A, ¬ B t → (triangleCoboundary A).dualMap c (Pi.single t 1) = 0) →
        ∃ z : ZMod 2, c = z • totalTetrahedronChain A ∧
          (triangleCoboundary A).dualMap c = z • markedTriangleChain A B) ∧
      Function.Injective (triangleCoboundary A).dualMap := by
  let : ConnectedSpace N := st.connectedSpace_relative_region hDN a H ha
  let : ConnectedSpace K.space := J.connectedSpace_iff.mp inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hfront : (frontier N).Nonempty :=
    ⟨st.sourceMap u, st.source_mem_frontier_of_original_rim hN hDN hNR hu hfu⟩
  exact ⟨original_chart_stars_tetrahedron_connected
    K hK L hLK hfull hN J F g hJF hg hLs hpure hstars hconn,
    fun c hc => original_chart_stars_relative_top_chain
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars hconn c hc,
    original_chart_stars_boundary3_injective
      K hK L hLK hfull hN J F g hJF hg hLs hpure hstars hconn hfront⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteChainInclusion
section
/-!
# Exact coordinates of the original chain inclusion

Dual restriction along the actual face injection retains each marked
coefficient and vanishes at every other face. Its range is exactly
the chains with that whole marked support. See Dehn derivation 018
and Hatcher pp. 104--107, 189--190.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {α β : Type*}

/-- Surjective restriction along the actual face embedding makes
its dual inclusion injective. See Dehn derivation 018. -/
theorem dual_restrict_injective (i : α ↪ β) :
    Function.Injective (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap :=
  LinearMap.dualMap_injective_of_surjective
    (LinearMap.funLeft_surjective_of_injective _ _ i i.injective)

open Classical in
/-- The coefficient at the actual image face is unchanged.
See Dehn derivation 018. -/
theorem dual_restrict_single_image (i : α ↪ β)
    (c : Module.Dual (ZMod 2) (α → ZMod 2)) (a : α) :
    (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap c (Pi.single (i a) 1) =
      c (Pi.single a 1) := by
  change c (fun x => (Pi.single (i a) 1 : β → ZMod 2) (i x)) = c (Pi.single a 1)
  congr 1
  funext x
  simp only [Pi.single_apply, i.injective.eq_iff]

open Classical in
/-- Every coefficient outside the whole original face image is zero.
See Dehn derivation 018. -/
theorem dual_restrict_single_off_range (i : α ↪ β)
    (c : Module.Dual (ZMod 2) (α → ZMod 2)) {b : β} (hb : b ∉ Set.range i) :
    (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap c (Pi.single b 1) = 0 := by
  have hzero : (fun x => (Pi.single b 1 : β → ZMod 2) (i x)) = (0 : α → ZMod 2) := by
    funext x
    have hi : i x ≠ b := fun h => hb ⟨x, h⟩
    simp only [Pi.single_apply, if_neg hi, Pi.zero_apply]
  change c (fun x => (Pi.single b 1 : β → ZMod 2) (i x)) = 0
  rw [hzero, map_zero]

open Classical in
/-- The dual inclusion has exactly the full marked support.
The converse uses finite original coordinate expansion and the
proved annihilator identity. See Dehn derivation 018. -/
theorem dual_restrict_range_iff [Finite β] (i : α ↪ β)
    (c : Module.Dual (ZMod 2) (β → ZMod 2)) :
    c ∈ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2) i).dualMap ↔
      ∀ b : β, b ∉ Set.range i → c (Pi.single b 1) = 0 := by
  let : Fintype β := Fintype.ofFinite β
  constructor
  · rintro ⟨d, rfl⟩ b hb
    exact dual_restrict_single_off_range i d hb
  · intro hsupport
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker_of_surjective
      (LinearMap.funLeft (ZMod 2) (ZMod 2) i)
      (LinearMap.funLeft_surjective_of_injective _ _ i i.injective)]
    apply (Submodule.mem_dualAnnihilator c).mpr
    intro f hf
    have hfzero : LinearMap.funLeft (ZMod 2) (ZMod 2) i f = 0 := hf
    rw [dual_apply_eq_sum_coordinates]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b ∈ Set.range i
    · obtain ⟨a, rfl⟩ := hb
      have hz : f (i a) = 0 := congrFun hfzero a
      rw [hz, zero_mul]
    · rw [hsupport b hb, mul_zero]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.SubcomplexFaceInclusion
section
/-!
# Literal face inclusions from the entire original subcomplex

The vertex map is the original subtype inclusion. Mapping finite faces
retains precisely the same geometric vertices, and every lower face of
a marked face has a unique marked preimage. See Dehn derivation 018
and Hatcher, Algebraic Topology, pp. 104--107 and 189--190.
-/

set_option autoImplicit false

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E)

/-- The original subcomplex vertex has exactly the same ambient value.
See Dehn derivation 018. -/
def subcomplexVertexEmbedding (hAK : A ≤ K) : A.vertices ↪ K.vertices where
  toFun p := ⟨p.val, hAK p.property⟩
  inj' := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : K.vertices => z.val) h

/-- Include each actual face by the original finite vertex map.
No new labels or geometric vertices are introduced. See Dehn018. -/
noncomputable def subcomplexFaceEmbedding (hAK : A ≤ K) (n : ℕ) :
    {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = n} ↪
      {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n} where
  toFun s := ⟨s.val.map (K.subcomplexVertexEmbedding A hAK), by
    change (s.val.map (K.subcomplexVertexEmbedding A hAK)).map
      (Function.Embedding.subtype _) ∈ K.faces
    rw [Finset.map_map]
    exact hAK s.property.1,
    by simpa only [Finset.card_map] using s.property.2⟩
  inj' := fun _ _ h => Subtype.ext
    (Finset.map_injective (K.subcomplexVertexEmbedding A hAK) (congrArg Subtype.val h))

/-- The face inclusion is literally the finite vertex-inclusion map.
See Dehn derivation 018. -/
theorem subcomplexFaceEmbedding_map (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = n}) :
    (K.subcomplexFaceEmbedding A hAK n s).val =
      s.val.map (K.subcomplexVertexEmbedding A hAK) := rfl

/-- Forgetting the included labels recovers the same original face.
See Dehn derivation 018. -/
theorem subcomplexFaceEmbedding_forget (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = n}) :
    (K.subcomplexFaceEmbedding A hAK n s).val.map (Function.Embedding.subtype _) =
      s.val.map (Function.Embedding.subtype _) := by
  rw [K.subcomplexFaceEmbedding_map, Finset.map_map]
  rfl

/-- The image is exactly the complete original subcomplex mark.
The inverse uses the actual geometric face equivalence. See Dehn018. -/
theorem subcomplexFaceEmbedding_range_iff (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n}) :
    s ∈ Set.range (K.subcomplexFaceEmbedding A hAK n) ↔
      s.val.map (Function.Embedding.subtype _) ∈ A.faces := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [K.subcomplexFaceEmbedding_forget]
    exact t.property.1
  · intro hs
    let a : A.FaceOfCard n := ⟨s.val.map (Function.Embedding.subtype _), hs,
      by simpa only [Finset.card_map] using s.property.2⟩
    let t := (A.vertexFaceEquiv n).symm a
    refine ⟨t, Subtype.ext ?_⟩
    apply Finset.map_injective (Function.Embedding.subtype _)
    rw [K.subcomplexFaceEmbedding_forget]
    exact A.vertexFaceEquiv_symm_map n a

/-- The original face relation is preserved and reflected by inclusion.
See Dehn derivation 018. -/
theorem subcomplexFaceEmbedding_subset_iff (hAK : A ≤ K) {n m : ℕ}
    (s : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = n})
    (t : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = m}) :
    (K.subcomplexFaceEmbedding A hAK n s).val ⊆
        (K.subcomplexFaceEmbedding A hAK m t).val ↔ s.val ⊆ t.val := by
  rw [K.subcomplexFaceEmbedding_map, K.subcomplexFaceEmbedding_map]
  exact Finset.map_subset_map

/-- Every lower face of an included face is included exactly once.
This retains the full incidence sum, including all marked lower faces.
See Dehn derivation 018. -/
theorem exists_unique_subcomplex_lower_face (hAK : A ≤ K) {n m : ℕ}
    (s : {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n})
    (t : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = m})
    (hst : s.val ⊆ (K.subcomplexFaceEmbedding A hAK m t).val) :
    ∃! u : {s : Finset A.vertices // s ∈ A.vertexAbstractComplex.faces ∧ s.card = n},
      K.subcomplexFaceEmbedding A hAK n u = s ∧ u.val ⊆ t.val := by
  have hgeom : s.val.map (Function.Embedding.subtype _) ⊆
      (K.subcomplexFaceEmbedding A hAK m t).val.map (Function.Embedding.subtype _) :=
    Finset.map_subset_map.mpr hst
  rw [K.subcomplexFaceEmbedding_forget] at hgeom
  have hmark : s.val.map (Function.Embedding.subtype _) ∈ A.faces :=
    A.down_closed t.property.1 hgeom (K.nonempty_of_mem_faces s.property.1)
  obtain ⟨u, hu⟩ := (K.subcomplexFaceEmbedding_range_iff A hAK n s).mpr hmark
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · apply (K.subcomplexFaceEmbedding_subset_iff A hAK u t).mp
    rw [hu]
    exact hst
  · intro v hv
    exact (K.subcomplexFaceEmbedding A hAK n).injective (hv.1.trans hu.symm)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.SubcomplexIncidence
section
/-!
# Original incidence commutes with the whole boundary inclusion

Every vertex and lower face of a marked simplex is retained by the
actual subcomplex map. Thus restriction commutes with the literal
incidence sums, and dual inclusion commutes with both boundary maps.
See Dehn derivation 018 and Hatcher pp. 104--107 and 189--190.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E)

local notation "KA" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex
local notation "AA" => A.vertexAbstractComplex.toPreAbstractSimplicialComplex

/-- Restriction retains both original endpoints of every marked edge.
See Dehn derivation 018. -/
theorem vertexCoboundary_subcomplex_restrict (hAK : A ≤ K)
    (a : K.vertices → ZMod 2) :
    vertexCoboundary AA (a ∘ K.subcomplexVertexEmbedding A hAK) =
      (vertexCoboundary KA a) ∘ K.subcomplexFaceEmbedding A hAK 2 := by
  classical
  funext e
  change vertexCoboundary AA (a ∘ K.subcomplexVertexEmbedding A hAK) e =
    vertexCoboundary KA a (K.subcomplexFaceEmbedding A hAK 2 e)
  rw [vertexCoboundary_apply, vertexCoboundary_apply,
    K.subcomplexFaceEmbedding_map, Finset.sum_map]
  rfl

/-- The actual first chain boundary commutes with inclusion on every
original marked edge chain. See Dehn derivation 018. -/
theorem boundary1_subcomplex_include (hAK : A ≤ K)
    (c : Module.Dual (ZMod 2) (Edge AA → ZMod 2)) :
    (vertexCoboundary KA).dualMap
        ((LinearMap.funLeft (ZMod 2) (ZMod 2)
          (K.subcomplexFaceEmbedding A hAK 2)).dualMap c) =
      (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.subcomplexVertexEmbedding A hAK)).dualMap ((vertexCoboundary AA).dualMap c) := by
  ext a
  change c ((vertexCoboundary KA a) ∘ K.subcomplexFaceEmbedding A hAK 2) =
    c (vertexCoboundary AA (a ∘ K.subcomplexVertexEmbedding A hAK))
  rw [K.vertexCoboundary_subcomplex_restrict A hAK]

variable [Fintype K.vertices] [Fintype A.vertices]

open Classical in
/-- The full edge set of each marked triangle is exactly the image
of its full original edge set. See Dehn derivation 018. -/
theorem triangleEdges_subcomplex (hAK : A ≤ K) (t : Triangle AA) :
    triangleEdges KA (K.subcomplexFaceEmbedding A hAK 3 t) =
      (triangleEdges AA t).map (K.subcomplexFaceEmbedding A hAK 2) := by
  ext s
  simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro hst
    obtain ⟨u, ⟨hu, hut⟩, _⟩ := K.exists_unique_subcomplex_lower_face A hAK s t hst
    exact ⟨u, hut, hu⟩
  · rintro ⟨u, hut, rfl⟩
    exact (K.subcomplexFaceEmbedding_subset_iff A hAK u t).mpr hut

/-- Restriction retains all original edge terms of every marked
triangle, with no support loss. See Dehn derivation 018. -/
theorem edgeCoboundary_subcomplex_restrict (hAK : A ≤ K)
    (z : Edge KA → ZMod 2) :
    edgeCoboundary AA (z ∘ K.subcomplexFaceEmbedding A hAK 2) =
      (edgeCoboundary KA z) ∘ K.subcomplexFaceEmbedding A hAK 3 := by
  classical
  funext t
  change edgeCoboundary AA (z ∘ K.subcomplexFaceEmbedding A hAK 2) t =
    edgeCoboundary KA z (K.subcomplexFaceEmbedding A hAK 3 t)
  rw [edgeCoboundary_apply, edgeCoboundary_apply,
    K.triangleEdges_subcomplex A hAK, Finset.sum_map]
  rfl

/-- The actual second boundary commutes with the whole marked chain
inclusion on the original triangle labels. See Dehn derivation 018. -/
theorem boundary2_subcomplex_include (hAK : A ≤ K)
    (c : Module.Dual (ZMod 2) (Triangle AA → ZMod 2)) :
    (edgeCoboundary KA).dualMap
        ((LinearMap.funLeft (ZMod 2) (ZMod 2)
          (K.subcomplexFaceEmbedding A hAK 3)).dualMap c) =
      (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.subcomplexFaceEmbedding A hAK 2)).dualMap ((edgeCoboundary AA).dualMap c) := by
  ext z
  change c ((edgeCoboundary KA z) ∘ K.subcomplexFaceEmbedding A hAK 3) =
    c (edgeCoboundary AA (z ∘ K.subcomplexFaceEmbedding A hAK 2))
  rw [K.edgeCoboundary_subcomplex_restrict A hAK]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.SubcomplexTriangleChains
section
/-!
# The entire marked triangle chain is the actual boundary inclusion

The exact image criterion for original faces identifies the included
total triangle chain with the complete marked chain in the region.
It also characterizes every supported chain using all original faces.
See Dehn derivation 018 and Hatcher pp. 104--107 and 189--190.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]

local notation "KA" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex
local notation "AA" => A.vertexAbstractComplex.toPreAbstractSimplicialComplex

open Classical in
/-- The original total subcomplex chain includes to exactly the
whole original marked triangle chain. See Dehn derivation 018. -/
theorem subcomplex_totalTriangleChain (hAK : A ≤ K) :
    (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.subcomplexFaceEmbedding A hAK 3)).dualMap (totalTriangleChain AA) =
      markedTriangleChain KA
        (fun t => t.val.map (Function.Embedding.subtype _) ∈ A.faces) := by
  classical
  apply LinearMap.ext
  intro f
  change totalTriangleChain AA (f ∘ K.subcomplexFaceEmbedding A hAK 3) = _
  rw [totalTriangleChain_apply, markedTriangleChain_apply]
  apply Finset.sum_bij (fun t _ => K.subcomplexFaceEmbedding A hAK 3 t)
  · intro t _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [K.subcomplexFaceEmbedding_forget]
    exact t.property.1
  · intro t _ u _ h
    exact (K.subcomplexFaceEmbedding A hAK 3).injective h
  · intro q hq
    obtain ⟨t, ht⟩ := (K.subcomplexFaceEmbedding_range_iff A hAK 3 q).mpr
      (Finset.mem_filter.mp hq).2
    exact ⟨t, Finset.mem_univ _, ht⟩
  · intro t _
    rfl

omit [Fintype K.vertices] [Fintype A.vertices] in
open Classical in
/-- The whole original boundary support is precisely the range of
the actual triangle-chain inclusion. See Dehn derivation 018. -/
theorem subcomplex_triangleChain_range_iff [Finite K.vertices] (hAK : A ≤ K)
    (c : Module.Dual (ZMod 2) (Triangle KA → ZMod 2)) :
    c ∈ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.subcomplexFaceEmbedding A hAK 3)).dualMap ↔
      ∀ t : Triangle KA,
        t.val.map (Function.Embedding.subtype _) ∉ A.faces → c (Pi.single t 1) = 0 := by
  let : Fintype K.vertices := Fintype.ofFinite _
  rw [dual_restrict_range_iff]
  simp only [K.subcomplexFaceEmbedding_range_iff A hAK 3]
  constructor
  · intro h t ht
    convert h t ht using 1
    congr 1
    funext q
    by_cases hq : q = t <;> simp [hq]
  · intro h t ht
    convert h t ht using 1
    congr 1
    funext q
    by_cases hq : q = t <;> simp [hq]

omit [Fintype A.vertices] in
/-- An actual original marked triangle makes the whole included
boundary chain nonzero. See Dehn derivation 018. -/
theorem subcomplex_markedTriangleChain_ne_zero (hAK : A ≤ K) (t : Triangle AA) :
    markedTriangleChain KA
      (fun q => q.val.map (Function.Embedding.subtype _) ∈ A.faces) ≠ 0 := by
  classical
  have ht : (K.subcomplexFaceEmbedding A hAK 3 t).val.map
      (Function.Embedding.subtype _) ∈ A.faces := by
    rw [K.subcomplexFaceEmbedding_forget]
    exact t.property.1
  intro h
  have hz := markedTriangleChain_single KA
    (fun q => q.val.map (Function.Embedding.subtype _) ∈ A.faces)
    (K.subcomplexFaceEmbedding A hAK 3 t)
  rw [h, LinearMap.zero_apply, if_pos ht] at hz
  exact zero_ne_one hz

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.BoundaryChainIntersection
section
/-!
# Exact intersection of original boundary cycles and tetrahedron boundaries

Full marked support and the proved relative top-chain uniqueness leave
exactly the span of the whole original boundary chain. Every map uses
the original face inclusion. See Dehn derivation 018 and Hatcher
pp. 235--239.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]

local notation "KA" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex
local notation "AA" => A.vertexAbstractComplex.toPreAbstractSimplicialComplex

/-- The actual image of all original subcomplex top cycles.
See Dehn derivation 018. -/
noncomputable def subcomplexTopCycles (hAK : A ≤ K) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) (Triangle KA → ZMod 2)) :=
  Submodule.map
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (K.subcomplexFaceEmbedding A hAK 3)).dualMap
    (LinearMap.ker (edgeCoboundary AA).dualMap)

/-- The literal chain-boundary commutation places every included
boundary cycle in the region's cycle kernel. See Dehn derivation 018. -/
theorem subcomplexTopCycles_le_ker (hAK : A ≤ K) :
    K.subcomplexTopCycles A hAK ≤ LinearMap.ker (edgeCoboundary KA).dualMap := by
  rintro z ⟨c, hc, rfl⟩
  change (edgeCoboundary KA).dualMap
    ((LinearMap.funLeft (ZMod 2) (ZMod 2)
      (K.subcomplexFaceEmbedding A hAK 3)).dualMap c) = 0
  rw [K.boundary2_subcomplex_include A hAK]
  have hz : (edgeCoboundary AA).dualMap c = 0 := hc
  rw [hz, map_zero]

open Classical in
/-- The exact intersection is the span of the entire original marked
boundary chain. Both containments use actual chain formulas.
See Dehn derivation 018. -/
theorem subcomplexTopCycles_inf_tetrahedron_boundaries (hAK : A ≤ K)
    (hcofaces : ∀ t : Triangle KA, (tetrahedronCofaces KA t).card =
      if t.val.map (Function.Embedding.subtype _) ∈ A.faces then 1 else 2)
    (hconn : (tetrahedronGraph KA).Connected)
    (hboundaryCofaces : ∀ e : Edge AA, (triangleCofaces AA e).card = 2) :
    K.subcomplexTopCycles A hAK ⊓ LinearMap.range (triangleCoboundary KA).dualMap =
      Submodule.span (ZMod 2) {(markedTriangleChain KA
        (fun t => t.val.map (Function.Embedding.subtype _) ∈ A.faces))} := by
  classical
  let B : Triangle KA → Prop := fun t =>
    t.val.map (Function.Embedding.subtype _) ∈ A.faces
  apply le_antisymm
  · rintro z ⟨⟨d, _hd, hdz⟩, ⟨c, hcz⟩⟩
    have hsupport : ∀ t : Triangle KA, ¬ B t →
        (triangleCoboundary KA).dualMap c (Pi.single t 1) = 0 := by
      apply (K.subcomplex_triangleChain_range_iff A hAK _).mp
      exact ⟨d, hdz.trans hcz.symm⟩
    obtain ⟨r, _hr, hb⟩ := exists_scalar_total_of_relative_boundary KA B
      hcofaces hconn c (by
        intro t ht
        apply Eq.trans _ (hsupport t ht)
        congr 1
        funext q
        by_cases hq : q = t <;> simp [hq])
    rw [← hcz, hb]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    constructor
    · exact ⟨totalTriangleChain AA, boundary2_total_eq_zero_of_two AA hboundaryCofaces,
        K.subcomplex_totalTriangleChain A hAK⟩
    · exact ⟨totalTetrahedronChain KA, boundary3_total_eq_marked KA B hcofaces⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.BoundaryChainRanks
section
/-!
# The actual whole-boundary cycle rank bound

The exact intersection with tetrahedron boundaries has dimension one,
witnessed by an original marked triangle. Both subspaces lie in the
original region cycle kernel. See Dehn derivation 018 and Hatcher
pp. 146--147 and 235--239.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]

local notation "KA" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex
local notation "AA" => A.vertexAbstractComplex.toPreAbstractSimplicialComplex

set_option maxHeartbeats 1200000 in
open Classical in
/-- The full boundary top-cycle dimension plus the number of actual
tetrahedra is bounded by the region cycle dimension plus one.
Nonemptiness is supplied by an actual marked triangle. See Dehn018. -/
theorem boundary_topCycle_rank_bound (hAK : A ≤ K)
    (hcofaces : ∀ t : Triangle KA, (tetrahedronCofaces KA t).card =
      if t.val.map (Function.Embedding.subtype _) ∈ A.faces then 1 else 2)
    (hconn : (tetrahedronGraph KA).Connected)
    (hboundaryCofaces : ∀ e : Edge AA, (triangleCofaces AA e).card = 2)
    (t : Triangle AA) :
    Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AA).dualMap) +
        Nat.card (Tetrahedron KA) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary KA).dualMap) + 1 := by
  classical
  let B : Triangle KA → Prop := fun q =>
    q.val.map (Function.Embedding.subtype _) ∈ A.faces
  let W := K.subcomplexTopCycles A hAK
  let T := LinearMap.range (triangleCoboundary KA).dualMap
  let Z := LinearMap.ker (edgeCoboundary KA).dualMap
  have hW : Module.finrank (ZMod 2) W =
      Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AA).dualMap) :=
    (Submodule.equivMapOfInjective
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (K.subcomplexFaceEmbedding A hAK 3)).dualMap
      (dual_restrict_injective _) (LinearMap.ker (edgeCoboundary AA).dualMap)).finrank_eq.symm
  have ht : B (K.subcomplexFaceEmbedding A hAK 3 t) := by
    change (K.subcomplexFaceEmbedding A hAK 3 t).val.map
      (Function.Embedding.subtype _) ∈ A.faces
    rw [K.subcomplexFaceEmbedding_forget]
    exact t.property.1
  have hinj := boundary3_injective_of_boundary_nonempty KA B hcofaces hconn
    ⟨K.subcomplexFaceEmbedding A hAK 3 t, ht⟩
  have hT : Module.finrank (ZMod 2) T = Nat.card (Tetrahedron KA) := by
    have h := LinearMap.finrank_range_of_inj hinj
    rw [Subspace.dual_finrank_eq, Module.finrank_pi] at h
    simpa only [Nat.card_eq_fintype_card] using h
  have hInf : Module.finrank (ZMod 2) (W ⊓ T : Submodule (ZMod 2) _) = 1 := by
    change Module.finrank (ZMod 2)
      (K.subcomplexTopCycles A hAK ⊓ LinearMap.range (triangleCoboundary KA).dualMap :
        Submodule (ZMod 2) (Module.Dual (ZMod 2) (Triangle KA → ZMod 2))) = 1
    rw [K.subcomplexTopCycles_inf_tetrahedron_boundaries A hAK hcofaces hconn hboundaryCofaces]
    exact finrank_span_singleton (K.subcomplex_markedTriangleChain_ne_zero A hAK t)
  have hWZ : W ≤ Z := K.subcomplexTopCycles_le_ker A hAK
  have hTZ : T ≤ Z := by
    rintro z ⟨c, rfl⟩
    exact boundary2_boundary3 KA c
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq W T
  have hle := Submodule.finrank_mono (sup_le hWZ hTZ)
  rw [hInf, hW, hT] at hdim
  dsimp only [Z] at hle
  omega

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.BoundaryExactnessRanks
section
/-!
# Finite original incidence ranks force whole-boundary exactness

The actual double count and exact top-cycle intersection bound close
the finite rank calculation. The argument uses the original incidence
maps and does not assume a boundary component count or duality theorem.
See Dehn derivation 018 and Hatcher pp. 146--147 and 235--239.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (K : AbstractSimplicialComplex ι) (A : AbstractSimplicialComplex κ)

local notation "KA" => K.toPreAbstractSimplicialComplex
local notation "AA" => A.toPreAbstractSimplicialComplex

/-- The literal incidence inclusions become equality by the actual
finite count and top-cycle bound. These algebraic hypotheses are
constructed from original charts in the consumer. See Dehn018. -/
theorem boundary_incidence_exact_of_counts
    (hconn : K.edgeGraph.Connected)
    (hexact : LinearMap.ker (edgeCoboundary KA) = LinearMap.range (vertexCoboundary KA))
    (htop : Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AA).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (vertexCoboundary AA)))
    (hbound : Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AA).dualMap) +
        Nat.card (Tetrahedron KA) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary KA).dualMap) + 1)
    (hcount : 2 * Nat.card ι + 2 * Nat.card (Triangle KA) + Nat.card (Edge AA) =
      2 * Nat.card (Edge KA) + 2 * Nat.card (Tetrahedron KA) +
        Nat.card κ + Nat.card (Triangle AA)) :
    LinearMap.ker (edgeCoboundary AA) = LinearMap.range (vertexCoboundary AA) := by
  classical
  have hK := K.edge_incidence_rank_of_exact hconn hexact
  have hK2 := (edgeCoboundary KA).dualMap.finrank_range_add_finrank_ker
  have hA0 := (vertexCoboundary AA).finrank_range_add_finrank_ker
  have hA1 := (edgeCoboundary AA).finrank_range_add_finrank_ker
  have hA2 := (edgeCoboundary AA).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq, Module.finrank_pi] at hK2 hA2
  rw [Module.finrank_pi] at hA0 hA1
  rw [htop] at hA2 hbound
  have hle : LinearMap.range (vertexCoboundary AA) ≤ LinearMap.ker (edgeCoboundary AA) := by
    rintro z ⟨a, rfl⟩
    exact edgeCoboundary_vertexCoboundary AA a
  have hdimle := Submodule.finrank_mono hle
  have heq : Module.finrank (ZMod 2) (LinearMap.range (vertexCoboundary AA)) =
      Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AA)) := by
    simp only [Nat.card_eq_fintype_card] at hK hcount hbound
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle heq).symm

/-- Exact original coboundaries give exact original chain boundaries
by the complete dual annihilator identities. See Dehn derivation 018. -/
theorem boundary_chain_exact_of_incidence
    (hexact : LinearMap.ker (edgeCoboundary AA) = LinearMap.range (vertexCoboundary AA)) :
    LinearMap.range (edgeCoboundary AA).dualMap =
      LinearMap.ker (vertexCoboundary AA).dualMap := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker (edgeCoboundary AA), hexact,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range (vertexCoboundary AA)]

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.TerminalCocycleExactness
section
/-!
# Edge cocycles of the actual compact terminal model

Both original strong deformations retain the same entire image. A
nontrivial edge cocycle on the given finite model constructs a connected
Hausdorff double cover of that same compact region. Its literal pullback
contradicts terminality of the original open stage. See Hatcher,
Algebraic Topology, pp. 68--70, Hatcher's 3-manifold notes, Theorem 3.1,
p. 46, and M76 Dehn derivations 002 and 005. No boundary classification
or homological duality is asserted here.
-/

set_option autoImplicit false

universe u v

open Set

namespace PreAbstractSimplicialComplex.ModTwoEdgeCocycle

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type v} [Fintype ι] {A : PreAbstractSimplicialComplex ι}

/-- The original finite model has no nontrivial mod-two edge cocycle.
Connectedness of the compact region follows from the two actual strong
deformations. The forbidden cover is constructed on the literal product
subtype in the maximum of the base and vertex universes.
See Dehn derivations 002 and 005 and Hatcher Theorem 3.1, p. 46. -/
theorem isCoboundary_of_terminal_common_deformation
    (c : A.ModTwoEdgeCocycle) (hvertex : ∀ i : ι, {i} ∈ A.faces)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D)
    (B : A.barycentricSpace ≃ₜ N)
    (hterminal : ∀ (Y : Type (max u v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False) :
    c.IsCoboundary := by
  classical
  let f : C(X, N) := ⟨fun x => ⟨r x, hDN (hr x)⟩, r.continuous.subtype_mk _⟩
  have hfrange : range f = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hr x
    · intro hn
      refine ⟨n, Subtype.ext ?_⟩
      change r n = (n : X)
      rw [← H.toHomotopy.apply_one (n : X)]
      exact H.eq_fst 1 hn
  have hsrange : range s = Subtype.val ⁻¹' D := by
    ext n
    constructor
    · rintro ⟨x, rfl⟩
      exact hs x
    · intro hn
      refine ⟨n, ?_⟩
      rw [← K.toHomotopy.apply_one n]
      exact K.eq_fst 1 hn
  let : ConnectedSpace N := K.toHomotopy.connectedSpace_of_range
    ((hsrange.trans hfrange.symm).symm ▸ isConnected_range f.continuous)
  let : ConnectedSpace A.barycentricSpace := B.connectedSpace_iff.mpr inferInstance
  by_contra hc
  let : ConnectedSpace c.bundle.TotalSpace := c.connectedSpace_of_not_isCoboundary hvertex hc
  let p : c.bundle.TotalSpace → N := fun q => B (c.bundle.proj q)
  have hp : IsCoveringMap p := c.isCoveringMap.homeomorph_comp B
  have htwo (n : N) : (p ⁻¹' {n}).ncard = 2 := by
    have heq : p ⁻¹' {n} = c.bundle.proj ⁻¹' {B.symm n} := by
      ext q
      change B (c.bundle.proj q) = n ↔ c.bundle.proj q = B.symm n
      exact B.toEquiv.eq_symm_apply.symm
    rw [heq]
    exact c.fiber_ncard _
  obtain ⟨hq, hconn, hqcard⟩ :=
    hp.exists_two_sheet_pullback_of_common_deformation hDN H hr K hs htwo
  let : ConnectedSpace (CoveringPullback.Total p f) := hconn
  exact hterminal (CoveringPullback.Total p f) (CoveringPullback.proj p f) hq hqcard

end PreAbstractSimplicialComplex.ModTwoEdgeCocycle

namespace Geometry.SimplicialComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  {G : Type v} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Specialize the terminal obstruction to the actual geometric complex
and the retained graph homeomorphism of the compact region. Barycentric
synthesis followed by the original inverse graph map is the exact
transport of the constructed cover. See Dehn derivations 003 and 005. -/
theorem edgeCocycle_isCoboundary_of_terminal_common_deformation
    (L : SimplicialComplex ℝ G) [Finite L.vertices]
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D)
    {s : C(N, N)}
    (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ n, (s n : X) ∈ D) (J : N ≃ₜ L.space)
    (hterminal : ∀ (Y : Type (max u v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : L.vertexAbstractComplex.toPreAbstractSimplicialComplex.ModTwoEdgeCocycle) :
    c.IsCoboundary := by
  classical
  let : Fintype L.vertices := Fintype.ofFinite _
  exact c.isCoboundary_of_terminal_common_deformation L.vertexAbstractComplex.singleton_mem
    hDN H hr K hs (L.finiteBarycentricHomeomorph.trans J.symm) hterminal

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.TerminalModTwoChains
section
/-!
# Degree-one chain exactness of the same compact terminal model

Every closed original edge cochain constructs an actual cocycle and
cover. The original terminal obstruction supplies its vertex potential.
Vector-space annihilator identities then give the exact equality of
triangle boundaries and edge cycles on that same finite model.
See Hatcher, Algebraic Topology, pp. 105, 189 and 196--197, and M76 Dehn
derivations 005 and 007. No manifold duality is used here.
-/

set_option autoImplicit false

universe u v

open Set

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type v} [Fintype ι] (A : PreAbstractSimplicialComplex ι)
  (hvertex : ∀ i : ι, {i} ∈ A.faces)
  {N D : Set X} (hDN : D ⊆ N)
  {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
  (hr : ∀ x, r x ∈ D)
  {s : C(N, N)}
  (K : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
  (hs : ∀ n, (s n : X) ∈ D) (B : A.barycentricSpace ≃ₜ N)
  (hterminal : ∀ (Y : Type (max u v)) [TopologicalSpace Y]
    [T2Space Y] [ConnectedSpace Y] (p : Y → X),
    IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)

include hvertex hDN H hr K hs B hterminal

/-- The original edge and triangle incidence maps are cochain exact
on the actual compact terminal model, by the constructed double cover
and the original common deformations. See Dehn derivations 005 and 007. -/
theorem ker_edgeCoboundary_eq_range_vertexCoboundary :
    LinearMap.ker (edgeCoboundary A) = LinearMap.range (vertexCoboundary A) := by
  apply le_antisymm
  · intro z hz
    have hz' : edgeCoboundary A z = 0 := hz
    let c := cocycleOfClosed A z hz'
    have hc : c.IsCoboundary := c.isCoboundary_of_terminal_common_deformation
      hvertex hDN H hr K hs B hterminal
    exact mem_range_vertexCoboundary_of_coboundary A z hz' hc
  · rintro _ ⟨a, rfl⟩
    exact edgeCoboundary_vertexCoboundary A a

/-- Actual triangle boundaries are exactly the actual edge cycles.
The dual spaces have the original simplex evaluation bases, whose
literal incidence formulas were proved in the preceding module.
See Hatcher pp. 189 and 196--197 and Dehn derivation 007. -/
theorem range_boundary2_eq_ker_boundary1 :
    LinearMap.range (edgeCoboundary A).dualMap =
      LinearMap.ker (vertexCoboundary A).dualMap := by
  have hcochain := ker_edgeCoboundary_eq_range_vertexCoboundary A
    hvertex hDN H hr K hs B hterminal
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker (edgeCoboundary A), hcochain,
    LinearMap.ker_dualMap_eq_dualAnnihilator_range (vertexCoboundary A)]

/-- Every original degree-one chain cycle is the boundary of an actual
chain of the original triangles. See Dehn derivation 007. -/
theorem exists_triangle_chain_of_cycle
    (z : Module.Dual (ZMod 2) (Edge A → ZMod 2))
    (hz : (vertexCoboundary A).dualMap z = 0) :
    ∃ t : Module.Dual (ZMod 2) (Triangle A → ZMod 2),
      (edgeCoboundary A).dualMap t = z := by
  have hmem : z ∈ LinearMap.ker (vertexCoboundary A).dualMap := hz
  rw [← range_boundary2_eq_ker_boundary1 A hvertex hDN H hr K hs B hterminal] at hmem
  exact hmem

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalStageBoundaryExactness
section
/-!
# Exact incidence on the whole boundary of the actual terminal region

The retained original stage, common deformation and actual rim point
produce every connectedness and nonemptiness witness. Original chart
stars produce both complete coface counts and the whole boundary rank
identity. The resulting exactness concerns the same entire frontier
mark. See Dehn derivation 018 and Hatcher pp. 45--46 and 235--239.
-/

set_option autoImplicit false

universe u v w z

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The actual terminal region has exact incidence on its entire
original boundary. No boundary exactness, component count, purity,
coface count or connectedness conclusion is supplied as a premise.
See Dehn derivation 018. -/
theorem Stage.relative_region_boundary_exactness (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K) [Fintype A.vertices]
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hterminal : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False) :
    let L := A.vertexAbstractComplex.toPreAbstractSimplicialComplex
    LinearMap.ker (edgeCoboundary L) = LinearMap.range (vertexCoboundary L) ∧
      LinearMap.range (edgeCoboundary L).dualMap =
        LinearMap.ker (vertexCoboundary L).dualMap := by
  classical
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces hK).fintype
  let KL := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let AL := A.vertexAbstractComplex.toPreAbstractSimplicialComplex
  have hboundary (z : G) (hz : z ∈ K.space) :
      (g z : st.Carrier) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hpure := PoincareMT.M76.exists_tetrahedral_coface_of_original_chart_stars
    K hK J g hg hstars
  let : ConnectedSpace N := st.connectedSpace_relative_region hDN a H ha
  let : ConnectedSpace K.space := J.connectedSpace_iff.mp inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have hedge := K.connected_edgeGraph_of_isConnected hK hconn
  have htet := original_chart_stars_tetrahedron_connected
    K hK A hAK hfull hN J F g hJF hg hAs hpure hstars hconn
  have hcofaces := original_chart_stars_tetrahedron_cofaces
    K hK A hAK hfull hN J F g hJF hg hAs hpure hstars
  have hsurface := PoincareMT.M76.original_boundary_surface_incidence
    K A hK hAK hN.frontier_subset J g hg hboundary hstars
  have hboundaryCofaces (q : Edge AL) : (triangleCofaces AL q).card = 2 := by
    rw [A.triangleCofaces_card_eq_original q]
    let s : Finset G := q.val.map (Function.Embedding.subtype _)
    have hs : s ∈ A.faces := q.property.1
    have hsc : s.card = 2 := by
      simpa only [s, Finset.card_map] using q.property.2
    have hlink : (A.faceLink s).vertices.ncard =
        {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
      simpa only [hsc] using A.ncard_faceLink_vertices_eq_cofaces s
    exact hlink.symm.trans (hsurface.2.1 s hs hsc)
  have huN := st.source_mem_frontier_of_original_rim hN hDN hNR hu hfu
  have huA : F (st.sourceMap u) ∈ A.space :=
    hAs.symm ▸ mem_image_of_mem F huN
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp huA
  obtain ⟨t, ht, _, htc⟩ := hsurface.1 s hs
  let tg : Triangle A.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
  let tv : Triangle AL := (A.vertexFaceEquiv 3).symm tg
  have hbound := K.boundary_topCycle_rank_bound A hAK hcofaces htet hboundaryCofaces tv
  have htop : Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary AL).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (vertexCoboundary AL)) :=
    (PoincareMT.M76.original_boundary_topCycleEquiv
      K A hK hAK hN.frontier_subset J g hg hboundary hstars).finrank_eq.symm
  have hgeometricCount := (PoincareMT.M76.original_chart_stars_boundary_counts
    K A hK hAK hfull hN.frontier_subset J g hg hboundary hstars).2.2.2
  have hcount : 2 * Nat.card K.vertices + 2 * Nat.card (Triangle KL) +
      Nat.card (Edge AL) = 2 * Nat.card (Edge KL) + 2 * Nat.card (Tetrahedron KL) +
        Nat.card A.vertices + Nat.card (Triangle AL) := by
    rw [Nat.card_congr (K.vertexFaceEquiv 3), Nat.card_congr (A.vertexFaceEquiv 2),
      Nat.card_congr (K.vertexFaceEquiv 2), Nat.card_congr (K.vertexFaceEquiv 4),
      Nat.card_congr (A.vertexFaceEquiv 3)]
    exact hgeometricCount
  have hend (x : st.Carrier) : st.endpoint x ∈ st.sourceMap '' S.space :=
    st.endpoint_range.subset (mem_range_self x)
  have haend (x : N) : (a x : st.Carrier) ∈ st.sourceMap '' S.space :=
    ha.subset (mem_range_self x)
  have hexactK := ker_edgeCoboundary_eq_range_vertexCoboundary KL
    K.vertexAbstractComplex.singleton_mem hDN st.deformation hend H haend
    (K.finiteBarycentricHomeomorph.trans J.symm) hterminal
  have hexact := K.vertexAbstractComplex.boundary_incidence_exact_of_counts
    A.vertexAbstractComplex hedge hexactK htop hbound hcount
  exact ⟨hexact, A.vertexAbstractComplex.boundary_chain_exact_of_incidence hexact⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ComponentCochainExactness
section
/-!
# Literal zero extension and edge exactness on an actual component

Every original coface of a retained face remains in the component.
A component cocycle therefore extends by zero to the whole original
complex, where an actual potential exists. Restriction returns that
same potential on the original component vertices. See Dehn derivation
019 and Hatcher, Algebraic Topology, pp. 104--107 and 189--190.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]

local notation "KA" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex
local notation "AA" => A.vertexAbstractComplex.toPreAbstractSimplicialComplex

/-- A cocycle extends by zero when every original coface of a retained
face is retained. The incidence sum uses all three original edges.
See Dehn derivation 019. -/
theorem edgeCoboundary_zeroExtend_of_closed_cofaces (hAK : A ≤ K)
    (hcoface : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces)
    (z : Edge AA → ZMod 2) (hz : edgeCoboundary AA z = 0) :
    edgeCoboundary KA (Function.extend (K.subcomplexFaceEmbedding A hAK 2) z 0) = 0 := by
  classical
  let : DecidableEq K.vertices := Classical.decEq K.vertices
  let i2 := K.subcomplexFaceEmbedding A hAK 2
  let i3 := K.subcomplexFaceEmbedding A hAK 3
  let ze := Function.extend i2 z 0
  have hrestrict : ze ∘ i2 = z := by
    funext q
    exact i2.injective.extend_apply z 0 q
  funext t
  change edgeCoboundary KA ze t = 0
  by_cases ht : t ∈ Set.range i3
  · obtain ⟨q, rfl⟩ := ht
    calc
      edgeCoboundary KA ze (i3 q) = edgeCoboundary AA (ze ∘ i2) q :=
        (congrFun (K.edgeCoboundary_subcomplex_restrict A hAK ze) q).symm
      _ = 0 := by rw [hrestrict, hz]; rfl
  · rw [edgeCoboundary_apply]
    apply Finset.sum_eq_zero
    intro e he
    have hne : ¬∃ q, i2 q = e := by
      rintro ⟨q, rfl⟩
      apply ht
      apply (K.subcomplexFaceEmbedding_range_iff A hAK 3 t).mpr
      have hsub : (i2 q).val ⊆ t.val := (Finset.mem_filter.mp he).2
      have hgeom : (i2 q).val.map (Function.Embedding.subtype _) ⊆
          t.val.map (Function.Embedding.subtype _) := Finset.map_subset_map.mpr hsub
      change (K.subcomplexFaceEmbedding A hAK 2 q).val.map
        (Function.Embedding.subtype _) ⊆ t.val.map (Function.Embedding.subtype _) at hgeom
      rw [K.subcomplexFaceEmbedding_forget] at hgeom
      exact hcoface q.property.1 t.property.1 hgeom
    exact Function.extend_apply' (f := (i2 : Edge AA → Edge KA))
      z (0 : Edge KA → ZMod 2) e hne

/-- Restrict the actual original potential of the zero-extended
cocycle. This proves exactness on the entire retained subcomplex.
See Dehn derivation 019. -/
theorem edge_incidence_exact_of_closed_cofaces (hAK : A ≤ K)
    (hcoface : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces)
    (hexact : LinearMap.ker (edgeCoboundary KA) = LinearMap.range (vertexCoboundary KA)) :
    LinearMap.ker (edgeCoboundary AA) = LinearMap.range (vertexCoboundary AA) := by
  classical
  apply le_antisymm
  · intro z hz
    let i2 := K.subcomplexFaceEmbedding A hAK 2
    let ze := Function.extend i2 z 0
    have hze : ze ∈ LinearMap.ker (edgeCoboundary KA) :=
      K.edgeCoboundary_zeroExtend_of_closed_cofaces A hAK hcoface z hz
    rw [hexact] at hze
    obtain ⟨a, ha⟩ := hze
    refine ⟨a ∘ K.subcomplexVertexEmbedding A hAK, ?_⟩
    rw [K.vertexCoboundary_subcomplex_restrict A hAK, ha]
    funext e
    exact i2.injective.extend_apply z 0 e
  · rintro z ⟨a, rfl⟩
    exact edgeCoboundary_vertexCoboundary AA a

variable [DecidableEq E]

/-- The actual edge-graph component inherits exactness from the same
original whole boundary, using its proved full coface retention.
See Dehn derivation 019. -/
theorem edgeComponentComplex_edge_exactness
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    [Fintype (K.edgeComponentComplex C).vertices]
    (hexact : LinearMap.ker (edgeCoboundary KA) = LinearMap.range (vertexCoboundary KA)) :
    let L := (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex
    LinearMap.ker (edgeCoboundary L) = LinearMap.range (vertexCoboundary L) :=
  K.edge_incidence_exact_of_closed_cofaces (K.edgeComponentComplex C)
    (K.edgeComponentComplex_le C) (fun hs ht hst => K.edgeComponentComplex_coface C hs ht hst)
    hexact

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.OriginalComponentSurfaceCounts
section
/-!
# The literal surface count on each whole original component

Original cofaces and entire vertex links survive component restriction.
Their actual incidence, connected graph and restricted cocycle exactness
give the component count directly by finite rank-nullity. See Dehn
derivation 019 and Putman, The Classification of Surfaces, pp. 15--16.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- Every original edge in the selected component keeps both original
triangle cofaces, with no boundary truncation. See Dehn derivation 019. -/
theorem edgeComponentComplex_triangle_cofaces
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    [Fintype (K.edgeComponentComplex C).vertices]
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) :
    ∀ e : Edge (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex,
      (triangleCofaces
        (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex e).card =
          2 := by
  intro e
  rw [(K.edgeComponentComplex C).triangleCofaces_card_eq_original e,
    K.edgeComponentComplex_cofaces C e.property.1 3]
  apply hcofaces _ (K.edgeComponentComplex_le C e.property.1)
  simpa only [Finset.card_map] using e.property.2

/-- The actual triangle graph of the whole selected component is
connected, using its entire unchanged original vertex links.
See Dehn derivation 019. -/
theorem edgeComponentComplex_triangle_connected
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected) :
    (triangleGraph
      (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex).Connected :=
  by
    apply (K.edgeComponentComplex C).vertex_triangleGraph_connected
    apply (K.edgeComponentComplex C).triangleGraph_connected_of_links
      (K.edgeComponentComplex_pure C hpure) (K.edgeComponentComplex_connected C)
    intro p hp
    rw [K.edgeComponentComplex_vertex_link C hp]
    exact hlinks p (K.edgeComponentComplex_le C hp)

/-- The actual component vertices, edges and triangles satisfy the
count V + F = E + 2. Its connectedness, cofaces and exactness are
constructed from the same whole original complex. See Dehn019. -/
theorem edgeComponentComplex_surface_count [Fintype K.vertices]
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected)
    (hexact : LinearMap.ker
      (edgeCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex)) :
    let L := (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex
    Nat.card (K.edgeComponentComplex C).vertices + Nat.card (Triangle L) =
      Nat.card (Edge L) + 2 := by
  classical
  let J := K.edgeComponentComplex C
  let i := K.subcomplexVertexEmbedding J (K.edgeComponentComplex_le C)
  let : Fintype J.vertices := Fintype.ofInjective i i.injective
  exact J.vertexAbstractComplex.triangle_incidence_count_of_two_cofaces
    (K.edgeComponentComplex_connected C) (K.edgeComponentComplex_edge_exactness C hexact)
    (K.edgeComponentComplex_triangle_cofaces C hcofaces)
    (K.edgeComponentComplex_triangle_connected C hpure hlinks)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.AcyclicEdgeChains
section
/-!
# No actual one-cycle can be supported on an acyclic graph

Deleting one graph edge gives a literal vertex cut. Its characteristic
potential detects exactly that edge among supported coordinates, so
the zero first-boundary equation kills the coefficient. See Dehn
derivation 019 and Putman, The Classification of Surfaces, pp. 15--16.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- Membership of an actual two-vertex face in a graph retains its
two original endpoints. See Dehn derivation 019. -/
def edgeInGraph (T : SimpleGraph ι) (e : Edge A) : Prop :=
  ∃ u v, T.Adj u v ∧ e.val = {u, v}

open Classical in
/-- An actual graph adjacency equates the characteristic values of
one original reachable component. See Dehn derivation 019. -/
theorem reachableCut_value_eq (G : SimpleGraph ι) (u : ι) {v w : ι}
    (hvw : G.Adj v w) :
    (if G.Reachable u v then (1 : ZMod 2) else 0) =
      (if G.Reachable u w then (1 : ZMod 2) else 0) := by
  have h : G.Reachable u v ↔ G.Reachable u w :=
    ⟨fun h => h.trans hvw.reachable, fun h => h.trans hvw.symm.reachable⟩
  rw [h]

variable [Finite ι]

open Classical in
/-- The first-boundary equation kills every coefficient of a chain
supported on the actual edges of an acyclic graph. No cycle-space
comparison theorem or potential supplier is assumed. See Dehn019. -/
theorem edgeChain_eq_zero_of_acyclic_support (T : SimpleGraph ι) (hT : T.IsAcyclic)
    (c : Module.Dual (ZMod 2) (Edge A → ZMod 2))
    (hc : (vertexCoboundary A).dualMap c = 0)
    (hsupport : ∀ e : Edge A, ¬edgeInGraph A T e → c (Pi.single e 1) = 0) : c = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  apply (Pi.basisFun (ZMod 2) (Edge A)).ext
  intro e
  rw [Pi.basisFun_apply]
  change c (Pi.single e 1) = 0
  by_cases heT : edgeInGraph A T e
  · obtain ⟨u, v, huv, he⟩ := heT
    let G := T.deleteEdges {s(u, v)}
    have hnot : ¬G.Reachable u v :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT huv)
    let a : ι → ZMod 2 := fun w => if G.Reachable u w then 1 else 0
    have hae : vertexCoboundary A a e = 1 := by
      rw [vertexCoboundary_apply, he, Finset.sum_pair huv.ne]
      simp only [a, if_pos (SimpleGraph.Reachable.refl u), if_neg hnot, add_zero]
    have haq (q : Edge A) (hqT : edgeInGraph A T q) (hqe : q ≠ e) :
        vertexCoboundary A a q = 0 := by
      obtain ⟨w, z, hwz, hq⟩ := hqT
      have hadj : G.Adj w z := by
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨hwz, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro hpair
        apply hqe
        apply Subtype.ext
        have hp := congrArg Sym2.toFinset hpair
        simp only [Sym2.toFinset_mk_eq] at hp
        exact hq.trans (hp.trans he.symm)
      have hav : a w = a z := by
        have hh : G.Reachable u w ↔ G.Reachable u z :=
          ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
        simp only [a,hh]
      rw [vertexCoboundary_apply, hq, Finset.sum_pair hwz.ne, hav]
      exact CharTwo.add_self_eq_zero (a z)
    have hzero := congrArg (fun d : Module.Dual (ZMod 2) (ι → ZMod 2) => d a) hc
    change c (vertexCoboundary A a) = 0 at hzero
    rw [dual_apply_eq_sum_coordinates] at hzero
    have hsum : (∑ q : Edge A, vertexCoboundary A a q * c (Pi.single q 1)) =
        c (Pi.single e 1) := by
      calc
        _ = vertexCoboundary A a e * c (Pi.single e 1) := by
          apply Finset.sum_eq_single e
          · intro q _ hqe
            by_cases hqT : edgeInGraph A T q
            · rw [haq q hqT hqe, zero_mul]
            · rw [hsupport q hqT, mul_zero]
          · simp
        _ = c (Pi.single e 1) := by rw [hae, one_mul]
    exact hsum.symm.trans hzero
  · exact hsupport e heT

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.ComplementaryTriangleGraph
section
/-!
# Connectedness of the actual complementary triangle graph

Only original shared edges outside the selected primal forest remain.
A component's actual triangle chain has boundary supported on that
forest. The bridge-cut proof kills the boundary, and full original
triangle adjacency makes the component label constant. See Dehn019
and Putman, The Classification of Surfaces, Theorem 5.1, pp. 15--16.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

/-- Keep the actual shared edges outside the given primal graph.
The vertices are the unchanged original triangles. See Dehn019. -/
def complementaryTriangleGraph (T : SimpleGraph ι) : SimpleGraph (Triangle A) where
  Adj q r := q ≠ r ∧ ∃ e : Edge A,
    ¬edgeInGraph A T e ∧ e.val ⊆ q.val ∧ e.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, e, he, heq, her⟩
    exact ⟨Ne.symm hqr, e, he, her, heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable [Fintype ι]

/-- Deleting the primal forest leaves the actual triangle graph
connected. The proof constructs and evaluates the original component
chain, with every original coface retained. See Dehn derivation 019. -/
theorem complementaryTriangleGraph_connected (T : SimpleGraph ι) (hT : T.IsAcyclic)
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)
    (htri : (triangleGraph A).Connected) :
    (complementaryTriangleGraph A T).Connected := by
  classical
  let G := complementaryTriangleGraph A T
  let : Nonempty (Triangle A) := htri.nonempty
  refine ⟨?_⟩
  intro q r
  by_contra hnot
  let a : Triangle A → ZMod 2 := fun t => if G.Reachable q t then 1 else 0
  let c := coordinateChainEquiv (Triangle A) a
  have hcoordinate (t : Triangle A) : c (Pi.single t 1) = a t := by
    convert coordinateChainEquiv_single (Triangle A) a t using 1
    congr 1
    funext s
    by_cases hs : s = t <;> simp [hs]
  have hcycle : (vertexCoboundary A).dualMap ((edgeCoboundary A).dualMap c) = 0 := by
    apply LinearMap.ext
    intro v
    change c (edgeCoboundary A (vertexCoboundary A v)) = 0
    rw [edgeCoboundary_vertexCoboundary, map_zero]
  have hsupport (e : Edge A) (he : ¬edgeInGraph A T e) :
      (edgeCoboundary A).dualMap c (Pi.single e 1) = 0 := by
    obtain ⟨s, t, hst, hpair⟩ := Finset.card_eq_two.mp (hcofaces e)
    have hes : e.val ⊆ s.val := (Finset.mem_filter.mp
      (show s ∈ triangleCofaces A e by rw [hpair]; simp)).2
    have het : e.val ⊆ t.val := (Finset.mem_filter.mp
      (show t ∈ triangleCofaces A e by rw [hpair]; simp)).2
    have hadj : G.Adj s t := ⟨hst, e, he, hes, het⟩
    have hast : a s = a t := by
      have h : G.Reachable q s ↔ G.Reachable q t :=
        ⟨fun hs => hs.trans hadj.reachable, fun ht => ht.trans hadj.symm.reachable⟩
      dsimp only [a]
      by_cases hs : G.Reachable q s
      · rw [if_pos hs, if_pos (h.mp hs)]
      · rw [if_neg hs, if_neg (fun ht => hs (h.mpr ht))]
    rw [boundary2_single_eq_sum_coordinates, hpair, Finset.sum_pair hst,
      hcoordinate, hcoordinate, hast]
    exact CharTwo.add_self_eq_zero (a t)
  have hc := edgeChain_eq_zero_of_acyclic_support A T hT
    ((edgeCoboundary A).dualMap c) hcycle hsupport
  have hconstant := boundary2_ker_coordinates_eq A (fun e => (hcofaces e).le)
    htri.preconnected c hc q r
  rw [hcoordinate, hcoordinate] at hconstant
  change (if G.Reachable q q then (1 : ZMod 2) else 0) =
    (if G.Reachable q r then (1 : ZMod 2) else 0) at hconstant
  rw [if_pos (SimpleGraph.Reachable.refl q), if_neg hnot] at hconstant
  exact one_ne_zero hconstant

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.OriginalGraphEdges
section
/-!
# Graph edges retain the exact original two-vertex faces

The unordered graph edge is identified by its whole finite vertex set.
For a subgraph of the original edge graph this gives precisely the
original faces belonging to that subgraph. See Dehn derivation 019
and Putman, The Classification of Surfaces, pp. 15--16.
-/

set_option autoImplicit false

namespace Sym2

variable {ι : Type*} [DecidableEq ι]

/-- The full finite endpoint set determines an unordered pair.
See Dehn derivation 019. -/
theorem toFinset_injective : Function.Injective (toFinset : Sym2 ι → Finset ι) := by
  intro p q h
  apply Sym2.ext
  intro x
  rw [← mem_toFinset, ← mem_toFinset, h]

end Sym2

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι] (A : AbstractSimplicialComplex ι)

/-- Each edge of an actual original subgraph determines an original
two-vertex face and retains both endpoints. See Dehn derivation 019. -/
theorem exists_original_face_of_graph_edge (T : SimpleGraph ι) (hT : T ≤ A.edgeGraph)
    (q : T.edgeSet) :
    ∃ e : Edge A.toPreAbstractSimplicialComplex,
      e.val = q.val.toFinset ∧ edgeInGraph A.toPreAbstractSimplicialComplex T e := by
  rcases q with ⟨q, hq⟩
  induction q using Sym2.ind with
  | h u v =>
    have huv := T.mem_edgeSet.mp hq
    let e : Edge A.toPreAbstractSimplicialComplex :=
      ⟨{u, v}, (hT huv).2, Finset.card_pair huv.ne⟩
    refine ⟨e, ?_, u, v, huv, ?_⟩
    · exact Sym2.toFinset_mk_eq.symm
    · ext x
      simp only [e, Finset.mem_insert, Finset.mem_singleton]

/-- The actual subgraph edges correspond bijectively to precisely
its original two-vertex faces. No edge labels are discarded or
duplicated. See Dehn derivation 019. -/
noncomputable def originalGraphEdgeEquiv (T : SimpleGraph ι) (hT : T ≤ A.edgeGraph) :
    T.edgeSet ≃ {e : Edge A.toPreAbstractSimplicialComplex //
      edgeInGraph A.toPreAbstractSimplicialComplex T e} := by
  classical
  choose f hface hmark using A.exists_original_face_of_graph_edge T hT
  let j : T.edgeSet → {e : Edge A.toPreAbstractSimplicialComplex //
      edgeInGraph A.toPreAbstractSimplicialComplex T e} := fun q => ⟨f q, hmark q⟩
  apply Equiv.ofBijective j
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply Sym2.toFinset_injective
    have h := congrArg (fun e : {e : Edge A.toPreAbstractSimplicialComplex //
      edgeInGraph A.toPreAbstractSimplicialComplex T e} => e.val.val) hpq
    change (f p).val = (f q).val at h
    rwa [hface p, hface q] at h
  · intro e
    obtain ⟨u, v, huv, he⟩ := e.property
    let q : T.edgeSet := ⟨s(u, v), T.mem_edgeSet.mpr huv⟩
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (f q).val = e.val.val
    rw [hface q]
    ext x
    rw [he]
    simp only [q, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The original graph-edge cardinality is the count of the actual
faces belonging to that subgraph. See Dehn derivation 019. -/
theorem card_original_graph_edges (T : SimpleGraph ι) (hT : T ≤ A.edgeGraph) :
    Nat.card T.edgeSet = Nat.card {e : Edge A.toPreAbstractSimplicialComplex //
      edgeInGraph A.toPreAbstractSimplicialComplex T e} :=
  Nat.card_congr (A.originalGraphEdgeEquiv T hT)

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.ComplementaryTriangleEdges
section
/-!
# Exact original edge labels of the complementary dual graph

Two distinct original triangles share at most one original edge.
Their exact two-coface incidence identifies each complementary graph
edge with precisely one non-primal original edge, and conversely.
See Dehn derivation 019 and Putman, The Classification of Surfaces,
Theorem 5.1, pp. 15--16.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

/-- Two distinct original triangles have at most one common original
two-vertex edge. See Dehn derivation 019. -/
theorem triangle_shared_edge_unique (q r : Triangle A) (hqr : q ≠ r)
    (e f : Edge A) (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val)
    (hfq : f.val ⊆ q.val) (hfr : f.val ⊆ r.val) : e = f := by
  classical
  have hne : q.val ∩ r.val ≠ q.val := by
    intro h
    have hsub : q.val ⊆ r.val := by
      intro x hx
      rw [← h] at hx
      exact (Finset.mem_inter.mp hx).2
    apply hqr
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub (by rw [q.property.2, r.property.2])
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
  have hcard : (q.val ∩ r.val).card ≤ 2 := by rw [q.property.2] at hlt; omega
  have he : e.val = q.val ∩ r.val := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_inter.mpr ⟨heq hx, her hx⟩)
    (by rw [e.property.2]; exact hcard)
  have hf : f.val = q.val ∩ r.val := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_inter.mpr ⟨hfq hx, hfr hx⟩)
    (by rw [f.property.2]; exact hcard)
  exact Subtype.ext (he.trans hf.symm)

/-- Each actual complementary graph edge has exactly one original
non-primal shared edge label. See Dehn derivation 019. -/
theorem exists_unique_complementary_shared_edge (T : SimpleGraph ι)
    (s : (complementaryTriangleGraph A T).edgeSet) :
    ∃! e : Edge A, ¬edgeInGraph A T e ∧ ∀ q ∈ s.val, e.val ⊆ q.val := by
  rcases s with ⟨s, hs⟩
  induction s using Sym2.ind with
  | h q r =>
    obtain ⟨hqr, e, he, heq, her⟩ := (complementaryTriangleGraph A T).mem_edgeSet.mp hs
    refine ⟨e, ⟨he, ?_⟩, ?_⟩
    · intro t ht
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact heq
      · exact her
    · intro f hf
      exact triangle_shared_edge_unique A q r hqr f e
        (hf.2 q (Sym2.mem_mk_left q r)) (hf.2 r (Sym2.mem_mk_right q r)) heq her

variable [Fintype ι]

open Classical in
/-- The entire coface pair of a shared original edge is exactly the
unordered endpoint set of its complementary graph edge. See Dehn019. -/
theorem complementary_edge_cofaces (T : SimpleGraph ι)
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)
    (s : (complementaryTriangleGraph A T).edgeSet) (e : Edge A)
    (hshare : ∀ q ∈ s.val, e.val ⊆ q.val) : triangleCofaces A e = s.val.toFinset := by
  rcases s with ⟨s, hs⟩
  induction s using Sym2.ind with
  | h q r =>
    have hqr := ((complementaryTriangleGraph A T).mem_edgeSet.mp hs).1
    rw [Sym2.toFinset_mk_eq]
    exact triangleCofaces_eq_pair_of_distinct A (fun e => (hcofaces e).le) e q r hqr
      (hshare q (Sym2.mem_mk_left q r)) (hshare r (Sym2.mem_mk_right q r))

/-- Exact two-coface incidence gives a bijection between the actual
complementary graph edges and original non-primal edges. See Dehn019. -/
noncomputable def complementaryTriangleEdgeEquiv (T : SimpleGraph ι)
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2) :
    (complementaryTriangleGraph A T).edgeSet ≃ {e : Edge A // ¬edgeInGraph A T e} := by
  classical
  choose f hf using fun s => (exists_unique_complementary_shared_edge A T s).exists
  let j : (complementaryTriangleGraph A T).edgeSet →
      {e : Edge A // ¬edgeInGraph A T e} := fun s => ⟨f s, (hf s).1⟩
  apply Equiv.ofBijective j
  constructor
  · intro p q hpq
    have he : f p = f q := congrArg Subtype.val hpq
    apply Subtype.ext
    apply Sym2.toFinset_injective
    rw [← complementary_edge_cofaces A T hcofaces p (f p) (hf p).2,
      ← complementary_edge_cofaces A T hcofaces q (f q) (hf q).2, he]
  · intro e
    obtain ⟨q, r, hqr, hpair⟩ := Finset.card_eq_two.mp (hcofaces e.val)
    have heq : e.val.val ⊆ q.val := (Finset.mem_filter.mp
      (show q ∈ triangleCofaces A e.val by rw [hpair]; simp)).2
    have her : e.val.val ⊆ r.val := (Finset.mem_filter.mp
      (show r ∈ triangleCofaces A e.val by rw [hpair]; simp)).2
    let s : (complementaryTriangleGraph A T).edgeSet :=
      ⟨s(q, r), (complementaryTriangleGraph A T).mem_edgeSet.mpr
        ⟨hqr, e.val, e.property, heq, her⟩⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    exact triangle_shared_edge_unique A q r hqr (f s) e.val
      ((hf s).2 q (Sym2.mem_mk_left q r)) ((hf s).2 r (Sym2.mem_mk_right q r)) heq her

/-- The complementary graph counts precisely the original edges
outside the primal graph. See Dehn derivation 019. -/
theorem card_complementary_triangle_edges (T : SimpleGraph ι)
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2) :
    Nat.card (complementaryTriangleGraph A T).edgeSet =
      Nat.card {e : Edge A // ¬edgeInGraph A T e} :=
  Nat.card_congr (complementaryTriangleEdgeEquiv A T hcofaces)

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.PrimalDualTrees
section
/-!
# Primal and complementary dual trees on the original vertices

The actual original-edge partition and the literal surface count
force the connected complementary triangle graph to be a tree.
No neighborhood or disk conclusion follows from this graph result.
See Dehn derivation 019 and Putman, The Classification of Surfaces,
Theorem 5.1, pp. 15--16.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : AbstractSimplicialComplex ι)

/-- The unchanged original primal vertices and triangles carry
complementary trees. Their edge partition uses the actual shared
original edges, with no extra dual-edge choices. See Dehn019. -/
theorem exists_primal_complementary_trees (hconn : A.edgeGraph.Connected)
    (hcofaces : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (triangleCofaces A.toPreAbstractSimplicialComplex e).card = 2)
    (htri : (triangleGraph A.toPreAbstractSimplicialComplex).Connected)
    (hcount : Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 2) :
    ∃ T : SimpleGraph ι, T ≤ A.edgeGraph ∧ T.IsTree ∧
      (complementaryTriangleGraph A.toPreAbstractSimplicialComplex T).IsTree := by
  classical
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  have hdual := complementaryTriangleGraph_connected A.toPreAbstractSimplicialComplex
    T hT.isAcyclic hcofaces htri
  have hTcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  have hpartition : Nat.card T.edgeSet +
      Nat.card (complementaryTriangleGraph A.toPreAbstractSimplicialComplex T).edgeSet =
        Nat.card (Edge A.toPreAbstractSimplicialComplex) := by
    rw [A.card_original_graph_edges T hle,
      card_complementary_triangle_edges A.toPreAbstractSimplicialComplex T hcofaces,
      ← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl
      (edgeInGraph A.toPreAbstractSimplicialComplex T))
  refine ⟨T, hle, hT, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hdual, ?_⟩⟩
  omega

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.OriginalComponentTrees
section
/-!
# Actual complementary trees on each whole original component

The literal component restriction retains all cofaces and vertex
links. Its connectedness, restricted exactness and finite incidence
counts construct both trees on their original vertex types.
See Dehn derivation 019 and Putman, pp. 15--16.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]

/-- Each whole component of the original complex has an actual
primal tree whose exact complementary triangle graph is a tree.
The component count and connectedness are derived here from the
retained original geometry and incidence. See Dehn derivation 019. -/
theorem edgeComponentComplex_primal_dual_trees
    (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected)
    (hexact : LinearMap.ker
      (edgeCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex) =
      LinearMap.range (vertexCoboundary K.vertexAbstractComplex.toPreAbstractSimplicialComplex)) :
    ∃ T : SimpleGraph (K.edgeComponentComplex C).vertices,
      T ≤ (K.edgeComponentComplex C).vertexAbstractComplex.edgeGraph ∧ T.IsTree ∧
      (complementaryTriangleGraph
        (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree :=
  by
    classical
    let J := K.edgeComponentComplex C
    let i := K.subcomplexVertexEmbedding J (K.edgeComponentComplex_le C)
    let : Fintype J.vertices := Fintype.ofInjective i i.injective
    exact J.vertexAbstractComplex.exists_primal_complementary_trees
      (K.edgeComponentComplex_connected C)
      (K.edgeComponentComplex_triangle_cofaces C hcofaces)
      (K.edgeComponentComplex_triangle_connected C hpure hlinks)
      (K.edgeComponentComplex_surface_count C hpure hcofaces hlinks hexact)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.OriginalStageBoundaryTrees
section
/-!
# Complementary trees on the actual terminal boundary components

The same original stage and chart stars produce the full boundary
incidence and exactness. Every selected component then carries the
actual primal and complementary dual trees, without a supplied
surface count, connectedness or sphere. See Dehn derivation 019.
-/

set_option autoImplicit false

universe u v w z

open Set Geometry PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- On each whole component of the actual terminal boundary, the
unchanged original vertices and triangles carry complementary trees.
All incidence, exactness and count inputs are derived from the same
stage, deformation, rim and chart stars. See Dehn derivation 019. -/
theorem Stage.relative_region_boundary_trees (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hterminal : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : A.vertexAbstractComplex.edgeGraph.ConnectedComponent) :
    ∃ T : SimpleGraph (A.edgeComponentComplex c).vertices,
      T ≤ (A.edgeComponentComplex c).vertexAbstractComplex.edgeGraph ∧ T.IsTree ∧
      (complementaryTriangleGraph
        (A.edgeComponentComplex c).vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree :=
  by
    classical
    have hA : A.faces.Finite := hK.subset hAK
    let : Fintype A.vertices := (A.finite_vertices_of_finite_faces hA).fintype
    have hboundary (x : G) (hx : x ∈ K.space) :
        (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
      rw [hAs]
      exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
        hN.frontier_subset ⟨x, hx⟩
    obtain ⟨hpure, hcounts, hlinks⟩ := PoincareMT.M76.original_boundary_surface_incidence
      K A hK hAK hN.frontier_subset J g hg hboundary hstars
    have hexact := (st.relative_region_boundary_exactness hN hDN hNR hu hfu
      a H ha K hK A hAK hfull J F g hJF hg hAs hstars hterminal).1
    apply A.edgeComponentComplex_primal_dual_trees c hpure _ _ hexact
    · intro s hs hsc
      have hlink : (A.faceLink s).vertices.ncard =
          {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
        simpa only [hsc] using A.ncard_faceLink_vertices_eq_cofaces s
      exact hlink.symm.trans (hcounts s hs hsc)
    · intro p hp
      exact ((A.faceLink {p}).connected_edgeGraph_of_isConnected
        (SimplicialComplex.finite_faceLink_faces hA _) (hlinks p hp)).preconnected

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Barycentric.Mathlib.EdgeSubdivisionTree
section
/-!
# The actual incidence subdivision of a finite tree

Insert one new vertex for each original unordered edge, adjacent exactly
to its two original endpoints. Original walks lift to two-edge walks and
the exact incidence count proves the resulting graph is still a tree.
This is the graph used for both centroid colors in Putman, Theorem 5.1,
pp. 15--16, reconstructed in M76 Dehn derivation 021, section 1.
-/

set_option autoImplicit false

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The subdivision retaining the literal original vertices and one
vertex for each actual original unordered edge. See Dehn 021, section 1. -/
def incidenceSubdivision : SimpleGraph (V ⊕ G.edgeSet) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inr e => v ∈ e.val
    | Sum.inr e, Sum.inl v => v ∈ e.val
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- A walk between original vertices lifts to the actual incidence
subdivision by traversing each original edge's new vertex.
See Dehn derivation 021, section 1. -/
theorem reachable_incidenceSubdivision {v w : V} (h : G.Reachable v w) :
    G.incidenceSubdivision.Reachable (Sum.inl v) (Sum.inl w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w huv p ih =>
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    have hleft : G.incidenceSubdivision.Adj (Sum.inl u) (Sum.inr e) :=
      Sym2.mem_mk_left u v
    have hright : G.incidenceSubdivision.Adj (Sum.inr e) (Sum.inl v) :=
      Sym2.mem_mk_right u v
    exact hleft.reachable.trans (hright.reachable.trans ih)

/-- The incidence subdivision of an actual connected graph is connected,
including every inserted edge vertex. See Dehn 021, section 1. -/
theorem Connected.incidenceSubdivision (hG : G.Connected) :
    G.incidenceSubdivision.Connected := by
  let : Nonempty V := hG.nonempty
  have attached (x : V ⊕ G.edgeSet) :
      ∃ v : V, G.incidenceSubdivision.Reachable x (Sum.inl v) := by
    rcases x with v | e
    · exact ⟨v, Reachable.refl _⟩
    · have h : G.incidenceSubdivision.Adj (Sum.inr e) (Sum.inl e.val.out.1) :=
        Sym2.out_fst_mem e.val
      exact ⟨e.val.out.1, h.reachable⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨v, hx⟩ := attached x
  obtain ⟨w, hy⟩ := attached y
  exact hx.trans ((G.reachable_incidenceSubdivision (hG.preconnected v w)).trans hy.symm)

/-- Each actual subdivided edge corresponds to an original edge together
with one of its two retained endpoints. See Dehn 021, section 1. -/
noncomputable def incidenceSubdivisionEdgeEquiv :
    (Σ e : G.edgeSet, {v : V // v ∈ e.val}) ≃ G.incidenceSubdivision.edgeSet := by
  let f : (Σ e : G.edgeSet, {v : V // v ∈ e.val}) → G.incidenceSubdivision.edgeSet :=
    fun q => ⟨s(Sum.inl q.2.val, Sum.inr q.1), G.incidenceSubdivision.mem_edgeSet.mpr q.2.property⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨e, v⟩ ⟨d, w⟩ h
    have hval := congrArg Subtype.val h
    change s(Sum.inl v.val, Sum.inr e) = s(Sum.inl w.val, Sum.inr d) at hval
    rcases Sym2.eq_iff.mp hval with ⟨hvw, hed⟩ | ⟨hbad, _⟩
    · cases Sum.inr.inj hed
      have hvw' : v = w := Subtype.ext (Sum.inl.inj hvw)
      cases hvw'
      rfl
    · cases hbad
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | h x y =>
      have hxy := G.incidenceSubdivision.mem_edgeSet.mp hs
      rcases x with v | e <;> rcases y with w | d
      · exact hxy.elim
      · exact ⟨⟨d, ⟨v, hxy⟩⟩, rfl⟩
      · refine ⟨⟨e, ⟨w, hxy⟩⟩, Subtype.ext ?_⟩
        exact Sym2.eq_swap
      · exact hxy.elim

/-- Subdivision gives exactly two actual edges for every original edge.
See Dehn derivation 021, section 1. -/
theorem card_incidenceSubdivision_edges [Finite V] :
    Nat.card G.incidenceSubdivision.edgeSet = 2 * Nat.card G.edgeSet := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hfiber (e : G.edgeSet) : Nat.card {v : V // v ∈ e.val} = 2 := by
    calc
      _ = Nat.card (e.val.toFinset : Set V) := Nat.card_congr
        (Equiv.subtypeEquivRight (fun _ => Sym2.mem_toFinset.symm))
      _ = e.val.toFinset.card := by
        simp only [Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = 2 := Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.property)
  rw [← Nat.card_congr G.incidenceSubdivisionEdgeEquiv, Nat.card_sigma]
  simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card, Nat.mul_comm]

/-- Subdividing all actual edges of a finite tree gives a tree on the
literal original-vertex and original-edge sum type. See Dehn 021, section 1. -/
theorem IsTree.incidenceSubdivision [Finite V] (hG : G.IsTree) :
    G.incidenceSubdivision.IsTree := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hcount := (isTree_iff_connected_and_card.mp hG).2
  apply isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.Connected.incidenceSubdivision G hG.connected, ?_⟩
  rw [G.card_incidenceSubdivision_edges, Nat.card_sum]
  omega

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.PrimalFaceGraph
section
/-!
# The literal primal color in the original face graph

Original vertices label singleton faces and actual primal edges label
their entire two-endpoint faces. The induced graph on precisely these
labels is the incidence subdivision of the same original graph.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivation 021, section 1.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex

variable {V : Type*} (A : PreAbstractSimplicialComplex V)

/-- Distinct comparable faces cannot have the same cardinality.
See the full face-chain description in Dehn derivation 021, section 1. -/
theorem faceInclusionGraph_not_adj_of_card_eq (s t : A.faces)
    (hcard : s.val.card = t.val.card) : ¬A.faceInclusionGraph.Adj s t := by
  rintro ⟨hne, hst | hts⟩
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hst hcard.ge))
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hts hcard.le).symm)

/-- For different face sizes the full graph adjacency is exactly the
inclusion from the smaller face to the larger one. See Dehn 021, section 1. -/
theorem faceInclusionGraph_adj_iff_of_card_lt (s t : A.faces)
    (hcard : s.val.card < t.val.card) : A.faceInclusionGraph.Adj s t ↔ s.val ⊆ t.val := by
  constructor
  · rintro ⟨_, hst | hts⟩
    · exact hst
    · exact (Nat.not_le_of_lt hcard (Finset.card_le_card hts)).elim
  · intro hst
    refine ⟨?_, Or.inl hst⟩
    intro he
    exact (Nat.ne_of_lt hcard) (congrArg (fun q : A.faces => q.val.card) he)

end PreAbstractSimplicialComplex

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] (A : AbstractSimplicialComplex V)
  (T : SimpleGraph V) (hT : T ≤ A.edgeGraph)

/-- Literal primal labels: original vertices give singleton faces and
original graph edges give their full endpoint faces. See Dehn 021, section 1. -/
noncomputable def primalFaceLabel : V ⊕ T.edgeSet → A.faces
  | Sum.inl v => ⟨{v}, A.singleton_mem v⟩
  | Sum.inr e => ⟨e.val.toFinset, by
      obtain ⟨q, hq, _⟩ := A.exists_original_face_of_graph_edge T hT e
      rw [← hq]
      exact q.property.1⟩

/-- Each edge label retains both original endpoints.
See Dehn derivation 021, section 1. -/
theorem primalFaceLabel_edge_card (e : T.edgeSet) :
    (A.primalFaceLabel T hT (Sum.inr e)).val.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag_of_mem_edgeSet e.property)

/-- The primal labels never identify distinct original vertices or
distinct whole original edges. See Dehn derivation 021, section 1. -/
theorem primalFaceLabel_injective : Function.Injective (A.primalFaceLabel T hT) := by
  intro x y h
  rcases x with v | e <;> rcases y with w | d
  · exact congrArg Sum.inl (Finset.singleton_injective (congrArg Subtype.val h))
  · have hc := congrArg (fun s : A.faces => s.val.card) h
    change 1 = (A.primalFaceLabel T hT (Sum.inr d)).val.card at hc
    rw [A.primalFaceLabel_edge_card] at hc
    omega
  · have hc := congrArg (fun s : A.faces => s.val.card) h
    change (A.primalFaceLabel T hT (Sum.inr e)).val.card = 1 at hc
    rw [A.primalFaceLabel_edge_card] at hc
    omega
  · exact congrArg Sum.inr
      (Subtype.ext (Sym2.toFinset_injective (congrArg Subtype.val h)))

private theorem primalFaceLabel_mixed_adj (v : V) (e : T.edgeSet) :
    A.toPreAbstractSimplicialComplex.faceInclusionGraph.Adj
      (A.primalFaceLabel T hT (Sum.inl v)) (A.primalFaceLabel T hT (Sum.inr e)) ↔
        v ∈ e.val := by
  rw [A.toPreAbstractSimplicialComplex.faceInclusionGraph_adj_iff_of_card_lt _ _ (by
    change 1 < (A.primalFaceLabel T hT (Sum.inr e)).val.card
    rw [A.primalFaceLabel_edge_card]
    omega)]
  change {v} ⊆ e.val.toFinset ↔ v ∈ e.val
  rw [Finset.singleton_subset_iff, Sym2.mem_toFinset]

/-- The full primal face-label graph is precisely the original incidence
subdivision, with adjacency preserved in both directions.
See Dehn derivation 021, section 1. -/
noncomputable def primalFaceGraphEmbedding :
    T.incidenceSubdivision ↪g A.toPreAbstractSimplicialComplex.faceInclusionGraph where
  toFun := A.primalFaceLabel T hT
  inj' := A.primalFaceLabel_injective T hT
  map_rel_iff' := by
    intro x y
    rcases x with v | e <;> rcases y with w | d
    · exact iff_false_intro
        (A.toPreAbstractSimplicialComplex.faceInclusionGraph_not_adj_of_card_eq _ _ (by
          change ({v} : Finset V).card = ({w} : Finset V).card
          simp only [Finset.card_singleton]))
    · exact A.primalFaceLabel_mixed_adj T hT v d
    · exact (A.toPreAbstractSimplicialComplex.faceInclusionGraph.adj_comm _ _).trans
        (A.primalFaceLabel_mixed_adj T hT w e)
    · exact iff_false_intro
        (A.toPreAbstractSimplicialComplex.faceInclusionGraph_not_adj_of_card_eq _ _ (by
          change (A.primalFaceLabel T hT (Sum.inr e)).val.card =
            (A.primalFaceLabel T hT (Sum.inr d)).val.card
          rw [A.primalFaceLabel_edge_card, A.primalFaceLabel_edge_card]))

/-- The actual full graph on the primal labels is a tree when the
original primal graph is a tree. See Dehn derivation 021, section 1. -/
theorem isTree_induce_primalFaceLabels [Finite V] (htree : T.IsTree) :
    (A.toPreAbstractSimplicialComplex.faceInclusionGraph.induce
      (Set.range (A.primalFaceLabel T hT))).IsTree := by
  exact (A.primalFaceGraphEmbedding T hT).isoInduceRange.isTree_iff.mp
    (SimpleGraph.IsTree.incidenceSubdivision T htree)

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.DualFaceGraph
section
/-!
# The literal complementary color in the original face graph

The complementary edge bijection retains its entire pair of original
triangle cofaces. Triangle labels and non-primal edge labels therefore
induce precisely the incidence subdivision of the complementary graph.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivation 021, section 1.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {V : Type*} [Fintype V] (A : PreAbstractSimplicialComplex V)
  (T : SimpleGraph V)
  (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)

/-- The previously constructed complementary edge bijection retains
each of the two whole original triangle cofaces. See Dehn 021, section 1. -/
theorem complementaryTriangleEdgeEquiv_subset
    (s : (complementaryTriangleGraph A T).edgeSet) (q : Triangle A) (hq : q ∈ s.val) :
    (complementaryTriangleEdgeEquiv A T hcofaces s).val.val ⊆ q.val := by
  classical
  change (Classical.choose (exists_unique_complementary_shared_edge A T s).exists).val ⊆ q.val
  exact (Classical.choose_spec (exists_unique_complementary_shared_edge A T s).exists).2 q hq

open Classical in
/-- All original cofaces of the complementary edge label are precisely
the original unordered graph endpoints. See Dehn 021, section 1. -/
theorem complementaryTriangleEdgeEquiv_cofaces
    (s : (complementaryTriangleGraph A T).edgeSet) :
    triangleCofaces A (complementaryTriangleEdgeEquiv A T hcofaces s).val =
      s.val.toFinset :=
  complementary_edge_cofaces A T hcofaces s _
    (complementaryTriangleEdgeEquiv_subset A T hcofaces s)

/-- Literal complementary labels: original triangles give their whole
faces and complementary graph edges give the exact original non-primal
two-vertex faces. See Dehn derivation 021, section 1. -/
noncomputable def dualFaceLabel :
    Triangle A ⊕ (complementaryTriangleGraph A T).edgeSet → A.faces
  | Sum.inl q => ⟨q.val, q.property.1⟩
  | Sum.inr s => ⟨(complementaryTriangleEdgeEquiv A T hcofaces s).val.val,
      (complementaryTriangleEdgeEquiv A T hcofaces s).val.property.1⟩

/-- Original triangle labels retain all three actual vertices.
See Dehn derivation 021, section 1. -/
theorem dualFaceLabel_triangle_card (q : Triangle A) :
    (dualFaceLabel A T hcofaces (Sum.inl q)).val.card = 3 := q.property.2

/-- Complementary edge labels retain both original edge endpoints.
See Dehn derivation 021, section 1. -/
theorem dualFaceLabel_edge_card (s : (complementaryTriangleGraph A T).edgeSet) :
    (dualFaceLabel A T hcofaces (Sum.inr s)).val.card = 2 :=
  (complementaryTriangleEdgeEquiv A T hcofaces s).val.property.2

/-- The complementary labels preserve all original triangles and
non-primal edges without identifications. See Dehn 021, section 1. -/
theorem dualFaceLabel_injective : Function.Injective (dualFaceLabel A T hcofaces) := by
  intro x y h
  rcases x with q | s <;> rcases y with r | t
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun f : A.faces => f.val) h))
  · have hc := congrArg (fun f : A.faces => f.val.card) h
    rw [dualFaceLabel_triangle_card, dualFaceLabel_edge_card] at hc
    omega
  · have hc := congrArg (fun f : A.faces => f.val.card) h
    rw [dualFaceLabel_edge_card, dualFaceLabel_triangle_card] at hc
    omega
  · apply congrArg Sum.inr
    apply (complementaryTriangleEdgeEquiv A T hcofaces).injective
    exact Subtype.ext (Subtype.ext (congrArg (fun f : A.faces => f.val) h))

private theorem dualFaceLabel_mixed_adj
    (q : Triangle A) (s : (complementaryTriangleGraph A T).edgeSet) :
    A.faceInclusionGraph.Adj (dualFaceLabel A T hcofaces (Sum.inr s))
      (dualFaceLabel A T hcofaces (Sum.inl q)) ↔ q ∈ s.val := by
  classical
  rw [A.faceInclusionGraph_adj_iff_of_card_lt _ _ (by
    rw [dualFaceLabel_edge_card, dualFaceLabel_triangle_card]
    omega)]
  change (complementaryTriangleEdgeEquiv A T hcofaces s).val.val ⊆ q.val ↔ q ∈ s.val
  have h := complementaryTriangleEdgeEquiv_cofaces A T hcofaces s
  calc
    _ ↔ q ∈ triangleCofaces A (complementaryTriangleEdgeEquiv A T hcofaces s).val := by
      simp only [triangleCofaces, Finset.mem_filter, Finset.mem_univ, true_and]
    _ ↔ q ∈ s.val := by rw [h, Sym2.mem_toFinset]

/-- The full graph on complementary labels is exactly the incidence
subdivision of the actual complementary triangle graph.
See Dehn derivation 021, section 1. -/
noncomputable def dualFaceGraphEmbedding :
    (complementaryTriangleGraph A T).incidenceSubdivision ↪g A.faceInclusionGraph where
  toFun := dualFaceLabel A T hcofaces
  inj' := dualFaceLabel_injective A T hcofaces
  map_rel_iff' := by
    intro x y
    rcases x with q | s <;> rcases y with r | t
    · exact iff_false_intro (A.faceInclusionGraph_not_adj_of_card_eq _ _ (by
        change (dualFaceLabel A T hcofaces (Sum.inl q)).val.card =
          (dualFaceLabel A T hcofaces (Sum.inl r)).val.card
        rw [dualFaceLabel_triangle_card, dualFaceLabel_triangle_card]))
    · exact (A.faceInclusionGraph.adj_comm _ _).trans
        (dualFaceLabel_mixed_adj A T hcofaces q t)
    · exact dualFaceLabel_mixed_adj A T hcofaces r s
    · exact iff_false_intro (A.faceInclusionGraph_not_adj_of_card_eq _ _ (by
        change (dualFaceLabel A T hcofaces (Sum.inr s)).val.card =
          (dualFaceLabel A T hcofaces (Sum.inr t)).val.card
        rw [dualFaceLabel_edge_card, dualFaceLabel_edge_card]))

/-- The full graph induced on the complementary face labels is a tree
when the actual complementary graph is a tree. See Dehn 021, section 1. -/
theorem isTree_induce_dualFaceLabels (htree : (complementaryTriangleGraph A T).IsTree) :
    (A.faceInclusionGraph.induce (Set.range (dualFaceLabel A T hcofaces))).IsTree :=
  (dualFaceGraphEmbedding A T hcofaces).isoInduceRange.isTree_iff.mp
    (SimpleGraph.IsTree.incidenceSubdivision _ htree)

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.ComplementaryFaceColors
section
/-!
# The two literal complementary classes of original faces

Every nonempty face of a triangular surface is either an original
vertex, an original edge, or an original triangle. Original edges are
partitioned by the actual primal graph. Thus the two label maps cover
all original faces and have exactly complementary ranges.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivation 021, section 1.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace AbstractSimplicialComplex

variable {V : Type*} [DecidableEq V] (A : AbstractSimplicialComplex V)
  (T : SimpleGraph V) (hT : T ≤ A.edgeGraph)

/-- The primal label range consists of all original singleton faces and
exactly the original edges in the primal graph. See Dehn 021, section 1. -/
theorem mem_range_primalFaceLabel_iff (s : A.faces) :
    s ∈ Set.range (A.primalFaceLabel T hT) ↔ s.val.card = 1 ∨
      ∃ e : Edge A.toPreAbstractSimplicialComplex,
        edgeInGraph A.toPreAbstractSimplicialComplex T e ∧ s.val = e.val := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with v | q
    · exact Or.inl (Finset.card_singleton v)
    · obtain ⟨e, he, hmark⟩ := A.exists_original_face_of_graph_edge T hT q
      exact Or.inr ⟨e, hmark, he.symm⟩
  · rintro (hcard | ⟨e, he, hs⟩)
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
      exact ⟨Sum.inl v, Subtype.ext hv.symm⟩
    · obtain ⟨u, v, huv, he⟩ := he
      refine ⟨Sum.inr ⟨s(u, v), T.mem_edgeSet.mpr huv⟩, Subtype.ext ?_⟩
      change (s(u, v)).toFinset = s.val
      rw [Sym2.toFinset_mk_eq, hs, he]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]

variable [Fintype V]
  (hcofaces : ∀ e : Edge A.toPreAbstractSimplicialComplex,
    (triangleCofaces A.toPreAbstractSimplicialComplex e).card = 2)

omit [DecidableEq V] in
/-- The complementary label range consists of all original triangles
and exactly the original edges outside the primal graph.
See Dehn derivation 021, section 1. -/
theorem mem_range_dualFaceLabel_iff (s : A.faces) :
    s ∈ Set.range (dualFaceLabel A.toPreAbstractSimplicialComplex T hcofaces) ↔
      s.val.card = 3 ∨ ∃ e : Edge A.toPreAbstractSimplicialComplex,
        ¬edgeInGraph A.toPreAbstractSimplicialComplex T e ∧ s.val = e.val := by
  constructor
  · rintro ⟨x, rfl⟩
    rcases x with q | t
    · exact Or.inl q.property.2
    · exact Or.inr ⟨(complementaryTriangleEdgeEquiv
        A.toPreAbstractSimplicialComplex T hcofaces t).val,
        (complementaryTriangleEdgeEquiv
          A.toPreAbstractSimplicialComplex T hcofaces t).property, rfl⟩
  · rintro (hcard | ⟨e, he, hs⟩)
    · exact ⟨Sum.inl ⟨s.val, s.property, hcard⟩, rfl⟩
    · refine ⟨Sum.inr ((complementaryTriangleEdgeEquiv
        A.toPreAbstractSimplicialComplex T hcofaces).symm ⟨e, he⟩), Subtype.ext ?_⟩
      change ((complementaryTriangleEdgeEquiv A.toPreAbstractSimplicialComplex T hcofaces)
        ((complementaryTriangleEdgeEquiv A.toPreAbstractSimplicialComplex T hcofaces).symm
          ⟨e, he⟩)).val.val = s.val
      rw [Equiv.apply_symm_apply]
      exact hs.symm

/-- On the entire original triangular complex the two label ranges are
exact complements, including every original edge and singleton.
See Dehn derivation 021, section 1. -/
theorem range_dualFaceLabel_eq_compl
    (hbound : ∀ s ∈ A.faces, s.card ≤ 3) :
    Set.range (dualFaceLabel A.toPreAbstractSimplicialComplex T hcofaces) =
      (Set.range (A.primalFaceLabel T hT))ᶜ := by
  classical
  ext s
  change s ∈ Set.range (dualFaceLabel A.toPreAbstractSimplicialComplex T hcofaces) ↔
    ¬s ∈ Set.range (A.primalFaceLabel T hT)
  rw [A.mem_range_dualFaceLabel_iff T hcofaces,
    A.mem_range_primalFaceLabel_iff T hT]
  constructor
  · rintro (hthree | ⟨e, he, hse⟩) (hone | ⟨f, hf, hsf⟩)
    · omega
    · have htwo : s.val.card = 2 := by rw [hsf]; exact f.property.2
      omega
    · have htwo : s.val.card = 2 := by rw [hse]; exact e.property.2
      omega
    · have hef : e = f := Subtype.ext (hse.symm.trans hsf)
      exact he (hef.symm ▸ hf)
  · intro hnot
    have hone : s.val.card ≠ 1 := fun h => hnot (Or.inl h)
    by_cases htwo : s.val.card = 2
    · let e : Edge A.toPreAbstractSimplicialComplex := ⟨s.val, s.property, htwo⟩
      refine Or.inr ⟨e, ?_, rfl⟩
      intro he
      exact hnot (Or.inr ⟨e, he, rfl⟩)
    · have hpos : 0 < s.val.card :=
        Finset.card_pos.mpr (A.isRelLowerSet_faces s.property).1
      have hle := hbound s.val s.property
      exact Or.inl (by omega)

end AbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.CentroidComplementaryTrees
section
/-!
# Complementary induced trees on the actual centroid vertices

Transport the two literal original label maps through the entire
centroid graph isomorphism. Their exact complementary ranges give
two full induced trees in the same geometric barycentric subdivision.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivation 021, section 1.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The actual primal and complementary trees give exactly complementary
full induced trees on the actual centroid vertices. Every original face
label is retained. See Dehn derivation 021, section 1. -/
theorem exists_complementary_barycentric_trees
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.vertexAbstractComplex.edgeGraph)
    (hprimal : T.IsTree)
    (hdual : (complementaryTriangleGraph
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ S : Finset K.barycentricSubdivision.vertices,
      (K.barycentricSubdivision.vertexAbstractComplex.edgeGraph.induce
        (S : Set K.barycentricSubdivision.vertices)).IsTree ∧
      (K.barycentricSubdivision.vertexAbstractComplex.edgeGraph.induce
        (S : Set K.barycentricSubdivision.vertices)ᶜ).IsTree := by
  classical
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces (Set.toFinite _)).fintype
  let : Fintype K.barycentricSubdivision.vertices :=
    (K.barycentricSubdivision.finite_vertices_of_finite_faces
      K.barycentricSubdivision_finite).fintype
  let A := K.vertexAbstractComplex
  have hcounts (e : Edge A.toPreAbstractSimplicialComplex) :
      (triangleCofaces A.toPreAbstractSimplicialComplex e).card = 2 := by
    rw [K.triangleCofaces_card_eq_original e]
    apply hcofaces _ e.property.1
    simpa only [Finset.card_map] using e.property.2
  have hsize (s : Finset K.vertices) (hs : s ∈ A.faces) : s.card ≤ 3 := by
    have h := hbound (s.map (Function.Embedding.subtype _)) hs
    simpa only [Finset.card_map] using h
  let phi := K.vertexFaceCentroidGraphIso
  let p : T.incidenceSubdivision ↪g
      K.barycentricSubdivision.vertexAbstractComplex.edgeGraph :=
    (A.primalFaceGraphEmbedding T hT).trans phi.toEmbedding
  let d : (complementaryTriangleGraph A.toPreAbstractSimplicialComplex T).incidenceSubdivision ↪g
      K.barycentricSubdivision.vertexAbstractComplex.edgeGraph :=
    (dualFaceGraphEmbedding A.toPreAbstractSimplicialComplex T hcounts).trans phi.toEmbedding
  have hcolors : Set.range d = (Set.range p)ᶜ := by
    change Set.range (phi.toEquiv ∘ dualFaceLabel A.toPreAbstractSimplicialComplex T hcounts) =
      (Set.range (phi.toEquiv ∘ A.primalFaceLabel T hT))ᶜ
    rw [Set.range_comp, Set.range_comp, A.range_dualFaceLabel_eq_compl T hT hcounts hsize]
    exact phi.toEquiv.image_compl _
  let S := (Set.toFinite (Set.range p)).toFinset
  have hS : (S : Set K.barycentricSubdivision.vertices) = Set.range p :=
    (Set.toFinite (Set.range p)).coe_toFinset
  refine ⟨S, ?_, ?_⟩
  · rw [hS]
    exact (SimpleGraph.Embedding.isoInduceRange p).isTree_iff.mp
      (SimpleGraph.IsTree.incidenceSubdivision T hprimal)
  · rw [hS, ← hcolors]
    exact (SimpleGraph.Embedding.isoInduceRange d).isTree_iff.mp
      (SimpleGraph.IsTree.incidenceSubdivision _ hdual)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualBlocks
section
/-!
# The actual geometric dual blocks of finite faces

Retain the barycentric vertices labelled by cofaces of one prescribed
face. The resulting finite subcomplexes have the exact geometric
intersections needed to glue normal products. See Hudson 1969,
pp.8--9, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The closed dual block consists of chains of original cofaces of
the marked face. Its points are the actual barycentric points in the
original ambient space. See Hudson pp.8--9 and derivation351. -/
noncomputable def barycentricDualBlock (s : Finset E) : SimplicialComplex ℝ E :=
  K.barycentricSubdivision.vertexSubcomplex
    {x | ∃ t ∈ K.faces, s ⊆ t ∧ t.centroid ℝ id = x}

/-- Every dual block is a finite subcomplex of the same barycentric
subdivision. See Hudson pp.8--9 and derivation351. -/
theorem barycentricDualBlock_finite (s : Finset E) :
    (K.barycentricDualBlock s).faces.Finite :=
  K.barycentricSubdivision.vertexSubcomplex_finite _ K.barycentricSubdivision_finite

/-- Dual-block faces are faces of the common barycentric subdivision.
See Hudson pp.8--9 and derivation351. -/
theorem barycentricDualBlock_le (s : Finset E) :
    K.barycentricDualBlock s ≤ K.barycentricSubdivision :=
  K.barycentricSubdivision.vertexSubcomplex_le _

/-- Enlarging the marked original face shrinks its actual dual block.
See Hudson pp.8--9 and derivation351. -/
theorem barycentricDualBlock_antitone {s t : Finset E} (hst : s ⊆ t) :
    K.barycentricDualBlock t ≤ K.barycentricDualBlock s := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  intro x hx
  obtain ⟨v, hv, htv, hvx⟩ := hu.2 x hx
  exact ⟨v, hv, hst.trans htv, hvx⟩

/-- Two actual dual blocks meet in precisely the dual block of the
union of their marked faces. This is equality of geometric carriers,
not merely agreement of face labels. See derivation351. -/
theorem barycentricDualBlock_space_inter [DecidableEq E] (s t : Finset E) :
    (K.barycentricDualBlock s).space ∩ (K.barycentricDualBlock t).space =
      (K.barycentricDualBlock (s ∪ t)).space := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.mp hy
    have hxi : x ∈ convexHull ℝ ((a ∩ b : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using
        K.barycentricSubdivision.inter_subset_convexHull ha.1 hb.1 ⟨hxa, hxb⟩
    have hne : (a ∩ b).Nonempty := by
      have h := convexHull_nonempty_iff.mp ⟨x, hxi⟩
      exact h
    refine mem_space_iff.mpr ⟨a ∩ b, ⟨?_, ?_⟩, hxi⟩
    · exact K.barycentricSubdivision.down_closed ha.1 Finset.inter_subset_left hne
    · intro y hy
      obtain ⟨u, hu, hsu, huy⟩ := ha.2 y (Finset.mem_inter.mp hy).1
      obtain ⟨v, hv, htv, hvy⟩ := hb.2 y (Finset.mem_inter.mp hy).2
      have huv' : (⟨u, hu⟩ : K.faces) = ⟨v, hv⟩ :=
        K.faceCentroid_injective (huy.trans hvy.symm)
      have huv : u = v := congrArg Subtype.val huv'
      subst v
      exact ⟨u, hu, Finset.union_subset_iff.mpr ⟨hsu, htv⟩, huy⟩
  · intro hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    exact ⟨mem_space_iff.mpr ⟨a, K.barycentricDualBlock_antitone
      Finset.subset_union_left ha, hxa⟩,
      mem_space_iff.mpr ⟨a, K.barycentricDualBlock_antitone
        Finset.subset_union_right ha, hxa⟩⟩

/-- A nonempty marked vertex set which is not an original face has
empty dual block. In particular, blocks indexed by incompatible
faces are geometrically disjoint. See derivation351. -/
theorem barycentricDualBlock_space_eq_empty_of_not_face
    {s : Finset E} (hs : s.Nonempty) (hsK : s ∉ K.faces) :
    (K.barycentricDualBlock s).space = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨t, ht, _⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := K.barycentricSubdivision.nonempty_of_mem_faces ht.1
  obtain ⟨u, hu, hsu, _⟩ := ht.2 v hv
  exact hsK (K.down_closed hu hsu hs)

/-- Vertex dual blocks cover the whole derived neighborhood of the
actual subcomplex. A least face in each barycentric chain supplies one
common original vertex for that entire fine simplex. See derivation351. -/
theorem barycentricNeighborhood_space_eq_iUnion_dualBlocks
    (L : SimplicialComplex ℝ E) :
    (K.barycentricNeighborhood L).space =
      ⋃ v ∈ L.vertices, (K.barycentricDualBlock {v}).space := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hfaces, hchain, heq⟩ :=
      (K.barycentricSubdivision_faces_of_face_chains t).mp ht.1
    obtain ⟨s, hs, hmin⟩ := a.exists_min_image Finset.card ha
    have hst (u : Finset E) (hu : u ∈ a) : s ⊆ u := by
      rcases hchain s hs u hu with hsu | hus
      · exact hsu
      · exact (Finset.eq_of_subset_of_card_le hus (hmin u hu)).symm.subset
    have hcs : s.centroid ℝ id ∈ t := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    obtain ⟨r, hr, ⟨v, hvr, hvL⟩, hrs⟩ := ht.2 _ hcs
    have hrs'' : (⟨r, hr⟩ : K.faces) = ⟨s, hfaces s hs⟩ :=
      K.faceCentroid_injective hrs
    have hrs' : r = s := congrArg Subtype.val hrs''
    subst r
    refine mem_iUnion₂.mpr ⟨v, hvL, mem_space_iff.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩⟩
    intro y hy
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp (heq ▸ hy)
    exact ⟨u, hfaces u hu, Finset.singleton_subset_iff.mpr (hst u hu hvr), huy⟩
  · intro hx
    obtain ⟨v, hvL, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    refine mem_space_iff.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩
    intro y hy
    obtain ⟨s, hs, hvs, hsy⟩ := ht.2 y hy
    exact ⟨s, hs, ⟨v, hvs (Finset.mem_singleton_self v), hvL⟩, hsy⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualLink
section
/-!
# The literal link of a barycentric dual block

Joining the marked face identifies chains in its original face link
with the strict-coface chains in the actual dual block. The induced
finite PL carrier map retains every coface centroid. See Hudson 1969,
pp.8--9, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Removing the marked face from each strict coface identifies all
faces of the actual dual link with chains in the original face link.
See Hudson pp.8--9 and derivation351. -/
theorem barycentricDualBlock_link_faces {s : Finset E} (hs : s ∈ K.faces)
    (f : Finset E) :
    f ∈ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).faces ↔
      ∃ a : Finset (K.faceLink s).faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
        f = a.image (fun u => (s ∪ u.val).centroid ℝ id) := by
  classical
  let d : (K.faceLink s).faces → E := fun u => (s ∪ u.val).centroid ℝ id
  constructor
  · intro hf
    obtain ⟨b, hb, hchain, hfb⟩ :=
      (K.barycentricSubdivision_faces f).mp hf.1.1
    have hall (i : K.faces) (hi : i ∈ b) : s ⊆ i.val := by
      obtain ⟨t, ht, hst, hti⟩ := hf.1.2 _
        (hfb.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have he' : (⟨t, ht⟩ : K.faces) = i := K.faceCentroid_injective hti
      have he : t = i.val := congrArg Subtype.val he'
      exact he ▸ hst
    have herase (i : K.faces) (hi : i ∈ b) : i.val \ s ∈ (K.faceLink s).faces := by
      have hnot : i.val ≠ s := by
        intro h
        apply hf.2.1
        rw [hfb]
        exact Finset.mem_image.mpr ⟨i, hi, congrArg (fun t => t.centroid ℝ id) h⟩
      have hne : (i.val \ s).Nonempty := Finset.sdiff_nonempty.mpr
        (fun h => hnot (Finset.Subset.antisymm h (hall i hi)))
      refine ⟨K.down_closed i.property Finset.sdiff_subset hne,
        Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx), ?_⟩
      simpa only [Finset.union_sdiff_of_subset (hall i hi)] using i.property
    let er : b → (K.faceLink s).faces := fun i => ⟨i.val.val \ s, herase i.val i.property⟩
    have hcenter (i : b) : d (er i) = i.val.val.centroid ℝ id := by
      dsimp only [d, er]
      rw [Finset.union_sdiff_of_subset (hall i.val i.property)]
    refine ⟨b.attach.image er, hb.attach.image er, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
      rcases hchain u.val u.property v.val v.property with h | h
      · exact Or.inl (Finset.sdiff_subset_sdiff h Subset.rfl)
      · exact Or.inr (Finset.sdiff_subset_sdiff h Subset.rfl)
    · change f = (b.attach.image er).image d
      rw [hfb]
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
        refine Finset.mem_image.mpr ⟨er ⟨i, hi⟩,
          Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
        exact (hcenter ⟨i, hi⟩).trans hix
      · intro hx
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨i.val, i.property, (hcenter i).symm.trans hjx⟩
  · rintro ⟨a, ha, hchain, rfl⟩
    let ins : (K.faceLink s).faces → K.faces := fun u => ⟨s ∪ u.val, u.property.2.2⟩
    have hins (i j : (K.faceLink s).faces) (hij : i ≤ j) : ins i ≤ ins j :=
      Finset.union_subset_union Subset.rfl hij
    have hfaces (b : Finset K.faces) (hb : b.Nonempty)
        (hbc : ∀ i ∈ b, ∀ j ∈ b, i ≤ j ∨ j ≤ i)
        (hbs : ∀ i ∈ b, s ⊆ i.val) :
        b.image (fun i => i.val.centroid ℝ id) ∈ (K.barycentricDualBlock s).faces := by
      refine ⟨(K.barycentricSubdivision_faces _).mpr ⟨b, hb, hbc, rfl⟩, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i.val, i.property, hbs i hi, rfl⟩
    have hbase : a.image d ∈ (K.barycentricDualBlock s).faces := by
      have hb := hfaces (a.image ins) (ha.image ins) (by
        intro i hi j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        exact (hchain u hu v hv).imp (hins u v) (hins v u)) (by
        intro i hi
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.subset_union_left)
      simpa only [Finset.image_image, Function.comp_def, ins, d] using hb
    have hjoin : insert (s.centroid ℝ id) (a.image d) ∈
        (K.barycentricDualBlock s).faces := by
      have hb := hfaces (insert ⟨s, hs⟩ (a.image ins)) (Finset.insert_nonempty _ _) (by
        intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl le_rfl
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
            exact Or.inl Finset.subset_union_left
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
            exact Or.inr Finset.subset_union_left
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
            exact (hchain u hu v hv).imp (hins u v) (hins v u)) (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Subset.rfl
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.subset_union_left)
      simpa only [Finset.image_insert, Finset.image_image, Function.comp_def, ins, d] using hb
    refine ⟨hbase, ?_, hjoin⟩
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have he' : ins i = ⟨s, hs⟩ := K.faceCentroid_injective hi
    have he : s ∪ i.val = s := congrArg Subtype.val he'
    obtain ⟨x, hx⟩ := (K.faceLink s).nonempty_of_mem_faces i.property
    exact Finset.disjoint_left.mp i.property.2.1
      (he ▸ Finset.mem_union_right s hx) hx

variable [FiniteDimensional ℝ E]

/-- The entire original face link is finite PL homeomorphic to the
literal link of the face centroid in its dual block. The map retains
every coface centroid, including all later gluing marks. See Hudson
pp.8--9, 58--63 and derivation351. -/
theorem exists_finitePL_barycentricDualLink {s : Finset E} (hs : s ∈ K.faces) :
    ∃ (f : E → E)
      (e : (K.faceLink s).space ≃ₜ
        ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space),
      e.IsFinitePL ∧
      (∀ t ∈ (K.faceLink s).faces,
        f (t.centroid ℝ id) = (s ∪ t).centroid ℝ id) ∧
      ∀ x, (e x : E) = f x := by
  classical
  let L := K.faceLink s
  let : Fintype L.faces := (finite_faceLink_faces (Set.toFinite K.faces) s).fintype
  let M := L.barycentricSubdivision
  let N := (K.barycentricDualBlock s).link (s.centroid ℝ id)
  let p : L.faces → E := fun u => u.val.centroid ℝ id
  let q : L.faces → E := fun u => (s ∪ u.val).centroid ℝ id
  have hp : Function.Injective p := L.faceCentroid_injective
  have hq : Function.Injective q := by
    intro i j hij
    have he' : (⟨s ∪ i.val, i.property.2.2⟩ : K.faces) =
        ⟨s ∪ j.val, j.property.2.2⟩ := K.faceCentroid_injective hij
    have he : s ∪ i.val = s ∪ j.val := congrArg Subtype.val he'
    apply Subtype.ext
    have hdiff := congrArg (fun t : Finset E => t \ s) he
    simpa only [Finset.union_sdiff_cancel_left i.property.2.1,
      Finset.union_sdiff_cancel_left j.property.2.1] using hdiff
  let v : E → E := Function.extend p q (fun _ => 0)
  let w : E → E := Function.extend q p (fun _ => 0)
  have hv (i : L.faces) : v (p i) = q i := hp.extend_apply q _ i
  have hw (i : L.faces) : w (q i) = p i := hq.extend_apply p _ i
  have hM (f : Finset E) : f ∈ M.faces ↔
      ∃ a : Finset L.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧ f = a.image p :=
    L.barycentricSubdivision_faces f
  have hN (f : Finset E) : f ∈ N.faces ↔
      ∃ a : Finset L.faces, a.Nonempty ∧
        (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧ f = a.image q :=
    K.barycentricDualBlock_link_faces hs f
  have hMv : M.vertices = range p := by
    ext x
    rw [L.mem_barycentricSubdivision_vertices_iff]
    exact ⟨fun ⟨t, ht, htx⟩ => ⟨⟨t, ht⟩, htx⟩,
      fun ⟨t, htx⟩ => ⟨t.val, t.property, htx⟩⟩
  have hNv : N.vertices = range q := by
    ext x
    change {x} ∈ N.faces ↔ _
    rw [hN]
    constructor
    · rintro ⟨a, ha, _, heq⟩
      obtain ⟨i, hi⟩ := ha
      exact ⟨i, Finset.mem_singleton.mp (heq.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    · rintro ⟨i, rfl⟩
      refine ⟨{i}, Finset.singleton_nonempty i, ?_, by simp⟩
      intro j hj k hk
      have hj' := Finset.mem_singleton.mp hj
      have hk' := Finset.mem_singleton.mp hk
      exact Or.inl (hj'.trans hk'.symm).le
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    M.exists_homeomorph_of_vertex_maps N L.barycentricSubdivision_finite v w (by
      intro t ht
      obtain ⟨a, ha, hchain, rfl⟩ := (hM t).mp ht
      refine ⟨a.image q, (hN _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, hi, (hv i).symm⟩) (by
      intro t ht
      obtain ⟨a, ha, hchain, rfl⟩ := (hN t).mp ht
      refine ⟨a.image p, (hM _).mpr ⟨a, ha, hchain, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, hi, (hw i).symm⟩) (by
      intro x hx
      obtain ⟨i, rfl⟩ := hMv.subset hx
      rw [hv, hw]) (by
      intro x hx
      obtain ⟨i, rfl⟩ := hNv.subset hx
      rw [hw, hv])
  have hspace : M.space = L.space := L.barycentricSubdivision_isSubdivision.space_eq
  let e := (Homeomorph.setCongr hspace.symm).trans H
  have heval (x : L.space) : (e x : E) = f x := hH ⟨x, hspace.symm ▸ x.property⟩
  refine ⟨f, e, ⟨f, ⟨M, L.barycentricSubdivision_finite, hspace, hf⟩, heval⟩, ?_, heval⟩
  intro t ht
  exact (hfv (hMv.symm.subset (mem_range_self (⟨t, ht⟩ : L.faces)))).trans (hv ⟨t, ht⟩)

end Geometry.SimplicialComplex
end
