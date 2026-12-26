-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL017

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.ComponentCycleLabels
section
/-!
# Cyclic labels for each component of a degree-two graph

Restriction to a connected component retains every neighbor.
Thus finite degree-two graphs decompose into cyclically labelled
components, including when the whole graph is empty. See
Alexander 1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V : Type*}

/-- Restricting a graph to one connected component preserves
the cardinality of every neighbor set. See Alexander p. 6 and
M76 derivation 93. -/
theorem ConnectedComponent.ncard_neighborSet (G : SimpleGraph V)
    (C : G.ConnectedComponent) (v : C) :
    (C.toSimpleGraph.neighborSet v).ncard = (G.neighborSet v.val).ncard := by
  have he : Subtype.val '' C.toSimpleGraph.neighborSet v = G.neighborSet v.val := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hw
      exact ⟨⟨w, C.mem_supp_of_adj_mem_supp v.property hw⟩, hw, rfl⟩
  rw [← he, ncard_image_of_injective _ Subtype.val_injective]

/-- Every component of a finite degree-two graph has an exact
cyclic labelling of its vertices and edges. No connectedness
of the whole graph is assumed. See Alexander p. 6 and M76
derivation 93. -/
theorem exists_cyclic_component_labels_of_two_neighbors [Finite V]
    (G : SimpleGraph V) (hdegree : ∀ v, (G.neighborSet v).ncard = 2)
    (C : G.ConnectedComponent) :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ C), ∀ x y : C,
      G.Adj x.val y.val ↔ ∃ i, (e i = x ∧ e (i + 1) = y) ∨
        (e i = y ∧ e (i + 1) = x) := by
  apply C.toSimpleGraph.exists_cyclic_labels_of_two_neighbors C.connected_toSimpleGraph
  intro v
  rw [C.ncard_neighborSet, hdegree]

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.GeometricGraphComponents
section
/-!
# Segment carriers of graph components

A straight-edge graph decomposes into the carriers of its connected
components. Injective vertex placements with the simplicial intersection
law give disjoint component carriers. Cyclic labels identify each
degree-two component with a Mathlib polygon boundary. See Alexander
1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The union of straight segments representing the edges of a graph.
Isolated vertices contribute no segments. See Alexander p. 6 and
M76 derivation 93. -/
def segmentCarrier (G : SimpleGraph V) (p : V → E) : Set E :=
  {x | ∃ v w, G.Adj v w ∧ x ∈ segment ℝ (p v) (p w)}

/-- The straight-edge carrier is the union of the induced component
carriers, also for empty graphs and isolated vertices. See Alexander
p. 6 and M76 derivation 93. -/
theorem segmentCarrier_eq_iUnion_components (G : SimpleGraph V) (p : V → E) :
    G.segmentCarrier p = ⋃ C : G.ConnectedComponent,
      C.toSimpleGraph.segmentCarrier (fun v => p v.val) := by
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    let C := G.connectedComponentMk v
    have hv : v ∈ C := rfl
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hv hvw
    exact mem_iUnion.mpr ⟨C, ⟨v, hv⟩, ⟨w, hw⟩, hvw, hx⟩
  · intro hx
    obtain ⟨C, v, w, hvw, hx⟩ := mem_iUnion.mp hx
    exact ⟨v.val, w.val, hvw, hx⟩

/-- Distinct graph components have disjoint geometric carriers when
vertices are distinct and segments meet only over common endpoints.
See Alexander p. 6 and M76 derivation 93. -/
theorem pairwise_disjoint_component_segmentCarrier (G : SimpleGraph V) (p : V → E)
    (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    Pairwise fun C D : G.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.segmentCarrier (fun v => p v.val))
        (D.toSimpleGraph.segmentCarrier (fun v => p v.val)) := by
  intro C D hCD
  apply Set.disjoint_left.mpr
  rintro x ⟨v, w, hvw, hx⟩ ⟨a, b, hab, hy⟩
  have hne (s : C) (t : D) : p s.val ≠ p t.val := by
    intro h
    exact hCD (SimpleGraph.ConnectedComponent.eq_of_common_vertex s.property
      (hinj h ▸ t.property))
  have hempty : ({p v.val, p w.val} : Set E) ∩ {p a.val, p b.val} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with ⟨h | h, k | k⟩ <;>
      exact hne _ _ (h.symm.trans k)
  have h : x ∈ convexHull ℝ (({p v.val, p w.val} : Set E) ∩ {p a.val, p b.val}) :=
    hinter hvw hab ⟨hx, hy⟩
  simp only [hempty, convexHull_empty, notMem_empty] at h

/-- Exact cyclic labels realize the graph's segment carrier as the
boundary of the corresponding polygon. See Alexander p. 6 and
M76 derivation 93. -/
theorem segmentCarrier_eq_polygonBoundary (G : SimpleGraph V) (p : V → E)
    {n : ℕ} (e : Fin (n + 3) ≃ V)
    (he : ∀ v w, G.Adj v w ↔ ∃ i, (e i = v ∧ e (i + 1) = w) ∨
      (e i = w ∧ e (i + 1) = v)) :
    G.segmentCarrier p = (Polygon.mk (fun i => p (e i))).boundary ℝ := by
  ext x
  simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
    finRotate_apply, mem_iUnion]
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (he v w).mp hvw
    · exact ⟨i, hx⟩
    · exact ⟨i, by simpa only [segment_symm] using hx⟩
  · rintro ⟨i, hx⟩
    exact ⟨e i, e (i + 1), (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hx⟩

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.GeometricCyclePolygons
section
/-!
# Polygonal components of finite degree-two geometric graphs

Cyclic labels turn each connected component into a polygon with distinct
vertices and compatible straight edges. Their boundaries are disjoint
and cover exactly the original segment carrier. See Alexander 1924,
p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V E : Type*} [Finite V] [AddCommGroup E] [Module ℝ E]

/-- A connected degree-two geometric graph is a polygon boundary with
distinct vertices and the same edge-intersection law. See Alexander
p. 6 and M76 derivation 93. -/
theorem exists_polygon_of_two_neighbors (G : SimpleGraph V) (p : V → E)
    (hconn : G.Connected) (hdegree : ∀ v, (G.neighborSet v).ncard = 2)
    (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = G.segmentCarrier p := by
  obtain ⟨n, e, he⟩ := G.exists_cyclic_labels_of_two_neighbors hconn hdegree
  let P : Polygon E (n + 3) := ⟨fun i => p (e i)⟩
  have hadj (i : Fin (n + 3)) : G.Adj (e i) (e (i + 1)) :=
    (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨n, P, hinj.comp e.injective, ?_, (G.segmentCarrier_eq_polygonBoundary p e he).symm⟩
  intro i j
  simpa only [Polygon.edgeSet, Polygon.edgeVertices, Finset.coe_pair,
    affineSegment_eq_segment, finRotate_apply] using
    (hinter (hadj i) (hadj j))

/-- A finite degree-two geometric graph decomposes into disjoint polygon
boundaries, one for each connected component. Empty graphs give an empty
family. See Alexander p. 6 and M76 derivation 93. -/
theorem exists_component_polygons_of_two_neighbors (G : SimpleGraph V) (p : V → E)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 2) (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (n : G.ConnectedComponent → ℕ) (P : ∀ C, Polygon E (n C + 3)),
      (∀ C, Function.Injective (P C) ∧ (P C).HasSimplicialEdges ∧
        (P C).boundary ℝ = C.toSimpleGraph.segmentCarrier (fun v => p v.val)) ∧
      G.segmentCarrier p = ⋃ C, (P C).boundary ℝ ∧
      Pairwise (fun C D => Disjoint ((P C).boundary ℝ) ((P D).boundary ℝ)) := by
  have hex (C : G.ConnectedComponent) :=
    C.toSimpleGraph.exists_polygon_of_two_neighbors (fun v => p v.val)
      C.connected_toSimpleGraph
      (fun v => (C.ncard_neighborSet G v).trans (hdegree v.val))
      (hinj.comp Subtype.val_injective) (fun {_ _ _ _} hvw hab => hinter hvw hab)
  choose n P hinjP hinterP hbound using hex
  refine ⟨n, P, fun C => ⟨hinjP C, hinterP C, hbound C⟩, ?_, ?_⟩
  · simp only [hbound, G.segmentCarrier_eq_iUnion_components p]
  · simpa only [hbound] using G.pairwise_disjoint_component_segmentCarrier p hinj hinter

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PureEdgeComplexPolygon
section
/-!
# The actual polygon of a connected pure edge complex

Finite connected degree-two incidence identifies the complete
geometric carrier with one simple simplicial polygon. Singleton
faces are covered by genuine edges. See Alexander 1924, pp. 6--8,
Cairns 1940, pp. 800--802 and M76 derivation 268.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A finite pure one-dimensional complex with connected
degree-two edge graph is literally a simple polygon boundary.
No height or radial genericity assumption is made. See
Alexander pp. 6--8 and M76 derivation 268. -/
theorem exists_polygon_of_pure_edges
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t)
    (hconn : K.vertexAbstractComplex.edgeGraph.Connected)
    (hdegree : ∀ v, (K.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = K.space := by
  classical
  let : Finite K.vertices := (K.finite_vertices_of_finite_faces hK).to_subtype
  let G := K.vertexAbstractComplex.edgeGraph
  have hedge {v w : K.vertices} (hvw : G.Adj v w) :
      ({(v : E), (w : E)} : Finset E) ∈ K.faces := by
    have h := hvw.2
    change ({v, w} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : K.vertices} (hvw : G.Adj v w) (hab : G.Adj a b) :
      segment ℝ (v : E) (w : E) ∩ segment ℝ (a : E) (b : E) ⊆
        convexHull ℝ (({(v : E), (w : E)} : Set E) ∩ {(a : E), (b : E)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (hedge hvw) (hedge hab)
  have hcarrier : G.segmentCarrier ((↑) : K.vertices → E) = K.space := by
    apply Subset.antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      apply K.convexHull_subset_space (hedge hvw)
      simpa only [Finset.coe_pair, convexHull_pair] using hx
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨t, ht, htc, hst⟩ := hpure s hs
      obtain ⟨v, w, hvw, htval⟩ := Finset.card_eq_two.mp htc
      subst t
      have hv : v ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
        (Finset.singleton_nonempty v)
      have hw : w ∈ K.vertices := K.down_closed ht
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (Finset.singleton_nonempty w)
      have hadj : G.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
        refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
        change ({(⟨v, hv⟩ : K.vertices), ⟨w, hw⟩} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
          using ht
      refine ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj, ?_⟩
      simpa only [Finset.coe_pair, convexHull_pair] using convexHull_mono hst hxs
  obtain ⟨n, P, hinj, hP, heq⟩ := G.exists_polygon_of_two_neighbors
    ((↑) : K.vertices → E) hconn hdegree Subtype.val_injective
    (fun {_ _ _ _} hvw hab => hinter hvw hab)
  exact ⟨n, P, hinj, hP, heq.trans hcarrier⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.InteriorEdgeLinkPolygon
section
/-!
# The actual polygon link of an interior edge

Local carrier geometry supplies the full cofaces, connectedness and
degree-two incidence. The complete face link is therefore a simple
polygon, with no combinatorial-manifold hypothesis added. See Cairns
1940, pp.800--802, Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- An edge meeting the interior of a finite three-dimensional
carrier has one actual simple polygon as its whole link. Purity,
connectedness and degree two are derived from the same carrier.
See Cairns pp.800--802 and derivation351. -/
theorem exists_polygon_faceLink_of_interior_edge
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (h3 : Module.finrank ℝ E = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = (K.faceLink s).space := by
  classical
  let L := K.faceLink s
  have hL : L.faces.Finite := finite_faceLink_faces hK s
  have hcoface_meet {t : Finset E} (hst : s ⊆ t) :
      (convexHull ℝ (t : Set E) ∩ interior K.space).Nonempty := by
    obtain ⟨x, hxs, hxint⟩ := hmeet
    exact ⟨x, convexHull_mono hst hxs, hxint⟩
  have hpure : ∀ t ∈ L.faces, ∃ u ∈ L.faces, u.card = 2 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := K.exists_full_coface_of_hull_meets_interior
      hK ht.2.2 (hcoface_meet Finset.subset_union_left)
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have hcard : (u \ s).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsu, hucard, h3, hscard]
    have hne : (u \ s).Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨u \ s, ⟨K.down_closed hu Finset.sdiff_subset hne, ?_, ?_⟩, hcard, ?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · simpa only [Finset.union_sdiff_of_subset hsu] using hu
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hstu (Finset.mem_union_right s hx),
        fun hxs => Finset.disjoint_left.mp ht.2.1 hxs hx⟩
  have hconn : IsConnected L.space := by
    apply K.isConnected_faceLink_of_hull_meets_interior hK hs _ hmeet
    rw [K.finrank_faceDirection_of_card hs (show s.card = 1 + 1 from hscard), h3]
    norm_num
  have hdegree (v : L.vertices) :
      (L.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 2 := by
    rw [K.ncard_faceLink_edgeGraph_neighborSet s v]
    apply K.faceLink_ncard_eq_two_of_hull_meets_interior hK v.property.2.2 _
      (hcoface_meet Finset.subset_union_left)
    have hv : v.val ∉ s := (K.faceLink_vertices_subset s v.property).2
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hv, hscard, h3]
  exact L.exists_polygon_of_pure_edges hL hpure
    (L.connected_edgeGraph_of_isConnected hL hconn) hdegree

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonFinitePLBoundary
section
/-!
# Polygon boundary correspondences retaining finite PL certificates

The simplicial cyclic correspondence is finite PL and preserves
each affine edge parameter exactly. See Erickson pp. 8--10,
Hudson 1969, pp. 15--19 and M76 derivation 121.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Cyclic edge correspondence gives a finite PL homeomorphism
with exact affine parameters on every original edge.
See Erickson pp. 8--10 and M76 derivation 121. -/
theorem exists_finitePL_boundary_edge_coordinates {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hinjQ : Function.Injective Q) :
    ∃ e : P.boundary ℝ ≃ₜ Q.boundary ℝ, e.IsFinitePL ∧
      ∀ (i : Fin (n + 3)) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ : F) =
          AffineMap.lineMap (Q i) (Q (finRotate (n + 3) i)) t := by
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    P.exists_simplicial_homeomorph Q hP hQ hinjP hinjQ
  let e := ((Homeomorph.setCongr (P.simplicialComplex_space hP).symm).trans H).trans
    (Homeomorph.setCongr (Q.simplicialComplex_space hQ))
  have he (x : P.boundary ℝ) : (e x : F) = f x := hH _
  refine ⟨e, ⟨f, ⟨P.simplicialComplex hP, P.finite_simplicialComplex_faces hP,
    P.simplicialComplex_space hP, hf⟩, he⟩, ?_⟩
  intro i t ht hx
  obtain ⟨a, ha⟩ := hf _ (P.edgeVertices_mem_faces hP i)
  have hp : a (P i) = Q i :=
    (ha (subset_convexHull ℝ _ (by simp [edgeVertices]))).symm.trans (hfv i)
  have hq : a (P (finRotate (n + 3) i)) = Q (finRotate (n + 3) i) :=
    (ha (subset_convexHull ℝ _ (by simp [edgeVertices]))).symm.trans (hfv _)
  rw [he, ha, a.apply_lineMap, hp, hq]
  rw [← P.edgeSet_eq_convexHull]
  exact ⟨t, ht, rfl⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitEdges
section
/-!
# Edges of the two polygons obtained by adding a diagonal

The two forward edge strings are the original edges, and each
new closing edge is the diagonal. These identities do not require
simplicity. See Erickson, Simple Polygons, pp. 8--9 and M76
derivation 104.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} {m n : ℕ}

/-- The first split cycle inherits the endpoints of each edge
in the first original string. See M76 derivation 104. -/
theorem edgeVertices_split_left (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    (mk (Fin.snoc u (v 0))).edgeVertices i.castSucc =
      (mk (Fin.append u v)).edgeVertices (i.castAdd (n + 1)) := by
  classical
  have hrot : finRotate ((m + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [edgeVertices, hrot, Fin.snoc_castSucc,
    Fin.append_left, Fin.append_finRotate_castAdd]

/-- The second split cycle inherits the endpoints of each edge
in the second original string. See M76 derivation 104. -/
theorem edgeVertices_split_right (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    (mk (Fin.snoc v (u 0))).edgeVertices i.castSucc =
      (mk (Fin.append u v)).edgeVertices (Fin.natAdd (m + 1) i) := by
  classical
  have hrot : finRotate ((n + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp only [edgeVertices, hrot, Fin.snoc_castSucc,
    Fin.append_right, Fin.append_finRotate_natAdd]

/-- Appending a vertex creates the closing edge from that vertex
to the first vertex of the string. See M76 derivation 104. -/
theorem edgeVertices_snoc_last (u : Fin (m + 1) → E) (z : E) :
    ((mk (Fin.snoc u z)).edgeVertices (Fin.last (m + 1)) : Set E) = {z, u 0} := by
  classical
  simp [edgeVertices]

variable [AddCommGroup E] [Module ℝ E]

/-- The first split cycle retains each original edge in its first
string as an actual geometric segment. See M76 derivation 104. -/
theorem edgeSet_split_left (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    (mk (Fin.snoc u (v 0))).edgeSet ℝ i.castSucc =
      (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1)) := by
  rw [edgeSet_eq_convexHull, edgeSet_eq_convexHull, edgeVertices_split_left]

/-- The second split cycle retains each original edge in its
second string. See M76 derivation 104. -/
theorem edgeSet_split_right (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    (mk (Fin.snoc v (u 0))).edgeSet ℝ i.castSucc =
      (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i) := by
  rw [edgeSet_eq_convexHull, edgeSet_eq_convexHull, edgeVertices_split_right]

/-- The new closing edge is precisely the segment between the
last and first vertices. See M76 derivation 104. -/
theorem edgeSet_snoc_last (u : Fin (m + 1) → E) (z : E) :
    (mk (Fin.snoc u z)).edgeSet ℝ (Fin.last (m + 1)) = segment ℝ z (u 0) := by
  rw [edgeSet_eq_convexHull, edgeVertices_snoc_last, convexHull_pair]

/-- The first split boundary consists of its original edge string
and the diagonal. See Erickson pp. 8--9 and M76 derivation 104. -/
theorem boundary_split_left (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc u (v 0))).boundary ℝ =
      (⋃ i : Fin (m + 1), (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1))) ∪
        segment ℝ (u 0) (v 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.lastCases with
    | last =>
      right
      rwa [edgeSet_snoc_last, segment_symm] at hi
    | cast i =>
      left
      exact mem_iUnion.mpr ⟨i, (edgeSet_split_left u v i) ▸ hi⟩
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castSucc, (edgeSet_split_left u v i).symm ▸ hi⟩
    · apply mem_iUnion.mpr
      refine ⟨Fin.last (m + 1), ?_⟩
      rwa [edgeSet_snoc_last, segment_symm]

/-- The second split boundary consists of its original edge string
and the same diagonal. See Erickson pp. 8--9 and M76 derivation 104. -/
theorem boundary_split_right (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc v (u 0))).boundary ℝ =
      (⋃ i : Fin (n + 1), (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i)) ∪
        segment ℝ (u 0) (v 0) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.lastCases with
    | last =>
      right
      rwa [edgeSet_snoc_last] at hi
    | cast i =>
      left
      exact mem_iUnion.mpr ⟨i, (edgeSet_split_right u v i) ▸ hi⟩
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castSucc, (edgeSet_split_right u v i).symm ▸ hi⟩
    · apply mem_iUnion.mpr
      refine ⟨Fin.last (n + 1), ?_⟩
      rwa [edgeSet_snoc_last]

/-- The split boundaries together cover exactly the original boundary
and the added diagonal. See Erickson pp. 8--9 and M76 derivation 104. -/
theorem boundary_split_union (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ =
      (mk (Fin.append u v)).boundary ℝ ∪ segment ℝ (u 0) (v 0) := by
  rw [boundary_split_left, boundary_split_right]
  have h :
      (⋃ i : Fin (m + 1), (mk (Fin.append u v)).edgeSet ℝ (i.castAdd (n + 1))) ∪
        (⋃ i : Fin (n + 1), (mk (Fin.append u v)).edgeSet ℝ (Fin.natAdd (m + 1) i)) =
      (mk (Fin.append u v)).boundary ℝ := by
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.castAdd (n + 1), hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      induction i using Fin.addCases with
      | left i => exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
      | right i => exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
  rw [union_union_union_comm, union_self, h]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.SubdividedTrianglePolygon
section
/-!
# A triangle polygon with one subdivided side

Integer-spaced vertices on the horizontal base, followed by the
unit vertical vertex, give simple polygons of every size at least
three. The closing vertical edge remains unsplit. This is the
reference boundary in Erickson's disk induction, pp. 8--10;
see M76 derivation 117.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The triangle with vertices `(0,0)`, `(n+1,0)`, `(0,1)`,
with every integer base point retained as a polygon vertex.
See M76 derivation 117. -/
def subdividedTriangle (n : ℕ) : Polygon (ℝ × ℝ) (n + 3) :=
  ⟨Fin.snoc (fun i : Fin (n + 2) => ((i : ℝ), 0)) (0, 1)⟩

/-- The base vertices of the reference polygon have their
integer horizontal coordinates. See M76 derivation 117. -/
theorem subdividedTriangle_castSucc (n : ℕ) (i : Fin (n + 2)) :
    subdividedTriangle n i.castSucc = ((i : ℝ), 0) := by
  simp [subdividedTriangle]

/-- The final reference vertex is the unit vertical vertex.
See M76 derivation 117. -/
theorem subdividedTriangle_last (n : ℕ) :
    subdividedTriangle n (Fin.last (n + 2)) = (0, 1) := by
  simp [subdividedTriangle]

/-- All vertices of the reference polygon are distinct,
including in the three-vertex case. See M76 derivation 117. -/
theorem injective_subdividedTriangle (n : ℕ) :
    Function.Injective (subdividedTriangle n) := by
  change Function.Injective (Fin.snoc (fun i : Fin (n + 2) => ((i : ℝ), (0 : ℝ))) (0, 1))
  apply Fin.snoc_injective_iff.mpr
  constructor
  · intro i j hij
    apply Fin.ext
    have h : (i.val : ℝ) = j.val := congrArg Prod.fst hij
    exact_mod_cast h
  · rintro ⟨i, hi⟩
    have := congrArg Prod.snd hi
    norm_num at this

/-- Each base edge joins consecutive integer base points.
See M76 derivation 117. -/
theorem subdividedTriangle_edge_base (n : ℕ) (i : Fin (n + 1)) :
    (subdividedTriangle n).edgeSet ℝ i.castSucc.castSucc =
      segment ℝ ((i : ℝ), 0) ((i : ℝ) + 1, 0) := by
  have hr : finRotate (n + 3) i.castSucc.castSucc = i.castSucc.succ :=
    finRotate_of_lt (by omega)
  have hi : i.castSucc.succ = i.succ.castSucc := rfl
  simp only [edgeSet, hr, hi, subdividedTriangle_castSucc,
    Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, affineSegment_eq_segment]

/-- The penultimate reference edge is the sloping triangle side.
See M76 derivation 117. -/
theorem subdividedTriangle_edge_slope (n : ℕ) :
    (subdividedTriangle n).edgeSet ℝ (Fin.last (n + 1)).castSucc =
      segment ℝ ((n : ℝ) + 1, 0) (0, 1) := by
  have hr : finRotate (n + 3) (Fin.last (n + 1)).castSucc = Fin.last (n + 2) := by simp
  simp only [edgeSet, hr, subdividedTriangle_castSucc, subdividedTriangle_last,
    Fin.val_last, Nat.cast_add, Nat.cast_one, affineSegment_eq_segment]

/-- The closing vertical edge of the reference polygon is
independent of its number of vertices. See M76 derivation 117. -/
theorem subdividedTriangle_edge_last (n : ℕ) :
    (subdividedTriangle n).edgeSet ℝ (Fin.last (n + 2)) =
      segment ℝ (0, 1) (0, 0) := by
  simpa [subdividedTriangle] using
    edgeSet_snoc_last (fun i : Fin (n + 2) => ((i : ℝ), 0)) ((0, 1) : ℝ × ℝ)

private theorem horizontal_coords {a b : ℝ} (hab : a ≤ b) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (a, 0) (b, 0)) : x.2 = 0 ∧ a ≤ x.1 ∧ x.1 ≤ b := by
  obtain ⟨hx1, hx2⟩ := Prod.segment_subset (𝕜 := ℝ) (a, 0) (b, 0) hx
  rw [segment_same] at hx2
  rw [segment_eq_Icc hab] at hx1
  exact ⟨hx2, hx1⟩

private theorem slope_coords {r : ℝ} (hr : 0 ≤ r) {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (r, 0) (0, 1)) :
    0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + r * x.2 = r := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  change 0 ≤ a * r + b * 0 ∧ 0 ≤ a * 0 + b * 1 ∧
    a * r + b * 0 + r * (a * 0 + b * 1) = r
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

private theorem vertical_coords {x : ℝ × ℝ}
    (hx : x ∈ segment ℝ (0, 1) (0, 0)) : x.1 = 0 := by
  have h := (Prod.segment_subset (𝕜 := ℝ) (0, 1) (0, 0) hx).1
  simpa only [segment_same, mem_singleton_iff] using h

private theorem base_base_inter (i j : ℕ) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩
        segment ℝ ((j : ℝ), 0) ((j : ℝ) + 1, 0) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩
        {((j : ℝ), 0), ((j : ℝ) + 1, 0)}) := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [inter_comm] using this j i (le_of_not_ge hij)
  by_cases heq : i = j
  · subst j
    simp only [inter_self, convexHull_pair]
    exact Subset.rfl
  intro x hx
  obtain ⟨hy, hi, hi'⟩ := horizontal_coords (le_add_of_nonneg_right zero_le_one) hx.1
  obtain ⟨_, hj, _⟩ := horizontal_coords (le_add_of_nonneg_right zero_le_one) hx.2
  have hn : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
  have hxi : x = ((i : ℝ) + 1, 0) := Prod.ext (by linarith) hy
  have hxj : x = ((j : ℝ), 0) := Prod.ext (by linarith) hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxj]⟩

private theorem base_slope_inter {n : ℕ} (i : Fin (n + 1)) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩
        segment ℝ ((n : ℝ) + 1, 0) (0, 1) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩
        {((n : ℝ) + 1, 0), (0, 1)}) := by
  intro x hx
  obtain ⟨hy, _, hi⟩ := horizontal_coords (le_add_of_nonneg_right zero_le_one) hx.1
  obtain ⟨_, _, he⟩ := slope_coords (r := (n : ℝ) + 1) (by positivity) hx.2
  have hn : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show i.val + 1 ≤ n + 1 by omega)
  have hxi : x = ((i : ℝ) + 1, 0) := Prod.ext (by rw [hy] at he; nlinarith) hy
  have hxn : x = ((n : ℝ) + 1, 0) := Prod.ext (by rw [hy] at he; nlinarith) hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxn]⟩

private theorem base_vertical_inter (i : ℕ) :
    segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0) ∩ segment ℝ (0, 1) (0, 0) ⊆
      convexHull ℝ (({((i : ℝ), 0), ((i : ℝ) + 1, 0)} : Set (ℝ × ℝ)) ∩ {(0, 1), (0, 0)}) := by
  intro x hx
  obtain ⟨hy, hi, _⟩ := horizontal_coords (le_add_of_nonneg_right zero_le_one) hx.1
  have hx0 := vertical_coords hx.2
  have hxi : x = ((i : ℝ), 0) := Prod.ext (by have := Nat.cast_nonneg (α := ℝ) i; linarith) hy
  have hxz : x = (0, 0) := Prod.ext hx0 hy
  exact subset_convexHull ℝ _ ⟨by simp [hxi], by simp [hxz]⟩

private theorem slope_vertical_inter {r : ℝ} (hr : 0 < r) :
    segment ℝ (r, (0 : ℝ)) (0, 1) ∩ segment ℝ (0, 1) (0, 0) ⊆
      convexHull ℝ (({(r, 0), (0, 1)} : Set (ℝ × ℝ)) ∩ {(0, 1), (0, 0)}) := by
  intro x hx
  obtain ⟨_, _, he⟩ := slope_coords hr.le hx.1
  have hx0 := vertical_coords hx.2
  have hxc : x = (0, 1) := Prod.ext hx0 (by rw [hx0] at he; nlinarith)
  exact subset_convexHull ℝ _ ⟨by simp [hxc], by simp [hxc]⟩

/-- The reference polygon satisfies the exact simplicial edge
intersection law, despite collinear base vertices.
See M76 derivation 117. -/
theorem hasSimplicialEdges_subdividedTriangle (n : ℕ) :
    (subdividedTriangle n).HasSimplicialEdges := by
  intro i j
  have hbase (i : Fin (n + 1)) :
      ((subdividedTriangle n).edgeVertices i.castSucc.castSucc : Set (ℝ × ℝ)) =
        {((i : ℝ), 0), ((i : ℝ) + 1, 0)} := by
    have hr : finRotate (n + 3) i.castSucc.castSucc = i.succ.castSucc :=
      finRotate_of_lt (by omega)
    simp only [edgeVertices, Finset.coe_pair, hr, subdividedTriangle_castSucc,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  have hslope :
      ((subdividedTriangle n).edgeVertices (Fin.last (n + 1)).castSucc : Set (ℝ × ℝ)) =
        {((n : ℝ) + 1, 0), (0, 1)} := by
    have hr : finRotate (n + 3) (Fin.last (n + 1)).castSucc = Fin.last (n + 2) := by simp
    simp [edgeVertices, hr, subdividedTriangle_castSucc, subdividedTriangle_last]
  have hlast :
      ((subdividedTriangle n).edgeVertices (Fin.last (n + 2)) : Set (ℝ × ℝ)) =
        {(0, 1), (0, 0)} := by
    simpa [subdividedTriangle] using
      edgeVertices_snoc_last (fun i : Fin (n + 2) => ((i : ℝ), 0)) ((0, 1) : ℝ × ℝ)
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp only [inter_self, edgeSet_eq_convexHull, subset_refl]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [subdividedTriangle_edge_last, subdividedTriangle_edge_slope,
          hlast, hslope, inter_comm] using slope_vertical_inter (show 0 < (n : ℝ) + 1 by positivity)
      | cast j =>
        simpa only [subdividedTriangle_edge_last, subdividedTriangle_edge_base,
          hlast, hbase, inter_comm] using base_vertical_inter j.val
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [subdividedTriangle_edge_last, subdividedTriangle_edge_slope,
          hlast, hslope] using slope_vertical_inter (show 0 < (n : ℝ) + 1 by positivity)
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp only [inter_self, edgeSet_eq_convexHull, subset_refl]
        | cast j =>
          simpa only [subdividedTriangle_edge_slope, subdividedTriangle_edge_base,
            hslope, hbase, inter_comm] using base_slope_inter j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simpa only [subdividedTriangle_edge_last, subdividedTriangle_edge_base,
          hlast, hbase] using base_vertical_inter i.val
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          simpa only [subdividedTriangle_edge_slope, subdividedTriangle_edge_base,
            hslope, hbase] using base_slope_inter i
        | cast j =>
          simpa only [subdividedTriangle_edge_base, hbase] using base_base_inter i.val j.val

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangleRegion
section
/-!
# A simple triangle bounds its convex hull

The simplex frontier formula identifies the three polygon edges,
and bounded-region recognition identifies the actual closed inside.
This is the triangle base of Erickson's triangulation theorem,
pp. 8--9. See M76 derivation 113.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A three-vertex polygon with distinct vertices and simplicial
edge intersections is affinely independent. See derivation 113. -/
theorem affineIndependent_triangle {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Polygon E 3) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    AffineIndependent ℝ P := by
  obtain ⟨_, i, _, _, hind⟩ := P.exists_nondegenerate_strict_max hP hinj
  have hfun : P.vertices = ![P 0, P 1, P 2] := List.ofFn_inj.mp rfl
  rw [hfun]
  fin_cases i
  · simpa [show (-1 : Fin 3) = 2 by decide] using hind.comm_left.comm_right
  · simpa using hind
  · simpa using hind.comm_right.comm_left

/-- The three edges of an independent planar triangle form
exactly the frontier of its convex hull. See derivation 113. -/
theorem frontier_convexHull_triangle (P : Polygon (ℝ × ℝ) 3)
    (hind : AffineIndependent ℝ P) : frontier (convexHull ℝ (range P)) = P.boundary ℝ := by
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  have hi : intrinsicInterior ℝ (convexHull ℝ (range P)) =
      interior (convexHull ℝ (range P)) :=
    Subset.antisymm (fun _ hx => b.mem_interior_convexHull_of_mem_intrinsicInterior hx)
      interior_subset_intrinsicInterior
  have hf : intrinsicFrontier ℝ (convexHull ℝ (range P)) =
      frontier (convexHull ℝ (range P)) := by
    rw [← closure_sdiff_intrinsicInterior, hi, frontier]
  rw [← hf, StdSimplexCore.intrinsicFrontier_convexHull_range P hind]
  have himage (i : Fin 3) : P '' {j | j ≠ i} = (P.edgeVertices (finRotate 3 i) : Set (ℝ × ℝ)) := by
    fin_cases i <;> ext x <;> simp [edgeVertices, Fin.exists_fin_succ, eq_comm]
    tauto
  simp only [himage, ← P.edgeSet_eq_convexHull]
  exact (finRotate 3).surjective.iUnion_comp _

/-- The canonical closed inside of a simple triangle is the
convex hull of its three vertices. See Erickson pp. 8--9 and
M76 derivation 113. -/
theorem closure_inside_triangle (P : Polygon (ℝ × ℝ) 3)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    closure P.inside = convexHull ℝ (range P) := by
  have hind := P.affineIndependent_triangle hP hinj
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hind,
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  apply P.closure_inside_eq_of_compact_convex hP hinj
    ((finite_range P).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  · exact ⟨_, b.centroid_mem_interior_convexHull⟩
  · exact P.frontier_convexHull_triangle hind

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.SubdividedTriangleBoundary
section
/-!
# The reference polygon has exactly the triangle boundary

The integer base segments cover the whole base. Together with
the two unsplit sides they are the triangle frontier, including
all subdivision vertices. See Erickson pp. 8--10 and M76
derivation 117.
-/

set_option autoImplicit false

open Set

private theorem iUnion_integer_intervals (n : ℕ) :
    (⋃ i : Fin (n + 1), Icc (i : ℝ) ((i : ℝ) + 1)) = Icc (0 : ℝ) ((n : ℝ) + 1) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    have hsplit :
        (⋃ i : Fin (n + 2), Icc (i : ℝ) ((i : ℝ) + 1)) =
          (⋃ i : Fin (n + 1), Icc (i : ℝ) ((i : ℝ) + 1)) ∪
            Icc ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) := by
      ext x
      simp only [mem_iUnion, Fin.exists_iff_castSucc, Fin.val_last,
        Fin.val_castSucc, Nat.cast_add, Nat.cast_one, mem_union, or_comm]
    rw [hsplit, ih, Icc_union_Icc_eq_Icc (by positivity) (by linarith)]
    simp only [Nat.cast_add, Nat.cast_one]

private theorem iUnion_horizontal_segments (n : ℕ) :
    (⋃ i : Fin (n + 1), segment ℝ ((i : ℝ), (0 : ℝ)) ((i : ℝ) + 1, 0)) =
      segment ℝ (0, 0) ((n : ℝ) + 1, 0) := by
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prod 0).toAffineMap
  have hi (a b : ℝ) (hab : a ≤ b) :
      f '' Icc a b = segment ℝ (a, 0) (b, 0) := by
    rw [← segment_eq_Icc hab, image_segment]
    rfl
  simp_rw [← hi _ _ (le_add_of_nonneg_right zero_le_one)]
  rw [← image_iUnion, iUnion_integer_intervals, hi _ _ (by positivity)]

namespace Polygon

/-- The underlying unsubdivided reference triangle.
See M76 derivation 117. -/
def referenceTriangle (n : ℕ) : Polygon (ℝ × ℝ) 3 :=
  ⟨![(0, 0), ((n : ℝ) + 1, 0), (0, 1)]⟩

/-- The three reference corner points are affinely independent.
See M76 derivation 117. -/
theorem affineIndependent_referenceTriangle (n : ℕ) :
    AffineIndependent ℝ (referenceTriangle n) := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have h : AffineIndependent ℝ
      ![((n : ℝ) + 1, (0 : ℝ)), (0, 1), (0, 0)] := by
    apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
    · have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
      simpa only [ne_eq, Prod.mk.injEq, and_true] using hn
    · simp [S]
    · simp [S]
    · simp [S]
  exact h.comm_right.comm_left

/-- Subdividing the reference base leaves the whole boundary
exactly equal to that of its three corner vertices.
See M76 derivation 117. -/
theorem boundary_subdividedTriangle (n : ℕ) :
    (subdividedTriangle n).boundary ℝ = (referenceTriangle n).boundary ℝ := by
  have hsplit : (subdividedTriangle n).boundary ℝ =
      (⋃ i : Fin (n + 1), segment ℝ ((i : ℝ), 0) ((i : ℝ) + 1, 0)) ∪
        segment ℝ ((n : ℝ) + 1, 0) (0, 1) ∪ segment ℝ (0, 1) (0, 0) := by
    ext x
    simp only [boundary, mem_iUnion, Fin.exists_iff_castSucc,
      subdividedTriangle_edge_last, subdividedTriangle_edge_slope,
      subdividedTriangle_edge_base, mem_union]
    tauto
  rw [hsplit, iUnion_horizontal_segments]
  ext x
  simp [boundary, referenceTriangle, edgeSet, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]

/-- The reference polygon boundary is the exact frontier of
the convex hull of its three corners. See M76 derivation 117. -/
theorem boundary_subdividedTriangle_eq_frontier (n : ℕ) :
    (subdividedTriangle n).boundary ℝ =
      frontier (convexHull ℝ (range (referenceTriangle n))) := by
  rw [boundary_subdividedTriangle,
    (referenceTriangle n).frontier_convexHull_triangle (affineIndependent_referenceTriangle n)]

/-- The reference polygon bounds the same closed convex triangle
as its three corner points. See M76 derivation 117. -/
theorem closure_inside_subdividedTriangle (n : ℕ) :
    closure (subdividedTriangle n).inside = convexHull ℝ (range (referenceTriangle n)) := by
  have h := affineIndependent_referenceTriangle n
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨referenceTriangle n, h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  exact (subdividedTriangle n).closure_inside_eq_of_compact_convex
    (hasSimplicialEdges_subdividedTriangle n) (injective_subdividedTriangle n)
    ((finite_range _).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    ⟨_, b.centroid_mem_interior_convexHull⟩ (boundary_subdividedTriangle_eq_frontier n).symm

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonBoundaryCoordinates
section
/-!
# Exact edge coordinates for polygon boundary homeomorphisms

The simplicial boundary correspondence preserves each affine
edge parameter, and identifies the whole edge in both directions.
This is the diagonal matching needed for polygon disk gluing in
Erickson pp. 8--10. See M76 derivation 117.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}

/-- A cyclic boundary homeomorphism can preserve the affine
parameter on every edge exactly. See M76 derivation 117. -/
theorem exists_boundary_homeomorph_edge_coordinates
    (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hinjQ : Function.Injective Q) :
    ∃ e : P.boundary ℝ ≃ₜ Q.boundary ℝ,
      (∀ (i : Fin (n + 3)) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ : F) =
          AffineMap.lineMap (Q i) (Q (finRotate (n + 3) i)) t) ∧
      (∀ (i : Fin (n + 3)) (x : P.boundary ℝ),
        (x : E) ∈ P.edgeSet ℝ i ↔ (e x : F) ∈ Q.edgeSet ℝ i) := by
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    P.exists_simplicial_homeomorph Q hP hQ hinjP hinjQ
  let e := ((Homeomorph.setCongr (P.simplicialComplex_space hP).symm).trans H).trans
    (Homeomorph.setCongr (Q.simplicialComplex_space hQ))
  have he (x : P.boundary ℝ) : (e x : F) = f x := hH _
  have hparam (i : Fin (n + 3)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ) :
      (e ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ : F) =
        AffineMap.lineMap (Q i) (Q (finRotate (n + 3) i)) t := by
    obtain ⟨a, ha⟩ := hf _ (P.edgeVertices_mem_faces hP i)
    have hp : a (P i) = Q i :=
      (ha (subset_convexHull ℝ _ (by simp [edgeVertices]))).symm.trans (hfv i)
    have hq : a (P (finRotate (n + 3) i)) = Q (finRotate (n + 3) i) :=
      (ha (subset_convexHull ℝ _ (by simp [edgeVertices]))).symm.trans (hfv _)
    rw [he, ha, a.apply_lineMap, hp, hq]
    rw [← P.edgeSet_eq_convexHull]
    exact ⟨t, ht, rfl⟩
  refine ⟨e, hparam, ?_⟩
  intro i x
  constructor
  · rintro ⟨t, ht, heq⟩
    have hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ :=
      heq.symm ▸ x.property
    have hsub : x = ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ :=
      Subtype.ext heq.symm
    rw [hsub, hparam i t ht hx]
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, heq⟩
    have hx : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t ∈ P.boundary ℝ :=
      mem_iUnion.mpr ⟨i, t, ht, rfl⟩
    have hsub : e ⟨AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) t, hx⟩ = e x :=
      Subtype.ext ((hparam i t ht hx).trans heq)
    have hv := congrArg (fun z : P.boundary ℝ => (z : E)) (e.injective hsub)
    exact ⟨t, ht, hv⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangleBoundaryModel
section
/-!
# Triangle boundary models with a controlled closing edge

An affine change of reference triangle, followed by the cyclic
boundary correspondence, maps a polygon's closing edge onto
one prescribed triangle edge with its exact affine parameter.
See Erickson pp. 8--10 and M76 derivation 117.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A simple polygon boundary can be identified with the
frontier of any independent planar triangle, preserving the
affine parameter on the closing edge and its exact membership.
See M76 derivation 117. -/
theorem exists_triangle_boundary_model {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (T : Polygon (ℝ × ℝ) 3) (hT : AffineIndependent ℝ T) :
    ∃ e : P.boundary ℝ ≃ₜ frontier (convexHull ℝ (range T)),
      (∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t, hx⟩ : ℝ × ℝ) =
          AffineMap.lineMap (T 2) (T 0) t) ∧
      (∀ x : P.boundary ℝ, (x : E) ∈ P.edgeSet ℝ (Fin.last (n + 2)) ↔
        (e x : ℝ × ℝ) ∈ segment ℝ (T 2) (T 0)) := by
  have hR := affineIndependent_referenceTriangle n
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨referenceTriangle n, hR,
    hR.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let c : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  obtain ⟨A, hA⟩ := b.exists_affineEquiv_map c 0
  let a := A.toContinuousAffineEquiv
  let Q := (subdividedTriangle n).affineImage A.toAffineMap
  have hQ : Q.HasSimplicialEdges := hasSimplicialEdges_affineImage _
    (hasSimplicialEdges_subdividedTriangle n) A.toAffineMap A.injective
  have hiQ : Function.Injective Q := A.injective.comp (injective_subdividedTriangle n)
  have hfirst : Q 0 = T 0 := by
    change A (subdividedTriangle n 0) = T 0
    rw [show subdividedTriangle n 0 = (0, 0) by simp [subdividedTriangle]]
    exact hA 0
  have hlast : Q (Fin.last (n + 2)) = T 2 := by
    change A (subdividedTriangle n (Fin.last (n + 2))) = T 2
    rw [subdividedTriangle_last]
    exact hA 2
  have hhull : a '' convexHull ℝ (range (referenceTriangle n)) = convexHull ℝ (range T) := by
    change A.toAffineMap '' convexHull ℝ (range (referenceTriangle n)) = _
    rw [A.toAffineMap.image_convexHull, ← range_comp]
    have hfun : A.toAffineMap ∘ referenceTriangle n = T := by
      funext i
      exact hA i
    rw [hfun]
  have hfront : Q.boundary ℝ = frontier (convexHull ℝ (range T)) := by
    rw [affineImage_boundary, boundary_subdividedTriangle_eq_frontier]
    change a.toHomeomorph '' frontier (convexHull ℝ (range (referenceTriangle n))) = _
    rw [a.toHomeomorph.image_frontier]
    exact congrArg frontier hhull
  obtain ⟨e, hp, he⟩ := P.exists_boundary_homeomorph_edge_coordinates Q hP hQ hinj hiQ
  let H := e.trans (Homeomorph.setCongr hfront)
  have hval (x : P.boundary ℝ) : (H x : ℝ × ℝ) = (e x : ℝ × ℝ) := rfl
  refine ⟨H, ?_, ?_⟩
  · intro t ht hx
    rw [hval]
    simpa only [finRotate_last, hlast, hfirst] using
      hp (Fin.last (n + 2)) t ht (by simpa only [finRotate_last] using hx)
  · intro x
    rw [hval, he]
    simp only [edgeSet, finRotate_last, hlast, hfirst, affineSegment_eq_segment]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonFinitePLTriangleBoundary
section
/-!
# Controlled finite PL triangle boundary models

The subdivided reference triangle retains the original cyclic
labels and the exact closing-edge parameter. The entire boundary
map has a finite PL certificate. See Erickson pp. 8--10,
Hudson 1969, pp. 15--19 and M76 derivation 121.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A polygon boundary has a finite PL triangle-frontier model
which preserves the affine parameter of its closing edge.
See M76 derivation 121. -/
theorem exists_finitePL_triangle_boundary_model {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (T : Polygon (ℝ × ℝ) 3) (hT : AffineIndependent ℝ T) :
    ∃ e : P.boundary ℝ ≃ₜ frontier (convexHull ℝ (range T)), e.IsFinitePL ∧
      ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t, hx⟩ : ℝ × ℝ) =
          AffineMap.lineMap (T 2) (T 0) t := by
  have hR := affineIndependent_referenceTriangle n
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨referenceTriangle n, hR,
    hR.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let c : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  obtain ⟨A, hA⟩ := b.exists_affineEquiv_map c 0
  let a := A.toContinuousAffineEquiv
  let Q := (subdividedTriangle n).affineImage A.toAffineMap
  have hQ : Q.HasSimplicialEdges := hasSimplicialEdges_affineImage _
    (hasSimplicialEdges_subdividedTriangle n) A.toAffineMap A.injective
  have hiQ : Function.Injective Q := A.injective.comp (injective_subdividedTriangle n)
  have hfirst : Q 0 = T 0 := by
    change A (subdividedTriangle n 0) = T 0
    rw [show subdividedTriangle n 0 = (0, 0) by simp [subdividedTriangle]]
    exact hA 0
  have hlast : Q (Fin.last (n + 2)) = T 2 := by
    change A (subdividedTriangle n (Fin.last (n + 2))) = T 2
    rw [subdividedTriangle_last]
    exact hA 2
  have hhull : a '' convexHull ℝ (range (referenceTriangle n)) = convexHull ℝ (range T) := by
    change A.toAffineMap '' convexHull ℝ (range (referenceTriangle n)) = _
    rw [A.toAffineMap.image_convexHull, ← range_comp]
    have hfun : A.toAffineMap ∘ referenceTriangle n = T := by
      funext i
      exact hA i
    rw [hfun]
  have hfront : Q.boundary ℝ = frontier (convexHull ℝ (range T)) := by
    rw [affineImage_boundary, boundary_subdividedTriangle_eq_frontier]
    change a.toHomeomorph '' frontier (convexHull ℝ (range (referenceTriangle n))) = _
    rw [a.toHomeomorph.image_frontier]
    exact congrArg frontier hhull
  obtain ⟨e, he, hp⟩ := P.exists_finitePL_boundary_edge_coordinates Q hP hQ hinj hiQ
  let H := (Homeomorph.setCongr (rfl : P.boundary ℝ = P.boundary ℝ)).trans
    (e.trans (Homeomorph.setCongr hfront))
  refine ⟨H, he.setCongr rfl hfront, ?_⟩
  intro t ht hx
  change (e ⟨_, hx⟩ : ℝ × ℝ) = _
  simpa only [finRotate_last, hlast, hfirst] using
    hp (Fin.last (n + 2)) t ht (by simpa only [finRotate_last] using hx)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSliceCoordinates
section
/-!
# Polygon coordinates on an affine slice

An affine projection that is injective on the polygon boundary
preserves its simplicial edge law. An affine inverse on that
boundary recovers the entire original polygon. See Alexander 1924,
pp. 6--7 and M76 derivation 123.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {n : ℕ}

/-- A polygon vertex belongs to the polygon boundary, including
degenerate polygons. See Alexander p. 6 and derivation 123. -/
theorem vertex_mem_boundary (P : Polygon E n) (i : Fin n) : P i ∈ P.boundary ℝ := by
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [edgeSet, affineSegment_eq_segment]
  exact left_mem_segment ℝ _ _

/-- Injectivity only on the original polygon boundary suffices
for an affine image to retain its edge-intersection law.
See Alexander pp. 6--7 and M76 derivation 123. -/
theorem hasSimplicialEdges_affineImage_of_injOn (P : Polygon E n)
    (hP : P.HasSimplicialEdges) (f : E →ᵃ[ℝ] F) (hf : InjOn f (P.boundary ℝ)) :
    (P.affineImage f).HasSimplicialEdges := by
  intro i j
  rw [P.affineImage_edgeSet, P.affineImage_edgeSet,
    P.affineImage_edgeVertices, P.affineImage_edgeVertices]
  rintro y ⟨⟨x, hxi, rfl⟩, z, hzj, hzx⟩
  have hzx' : z = x := hf (mem_iUnion.mpr ⟨j, hzj⟩) (mem_iUnion.mpr ⟨i, hxi⟩) hzx
  subst z
  apply convexHull_mono (image_inter_subset f _ _)
  rw [← f.image_convexHull]
  exact ⟨x, hP i j ⟨hxi, hzj⟩, rfl⟩

/-- A polygon projection with an inverse on the entire boundary
retains distinct vertices and simplicial edges, and inclusion
recovers its exact boundary. See Alexander pp. 6--7 and derivation 123. -/
theorem affineImage_of_leftInvOn (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (r : E →ᵃ[ℝ] F) (a : F →ᵃ[ℝ] E)
    (hleft : LeftInvOn a r (P.boundary ℝ)) :
    Function.Injective (P.affineImage r) ∧ (P.affineImage r).HasSimplicialEdges ∧
      a '' (P.affineImage r).boundary ℝ = P.boundary ℝ := by
  refine ⟨?_, P.hasSimplicialEdges_affineImage_of_injOn hP r hleft.injOn, ?_⟩
  · intro i j hij
    exact hinj (hleft.injOn (P.vertex_mem_boundary i) (P.vertex_mem_boundary j) hij)
  · rw [P.affineImage_boundary, image_image]
    exact image_congr hleft |>.trans (image_id _)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolygonClosedStarDisk
section
/-!
# An actual polygon-link star is a disk

Translate the same geometric complex and model triangle to their
chosen centers, extend the entire link map, and translate back. The
original link is the exact specified rim. See Cairns 1940, p.802,
Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A finite geometric vertex star with one actual simple polygon
as its complete link is a finite PL disk with precisely that link
as rim. The center and the original complex may be arbitrary.
See Cairns p.802 and derivation351. -/
theorem isFinitePLBallPair_closedStar_of_polygon_link
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPlink : P.boundary ℝ = (K.link p).space) :
    IsFinitePLBallPair (ℝ × ℝ) (K.closedStar p).space (K.link p).space := by
  classical
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hap : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let hf := K.affineOnFaces_affine a.toContinuousAffineMap
  let J := hf.embeddedImage a.injective.injOn
  have hJ : J.faces.Finite := hf.embeddedImage_finite a.injective.injOn hK
  have hJstar : (J.closedStar 0).space = a '' (K.closedStar p).space := by
    have h := hf.embeddedImage_closedStar_space a.injective.injOn hp
    change (J.closedStar (a p)).space = a '' (K.closedStar p).space at h
    simpa only [hap] using h
  have hJlink : (J.link 0).space = a '' (K.link p).space := by
    have h := hf.embeddedImage_link_space a.injective.injOn hp
    change (J.link (a p)).space = a '' (K.link p).space at h
    simpa only [hap] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices a.injective.injOn]
    exact ⟨p, hp, hap⟩
  have hne : (K.link p).space.Nonempty :=
    ⟨P 0, hPlink ▸ P.vertex_mem_boundary 0⟩
  have hneJ : (J.link 0).space.Nonempty := hJlink.symm ▸ hne.image a
  let T := Polygon.referenceTriangle 0
  have hT : AffineIndependent ℝ T := Polygon.affineIndependent_referenceTriangle 0
  let basis : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C := convexHull ℝ (range T)
  have hC : IsCompact C := (finite_range T).isCompact_convexHull ℝ
  have hcv : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨q, hq⟩ : (interior C).Nonempty := ⟨_, basis.centroid_mem_interior_convexHull⟩
  let b : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) := ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-q)
  have hbq : b q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hbC : IsCompact (b '' C) := hC.image b.continuous
  have hbcv : Convex ℝ (b '' C) := hcv.affine_image b.toAffineEquiv.toAffineMap
  have hb0 : (0 : ℝ × ℝ) ∈ interior (b '' C) := by
    change (0 : ℝ × ℝ) ∈ interior (b.toHomeomorph '' C)
    rw [← b.toHomeomorph.image_interior]
    exact ⟨q, hq, hbq⟩
  have hfront : b '' frontier C = frontier (b '' C) := b.toHomeomorph.image_frontier C
  obtain ⟨e, he, _⟩ := P.exists_finitePL_triangle_boundary_model hP hinj T hT
  let e' := (Homeomorph.setCongr hPlink.symm).trans
    (e.trans (Homeomorph.setCongr (rfl : frontier C = frontier C)))
  have he' : e'.IsFinitePL := he.setCongr hPlink rfl
  let d := (a.toHomeomorph.image (K.link p).space).symm.trans
    (e'.trans (b.toHomeomorph.image (frontier C)))
  let d' := (Homeomorph.setCongr hJlink).trans (d.trans (Homeomorph.setCongr hfront))
  have hd' : d'.IsFinitePL := (he'.affine_conjugate a b).setCongr hJlink.symm hfront
  have hball := hd'.isFinitePLBallPair_closedStar J hJ hzJ hneJ hbC hbcv hb0
  have hback (S : Set E) : a.symm '' (a '' S) = S := by simp
  have himage := hball.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change IsFinitePLBallPair (ℝ × ℝ)
    (a.symm '' (J.closedStar 0).space) (a.symm '' (J.link 0).space) at himage
  simpa only [hJstar, hJlink, hback] using himage

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualEdgeDisk
section
/-!
# The actual dual disk over an interior edge

The centroid is the apex of its whole geometric dual block. Its
actual link is the finite PL image of the original edge link, hence
one polygon. Coning that whole polygon gives the dual disk with its
literal centroid link as rim. See Hudson 1969, pp.58--63 and
M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [DecidableEq E] in
/-- The centroid of an actual face is a vertex of its own geometric
dual block. See Hudson pp.8--9 and derivation351. -/
theorem faceCentroid_mem_barycentricDualBlock_vertices
    {s : Finset E} (hs : s ∈ K.faces) :
    s.centroid ℝ id ∈ (K.barycentricDualBlock s).vertices := by
  refine ⟨(K.mem_barycentricSubdivision_vertices_iff _).mpr ⟨s, hs, rfl⟩, ?_⟩
  intro x hx
  have hx' := Finset.mem_singleton.mp hx
  exact ⟨s, hs, Subset.rfl, hx'.symm⟩

/-- Every simplex of the dual block joins to the original face
centroid inside that same block. Thus the entire dual block is its
actual closed star at the centroid. See derivation351. -/
theorem barycentricDualBlock_closedStar_faceCentroid
    {s : Finset E} (hs : s ∈ K.faces) :
    (K.barycentricDualBlock s).closedStar (s.centroid ℝ id) =
      K.barycentricDualBlock s := by
  classical
  ext f
  constructor
  · exact fun hf => hf.1
  · intro hf
    obtain ⟨a, ha, hchain, hfa⟩ := (K.barycentricSubdivision_faces f).mp hf.1
    have hcoface (i : K.faces) (hi : i ∈ a) : s ⊆ i.val := by
      obtain ⟨t, ht, hst, hti⟩ := hf.2 _
        (hfa.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      have he' : (⟨t, ht⟩ : K.faces) = i := K.faceCentroid_injective hti
      exact congrArg Subtype.val he' ▸ hst
    refine ⟨hf, ⟨?_, ?_⟩⟩
    · apply (K.barycentricSubdivision_faces _).mpr
      refine ⟨insert ⟨s, hs⟩ a, Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro i hi j hj
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl le_rfl
          · exact Or.inl (hcoface j hj)
        · rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inr (hcoface i hi)
          · exact hchain i hi j hj
      · rw [Finset.image_insert, ← hfa]
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact hf.2 x hx

variable [FiniteDimensional ℝ E]

/-- The whole geometric dual block of an ambient interior edge is
a finite PL disk, whose exact rim is the link of that edge centroid
inside the same block. Only the original finite carrier and interior
incidence are assumed. See Hudson pp.58--63 and derivation351. -/
theorem isFinitePLBallPair_barycentricDualBlock_of_interior_edge
    (h3 : Module.finrank ℝ E = 3) {s : Finset E}
    (hs : s ∈ K.faces) (hscard : s.card = 2)
    (hmeet : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock s).space
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
  obtain ⟨n, P, hPi, hP, hPs⟩ := K.exists_polygon_faceLink_of_interior_edge
    (Set.toFinite K.faces) h3 hs hscard hmeet
  obtain ⟨_, e, ⟨g, hg, heg⟩, _, _⟩ := K.exists_finitePL_barycentricDualLink hs
  have hginj : InjOn g (K.faceLink s).space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [heg] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hgs : g '' (K.faceLink s).space =
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← heg ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← heg, e.apply_symm_apply]
  obtain ⟨m, Q, hQi, hQ, hQb⟩ := P.exists_polygon_finitePL_image hP hPi hg
    hPs.subset (hginj.mono hPs.subset)
  have hQs : Q.boundary ℝ =
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
    rw [hQb, hPs, hgs]
  have hball := (K.barycentricDualBlock s).isFinitePLBallPair_closedStar_of_polygon_link
    (K.barycentricDualBlock_finite s) (K.faceCentroid_mem_barycentricDualBlock_vertices hs)
    Q hQ hQi hQs
  simpa only [K.barycentricDualBlock_closedStar_faceCentroid hs] using hball

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.FinePolygonSubdivision
section
/-!
# Polygon subdivisions subordinate to an ambient chart cover

One uniform subdivision makes every consecutive pair of edges
lie in a member of a prescribed open cover. The complete original
boundary and its cyclic incidence are retained. See Alexander
1924, pp. 6--8, Hudson 1969, pp. 12--19 and M76 derivation 285.
-/

set_option autoImplicit false

open Set Metric AffineMap

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A simple polygon has a common-parameter subdivision with
arbitrarily short edges, the exact same boundary and distinct
cyclic vertices. See Hudson pp. 12--19 and derivation 285. -/
theorem exists_subdivision_short_edges (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      ∀ i, dist (Q i) (Q (finRotate (N + 3) i)) < δ := by
  let D : ℝ := ∑ i : Fin (n + 3), dist (P i) (P (finRotate (n + 3) i))
  obtain ⟨m, hm⟩ := exists_nat_gt (D / δ)
  have hden : 0 < (m + 1 : ℝ) := by positivity
  have hsmall : D / (m + 1 : ℝ) < δ := by
    apply (div_lt_iff₀ hden).mpr
    have h := (div_lt_iff₀ hδ).mp hm
    nlinarith
  let t : Fin (m + 2) → ℝ := fun i => (i.val : ℝ) / (m + 1 : ℝ)
  have ht : StrictMono t := by
    intro i j hij
    exact (div_lt_div_iff_of_pos_right hden).mpr (by exact_mod_cast hij)
  have ht0 : t 0 = 0 := by simp [t]
  have ht1 : t (Fin.last (m + 1)) = 1 := by
    simp [t, Nat.cast_add, Nat.cast_one, hden.ne']
  have hstep (j : Fin (m + 1)) : dist (t j.castSucc) (t j.succ) = 1 / (m + 1 : ℝ) := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ht Fin.castSucc_lt_succ).le)]
    dsimp [t]
    push_cast
    ring
  let R := P.subdivide t
  have hRi := P.injective_subdivide hP hinj t ht ht0 ht1
  have hRs := P.hasSimplicialEdges_subdivide hP hinj t ht ht0 ht1
  have hRb := P.subdivide_boundary t ht ht0 ht1
  have hRd (k : Fin ((n + 3) * (m + 1))) :
      dist (R k) (R (finRotate ((n + 3) * (m + 1)) k)) < δ := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    change dist (P.subdivide t (finProdFinEquiv (i, j)))
      (P.subdivide t (finRotate ((n + 3) * (m + 1)) (finProdFinEquiv (i, j)))) < δ
    rw [P.subdivide_apply, P.subdivide_rotate_apply t ht0 ht1,
      dist_lineMap_lineMap, hstep]
    have hbound : dist (P i) (P (finRotate (n + 3) i)) ≤ D := by
      exact Finset.single_le_sum
        (f := fun j => dist (P j) (P (finRotate (n + 3) j)))
        (fun j _ => dist_nonneg) (Finset.mem_univ i)
    calc
      1 / (m + 1 : ℝ) * dist (P i) (P (finRotate (n + 3) i)) ≤
          1 / (m + 1 : ℝ) * D :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = D / (m + 1 : ℝ) := by ring
      _ < δ := hsmall
  have hex : ∃ Q : Polygon E ((n + 3) * (m + 1)), Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      ∀ i, dist (Q i) (Q (finRotate ((n + 3) * (m + 1)) i)) < δ :=
    ⟨R, hRs, hRi, hRb, hRd⟩
  refine ⟨(n + 3) * m + n, ?_⟩
  have hN : (n + 3) * (m + 1) = ((n + 3) * m + n) + 3 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact hN ▸ hex

/-- Every consecutive pair of edges in a sufficiently fine
subdivision lies in one original ambient cover member. This
retains whole arcs across old corners. See Alexander pp. 6--8
and M76 derivation 285. -/
theorem exists_subdivision_subordinate_adjacent_edges
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {ι : Type*} (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : P.boundary ℝ ⊆ ⋃ i, U i) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Q.HasSimplicialEdges ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      ∀ i, ∃ j, Q.edgeSet ℝ i ∪ Q.edgeSet ℝ (finRotate (N + 3) i) ⊆ U j := by
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric P.isCompact_boundary hU hcover
  obtain ⟨N, Q, hQ, hQi, hQP, hshort⟩ := P.exists_subdivision_short_edges hP hinj hδ
  refine ⟨N, Q, hQ, hQi, hQP, fun i => ?_⟩
  let j := finRotate (N + 3) i
  have hj : Q j ∈ P.boundary ℝ := by
    rw [← hQP]
    exact mem_iUnion.mpr ⟨j, 0, ⟨le_rfl, zero_le_one⟩, lineMap_apply_zero _ _⟩
  obtain ⟨k, hk⟩ := hLeb (Q j) hj
  refine ⟨k, (union_subset ?_ ?_).trans hk⟩
  · change affineSegment ℝ (Q i) (Q j) ⊆ ball (Q j) δ
    rw [affineSegment_eq_segment]
    exact (convex_ball (Q j) δ).segment_subset
      (show Q i ∈ ball (Q j) δ from hshort i) (mem_ball_self hδ)
  · change affineSegment ℝ (Q j) (Q (finRotate (N + 3) j)) ⊆ ball (Q j) δ
    rw [affineSegment_eq_segment]
    exact (convex_ball (Q j) δ).segment_subset (mem_ball_self hδ)
      (show Q (finRotate (N + 3) j) ∈ ball (Q j) δ by
        rw [mem_ball, dist_comm]
        exact hshort j)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonInteriorCutArcs
section
/-!
# Actual polygon arcs with interior cut points

Cut each edge at a point outside a prescribed finite set.
The two adjacent subsegments retain the intervening original
vertex and cover the original polygon exactly. See Alexander
1924, pp. 6--8, Hudson 1969, pp. 12--19 and M76 derivation 285.
-/

set_option autoImplicit false

open Set AffineMap

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The marked point on an original edge, with its actual
affine parameter. See M76 derivation 285. -/
def edgeCut (P : Polygon E n) (t : Fin n → ℝ) (i : Fin n) : E :=
  lineMap (P i) (P (finRotate n i)) (t i)

/-- The whole polygon arc from one edge-interior mark to
the next, retaining their common vertex. The two parameter
intervals may contain an original corner. See derivation 285. -/
def cutArc (P : Polygon E n) (t : Fin n → ℝ) (i : Fin n) : Set E :=
  (lineMap (P i) (P (finRotate n i)) '' Icc (t i) 1) ∪
    (lineMap (P (finRotate n i)) (P (finRotate n (finRotate n i))) ''
      Icc 0 (t (finRotate n i)))

/-- Every edge of a simple polygon admits an interior mark
outside an arbitrary finite ambient set. The choices retain
the original edge parameters. See M76 derivation 285. -/
theorem exists_edge_cuts_avoiding (P : Polygon E (n + 3))
    (hinj : Function.Injective P) {F : Set E} (hF : F.Finite) :
    ∃ t : Fin (n + 3) → ℝ, ∀ i, t i ∈ Ioo (0 : ℝ) 1 ∧ P.edgeCut t i ∉ F := by
  classical
  have h (i : Fin (n + 3)) : ∃ r ∈ Ioo (0 : ℝ) 1,
      lineMap (P i) (P (finRotate (n + 3) i)) r ∉ F := by
    have hfinite : ((lineMap (P i) (P (finRotate (n + 3) i))) ⁻¹' F).Finite :=
      Set.Finite.preimage
        (lineMap_injective ℝ (P.edge_endpoints_ne_of_injective hinj i)).injOn hF
    exact (Ioo_infinite zero_lt_one).exists_notMem_finite hfinite
  choose t ht havoid using h
  exact ⟨t, fun i => ⟨ht i, havoid i⟩⟩

/-- The chosen edge mark lies on its literal original edge.
See M76 derivation 285. -/
theorem edgeCut_mem_edgeSet (P : Polygon E n) (t : Fin n → ℝ)
    {i : Fin n} (ht : t i ∈ Icc (0 : ℝ) 1) : P.edgeCut t i ∈ P.edgeSet ℝ i :=
  ⟨t i, ht, rfl⟩

/-- Interior cut points on distinct edges of a simple polygon
are distinct, including the cyclic closing edge.
See Hudson pp. 12--19 and M76 derivation 285. -/
theorem edgeCut_injective (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (P.edgeCut t) := by
  intro i j hij
  exact (P.eq_of_halfOpen_edge_parameters hP hinj
    ⟨(ht i).1.le, (ht i).2⟩ ⟨(ht j).1.le, (ht j).2⟩ hij).1

/-- An interior edge cut is not an original polygon vertex.
See the exact edge-incidence check in M76 derivation 285. -/
theorem edgeCut_notMem_range (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) {i : Fin (n + 3)} (ht : t i ∈ Ioo (0 : ℝ) 1) :
    P.edgeCut t i ∉ range P := by
  rintro ⟨j, hj⟩
  have heq : lineMap (P i) (P (finRotate (n + 3) i)) (t i) =
      lineMap (P j) (P (finRotate (n + 3) j)) (0 : ℝ) := by
    rw [lineMap_apply_zero]
    exact hj.symm
  have h := P.eq_of_halfOpen_edge_parameters hP hinj
    ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ heq
  exact ht.1.ne' h.2

/-- A cut arc lies in its two complete adjacent original
edges; no new chord is introduced. See M76 derivation 285. -/
theorem cutArc_subset_adjacent_edges (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    P.cutArc t i ⊆ P.edgeSet ℝ i ∪ P.edgeSet ℝ (finRotate n i) := by
  rintro x (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
  · exact Or.inl ⟨r, ⟨(ht i).1.trans hr.1, hr.2⟩, rfl⟩
  · exact Or.inr ⟨r, ⟨hr.1, hr.2.trans (ht _).2⟩, rfl⟩

/-- The complete cyclic family of cut arcs covers precisely
the original boundary, including all original vertices and
all chosen marks. See Alexander pp. 6--8 and derivation 285. -/
theorem iUnion_cutArc (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
    (⋃ i, P.cutArc t i) = P.boundary ℝ := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases P.cutArc_subset_adjacent_edges t ht i hi with hx | hx
    · exact mem_iUnion.mpr ⟨i, hx⟩
    · exact mem_iUnion.mpr ⟨finRotate n i, hx⟩
  · intro x hx
    obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.mp hx
    by_cases hrt : t i ≤ r
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨r, ⟨hrt, hr.2⟩, rfl⟩⟩
    · apply mem_iUnion.mpr
      refine ⟨(finRotate n).symm i, Or.inr ?_⟩
      simpa only [Equiv.apply_symm_apply] using
        (show lineMap (P i) (P (finRotate n i)) r ∈
          lineMap (P i) (P (finRotate n i)) '' Icc 0 (t i) from
          ⟨r, ⟨hr.1, (lt_of_not_ge hrt).le⟩, rfl⟩)

/-- Actual cyclic arcs subordinate to an ambient cover can
have all endpoints avoid a finite forbidden set. The exact
original boundary, its corners and the cyclic mark labels
are retained. See Alexander pp. 6--8 and derivation 285. -/
theorem exists_subordinate_cut_arcs (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {ι : Type*} (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcover : P.boundary ℝ ⊆ ⋃ i, U i) {F : Set E} (hF : F.Finite) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)) (t : Fin (N + 3) → ℝ),
      Q.HasSimplicialEdges ∧ Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      (∀ i, t i ∈ Ioo (0 : ℝ) 1 ∧ Q.edgeCut t i ∉ F) ∧
      Function.Injective (Q.edgeCut t) ∧
      (⋃ i, Q.cutArc t i) = P.boundary ℝ ∧
      ∀ i, ∃ j, Q.cutArc t i ⊆ U j := by
  obtain ⟨N, Q, hQ, hQi, hQP, hQU⟩ :=
    P.exists_subdivision_subordinate_adjacent_edges hP hinj U hU hcover
  obtain ⟨t, ht⟩ := Q.exists_edge_cuts_avoiding hQi hF
  have htt (i) := (ht i).1
  have htc (i) : t i ∈ Icc (0 : ℝ) 1 := ⟨(htt i).1.le, (htt i).2.le⟩
  refine ⟨N, Q, t, hQ, hQi, hQP, ht, Q.edgeCut_injective hQ hQi t htt,
    (Q.iUnion_cutArc t htc).trans hQP, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hQU i
  exact ⟨j, (Q.cutArc_subset_adjacent_edges t htc i).trans hj⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FiniteSegmentCorrespondence
section
/-!
# Finite PL correspondences between labeled segment families

The simplicial intersection law constructs the actual finite
complexes. Matching vertex labels give a finite PL homeomorphism
with every vertex value retained. See Hudson 1969, pp. 12--19,
Alexander 1924, p. 8 and M76 derivation 219.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F ι V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]
  [DecidableEq E] [DecidableEq F]

/-- Compatible nondegenerate segments generate a finite
complex with precisely their nonempty endpoint subfaces and
their exact union as carrier. See Hudson pp. 12--19 and
M76 derivation 219. -/
theorem exists_finite_segment_complex (a b : ι → E) (hne : ∀ i, a i ≠ b i)
    (hinter : ∀ i j, segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j) ⊆
      convexHull ℝ (({a i, b i} : Set E) ∩ {a j, b j})) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      (∀ s : Finset E, s ∈ K.faces ↔ s.Nonempty ∧ ∃ i, s ⊆ {a i, b i}) ∧
      K.space = ⋃ i, segment ℝ (a i) (b i) := by
  classical
  let e : ι → Finset E := fun i => {a i, b i}
  have hind : ∀ s ∈ range e, AffineIndependent ℝ ((↑) : s → E) := by
    rintro _ ⟨i, rfl⟩
    change AffineIndependent ℝ ((↑) : ↥(e i : Set E) → E)
    rw [show (e i : Set E) = {a i, b i} by simp only [e, Finset.coe_pair]]
    have h := (affineIndependent_of_ne ℝ (hne i)).range
    rw [Matrix.range_cons_cons_empty] at h
    exact h
  have hgeom : ∀ s ∈ range e, ∀ t ∈ range e,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ t) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa only [e, Finset.coe_pair, convexHull_pair] using hinter i j
  refine ⟨ofGenerators (range e) hind hgeom,
    finite_ofGenerators_faces (finite_range e) hind hgeom, ?_, ?_⟩
  · intro s
    change (s.Nonempty ∧ ∃ t ∈ range e, s ⊆ t) ↔ _
    constructor
    · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
      exact ⟨hs, i, hsi⟩
    · rintro ⟨hs, i, hsi⟩
      exact ⟨hs, e i, mem_range_self i, hsi⟩
  · rw [space_ofGenerators, biUnion_range]
    simp only [e, Finset.coe_pair, convexHull_pair]

omit [Finite ι] in
private theorem vertices_eq_range_of_edge_labels (K : SimplicialComplex ℝ E)
    (a b : ι → V) (p : V → E)
    (hcover : ∀ v, ∃ i, v = a i ∨ v = b i)
    (hfaces : ∀ s : Finset E, s ∈ K.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {p (a i), p (b i)}) : K.vertices = range p := by
  classical
  ext x
  change ({x} : Finset E) ∈ K.faces ↔ _
  rw [hfaces]
  simp only [Finset.singleton_nonempty, true_and, Finset.singleton_subset_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl⟩ <;> exact mem_range_self _
  · rintro ⟨v, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := hcover v
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩

omit [Finite ι] in
private theorem preserves_edge_label_faces (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (a b : ι → V) (p : V → E) (q : V → F)
    (hK : ∀ s : Finset E, s ∈ K.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {p (a i), p (b i)})
    (hL : ∀ s : Finset F, s ∈ L.faces ↔
      s.Nonempty ∧ ∃ i, s ⊆ {q (a i), q (b i)})
    (v : E → F) (hv : ∀ x, v (p x) = q x) :
    ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F) := by
  classical
  intro s hs
  obtain ⟨_, i, hsi⟩ := (hK s).mp hs
  refine ⟨{q (a i), q (b i)}, (hL _).mpr
    ⟨Finset.insert_nonempty _ _, i, Finset.Subset.refl _⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases Finset.mem_insert.mp (hsi hx) with rfl | hx
  · rw [hv]
    exact Finset.mem_insert_self _ _
  · rw [Finset.mem_singleton.mp hx, hv]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty V]

omit [DecidableEq E] [DecidableEq F] in
/-- Two faithful realizations of the same finite edge labels
have a finite PL carrier homeomorphism retaining every vertex
value. Every label is required to occur in an edge. See Hudson
pp. 15--19 and M76 derivation 219. -/
theorem exists_finitePL_segment_correspondence (a b : ι → V)
    (hne : ∀ i, a i ≠ b i) (hcover : ∀ v, ∃ i, v = a i ∨ v = b i)
    (p : V → E) (q : V → F) (hp : Function.Injective p) (hq : Function.Injective q)
    (hpinter : ∀ i j, segment ℝ (p (a i)) (p (b i)) ∩
      segment ℝ (p (a j)) (p (b j)) ⊆
        convexHull ℝ (({p (a i), p (b i)} : Set E) ∩ {p (a j), p (b j)}))
    (hqinter : ∀ i j, segment ℝ (q (a i)) (q (b i)) ∩
      segment ℝ (q (a j)) (q (b j)) ⊆
        convexHull ℝ (({q (a i), q (b i)} : Set F) ∩ {q (a j), q (b j)})) :
    ∃ (f : E → F)
      (e : (⋃ i, segment ℝ (p (a i)) (p (b i))) ≃ₜ
        (⋃ i, segment ℝ (q (a i)) (q (b i)))),
      e.IsFinitePL ∧ (∀ v, f (p v) = q v) ∧
        ∀ x, (e x : F) = f x := by
  classical
  obtain ⟨K, hK, hKface, hKs⟩ := exists_finite_segment_complex
    (p ∘ a) (p ∘ b) (fun i => hp.ne (hne i)) hpinter
  obtain ⟨L, _, hLface, hLs⟩ := exists_finite_segment_complex
    (q ∘ a) (q ∘ b) (fun i => hq.ne (hne i)) hqinter
  have hKv := vertices_eq_range_of_edge_labels K a b p hcover hKface
  have hLv := vertices_eq_range_of_edge_labels L a b q hcover hLface
  let v : E → F := fun x => q (Function.invFun p x)
  let w : F → E := fun y => p (Function.invFun q y)
  have hv (x : V) : v (p x) = q x := congrArg q (Function.leftInverse_invFun hp x)
  have hw (x : V) : w (q x) = p x := congrArg p (Function.leftInverse_invFun hq x)
  obtain ⟨f, _, H, hf, _, hfv, _, hH, _⟩ :=
    K.exists_homeomorph_of_vertex_maps L hK v w
      (preserves_edge_label_faces K L a b p q hKface hLface v hv)
      (preserves_edge_label_faces L K a b q p hLface hKface w hw)
      (by
        intro x hx
        obtain ⟨u, rfl⟩ := hKv.subset hx
        rw [hv, hw])
      (by
        intro y hy
        obtain ⟨u, rfl⟩ := hLv.subset hy
        rw [hw, hv])
  let e := (Homeomorph.setCongr hKs.symm).trans
    (H.trans (Homeomorph.setCongr hLs))
  have heval (x) : (e x : F) = f x := hH ⟨x, hKs.symm ▸ x.property⟩
  refine ⟨f, e, ⟨f, ⟨K, hK, hKs, hf⟩, heval⟩, ?_, heval⟩
  intro u
  exact (hfv (hKv.symm.subset (mem_range_self u))).trans (hv u)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FinitePLLinearChain
section
/-!
# Finite PL interval models of embedded linear chains

Consecutive real unit intervals give the reference complex.
A faithful segment correspondence transports its exact endpoint
pair. See Hudson 1969, pp. 12--19, Alexander 1924, p. 8 and
M76 derivation 219.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- Consecutive real unit segments satisfy the simplicial
intersection law, including equal and adjacent segments.
See M76 derivation 219. -/
theorem nat_unit_segments_inter (i j : ℕ) :
    segment ℝ (i : ℝ) (i + 1) ∩ segment ℝ (j : ℝ) (j + 1) ⊆
      convexHull ℝ (({(i : ℝ), (i : ℝ) + 1} : Set ℝ) ∩ {(j : ℝ), (j : ℝ) + 1}) := by
  intro x hx
  have hi : x ∈ Icc (i : ℝ) (i + 1) :=
    (segment_eq_Icc (by linarith : (i : ℝ) ≤ i + 1)) ▸ hx.1
  have hj : x ∈ Icc (j : ℝ) (j + 1) :=
    (segment_eq_Icc (by linarith : (j : ℝ) ≤ j + 1)) ▸ hx.2
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
    apply subset_convexHull ℝ _
    exact ⟨Or.inr (by change x = (i : ℝ) + 1; linarith [hi.2, hj.1]),
      Or.inl (by linarith [hi.2, hj.1])⟩
  · simpa only [inter_self, convexHull_pair] using hx.1
  · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast (Nat.succ_le_of_lt hji)
    apply subset_convexHull ℝ _
    exact ⟨Or.inl (by linarith [hj.2, hi.1]),
      Or.inr (by change x = (j : ℝ) + 1; linarith [hj.2, hi.1])⟩

/-- The first n+1 consecutive real unit segments cover their
entire closed interval, including both outer endpoints.
See M76 derivation 219. -/
theorem iUnion_nat_unit_segments (n : ℕ) :
    (⋃ i : Fin (n + 1), segment ℝ (i.val : ℝ) (i.val + 1)) = Icc 0 (n + 1 : ℝ) := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rw [segment_eq_Icc (by linarith : (i.val : ℝ) ≤ i.val + 1)] at hi
    have hin : (i.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    exact ⟨(Nat.cast_nonneg i.val).trans hi.1, by linarith [hi.2]⟩
  · intro hx
    by_cases htop : x = (n : ℝ) + 1
    · refine ⟨Fin.last n, ?_⟩
      rw [segment_eq_Icc (by simp : ((Fin.last n).val : ℝ) ≤ (Fin.last n).val + 1)]
      simp [htop]
    · have hxn : x < (n + 1 : ℕ) := by push_cast; exact lt_of_le_of_ne hx.2 htop
      let i : Fin (n + 1) := ⟨Nat.floor x, (Nat.floor_lt hx.1).mpr hxn⟩
      refine ⟨i, ?_⟩
      rw [segment_eq_Icc (by linarith : (i.val : ℝ) ≤ i.val + 1)]
      exact ⟨Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- An injectively labeled chain whose segments satisfy the
simplicial intersection law is a finite PL interval with its
first and last vertices as the exact boundary. Consecutive
collinear edges are permitted. See Alexander p. 8, Hudson
pp. 15--19 and M76 derivation 219. -/
theorem isFinitePLBallPair_linear_chain (p : Fin (n + 2) → E)
    (hp : Function.Injective p)
    (hinter : ∀ i j : Fin (n + 1),
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) :
    IsFinitePLBallPair ℝ (⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
      {p 0, p (Fin.last (n + 1))} := by
  have hne (i : Fin (n + 1)) : i.castSucc ≠ i.succ := by
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at this
    omega
  have hcover (v : Fin (n + 2)) :
      ∃ i : Fin (n + 1), v = i.castSucc ∨ v = i.succ := by
    by_cases hv : v.val = 0
    · exact ⟨0, Or.inl (Fin.ext hv)⟩
    · exact ⟨⟨v.val - 1, by omega⟩, Or.inr (Fin.ext (by simp; omega))⟩
  have hrealinj : Function.Injective (fun i : Fin (n + 2) => (i.val : ℝ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  have hrealinter (i j : Fin (n + 1)) :
      segment ℝ (i.castSucc.val : ℝ) i.succ.val ∩
        segment ℝ (j.castSucc.val : ℝ) j.succ.val ⊆
          convexHull ℝ (({(i.castSucc.val : ℝ), (i.succ.val : ℝ)} : Set ℝ) ∩
            {(j.castSucc.val : ℝ), (j.succ.val : ℝ)}) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      nat_unit_segments_inter i.val j.val
  have hsource : (⋃ i : Fin (n + 1), segment ℝ (i.castSucc.val : ℝ) (i.succ.val : ℝ)) =
      Icc 0 (n + 1 : ℝ) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      iUnion_nat_unit_segments n
  have hex := SimplicialComplex.exists_finitePL_segment_correspondence
    (fun i : Fin (n + 1) => i.castSucc) (fun i => i.succ) hne hcover
    (fun i : Fin (n + 2) => (i.val : ℝ)) p hrealinj hp hrealinter hinter
  rw [hsource] at hex
  obtain ⟨f, e, he, hfv, hef⟩ := hex
  obtain ⟨g, hg, heg⟩ := he
  have hf : FinitePiecewiseAffineOn f (Icc 0 (n + 1 : ℝ)) :=
    hg.congr (fun x hx => (heg ⟨x, hx⟩).symm.trans (hef ⟨x, hx⟩))
  have hfi : InjOn f (Icc 0 (n + 1 : ℝ)) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  have himage : f '' Icc 0 (n + 1 : ℝ) =
      ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property,
        (hef _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  have hf0 : f 0 = p 0 := by simpa using hfv 0
  have hflast : f (n + 1 : ℝ) = p (Fin.last (n + 1)) := by
    simpa only [Fin.val_last, Nat.cast_add, Nat.cast_one] using hfv (Fin.last (n + 1))
  have hn : (0 : ℝ) < n + 1 := by positivity
  simpa only [himage, image_pair, hf0, hflast] using
    (isFinitePLBallPair_Icc hn).image hf hfi

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCutArcIntervals
section
/-!
# Finite PL interval models of the actual cut arcs

Each cut arc has two nondegenerate segments meeting exactly
at its retained original vertex. The finite linear-chain model
gives its entire carrier and both actual endpoints. See Hudson
1969, pp. 12--19, Alexander 1924, pp. 6--8 and M76 derivation 285.
-/

set_option autoImplicit false

open Set Geometry AffineMap

namespace Set

/-- Two nondegenerate segments meeting only at their shared
endpoint form an actual finite PL interval. Collinear consecutive
segments are allowed. See Hudson pp. 12--19 and derivation 285. -/
theorem isFinitePLBallPair_two_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b c : E} (hab : a ≠ b) (hbc : b ≠ c)
    (hinter : segment ℝ a b ∩ segment ℝ b c = {b}) :
    IsFinitePLBallPair ℝ (segment ℝ a b ∪ segment ℝ b c) {a, c} := by
  have hac : a ≠ c := by
    intro hac
    have h : a ∈ segment ℝ a b ∩ segment ℝ b c :=
      ⟨left_mem_segment ℝ a b, hac.symm ▸ right_mem_segment ℝ b c⟩
    exact hab (hinter.subset h)
  let p : Fin 3 → E := ![a, b, c]
  have hp : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hchain (i j : Fin 2) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}) := by
    fin_cases i <;> fin_cases j
    · change segment ℝ a b ∩ segment ℝ a b ⊆
        convexHull ℝ (({a, b} : Set E) ∩ {a, b})
      simp only [inter_self, convexHull_pair, subset_refl]
    · intro x hx
      have hxb : x = b := hinter.subset hx
      apply subset_convexHull ℝ _
      simp [p, hxb]
    · intro x hx
      have hxb : x = b := hinter.subset ⟨hx.2, hx.1⟩
      apply subset_convexHull ℝ _
      simp [p, hxb]
    · change segment ℝ b c ∩ segment ℝ b c ⊆
        convexHull ℝ (({b, c} : Set E) ∩ {b, c})
      simp only [inter_self, convexHull_pair, subset_refl]
  have h := isFinitePLBallPair_linear_chain p hp hchain
  have hcarrier : (⋃ i : Fin 2, segment ℝ (p i.castSucc) (p i.succ)) =
      segment ℝ a b ∪ segment ℝ b c := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (hx | hx)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · exact mem_iUnion.mpr ⟨1, hx⟩
  rw [hcarrier] at h
  exact h

end Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The two parameter intervals defining a cut arc are exactly
its two consecutive straight subsegments. The intervening vertex
is retained literally. See M76 derivation 285. -/
theorem cutArc_eq_segments (P : Polygon E n) (t : Fin n → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin n) :
    P.cutArc t i = segment ℝ (P.edgeCut t i) (P (finRotate n i)) ∪
      segment ℝ (P (finRotate n i)) (P.edgeCut t (finRotate n i)) := by
  have htail : lineMap (P i) (P (finRotate n i)) '' Icc (t i) 1 =
      segment ℝ (P.edgeCut t i) (P (finRotate n i)) := by
    rw [← segment_eq_Icc (ht i).2, ← affineSegment_eq_segment, affineSegment_image,
      lineMap_apply_one, affineSegment_eq_segment]
    rfl
  have hhead : lineMap (P (finRotate n i)) (P (finRotate n (finRotate n i))) ''
      Icc 0 (t (finRotate n i)) =
        segment ℝ (P (finRotate n i)) (P.edgeCut t (finRotate n i)) := by
    rw [← segment_eq_Icc (ht _).1, ← affineSegment_eq_segment, affineSegment_image,
      lineMap_apply_zero, affineSegment_eq_segment]
    rfl
  exact congrArg₂ (· ∪ ·) htail hhead

/-- Every actual cut arc of a simple polygon is a finite PL
interval with exactly its two consecutive cut marks as boundary.
No chord or replacement carrier is used. See Alexander pp. 6--8,
Hudson pp. 12--19 and M76 derivation 285. -/
theorem cutArc_ballPair [FiniteDimensional ℝ E]
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (t : Fin (n + 3) → ℝ) (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3)) :
    IsFinitePLBallPair ℝ (P.cutArc t i)
      {P.edgeCut t i, P.edgeCut t (finRotate (n + 3) i)} := by
  let j := finRotate (n + 3) i
  have htc (k) : t k ∈ Icc (0 : ℝ) 1 := ⟨(ht k).1.le, (ht k).2.le⟩
  have hleft : segment ℝ (P.edgeCut t i) (P j) ⊆ P.edgeSet ℝ i := by
    change segment ℝ (P.edgeCut t i) (P j) ⊆ affineSegment ℝ (P i) (P j)
    rw [affineSegment_eq_segment]
    exact (convex_segment (𝕜 := ℝ) (P i) (P j)).segment_subset
      (lineMap_mem_segment ℝ (P i) (P j) (htc i)) (right_mem_segment ℝ (P i) (P j))
  have hright : segment ℝ (P j) (P.edgeCut t j) ⊆ P.edgeSet ℝ j := by
    change segment ℝ (P j) (P.edgeCut t j) ⊆
      affineSegment ℝ (P j) (P (finRotate (n + 3) j))
    rw [affineSegment_eq_segment]
    exact (convex_segment (𝕜 := ℝ) (P j) (P (finRotate (n + 3) j))).segment_subset
      (left_mem_segment ℝ (P j) (P (finRotate (n + 3) j)))
      (lineMap_mem_segment ℝ (P j) (P (finRotate (n + 3) j)) (htc j))
  have hinter : segment ℝ (P.edgeCut t i) (P j) ∩
      segment ℝ (P j) (P.edgeCut t j) = {P j} := by
    apply Subset.antisymm
    · exact (inter_subset_inter hleft hright).trans
        (P.adjacent_edgeSet_inter hP hinj i).subset
    · rintro x rfl
      exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have hleftne : P.edgeCut t i ≠ P j := fun h =>
    P.edgeCut_notMem_range hP hinj t (ht i) ⟨j, h.symm⟩
  have hrightne : P j ≠ P.edgeCut t j := fun h =>
    P.edgeCut_notMem_range hP hinj t (ht j) ⟨j, h⟩
  rw [P.cutArc_eq_segments t htc i]
  exact isFinitePLBallPair_two_segments hleftne hrightne hinter

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualFacetInterval
section
/-!
# The actual normal interval over a paired facet

Only a facet and one of its two full cofaces can occur in a coface
chain. Its geometric dual block is therefore the two centroid segments,
meeting exactly at the facet centroid. See Hudson 1969, pp.8--9 and
M76 derivation351, the first descending normal-product step.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [FiniteDimensional ℝ E] in
/-- Two comparable original faces give the corresponding centroid
edge in the same barycentric subdivision. See derivation351. -/
private theorem centroid_pair_face [DecidableEq E]
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t) :
    {s.centroid ℝ id, t.centroid ℝ id} ∈ K.barycentricSubdivision.faces := by
  apply (K.barycentricSubdivision_faces_of_face_chains _).mpr
  refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hs
    · exact Finset.mem_singleton.mp hu ▸ ht
  · intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact Or.inl Subset.rfl
    · exact Or.inl hst
    · exact Or.inr hst
    · exact Or.inl Subset.rfl
  · simp only [Finset.image_insert, Finset.image_singleton]

/-- The whole dual block of a paired facet is one finite PL interval
with its two actual coface centroids as boundary. The original facet
centroid lies off that boundary. No normal-neighborhood premise occurs.
See Hudson pp.8--9 and derivation351. -/
theorem isFinitePLBallPair_barycentricDualBlock_of_paired_facet
    {n : ℕ} (hcard : ∀ t ∈ K.faces, t.card ≤ n + 1)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hucard : u.card = n + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (hcofaces : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t ∨ v = u) :
    IsFinitePLBallPair ℝ (K.barycentricDualBlock s).space
      {t.centroid ℝ id, u.centroid ℝ id} ∧
      s.centroid ℝ id ∈ (K.barycentricDualBlock s).space \
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let c : Finset E → E := fun v => v.centroid ℝ id
  have hstne : s ≠ t := by intro h; rw [h] at hscard; omega
  have hsune : s ≠ u := by intro h; rw [h] at hscard; omega
  have hcinj {a b : Finset E} (ha : a ∈ K.faces) (hb : b ∈ K.faces)
      (hab : c a = c b) : a = b := by
    have h : (⟨a, ha⟩ : K.faces) = ⟨b, hb⟩ := K.faceCentroid_injective hab
    exact congrArg Subtype.val h
  have hcst : c s ≠ c t := fun h => hstne (hcinj hs ht h)
  have hcsu : c s ≠ c u := fun h => hsune (hcinj hs hu h)
  have hctu : c t ≠ c u := fun h => htu (hcinj ht hu h)
  have hedge (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v) :
      ({c s, c v} : Finset E) ∈ (K.barycentricDualBlock s).faces := by
    refine ⟨K.centroid_pair_face hs hv hsv, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨s, hs, Subset.rfl, rfl⟩
    · exact ⟨v, hv, hsv, Finset.mem_singleton.mp hz |>.symm⟩
  have hcarrier : (K.barycentricDualBlock s).space =
      segment ℝ (c t) (c s) ∪ segment ℝ (c s) (c u) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      obtain ⟨b, hb, hfaces, hchain, heq⟩ :=
        (K.barycentricSubdivision_faces_of_face_chains a).mp ha.1
      have hsface (v : Finset E) (hv : v ∈ b) : s ⊆ v := by
        have hcv : c v ∈ a := heq.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
        obtain ⟨w, hw, hsw, hwv⟩ := ha.2 _ hcv
        exact hcinj hw (hfaces v hv) hwv ▸ hsw
      obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hb
      have hvm (v : Finset E) (hv : v ∈ b) : v ⊆ m := by
        rcases hchain v hv m hm with h | h
        · exact h
        · exact hmax hv h
      have hclass (v : Finset E) (hv : v ∈ b) : v = s ∨ v = t ∨ v = u := by
        by_cases hvs : v = s
        · exact Or.inl hvs
        · have hlt := Finset.card_lt_card
            ((hsface v hv).ssubset_of_ne (fun h => hvs h.symm))
          have hle := hcard v (hfaces v hv)
          exact Or.inr (hcofaces v (hfaces v hv) (hsface v hv) (by omega))
      have hsub (v : Finset E) (hv : v ∈ b) : v = s ∨ v = m := by
        rcases hclass v hv with hvs | hvt | hvu
        · exact Or.inl hvs
        · exact Or.inr (Finset.eq_of_subset_of_card_le (hvm v hv)
            (by have h := hcard m (hfaces m hm); rw [hvt, htcard]; exact h))
        · exact Or.inr (Finset.eq_of_subset_of_card_le (hvm v hv)
            (by have h := hcard m (hfaces m hm); rw [hvu, hucard]; exact h))
      have hxseg : x ∈ segment ℝ (c s) (c m) := by
        rw [← convexHull_pair]
        apply convexHull_mono (s := (a : Set E)) ?_ hxa
        intro z hz
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (heq ▸ hz)
        rcases hsub v hv with h | h
        · exact Or.inl (congrArg c h)
        · exact Or.inr (congrArg c h)
      rcases hclass m hm with hms | hmt | hmu
      · have hxs : x = c s := by simpa only [hms, segment_same, mem_singleton_iff] using hxseg
        exact Or.inl (hxs.symm ▸ right_mem_segment ℝ (c t) (c s))
      · exact Or.inl (by simpa only [hmt, segment_symm] using hxseg)
      · exact Or.inr (by simpa only [hmu] using hxseg)
    · rintro (hx | hx)
      · apply (K.barycentricDualBlock s).convexHull_subset_space (hedge t ht hst)
        simpa only [Finset.coe_pair, convexHull_pair, segment_symm] using hx
      · apply (K.barycentricDualBlock s).convexHull_subset_space (hedge u hu hsu)
        simpa only [Finset.coe_pair, convexHull_pair] using hx
  have hinter : segment ℝ (c t) (c s) ∩ segment ℝ (c s) (c u) = {c s} := by
    apply Subset.antisymm
    · intro x hx
      have hcommon := K.barycentricSubdivision.inter_subset_convexHull
        (hedge t ht hst).1 (hedge u hu hsu).1
        ⟨by simpa only [Finset.coe_pair, convexHull_pair, segment_symm] using hx.1,
          by simpa only [Finset.coe_pair, convexHull_pair] using hx.2⟩
      have hpair : ({c s, c t} : Set E) ∩ {c s, c u} = {c s} := by
        ext y
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ⟨h | h, k | k⟩
          · exact h
          · exact h
          · exact k
          · exact (hctu (h.symm.trans k)).elim
        · intro h
          exact ⟨Or.inl h, Or.inl h⟩
      simpa only [Finset.coe_pair, hpair, convexHull_singleton] using hcommon
    · rintro x rfl
      exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  rw [hcarrier]
  exact ⟨Set.isFinitePLBallPair_two_segments hcst.symm hcsu hinter,
    Or.inl (right_mem_segment ℝ _ _), fun h => h.elim hcst hcsu⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedStarIntersections
section
/-!
# Actual intersections of derived vertex stars

The simplicial intersection law turns an intersection of two
subcomplex carriers into a common face. In a derived subdivision,
the common face is a chain of coarse faces containing both original
vertices. For a pure triangular complex this is the literal dual
edge, made from the two-face centers and triangle centers. See
Hudson 1969, pp. 8--9 and M76 derivation 271.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- Two subcomplex carriers intersect only in their common
faces. The ambient complex supplies the geometric intersection
law. See Hudson pp. 5--6 and M76 derivation 271. -/
theorem exists_common_face_of_mem_subcomplexes
    (K S T : SimplicialComplex ℝ E) (hS : S ≤ K) (hT : T ≤ K)
    {x : E} (hx : x ∈ S.space ∩ T.space) :
    ∃ s, s ∈ S.faces ∧ s ∈ T.faces ∧ x ∈ convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.2
  have hxi : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using
      K.inter_subset_convexHull (hS hs) (hT ht) ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxi⟩)
  exact ⟨s ∩ t, S.down_closed hs Finset.inter_subset_left hne,
    T.down_closed ht Finset.inter_subset_right hne, hxi⟩

variable (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

/-- Membership in two actual derived stars is membership in a
chain all of whose coarse faces contain both vertices. See
Hudson pp. 8--9 and M76 derivation 271. -/
theorem mem_inter_derived_closedStars_iff
    {p q x : E} (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) :
    x ∈ ((K.derivedSubdivision c hc).closedStar p).space ∩
      ((K.derivedSubdivision c hc).closedStar q).space ↔
    ∃ a : Finset K.faces, a.Nonempty ∧
      (∀ i ∈ a, ∀ j ∈ a, i ≤ j ∨ j ≤ i) ∧
      (∀ s ∈ a, p ∈ s.val ∧ q ∈ s.val) ∧
      x ∈ convexHull ℝ (a.image c : Set E) := by
  constructor
  · intro hx
    obtain ⟨t, htp, htq, hxt⟩ :=
      (K.derivedSubdivision c hc).exists_common_face_of_mem_subcomplexes
        ((K.derivedSubdivision c hc).closedStar p)
        ((K.derivedSubdivision c hc).closedStar q)
        (fun _ h => h.1) (fun _ h => h.1) hx
    obtain ⟨a, ha, hchain, hta, hap⟩ :=
      (K.derivedSubdivision_closedStar_faces c hc hp t).mp htp
    obtain ⟨b, _, _, htb, hbq⟩ :=
      (K.derivedSubdivision_closedStar_faces c hc hq t).mp htq
    have hab : a = b := Finset.image_injective (K.positiveFaceCenter_injective c hc)
      (hta.symm.trans htb)
    refine ⟨a, ha, hchain, fun s hs => ⟨hap s hs, hbq s (hab ▸ hs)⟩, ?_⟩
    rwa [← hta]
  · rintro ⟨a, ha, hchain, hall, hx⟩
    exact ⟨convexHull_subset_space
      ((K.derivedSubdivision_closedStar_faces c hc hp _).mpr
        ⟨a, ha, hchain, rfl, fun s hs => (hall s hs).1⟩) hx,
      convexHull_subset_space
      ((K.derivedSubdivision_closedStar_faces c hc hq _).mpr
        ⟨a, ha, hchain, rfl, fun s hs => (hall s hs).2⟩) hx⟩

/-- Intersecting derived stars at original vertices require an
actual coarse edge. See Hudson pp. 8--9 and M76 derivation 271. -/
theorem pair_mem_faces_of_derivedStars_inter_nonempty
    {p q : E} (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces)
    (hne : (((K.derivedSubdivision c hc).closedStar p).space ∩
      ((K.derivedSubdivision c hc).closedStar q).space).Nonempty) :
    {p, q} ∈ K.faces := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha, _, hall, _⟩ := (K.mem_inter_derived_closedStars_iff c hc hp hq).mp hx
  obtain ⟨s, hs⟩ := ha
  exact K.down_closed s.property
    (Finset.insert_subset_iff.mpr
      ⟨(hall s hs).1, Finset.singleton_subset_iff.mpr (hall s hs).2⟩)
    (Finset.insert_nonempty p {q})

/-- Two distinct original vertex stars in a derived triangular
surface meet in the literal dual edge: segments from the edge
center to centers of its triangular cofaces. See Hudson pp. 8--9,
Alexander pp. 6--8 and M76 derivation 271. -/
theorem derived_closedStars_inter_eq_dual_edge
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    {p q : E} (hpq : p ≠ q) (he : {p, q} ∈ K.faces) :
    ((K.derivedSubdivision c hc).closedStar p).space ∩
      ((K.derivedSubdivision c hc).closedStar q).space =
      {x | ∃ t : K.faces, t.val.card = 3 ∧ {p, q} ⊆ t.val ∧
        x ∈ segment ℝ (c ⟨{p, q}, he⟩) (c t)} := by
  classical
  let e : K.faces := ⟨{p, q}, he⟩
  have hp : {p} ∈ K.faces := K.down_closed he (by simp) (Finset.singleton_nonempty p)
  have hq : {q} ∈ K.faces := K.down_closed he (by simp) (Finset.singleton_nonempty q)
  have hec : e.val.card = 2 := by simp [e, hpq]
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hchain, hall, hxa⟩ :=
      (K.mem_inter_derived_closedStars_iff c hc hp hq).mp hx
    obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
    have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
      rcases hchain i hi m hm with h | h
      · exact h
      · exact hmax hi h
    obtain ⟨t, ht, htc, hmt⟩ := hpure m.val m.property
    let t₀ : K.faces := ⟨t, ht⟩
    have hei (i : K.faces) (hi : i ∈ a) : e.val ⊆ i.val := by
      exact Finset.insert_subset_iff.mpr
        ⟨(hall i hi).1, Finset.singleton_subset_iff.mpr (hall i hi).2⟩
    refine ⟨t₀, htc, (hei m hm).trans hmt, ?_⟩
    have hsub : (a.image c : Set E) ⊆ {c e, c t₀} := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      by_cases hie : i = e
      · exact Or.inl (congrArg c hie)
      · have hei' : e.val ⊂ i.val :=
          (hei i hi).ssubset_of_ne (fun h => hie (Subtype.ext h.symm))
        have hi3 : i.val.card = 3 := by
          have hlo := Finset.card_lt_card hei'
          have hhi := Finset.card_le_card ((him i hi).trans hmt)
          omega
        have hit : i = t₀ := Subtype.ext (Finset.eq_of_subset_of_card_le
          ((him i hi).trans hmt) (by change t.card ≤ i.val.card; omega))
        exact Or.inr (congrArg c hit)
    rw [← convexHull_pair]
    exact convexHull_mono hsub hxa
  · rintro ⟨t, htc, het, hxt⟩
    apply (K.mem_inter_derived_closedStars_iff c hc hp hq).mpr
    refine ⟨{e, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
    · intro i hi j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl het
      · exact Or.inr het
      · exact Or.inl le_rfl
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [e]
      · exact ⟨het (Finset.mem_insert_self _ _),
          het (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · simpa only [Finset.image_insert, Finset.image_singleton,
        Finset.coe_pair, convexHull_pair] using hxt

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualFacetBoundary
section
/-!
# Exact base contact with a dual-block rim

A conical subcomplex meets the ambient vertex link in its own link.
For a paired facet that link consists precisely of the two full-coface
centroids. See Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The entire link of a conical subcomplex is its actual carrier
intersection with the ambient link. The proof uses common geometric
faces, not only intersections of vertex labels. See derivation351. -/
theorem link_space_eq_inter_of_closedStar_eq
    (K L : SimplicialComplex ℝ E) (hLK : L ≤ K) (p : E)
    (hstar : L.closedStar p = L) :
    (L.link p).space = L.space ∩ (K.link p).space := by
  ext x
  constructor
  · intro hx
    have hsource : L.link p ≤ L := fun _ ht => ht.1
    have htarget : L.link p ≤ K.link p :=
      fun _ ht => ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
    exact ⟨space_subset_of_le hsource hx, space_subset_of_le htarget hx⟩
  · intro hx
    obtain ⟨t, htL, htK, hxt⟩ := K.exists_common_face_of_mem_subcomplexes
      L (K.link p) hLK (fun _ ht => ht.1) hx
    have htstar : t ∈ (L.closedStar p).faces := hstar.symm ▸ htL
    exact (L.link p).convexHull_subset_space ⟨htL, htK.2.1, htstar.2⟩ hxt

variable (K : SimplicialComplex ℝ E) [Fintype K.faces]

omit [DecidableEq E] in
/-- A subcomplex's geometric dual block lies in the corresponding
ambient dual block, with the same face centroids. See derivation351. -/
theorem barycentricDualBlock_mono_of_subcomplex
    (L : SimplicialComplex ℝ E) [Fintype L.faces] (hLK : L ≤ K) (s : Finset E) :
    L.barycentricDualBlock s ≤ K.barycentricDualBlock s := by
  intro t ht
  refine ⟨L.barycentricSubdivision_mono hLK ht.1, ?_⟩
  intro x hx
  obtain ⟨u, hu, hsu, hux⟩ := ht.2 x hx
  exact ⟨u, hLK hu, hsu, hux⟩

/-- The actual link at a paired facet's dual midpoint consists of
exactly the two full-coface centroids. No geometric rim identification
is assumed. See Hudson pp.58--63 and derivation351. -/
theorem barycentricDualBlock_link_space_of_paired_facet
    {n : ℕ} (hcard : ∀ v ∈ K.faces, v.card ≤ n + 1)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hucard : u.card = n + 1)
    (hst : s ⊆ t) (hsu : s ⊆ u)
    (hcofaces : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t ∨ v = u) :
    ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space =
      {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  let N := K.barycentricDualBlock s
  let c : Finset E → E := fun v => v.centroid ℝ id
  have hcinj {v w : Finset E} (hv : v ∈ K.faces) (hw : w ∈ K.faces)
      (he : c v = c w) : v = w := by
    have h : (⟨v, hv⟩ : K.faces) = ⟨w, hw⟩ := K.faceCentroid_injective he
    exact congrArg Subtype.val h
  have hmark (v : Finset E) (hv : v ∈ K.faces) (hsv : s ⊆ v)
      (hvc : v.card = n + 1) : c v ∈ (N.link (c s)).space := by
    have hvertex : c v ∈ N.vertices := by
      refine ⟨(K.mem_barycentricSubdivision_vertices_iff _).mpr ⟨v, hv, rfl⟩, ?_⟩
      intro x hx
      exact ⟨v, hv, hsv, (Finset.mem_singleton.mp hx).symm⟩
    have hstar : ({c v} : Finset E) ∈ (N.closedStar (c s)).faces :=
      (K.barycentricDualBlock_closedStar_faceCentroid hs).symm ▸ hvertex
    apply vertices_subset_space
    refine ⟨hvertex, ?_, hstar.2⟩
    intro h
    have he := hcinj hs hv (Finset.mem_singleton.mp h)
    rw [he] at hscard
    omega
  ext x
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha, hfaces, hchain, hfa⟩ :=
      (K.barycentricSubdivision_faces_of_face_chains f).mp hf.1.1
    have hcoface (v : Finset E) (hv : v ∈ a) : s ⊆ v := by
      obtain ⟨w, hw, hsw, hwv⟩ := hf.1.2 _
        (hfa.symm ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩)
      exact hcinj hw (hfaces v hv) hwv ▸ hsw
    have hsize (v : Finset E) (hv : v ∈ a) : v.card = n + 1 := by
      have hne : s ≠ v := by
        intro h
        apply hf.2.1
        rw [hfa]
        exact Finset.mem_image.mpr ⟨v, hv, congrArg c h.symm⟩
      have hlt := Finset.card_lt_card ((hcoface v hv).ssubset_of_ne hne)
      have hle := hcard v (hfaces v hv)
      omega
    obtain ⟨v, hv⟩ := ha
    have hsame (w : Finset E) (hw : w ∈ a) : w = v := by
      rcases hchain w hw v hv with h | h
      · exact Finset.eq_of_subset_of_card_le h (by rw [hsize w hw, hsize v hv])
      · exact (Finset.eq_of_subset_of_card_le h (by rw [hsize w hw, hsize v hv])).symm
    have hsub : (f : Set E) ⊆ {c v} := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hfa ▸ hy)
      exact congrArg c (hsame w hw)
    have hxv : x = c v := by
      simpa only [convexHull_singleton, mem_singleton_iff] using convexHull_mono hsub hxf
    rcases hcofaces v (hfaces v hv) (hcoface v hv) (hsize v hv) with he | he
    · exact Or.inl (hxv.trans (congrArg c he))
    · exact Or.inr (hxv.trans (congrArg c he))
  · rintro (rfl | rfl)
    · exact hmark t ht hst htcard
    · exact hmark u hu hsu hucard

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricDualSubcomplex
section
/-!
# Literal vertex blocks and retained subcomplexes

An original vertex dual block is its closed star in the barycentric
subdivision. Intersecting any ambient dual block with a subcomplex
retains exactly that subcomplex's dual block, including its whole
geometric carrier. See Hudson 1969, pp.8--9, 58--63 and derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- An original vertex's whole dual block is the actual closed star
of that vertex in the same barycentric subdivision. See Hudson
pp.8--9 and M76 derivation351. -/
theorem barycentricDualBlock_singleton_eq_closedStar
    {p : E} (hp : p ∈ K.vertices) :
    K.barycentricDualBlock {p} = K.barycentricSubdivision.closedStar p := by
  classical
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, hchain, hfa⟩ := (K.barycentricSubdivision_faces f).mp hf.1
    apply (K.barycentricSubdivision_closedStar_faces hp f).mpr
    refine ⟨a, ha, hchain, hfa, ?_⟩
    intro t ht
    obtain ⟨u, hu, hpu, hut⟩ := hf.2 _
      (hfa.symm ▸ Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    have he : (⟨u, hu⟩ : K.faces) = t := K.faceCentroid_injective hut
    exact congrArg Subtype.val he ▸ hpu (Finset.mem_singleton_self p)
  · intro hf
    obtain ⟨a, ha, hchain, hfa, hpa⟩ :=
      (K.barycentricSubdivision_closedStar_faces hp f).mp hf
    refine ⟨(K.barycentricSubdivision_faces f).mpr ⟨a, ha, hchain, hfa⟩, ?_⟩
    intro x hx
    obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp (hfa ▸ hx)
    exact ⟨t.val, t.property, Finset.singleton_subset_iff.mpr (hpa t ht), htx⟩

omit [DecidableEq E] in
/-- Restricting an ambient dual block to a retained subcomplex gives
the same literal dual block formed in that subcomplex. This is an
equality of complete geometric carriers. See derivation351. -/
theorem barycentricDualBlock_space_inter_subcomplex
    (L : SimplicialComplex ℝ E) [Fintype L.faces] (hLK : L ≤ K) (s : Finset E) :
    (K.barycentricDualBlock s).space ∩ L.space =
      (L.barycentricDualBlock s).space := by
  classical
  ext x
  constructor
  · intro hx
    have hxL : x ∈ L.barycentricSubdivision.space :=
      L.barycentricSubdivision_isSubdivision.space_eq.symm.subset hx.2
    obtain ⟨f, hfK, hfL, hxf⟩ :=
      K.barycentricSubdivision.exists_common_face_of_mem_subcomplexes
        (K.barycentricDualBlock s) L.barycentricSubdivision
        (K.barycentricDualBlock_le s) (L.barycentricSubdivision_mono hLK) ⟨hx.1, hxL⟩
    refine (L.barycentricDualBlock s).convexHull_subset_space ⟨hfL, ?_⟩ hxf
    intro v hv
    obtain ⟨u, hu, hsu, huv⟩ := hfK.2 v hv
    obtain ⟨t, ht, htv⟩ := (L.mem_barycentricSubdivision_vertices_iff v).mp
      (L.barycentricSubdivision.face_subset_vertices hfL hv)
    have hut : u = t := by
      have he : (⟨u, hu⟩ : K.faces) = ⟨t, hLK ht⟩ :=
        K.faceCentroid_injective (huv.trans htv.symm)
      exact congrArg Subtype.val he
    exact ⟨t, ht, hut ▸ hsu, htv⟩
  · intro hx
    exact ⟨space_subset_of_le (K.barycentricDualBlock_mono_of_subcomplex L hLK s) hx,
      L.barycentricSubdivision_isSubdivision.space_eq.subset
        (space_subset_of_le (L.barycentricDualBlock_le s) hx)⟩

end Geometry.SimplicialComplex
end
