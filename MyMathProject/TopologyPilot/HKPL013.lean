-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL012

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.TriangleCofaceConstancy
section
/-!
# Constancy through the actual triangular cofaces

Agreement across original edges descends through full vertex links,
then through the original edge graph. See Hatcher, Algebraic Topology,
pp. 235--239 and Dehn derivation 016.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Actual walks in a full face link descend constancy from the
adjoined cofaces to the central face. See Dehn derivation 016. -/
theorem triangle_coface_constancy_of_link
    (a : Triangle K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    {s : Finset E} (hcard : s.card < 3)
    (hconn : (K.faceLink s).vertexAbstractComplex.edgeGraph.Preconnected)
    (hnext : ∀ v : (K.faceLink s).vertices,
      ∀ q r : Triangle K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ q.val → insert (v : E) s ⊆ r.val → a q = a r)
    (q r : Triangle K.toPreAbstractSimplicialComplex)
    (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
  classical
  have hcoface (v : (K.faceLink s).vertices) :
      ∃ c : Triangle K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ c.val := by
    have hv : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ hv
    exact ⟨⟨t, ht, htc⟩, hvt⟩
  choose c hc using hcoface
  have hedge {u v : (K.faceLink s).vertices}
      (huv : (K.faceLink s).vertexAbstractComplex.edgeGraph.Adj u v) :
      a (c u) = a (c v) := by
    have huvface : ({(u : E), (v : E)} : Finset E) ∈ (K.faceLink s).faces := by
      have hmap := huv.2
      change ({u, v} : Finset (K.faceLink s).vertices).map
        (Function.Embedding.subtype _) ∈ (K.faceLink s).faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hst, htc⟩ := hpure _ huvface.2.2
    let d : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : insert (u : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    have hv : insert (v : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    exact (hnext u (c u) d (hc u) hu).trans (hnext v d (c v) hv (hc v))
  have hconstant (u v : (K.faceLink s).vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hedge h).trans ih
  have hvertex (t : Triangle K.toPreAbstractSimplicialComplex) (hst : s ⊆ t.val) :
      ∃ v : (K.faceLink s).vertices, insert (v : E) s ⊆ t.val := by
    obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < t.val.card by rw [t.property.2]; exact hcard)
    have hvlink : v ∈ (K.faceLink s).vertices := by
      refine ⟨K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hvt)
        (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
      exact K.down_closed t.property.1
        (Finset.union_subset hst (Finset.singleton_subset_iff.mpr hvt))
        (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty v)))
    exact ⟨⟨v, hvlink⟩, Finset.insert_subset_iff.mpr ⟨hvt, hst⟩⟩
  obtain ⟨u, hu⟩ := hvertex q hsq
  obtain ⟨v, hv⟩ := hvertex r hsr
  exact (hnext u q (c u) hu (hc u)).trans
    ((hconstant u v).trans (hnext v (c v) r (hc v) hv))

/-- Agreement across every original edge is constant on all actual
triangles. Only full singleton links are used in the descent.
See Hatcher pp. 235--239 and Dehn derivation 016. -/
theorem triangle_label_constant
    (a : Triangle K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.vertexAbstractComplex.edgeGraph.Preconnected)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected)
    (hedge : ∀ t ∈ K.faces, t.card = 2 →
      ∀ q r : Triangle K.toPreAbstractSimplicialComplex,
        t ⊆ q.val → t ⊆ r.val → a q = a r)
    (q r : Triangle K.toPreAbstractSimplicialComplex) : a q = a r := by
  classical
  have hsingleton (v : K.vertices)
      (q r : Triangle K.toPreAbstractSimplicialComplex)
      (hvq : (v : E) ∈ q.val) (hvr : (v : E) ∈ r.val) : a q = a r := by
    apply K.triangle_coface_constancy_of_link a hpure
      (s := {(v : E)}) (by simp) (hlinks _ v.property) _ q r
      (Finset.singleton_subset_iff.mpr hvq) (Finset.singleton_subset_iff.mpr hvr)
    intro w u z hwu hwz
    have hwface : insert (w : E) {(v : E)} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert (w : E) {(v : E)} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.faceLink_vertices_subset {(v : E)} w.property).2, Finset.card_singleton]
    exact hedge _ hwface hwc u z hwu hwz
  have hcoface (v : K.vertices) :
      ∃ c : Triangle K.toPreAbstractSimplicialComplex, (v : E) ∈ c.val := by
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ v.property
    exact ⟨⟨t, ht, htc⟩, hvt (Finset.mem_singleton_self _)⟩
  choose c hc using hcoface
  have hadj {u v : K.vertices} (huv : K.vertexAbstractComplex.edgeGraph.Adj u v) :
      a (c u) = a (c v) := by
    have huvface : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have hmap := huv.2
      change ({u, v} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ huvface
    let d : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : (u : E) ∈ d.val := hvt (Finset.mem_insert_self _ _)
    have hv : (v : E) ∈ d.val := hvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (hsingleton u (c u) d (hc u) hu).trans
      (hsingleton v d (c v) hv (hc v))
  have hconstant (u v : K.vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces q.property.1
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces r.property.1
  have huK : u ∈ K.vertices := K.down_closed q.property.1
    (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hvK : v ∈ K.vertices := K.down_closed r.property.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  exact (hsingleton ⟨u, huK⟩ q (c ⟨u, huK⟩) hu (hc _)).trans
    ((hconstant ⟨u, huK⟩ ⟨v, hvK⟩).trans
      (hsingleton ⟨v, hvK⟩ (c ⟨v, hvK⟩) r (hc _) hv))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.TriangleAdjacency
section
/-!
# The connected graph of actual triangles

Distinct original triangles are adjacent when they share an original
edge. Actual link walks prove connectedness. See Hatcher, Algebraic
Topology, pp. 235--239 and Dehn derivation 016.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*}

/-- The original triangle graph retains its literal shared edges.
See Dehn derivation 016. -/
def triangleGraph (A : PreAbstractSimplicialComplex ι) : SimpleGraph (Triangle A) where
  Adj q r := q ≠ r ∧ ∃ e : Edge A, e.val ⊆ q.val ∧ e.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, e, heq, her⟩
    exact ⟨Ne.symm hqr, e, her, heq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Edge agreement propagates actual triangle reachability through
the complete singleton links. See Dehn derivation 016. -/
theorem triangleGraph_preconnected_of_links
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.vertexAbstractComplex.edgeGraph.Preconnected)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected) :
    (triangleGraph K.toPreAbstractSimplicialComplex).Preconnected := by
  intro q r
  let G := triangleGraph K.toPreAbstractSimplicialComplex
  have heq : G.Reachable q q = G.Reachable q r := by
    apply K.triangle_label_constant (fun u => G.Reachable q u) hpure hconn hlinks
    intro e he hec u v heu hev
    by_cases huv : u = v
    · rw [huv]
    · have hadj : G.Adj u v := ⟨huv, ⟨e, he, hec⟩, heu, hev⟩
      exact propext ⟨fun h => h.trans hadj.reachable,
        fun h => h.trans hadj.reachable.symm⟩
  exact heq ▸ SimpleGraph.Reachable.refl q

/-- An actual vertex and triangular purity supply nonemptiness of
the actual connected triangle graph. See Dehn derivation 016. -/
theorem triangleGraph_connected_of_links
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : K.vertexAbstractComplex.edgeGraph.Connected)
    (hlinks : ∀ p ∈ K.vertices,
      (K.faceLink {p}).vertexAbstractComplex.edgeGraph.Preconnected) :
    (triangleGraph K.toPreAbstractSimplicialComplex).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨t, ht, _, htc⟩ := hpure _ v.property
  let : Nonempty (Triangle K.toPreAbstractSimplicialComplex) := ⟨⟨t, ht, htc⟩⟩
  exact ⟨K.triangleGraph_preconnected_of_links hpure hconn.preconnected hlinks⟩

variable [FiniteDimensional ℝ E]

/-- The actual finite carrier and its entire vertex links construct
triangle adjacency connectedness. See Dehn derivation 016. -/
theorem triangleGraph_connected_of_isConnected
    (hK : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hconn : IsConnected K.space)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.faceLink {p}).space) :
    (triangleGraph K.toPreAbstractSimplicialComplex).Connected := by
  apply K.triangleGraph_connected_of_links hpure
    (K.connected_edgeGraph_of_isConnected hK hconn)
  intro p hp
  exact ((K.faceLink {p}).connected_edgeGraph_of_isConnected
    (finite_faceLink_faces hK {p}) (hlinks p hp)).preconnected

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.TetrahedronIncidence
section
/-!
# The actual edge, triangle and tetrahedron incidences

Every original edge in an original tetrahedron lies in exactly two
of its triangle faces. Their literal double incidence cancels over
ZMod 2. See Hatcher, Algebraic Topology, pp. 104--107 and 189--190,
and Dehn derivation 012.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

/-- The actual four-element original faces. See Dehn derivation 012. -/
abbrev Tetrahedron := {s : Finset ι // s ∈ A.faces ∧ s.card = 4}

variable [Fintype ι]

open Classical in
/-- All and only the original triangle faces of a tetrahedron.
See Hatcher p. 105 and Dehn derivation 012. -/
noncomputable def tetrahedronTriangles (q : Tetrahedron A) : Finset (Triangle A) :=
  Finset.univ.filter (fun t => t.val ⊆ q.val)

open Classical in
/-- Original triangles lying between one actual edge and tetrahedron.
See Dehn derivation 012. -/
noncomputable def edgeTetrahedronTriangles (e : Edge A) (q : Tetrahedron A) :
    Finset (Triangle A) :=
  Finset.univ.filter (fun t => e.val ⊆ t.val ∧ t.val ⊆ q.val)

/-- Sum the cochain values at the four original triangle faces.
See Hatcher pp. 105 and 189 and Dehn derivation 012. -/
noncomputable def triangleCoboundary :
    (Triangle A → ZMod 2) →ₗ[ZMod 2] (Tetrahedron A → ZMod 2) :=
  LinearMap.pi fun q => ∑ t ∈ tetrahedronTriangles A q, LinearMap.proj t

/-- The original tetrahedron-incidence formula.
See Dehn derivation 012. -/
theorem triangleCoboundary_apply (c : Triangle A → ZMod 2) (q : Tetrahedron A) :
    triangleCoboundary A c q = ∑ t ∈ tetrahedronTriangles A q, c t := by
  simp [triangleCoboundary]

open Classical in
/-- Exactly two actual triangle faces lie between an edge and a
tetrahedron containing it, and none if it is not contained.
See Hatcher p. 105 and Dehn derivation 012. -/
theorem edgeTetrahedronTriangles_card (e : Edge A) (q : Tetrahedron A) :
    (edgeTetrahedronTriangles A e q).card = if e.val ⊆ q.val then 2 else 0 := by
  classical
  by_cases heq : e.val ⊆ q.val
  · rw [if_pos heq]
    have hdiff : (q.val \ e.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset heq, q.property.2, e.property.2]
    obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp hdiff
    have hi : i ∈ q.val ∧ i ∉ e.val := Finset.mem_sdiff.mp (by rw [hdiff]; simp)
    have hj : j ∈ q.val ∧ j ∉ e.val := Finset.mem_sdiff.mp (by rw [hdiff]; simp)
    have hface (v : ι) (hvq : v ∈ q.val) (hve : v ∉ e.val) :
        insert v e.val ∈ A.faces ∧ (insert v e.val).card = 3 := by
      refine ⟨(A.isRelLowerSet_faces q.property.1).2
        (Finset.insert_subset_iff.mpr ⟨hvq, heq⟩) (Finset.insert_nonempty v e.val), ?_⟩
      rw [Finset.card_insert_of_notMem hve, e.property.2]
    let ti : Triangle A := ⟨insert i e.val, hface i hi.1 hi.2⟩
    let tj : Triangle A := ⟨insert j e.val, hface j hj.1 hj.2⟩
    have htij : ti ≠ tj := by
      intro h
      have hm : i ∈ tj.val := congrArg Subtype.val h ▸ Finset.mem_insert_self i e.val
      exact hij ((Finset.mem_insert.mp hm).resolve_right hi.2)
    have hset : edgeTetrahedronTriangles A e q = {ti, tj} := by
      ext t
      simp only [edgeTetrahedronTriangles, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨het, htq⟩
        have hdiffT : (t.val \ e.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset het, t.property.2, e.property.2]
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hdiffT
        have hvmem : v ∈ t.val \ e.val := hv.symm ▸ Finset.mem_singleton_self v
        have hvq : v ∈ q.val \ e.val :=
          Finset.mem_sdiff.mpr ⟨htq (Finset.mem_sdiff.mp hvmem).1,
            (Finset.mem_sdiff.mp hvmem).2⟩
        have ht : insert v e.val = t.val := by
          rw [← Finset.singleton_union, ← hv, Finset.sdiff_union_of_subset het]
        rw [hdiff] at hvq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvq
        rcases hvq with rfl | rfl
        · exact Or.inl (Subtype.ext ht.symm)
        · exact Or.inr (Subtype.ext ht.symm)
      · rintro (rfl | rfl)
        · exact ⟨Finset.subset_insert i e.val, Finset.insert_subset_iff.mpr ⟨hi.1, heq⟩⟩
        · exact ⟨Finset.subset_insert j e.val, Finset.insert_subset_iff.mpr ⟨hj.1, heq⟩⟩
    rw [hset, Finset.card_pair htij]
  · rw [if_neg heq]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    exact heq ((Finset.mem_filter.mp ht).2.1.trans (Finset.mem_filter.mp ht).2.2)

/-- The literal successive cochain incidences cancel: each original
edge occurs twice in an original tetrahedron. See Dehn derivation 012. -/
theorem triangleCoboundary_edgeCoboundary (z : Edge A → ZMod 2) :
    triangleCoboundary A (edgeCoboundary A z) = 0 := by
  classical
  funext q
  rw [triangleCoboundary_apply]
  simp_rw [edgeCoboundary_apply]
  calc
    (∑ t ∈ tetrahedronTriangles A q, ∑ e ∈ triangleEdges A t, z e) =
        ∑ e : Edge A, ∑ t ∈ edgeTetrahedronTriangles A e q, z e := by
      simp only [tetrahedronTriangles, triangleEdges, edgeTetrahedronTriangles,
        Finset.sum_filter, Finset.ite_sum_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro t _
      by_cases het : e.val ⊆ t.val <;> by_cases htq : t.val ⊆ q.val <;> simp [het, htq]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [Finset.sum_const, edgeTetrahedronTriangles_card]
      by_cases heq : e.val ⊆ q.val
      · rw [if_pos heq]
        exact CharTwo.two_nsmul (z e)
      · rw [if_neg heq, zero_nsmul]

/-- The dual maps give the original boundary-of-boundary identity
on every actual tetrahedral chain. See Hatcher p. 105 and derivation 012. -/
theorem boundary2_boundary3
    (z : Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2)) :
    (edgeCoboundary A).dualMap ((triangleCoboundary A).dualMap z) = 0 := by
  ext a
  change z (triangleCoboundary A (edgeCoboundary A a)) = 0
  rw [triangleCoboundary_edgeCoboundary, map_zero]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.TetrahedronBoundary
section
/-!
# Boundary of the actual sum of all tetrahedra

The original one/two coface counts identify this chain boundary with
the sum of the marked boundary triangles. Its next boundary is zero
by the proved literal incidence cancellation. See Hatcher, Algebraic
Topology, pp. 104--107, and Dehn derivation 012.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- All actual tetrahedral cofaces of an original triangle.
See Dehn derivation 012. -/
noncomputable def tetrahedronCofaces (t : Triangle A) : Finset (Tetrahedron A) :=
  Finset.univ.filter (fun q => t.val ⊆ q.val)

open Classical in
/-- The actual chain containing every original tetrahedron once.
See Hatcher p. 105 and Dehn derivation 012. -/
noncomputable def totalTetrahedronChain :
    Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2) :=
  ∑ q : Tetrahedron A, LinearMap.proj q

open Classical in
/-- The actual chain containing each marked original triangle once.
The predicate will be the whole original boundary mark.
See Dehn derivation 012. -/
noncomputable def markedTriangleChain (B : Triangle A → Prop) :
    Module.Dual (ZMod 2) (Triangle A → ZMod 2) :=
  ∑ t ∈ Finset.univ.filter B, LinearMap.proj t

open Classical in
theorem totalTetrahedronChain_apply (c : Tetrahedron A → ZMod 2) :
    totalTetrahedronChain A c = ∑ q : Tetrahedron A, c q := by
  simp [totalTetrahedronChain]

open Classical in
theorem markedTriangleChain_apply (B : Triangle A → Prop) (c : Triangle A → ZMod 2) :
    markedTriangleChain A B c = ∑ t ∈ Finset.univ.filter B, c t := by
  simp [markedTriangleChain]

open Classical in
/-- Reordering the literal incidences counts every tetrahedral coface
at its original triangle. See Hatcher p. 105 and derivation 012. -/
theorem boundary3_total_apply (c : Triangle A → ZMod 2) :
    (triangleCoboundary A).dualMap (totalTetrahedronChain A) c =
      ∑ t : Triangle A, (tetrahedronCofaces A t).card • c t := by
  classical
  change totalTetrahedronChain A (triangleCoboundary A c) = _
  rw [totalTetrahedronChain_apply]
  simp_rw [triangleCoboundary_apply]
  calc
    (∑ q : Tetrahedron A, ∑ t ∈ tetrahedronTriangles A q, c t) =
        ∑ t : Triangle A, ∑ q ∈ tetrahedronCofaces A t, c t := by
      simp only [tetrahedronTriangles, tetrahedronCofaces, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_const]

open Classical in
/-- The actual one/two coface count makes the boundary of all
tetrahedra exactly the entire marked triangle chain.
See Dehn derivation 012. -/
theorem boundary3_total_eq_marked (B : Triangle A → Prop)
    (hcofaces : ∀ t : Triangle A,
      (tetrahedronCofaces A t).card = if B t then 1 else 2) :
    (triangleCoboundary A).dualMap (totalTetrahedronChain A) = markedTriangleChain A B := by
  classical
  apply LinearMap.ext
  intro c
  rw [boundary3_total_apply, markedTriangleChain_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  rw [hcofaces t]
  by_cases ht : B t
  · simp only [if_pos ht, one_nsmul]
  · simp only [if_neg ht]
    exact CharTwo.two_nsmul (c t)

open Classical in
/-- The complete marked boundary is an actual two-cycle because it
is the proved boundary of all original tetrahedra.
See Hatcher p. 105 and Dehn derivation 012. -/
theorem boundary2_marked_eq_zero (B : Triangle A → Prop)
    (hcofaces : ∀ t : Triangle A,
      (tetrahedronCofaces A t).card = if B t then 1 else 2) :
    (edgeCoboundary A).dualMap (markedTriangleChain A B) = 0 := by
  rw [← boundary3_total_eq_marked A B hcofaces]
  exact boundary2_boundary3 A (totalTetrahedronChain A)

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.TetrahedronChainCoordinates
section
/-!
# Literal coordinates of the original tetrahedral chains

Finite expansion in the original single-coordinate vectors computes
the boundary at each original triangle. See Hatcher, Algebraic
Topology, pp. 104--107 and 238, and Dehn derivation 014.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

/-- A dual vector is evaluated by the finite sum of its actual
single-coordinate values. See Dehn derivation 014. -/
theorem dual_apply_eq_sum_coordinates {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Module.Dual (ZMod 2) (κ → ZMod 2)) (f : κ → ZMod 2) :
    c f = ∑ q : κ, f q * c (Pi.single q 1) := by
  calc
    c f = c (∑ q : κ, Pi.single q (f q)) :=
      congrArg c (Finset.univ_sum_single f).symm
    _ = ∑ q : κ, c (Pi.single q (f q)) := by rw [map_sum]
    _ = ∑ q : κ, f q * c (Pi.single q 1) := by
      apply Finset.sum_congr rfl
      intro q _
      have hsingle : Pi.single q (f q) = f q • Pi.single q (1 : ZMod 2) := by
        rw [← Pi.single_smul']
        simp only [smul_eq_mul, mul_one]
      rw [hsingle, map_smul, smul_eq_mul]

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- The original incidence at one triangle is its actual membership
in the tetrahedron's face set. See Dehn derivation 014. -/
theorem triangleCoboundary_single (t : Triangle A) (q : Tetrahedron A) :
    triangleCoboundary A (Pi.single t 1) q = if t.val ⊆ q.val then 1 else 0 := by
  rw [triangleCoboundary_apply, Finset.sum_pi_single']
  simp only [tetrahedronTriangles, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Evaluate the literal third boundary at an original triangle.
The sum ranges over exactly its actual tetrahedral cofaces.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem boundary3_single_eq_sum_coordinates
    (c : Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2)) (t : Triangle A) :
    (triangleCoboundary A).dualMap c (Pi.single t 1) =
      ∑ q ∈ tetrahedronCofaces A t, c (Pi.single q 1) := by
  classical
  change c (triangleCoboundary A (Pi.single t 1)) = _
  rw [dual_apply_eq_sum_coordinates]
  simp_rw [triangleCoboundary_single]
  rw [tetrahedronCofaces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases htq : t.val ⊆ q.val <;> simp only [htq, ite_true, ite_false, one_mul, zero_mul]

open Classical in
/-- Constant actual coordinates identify the chain with a scalar
multiple of the original total tetrahedron chain.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem tetrahedronChain_eq_smul_total_of_coordinates
    (c : Module.Dual (ZMod 2) (Tetrahedron A → ZMod 2)) (r : ZMod 2)
    (h : ∀ q : Tetrahedron A, c (Pi.single q 1) = r) :
    c = r • totalTetrahedronChain A := by
  apply LinearMap.ext
  intro f
  change c f = r * totalTetrahedronChain A f
  rw [dual_apply_eq_sum_coordinates, totalTetrahedronChain_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [h q, mul_comm]

open Classical in
/-- The complete marked boundary has coefficient one exactly at the
marked original triangles. See Dehn derivation 014. -/
theorem markedTriangleChain_single (B : Triangle A → Prop) (t : Triangle A) :
    markedTriangleChain A B (Pi.single t 1) = if B t then 1 else 0 := by
  rw [markedTriangleChain_apply, Finset.sum_pi_single']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.TriangleChainCoordinates
section
/-!
# Literal coordinates and boundary of all original triangles

Finite incidence interchange computes the second boundary at each
original edge. The total triangle chain retains every original face.
See Hatcher, Algebraic Topology, pp. 104--107, 235--239 and Dehn016.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- All actual triangular cofaces of an original edge.
See Dehn derivation 016. -/
noncomputable def triangleCofaces (e : Edge A) : Finset (Triangle A) :=
  Finset.univ.filter (fun t => e.val ⊆ t.val)

/-- The original triangle chain with coefficient one on every face.
See Hatcher p. 238 and Dehn derivation 016. -/
noncomputable abbrev totalTriangleChain :
    Module.Dual (ZMod 2) (Triangle A → ZMod 2) :=
  markedTriangleChain A (fun _ => True)

open Classical in
/-- The original edge chain with coefficient one exactly at its marks.
See Dehn derivation 016. -/
noncomputable def markedEdgeChain (B : Edge A → Prop) :
    Module.Dual (ZMod 2) (Edge A → ZMod 2) :=
  ∑ e ∈ Finset.univ.filter B, LinearMap.proj e

open Classical in
/-- The whole original triangle chain evaluates by summing all
original triangle coefficients. See Dehn derivation 016. -/
theorem totalTriangleChain_apply (c : Triangle A → ZMod 2) :
    totalTriangleChain A c = ∑ t : Triangle A, c t := by
  simp [totalTriangleChain, markedTriangleChain_apply]

open Classical in
/-- The marked original edge chain evaluates over exactly its full
marked edge set. See Dehn derivation 016. -/
theorem markedEdgeChain_apply (B : Edge A → Prop) (c : Edge A → ZMod 2) :
    markedEdgeChain A B c = ∑ e ∈ Finset.univ.filter B, c e := by
  simp [markedEdgeChain]

open Classical in
/-- Every actual triangle has coefficient one in the total chain.
See Dehn derivation 016. -/
theorem totalTriangleChain_single (t : Triangle A) :
    totalTriangleChain A (Pi.single t 1) = 1 := by
  rw [totalTriangleChain_apply]
  simp

open Classical in
/-- The incidence at one edge is its actual membership in the
original triangle. See Hatcher p. 105 and Dehn derivation 016. -/
theorem edgeCoboundary_single (e : Edge A) (t : Triangle A) :
    edgeCoboundary A (Pi.single e 1) t = if e.val ⊆ t.val then 1 else 0 := by
  rw [edgeCoboundary_apply, Finset.sum_pi_single']
  simp only [triangleEdges, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
/-- Evaluate the actual second boundary at an original edge using
precisely its triangular cofaces. See Dehn derivation 016. -/
theorem boundary2_single_eq_sum_coordinates
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2)) (e : Edge A) :
    (edgeCoboundary A).dualMap c (Pi.single e 1) =
      ∑ t ∈ triangleCofaces A e, c (Pi.single t 1) := by
  change c (edgeCoboundary A (Pi.single e 1)) = _
  rw [dual_apply_eq_sum_coordinates]
  simp_rw [edgeCoboundary_single]
  rw [triangleCofaces, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  by_cases het : e.val ⊆ t.val <;> simp only [het, ite_true, ite_false, one_mul, zero_mul]

open Classical in
/-- Constant literal coordinates identify a scalar multiple of the
whole original triangle chain. See Hatcher p. 238 and Dehn016. -/
theorem triangleChain_eq_smul_total_of_coordinates
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2)) (r : ZMod 2)
    (h : ∀ t : Triangle A, c (Pi.single t 1) = r) :
    c = r • totalTriangleChain A := by
  apply LinearMap.ext
  intro f
  change c f = r * totalTriangleChain A f
  rw [dual_apply_eq_sum_coordinates, totalTriangleChain_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [h t, mul_comm]

open Classical in
/-- Finite incidence interchange counts all triangle cofaces at each
original edge. See Hatcher p. 105 and Dehn derivation 016. -/
theorem boundary2_total_apply (c : Edge A → ZMod 2) :
    (edgeCoboundary A).dualMap (totalTriangleChain A) c =
      ∑ e : Edge A, (triangleCofaces A e).card • c e := by
  classical
  change totalTriangleChain A (edgeCoboundary A c) = _
  rw [totalTriangleChain_apply]
  simp_rw [edgeCoboundary_apply]
  calc
    (∑ t : Triangle A, ∑ e ∈ triangleEdges A t, c e) =
        ∑ e : Edge A, ∑ t ∈ triangleCofaces A e, c e := by
      simp only [triangleEdges, triangleCofaces, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_const]

open Classical in
/-- One/two coface incidence makes the total boundary exactly the
sum of its marked original edges. See Dehn derivation 016. -/
theorem boundary2_total_eq_marked (B : Edge A → Prop)
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = if B e then 1 else 2) :
    (edgeCoboundary A).dualMap (totalTriangleChain A) = markedEdgeChain A B := by
  classical
  apply LinearMap.ext
  intro c
  rw [boundary2_total_apply, markedEdgeChain_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [hcofaces e]
  by_cases he : B e
  · simp only [if_pos he, one_nsmul]
  · simp only [if_neg he]
    exact CharTwo.two_nsmul (c e)

/-- Two actual cofaces at every edge make the full triangle chain
an actual cycle. See Dehn derivation 016. -/
theorem boundary2_total_eq_zero_of_two
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2) :
    (edgeCoboundary A).dualMap (totalTriangleChain A) = 0 := by
  apply LinearMap.ext
  intro c
  rw [boundary2_total_apply]
  simp only [hcofaces, CharTwo.two_nsmul, Finset.sum_const_zero, LinearMap.zero_apply]

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.TriangleChainKernel
section
/-!
# The literal top kernel of the actual triangular complex

Shared-edge incidence and actual triangle walks propagate every cycle
coefficient. An actual one-coface edge forces zero; two cofaces at every
edge give the one-dimensional total-chain kernel. See Hatcher,
Algebraic Topology, pp. 235--239 and Dehn derivation 016.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- Two distinct triangles sharing an actual edge exhaust its
cofaces whenever the original count is at most two. See Dehn016. -/
theorem triangleCofaces_eq_pair_of_distinct
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (e : Edge A) (q r : Triangle A) (hqr : q ≠ r)
    (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val) :
    triangleCofaces A e = {q, r} := by
  have hq : q ∈ triangleCofaces A e := Finset.mem_filter.mpr ⟨Finset.mem_univ q, heq⟩
  have hr : r ∈ triangleCofaces A e := Finset.mem_filter.mpr ⟨Finset.mem_univ r, her⟩
  have hpair : {q, r} ⊆ triangleCofaces A e :=
    Finset.insert_subset_iff.mpr ⟨hq, Finset.singleton_subset_iff.mpr hr⟩
  apply (Finset.eq_of_subset_of_card_le hpair ?_).symm
  rw [Finset.card_pair hqr]
  exact hcofaces e

open Classical in
/-- An actual two-cycle has equal coefficients at all original
triangles, by the complete adjacency graph. See Dehn016. -/
theorem boundary2_ker_coordinates_eq
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (hconn : (triangleGraph A).Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (edgeCoboundary A).dualMap c = 0) (q r : Triangle A) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  have hadj {q r : Triangle A} (hqr : (triangleGraph A).Adj q r) :
      c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨hne, e, heq, her⟩ := hqr
    have hpair := triangleCofaces_eq_pair_of_distinct A hcofaces e q r hne heq her
    have hz : (edgeCoboundary A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [boundary2_single_eq_sum_coordinates, hpair, Finset.sum_pair hne] at hz
    exact CharTwo.add_eq_zero.mp hz
  obtain ⟨p⟩ := hconn q r
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj h).trans ih

open Classical in
/-- Every actual top cycle is a scalar multiple of the total
original triangle chain. See Hatcher p. 238 and Dehn016. -/
theorem boundary2_ker_eq_smul_total
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (hconn : (triangleGraph A).Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (edgeCoboundary A).dualMap c = 0) (q : Triangle A) :
    c = c (Pi.single q 1) • totalTriangleChain A :=
  triangleChain_eq_smul_total_of_coordinates A c _
    (fun t => boundary2_ker_coordinates_eq A hcofaces hconn c hc t q)

open Classical in
/-- One actual edge with a single coface forces every cycle's
common coefficient to vanish. See Dehn derivation 016. -/
theorem boundary2_ker_eq_bot_of_one_coface
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (hconn : (triangleGraph A).Preconnected)
    (hne : ∃ e : Edge A, (triangleCofaces A e).card = 1) :
    LinearMap.ker (edgeCoboundary A).dualMap = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro c hc
  obtain ⟨e, he⟩ := hne
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp he
  have hz : c (Pi.single q 1) = 0 := by
    have hz : (edgeCoboundary A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [boundary2_single_eq_sum_coordinates, hq, Finset.sum_singleton] at hz
    exact hz
  rw [boundary2_ker_eq_smul_total A hcofaces hconn c hc q, hz, zero_smul]

open Classical in
/-- Evaluation at one actual triangle and the total chain are
inverse linear maps on the full top kernel. See Dehn016. -/
noncomputable def boundary2KerEquiv
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)
    (hconn : (triangleGraph A).Preconnected) (q : Triangle A) :
    LinearMap.ker (edgeCoboundary A).dualMap ≃ₗ[ZMod 2] ZMod 2 where
  toFun c := c.val (Pi.single q 1)
  invFun r := ⟨r • totalTriangleChain A, by
    change (edgeCoboundary A).dualMap (r • totalTriangleChain A) = 0
    rw [map_smul, boundary2_total_eq_zero_of_two A hcofaces, smul_zero]⟩
  left_inv c := by
    apply Subtype.ext
    exact (boundary2_ker_eq_smul_total A (fun e => (hcofaces e).le)
      hconn c.val c.property q).symm
  right_inv r := by
    simp only [LinearMap.smul_apply, smul_eq_mul, totalTriangleChain_single, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Full two-coface incidence gives top-kernel dimension one on the
actual connected triangle graph. See Hatcher pp. 146--147 and Dehn016. -/
theorem finrank_boundary2_ker_of_two_cofaces
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)
    (hconn : (triangleGraph A).Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary A).dualMap) = 1 := by
  let q : Triangle A := Classical.choice hconn.nonempty
  simpa using (boundary2KerEquiv A hcofaces hconn.preconnected q).finrank_eq

/-- The actual one-coface edge gives top-kernel dimension zero.
See Hatcher pp. 146--147 and Dehn derivation 016. -/
theorem finrank_boundary2_ker_of_one_coface
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (hconn : (triangleGraph A).Preconnected)
    (hne : ∃ e : Edge A, (triangleCofaces A e).card = 1) :
    Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary A).dualMap) = 0 := by
  rw [boundary2_ker_eq_bot_of_one_coface A hcofaces hconn hne]
  simp

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.TetrahedronCofaceConstancy
section
/-!
# Constancy through the actual tetrahedral cofaces

Agreement across original triangles descends through connected edge
and vertex links, then through the original edge graph. No empty face
is used. See Hatcher, Algebraic Topology, p. 238 and Dehn derivation 014.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Constancy on the cofaces obtained by adjoining one actual link
vertex descends to the central face, using actual link walks.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem tetrahedron_coface_constancy_of_link
    (a : Tetrahedron K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    {s : Finset E} (hcard : s.card < 4)
    (hconn : (K.faceLink s).vertexAbstractComplex.edgeGraph.Preconnected)
    (hnext : ∀ v : (K.faceLink s).vertices,
      ∀ q r : Tetrahedron K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ q.val → insert (v : E) s ⊆ r.val → a q = a r)
    (q r : Tetrahedron K.toPreAbstractSimplicialComplex)
    (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
  classical
  have hcoface (v : (K.faceLink s).vertices) :
      ∃ c : Tetrahedron K.toPreAbstractSimplicialComplex,
        insert (v : E) s ⊆ c.val := by
    have hv : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ hv
    exact ⟨⟨t, ht, htc⟩, hvt⟩
  choose c hc using hcoface
  have hedge {u v : (K.faceLink s).vertices}
      (huv : (K.faceLink s).vertexAbstractComplex.edgeGraph.Adj u v) :
      a (c u) = a (c v) := by
    have huvface : ({(u : E), (v : E)} : Finset E) ∈ (K.faceLink s).faces := by
      have hmap := huv.2
      change ({u, v} : Finset (K.faceLink s).vertices).map
        (Function.Embedding.subtype _) ∈ (K.faceLink s).faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hst, htc⟩ := hpure _ huvface.2.2
    let d : Tetrahedron K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : insert (u : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    have hv : insert (v : E) s ⊆ d.val := Finset.insert_subset_iff.mpr
      ⟨hst (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))),
        (Finset.subset_union_left : s ⊆ s ∪ {(u : E), (v : E)}).trans hst⟩
    exact (hnext u (c u) d (hc u) hu).trans (hnext v d (c v) hv (hc v))
  have hconstant (u v : (K.faceLink s).vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hedge h).trans ih
  have hvertex (t : Tetrahedron K.toPreAbstractSimplicialComplex) (hst : s ⊆ t.val) :
      ∃ v : (K.faceLink s).vertices, insert (v : E) s ⊆ t.val := by
    obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < t.val.card by rw [t.property.2]; exact hcard)
    have hvlink : v ∈ (K.faceLink s).vertices := by
      refine ⟨K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hvt)
        (Finset.singleton_nonempty v), Finset.disjoint_singleton_right.mpr hvs, ?_⟩
      exact K.down_closed t.property.1
        (Finset.union_subset hst (Finset.singleton_subset_iff.mpr hvt))
        (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty v)))
    exact ⟨⟨v, hvlink⟩, Finset.insert_subset_iff.mpr ⟨hvt, hst⟩⟩
  obtain ⟨u, hu⟩ := hvertex q hsq
  obtain ⟨v, hv⟩ := hvertex r hsr
  exact (hnext u q (c u) hu (hc u)).trans
    ((hconstant u v).trans (hnext v (c v) r (hc v) hv))

/-- Agreement on every original shared triangle gives agreement on
all tetrahedra of the connected original complex. Connected links
are used only for original singleton and two-element faces.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem tetrahedron_label_constant
    (a : Tetrahedron K.toPreAbstractSimplicialComplex → Y)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.vertexAbstractComplex.edgeGraph.Preconnected)
    (hlinks : ∀ s ∈ K.faces, s.card < 3 →
      (K.faceLink s).vertexAbstractComplex.edgeGraph.Preconnected)
    (hfacet : ∀ t ∈ K.faces, t.card = 3 →
      ∀ q r : Tetrahedron K.toPreAbstractSimplicialComplex,
        t ⊆ q.val → t ⊆ r.val → a q = a r)
    (q r : Tetrahedron K.toPreAbstractSimplicialComplex) : a q = a r := by
  classical
  have hedge (s : Finset E) (hs : s ∈ K.faces) (hsc : s.card = 2)
      (q r : Tetrahedron K.toPreAbstractSimplicialComplex)
      (hsq : s ⊆ q.val) (hsr : s ⊆ r.val) : a q = a r := by
    apply K.tetrahedron_coface_constancy_of_link a hpure (by omega)
      (hlinks s hs (by omega)) _ q r hsq hsr
    intro v u w hvu hvw
    have hvface : insert (v : E) s ∈ K.faces := by
      simpa only [Finset.union_singleton] using v.property.2.2
    have hvc : (insert (v : E) s).card = 3 := by
      rw [Finset.card_insert_of_notMem (K.faceLink_vertices_subset s v.property).2, hsc]
    exact hfacet _ hvface hvc u w hvu hvw
  have hsingleton (v : K.vertices)
      (q r : Tetrahedron K.toPreAbstractSimplicialComplex)
      (hvq : (v : E) ∈ q.val) (hvr : (v : E) ∈ r.val) : a q = a r := by
    apply K.tetrahedron_coface_constancy_of_link a hpure
      (s := {(v : E)}) (by simp) (hlinks _ v.property (by simp)) _ q r
      (Finset.singleton_subset_iff.mpr hvq) (Finset.singleton_subset_iff.mpr hvr)
    intro w u z hwu hwz
    have hwface : insert (w : E) {(v : E)} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert (w : E) {(v : E)} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.faceLink_vertices_subset {(v : E)} w.property).2, Finset.card_singleton]
    exact hedge _ hwface hwc u z hwu hwz
  have hcoface (v : K.vertices) :
      ∃ c : Tetrahedron K.toPreAbstractSimplicialComplex, (v : E) ∈ c.val := by
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ v.property
    exact ⟨⟨t, ht, htc⟩, hvt (Finset.mem_singleton_self _)⟩
  choose c hc using hcoface
  have hadj {u v : K.vertices} (huv : K.vertexAbstractComplex.edgeGraph.Adj u v) :
      a (c u) = a (c v) := by
    have huvface : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      have hmap := huv.2
      change ({u, v} : Finset K.vertices).map
        (Function.Embedding.subtype _) ∈ K.faces at hmap
      simpa only [Finset.map_insert, Finset.map_singleton,
        Function.Embedding.coe_subtype] using hmap
    obtain ⟨t, ht, hvt, htc⟩ := hpure _ huvface
    let d : Tetrahedron K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
    have hu : (u : E) ∈ d.val := hvt (Finset.mem_insert_self _ _)
    have hv : (v : E) ∈ d.val := hvt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact (hsingleton u (c u) d (hc u) hu).trans
      (hsingleton v d (c v) hv (hc v))
  have hconstant (u v : K.vertices) : a (c u) = a (c v) := by
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨u, hu⟩ := K.nonempty_of_mem_faces q.property.1
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces r.property.1
  have huK : u ∈ K.vertices := K.down_closed q.property.1
    (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hvK : v ∈ K.vertices := K.down_closed r.property.1
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  exact (hsingleton ⟨u, huK⟩ q (c ⟨u, huK⟩) hu (hc _)).trans
    ((hconstant ⟨u, huK⟩ ⟨v, hvK⟩).trans
      (hsingleton ⟨v, hvK⟩ (c ⟨v, hvK⟩) r (hc _) hv))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.TetrahedronAdjacency
section
/-!
# The connected graph of original tetrahedra

Distinct original tetrahedra are joined precisely when they share an
original triangle. The actual coface descent proves connectedness.
See Hatcher, Algebraic Topology, p. 238 and Dehn derivation 014.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*}

/-- The graph whose vertices and shared triangles are literal faces
of the original complex. See Hatcher p. 238 and Dehn derivation 014. -/
def tetrahedronGraph (A : PreAbstractSimplicialComplex ι) : SimpleGraph (Tetrahedron A) where
  Adj q r := q ≠ r ∧ ∃ t : Triangle A, t.val ⊆ q.val ∧ t.val ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, t, htq, htr⟩
    exact ⟨Ne.symm hqr, t, htr, htq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- Actual triangle agreement propagates the proposition of being
reachable from a fixed tetrahedron. See Dehn derivation 014. -/
theorem tetrahedronGraph_preconnected_of_links
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.vertexAbstractComplex.edgeGraph.Preconnected)
    (hlinks : ∀ s ∈ K.faces, s.card < 3 →
      (K.faceLink s).vertexAbstractComplex.edgeGraph.Preconnected) :
    (tetrahedronGraph K.toPreAbstractSimplicialComplex).Preconnected := by
  intro q r
  let G := tetrahedronGraph K.toPreAbstractSimplicialComplex
  have heq : G.Reachable q q = G.Reachable q r := by
    apply K.tetrahedron_label_constant (fun u => G.Reachable q u) hpure hconn hlinks
    intro t ht htc u v htu htv
    by_cases huv : u = v
    · rw [huv]
    · have hadj : G.Adj u v := ⟨huv, ⟨t, ht, htc⟩, htu, htv⟩
      exact propext ⟨fun h => h.trans hadj.reachable,
        fun h => h.trans hadj.reachable.symm⟩
  exact heq ▸ SimpleGraph.Reachable.refl q

/-- Purity and an actual original vertex also supply nonemptiness of
the connected tetrahedron graph. See Dehn derivation 014. -/
theorem tetrahedronGraph_connected_of_links
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : K.vertexAbstractComplex.edgeGraph.Connected)
    (hlinks : ∀ s ∈ K.faces, s.card < 3 →
      (K.faceLink s).vertexAbstractComplex.edgeGraph.Preconnected) :
    (tetrahedronGraph K.toPreAbstractSimplicialComplex).Connected := by
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨t, ht, _, htc⟩ := hpure _ v.property
  let : Nonempty (Tetrahedron K.toPreAbstractSimplicialComplex) := ⟨⟨t, ht, htc⟩⟩
  exact ⟨K.tetrahedronGraph_preconnected_of_links hpure hconn.preconnected hlinks⟩

variable [FiniteDimensional ℝ E]

/-- Connectedness of the actual finite carrier and its actual small
face links constructs the tetrahedron graph's connectedness.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem tetrahedronGraph_connected_of_isConnected
    (hK : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 4)
    (hconn : IsConnected K.space)
    (hlinks : ∀ s ∈ K.faces, s.card < 3 → IsConnected (K.faceLink s).space) :
    (tetrahedronGraph K.toPreAbstractSimplicialComplex).Connected := by
  apply K.tetrahedronGraph_connected_of_links hpure
    (K.connected_edgeGraph_of_isConnected hK hconn)
  intro s hs hsc
  exact ((K.faceLink s).connected_edgeGraph_of_isConnected
    (finite_faceLink_faces hK s) (hlinks s hs hsc)).preconnected

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.VertexTetrahedronAdjacency
section
/-!
# Exact vertex labels for the original tetrahedron graph

Forgetting subtype labels and restricting original face vertices are
inverse, preserve the full face cardinality and preserve every shared
triangle. See Dehn derivation 014.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E)

/-- Literal vertex inclusion is an equivalence on original faces of
each fixed size. Its inverse is the finite subtype restriction.
See Dehn derivation 014. -/
noncomputable def vertexFaceEquiv (n : ℕ) :
    {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n} ≃
      {s : Finset E // s ∈ K.faces ∧ s.card = n} := by
  classical
  let emb : K.vertices ↪ E := Function.Embedding.subtype _
  let f : {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n} →
      {s : Finset E // s ∈ K.faces ∧ s.card = n} := fun s =>
    ⟨s.val.map emb, s.property.1, by simpa only [Finset.card_map] using s.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t h
    exact Subtype.ext (Finset.map_injective emb (congrArg Subtype.val h))
  · intro t
    have hv (x : E) (hx : x ∈ t.val) : x ∈ K.vertices :=
      K.down_closed t.property.1 (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty x)
    let s : Finset K.vertices := t.val.subtype (fun x => x ∈ K.vertices)
    have hmap : s.map emb = t.val := Finset.subtype_map_of_mem hv
    have hs : s ∈ K.vertexAbstractComplex.faces := by
      change s.map emb ∈ K.faces
      rw [hmap]
      exact t.property.1
    have hsc : s.card = n := by
      rw [← Finset.card_map emb, hmap]
      exact t.property.2
    exact ⟨⟨s, hs, hsc⟩, Subtype.ext hmap⟩

/-- The forward equivalence is exactly the original vertex-inclusion
map on finite faces. See Dehn derivation 014. -/
theorem vertexFaceEquiv_map (n : ℕ)
    (s : {s : Finset K.vertices // s ∈ K.vertexAbstractComplex.faces ∧ s.card = n}) :
    (K.vertexFaceEquiv n s).val = s.val.map (Function.Embedding.subtype _) := rfl

/-- The full geometric face is retained by the inverse label map.
See Dehn derivation 014. -/
theorem vertexFaceEquiv_symm_map (n : ℕ)
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = n}) :
    ((K.vertexFaceEquiv n).symm s).val.map (Function.Embedding.subtype _) = s.val :=
  congrArg Subtype.val ((K.vertexFaceEquiv n).apply_symm_apply s)

open Classical in
/-- The inverse equivalence is literally restriction to the actual
vertex subtype, without introducing or discarding any face vertex.
See Dehn derivation 014. -/
theorem vertexFaceEquiv_symm_val (n : ℕ)
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = n}) :
    ((K.vertexFaceEquiv n).symm s).val = s.val.subtype (fun x => x ∈ K.vertices) := by
  apply Finset.map_injective (Function.Embedding.subtype _)
  rw [K.vertexFaceEquiv_symm_map]
  symm
  apply Finset.subtype_map_of_mem
  intro x hx
  exact K.down_closed s.property.1 (Finset.singleton_subset_iff.mpr hx)
    (Finset.singleton_nonempty x)

/-- The actual finite vertex labels retain connectedness of the
original tetrahedron graph through the literal face equivalence.
See Hatcher p. 238 and Dehn derivation 014. -/
theorem vertex_tetrahedronGraph_connected
    (hconn : (tetrahedronGraph K.toPreAbstractSimplicialComplex).Connected) :
    (tetrahedronGraph K.vertexAbstractComplex.toPreAbstractSimplicialComplex).Connected := by
  let e := K.vertexFaceEquiv 4
  let f : tetrahedronGraph K.toPreAbstractSimplicialComplex →g
      tetrahedronGraph K.vertexAbstractComplex.toPreAbstractSimplicialComplex := {
    toFun := e.symm
    map_rel' := by
      intro q r hqr
      obtain ⟨hne, t, htq, htr⟩ := hqr
      refine ⟨fun h => hne (e.symm.injective h), (K.vertexFaceEquiv 3).symm t, ?_, ?_⟩
      · apply Finset.map_subset_map.mp
        change ((K.vertexFaceEquiv 3).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.vertexFaceEquiv 4).symm q).val.map (Function.Embedding.subtype _)
        rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
        exact htq
      · apply Finset.map_subset_map.mp
        change ((K.vertexFaceEquiv 3).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.vertexFaceEquiv 4).symm r).val.map (Function.Embedding.subtype _)
        rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
        exact htr }
  exact hconn.map f e.symm.surjective

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.VertexTriangleIncidence
section
/-!
# Literal vertex labels retain triangle adjacency and coface counts

The existing actual face equivalence preserves each full triangle,
its original edges and their exact coface sets. See Dehn016.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E)

/-- The original face equivalence transports all actual triangle
walks, retaining every shared edge. See Dehn derivation 016. -/
theorem vertex_triangleGraph_connected
    (hconn : (triangleGraph K.toPreAbstractSimplicialComplex).Connected) :
    (triangleGraph K.vertexAbstractComplex.toPreAbstractSimplicialComplex).Connected := by
  let e := K.vertexFaceEquiv 3
  let f : triangleGraph K.toPreAbstractSimplicialComplex →g
      triangleGraph K.vertexAbstractComplex.toPreAbstractSimplicialComplex := {
    toFun := e.symm
    map_rel' := by
      intro q r hqr
      obtain ⟨hne, t, htq, htr⟩ := hqr
      refine ⟨fun h => hne (e.symm.injective h), (K.vertexFaceEquiv 2).symm t, ?_, ?_⟩
      · apply Finset.map_subset_map.mp
        change ((K.vertexFaceEquiv 2).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.vertexFaceEquiv 3).symm q).val.map (Function.Embedding.subtype _)
        rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
        exact htq
      · apply Finset.map_subset_map.mp
        change ((K.vertexFaceEquiv 2).symm t).val.map (Function.Embedding.subtype _) ⊆
          ((K.vertexFaceEquiv 3).symm r).val.map (Function.Embedding.subtype _)
        rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
        exact htr }
  exact hconn.map f e.symm.surjective

/-- The finite triangle cofaces in the original vertex labels count
exactly the geometric triangular cofaces of that same edge.
See Hatcher p. 238 and Dehn derivation 016. -/
theorem triangleCofaces_card_eq_original [Fintype K.vertices]
    (e : Edge K.vertexAbstractComplex.toPreAbstractSimplicialComplex) :
    (triangleCofaces K.vertexAbstractComplex.toPreAbstractSimplicialComplex e).card =
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧
        e.val.map (Function.Embedding.subtype _) ⊆ t}.ncard := by
  classical
  let : DecidableEq K.vertices := Classical.decEq K.vertices
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let emb : K.vertices ↪ E := Function.Embedding.subtype _
  rw [← ncard_coe_finset (triangleCofaces A e)]
  apply ncard_congr (fun t _ => t.val.map emb)
  · intro t ht
    have hsub : e.val ⊆ t.val := (Finset.mem_filter.mp ht).2
    refine ⟨t.property.1, ?_, Finset.map_subset_map.mpr hsub⟩
    simpa only [Finset.card_map] using t.property.2
  · intro q r _ _ hqr
    exact Subtype.ext (Finset.map_injective emb hqr)
  · rintro t ⟨ht, htc, het⟩
    have hv (x : E) (hx : x ∈ t) : x ∈ K.vertices :=
      K.down_closed ht (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
    let b : Finset K.vertices := t.subtype (fun x => x ∈ K.vertices)
    have hbt : b.map emb = t := Finset.subtype_map_of_mem hv
    have hb : b ∈ A.faces := by
      change b.map emb ∈ K.faces
      rw [hbt]
      exact ht
    have hbc : b.card = 3 := by
      calc
        b.card = (b.map emb).card := by rw [Finset.card_map]
        _ = 3 := by rw [hbt]; exact htc
    have heb : e.val ⊆ b := Finset.map_subset_map.mp (hbt.symm ▸ het)
    refine ⟨⟨b, hb, hbc⟩, ?_, hbt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heb⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.VertexCycleConstancy
section
/-!
# Original cycle coefficients agree through the full vertex link

The two actual triangular cofaces of each shared edge give equality
of cycle coefficients. Complete vertex-link walks then propagate that
equality only through the original cofaces of the same central vertex.
No connectedness of the whole boundary is assumed. See Dehn018 and
Hatcher pp. 235--239.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} [Fintype ι] (A : PreAbstractSimplicialComplex ι)

open Classical in
/-- A shared actual edge equates the two cycle coefficients.
The equality case is included. See Dehn derivation 018. -/
theorem boundary2_ker_coordinates_of_common_edge
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card ≤ 2)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (edgeCoboundary A).dualMap c = 0)
    (e : Edge A) (q r : Triangle A) (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  by_cases hqr : q = r
  · rw [hqr]
  · have hpair := triangleCofaces_eq_pair_of_distinct A hcofaces e q r hqr heq her
    have hz : (edgeCoboundary A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [boundary2_single_eq_sum_coordinates, hpair, Finset.sum_pair hqr] at hz
    exact CharTwo.add_eq_zero.mp hz

end PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]

local notation "L" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex

open Classical in
/-- Original cycle coefficients are constant on the entire triangular
coface set of one original vertex. Only its full link is used.
See Dehn derivation 018. -/
theorem boundary2_ker_coordinates_of_common_vertex
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hcofaces : ∀ e : Edge L, (triangleCofaces L e).card ≤ 2)
    (p : K.vertices)
    (hlink : (K.faceLink {p.val}).vertexAbstractComplex.edgeGraph.Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle L → ZMod 2))
    (hc : (edgeCoboundary L).dualMap c = 0)
    (q r : Triangle L) (hpq : p ∈ q.val) (hpr : p ∈ r.val) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  classical
  let a : Triangle K.toPreAbstractSimplicialComplex → ZMod 2 :=
    fun t => c (Pi.single ((K.vertexFaceEquiv 3).symm t) 1)
  have hnext (w : (K.faceLink {p.val}).vertices)
      (u z : Triangle K.toPreAbstractSimplicialComplex)
      (hwu : insert w.val {p.val} ⊆ u.val)
      (hwz : insert w.val {p.val} ⊆ z.val) : a u = a z := by
    have hwface : insert w.val {p.val} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert w.val {p.val} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.faceLink_vertices_subset {p.val} w.property).2, Finset.card_singleton]
    let e : Edge K.toPreAbstractSimplicialComplex := ⟨insert w.val {p.val}, hwface, hwc⟩
    have heu : ((K.vertexFaceEquiv 2).symm e).val ⊆
        ((K.vertexFaceEquiv 3).symm u).val := by
      apply Finset.map_subset_map.mp
      change ((K.vertexFaceEquiv 2).symm e).val.map (Function.Embedding.subtype _) ⊆
        ((K.vertexFaceEquiv 3).symm u).val.map (Function.Embedding.subtype _)
      rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
      exact hwu
    have hez : ((K.vertexFaceEquiv 2).symm e).val ⊆
        ((K.vertexFaceEquiv 3).symm z).val := by
      apply Finset.map_subset_map.mp
      change ((K.vertexFaceEquiv 2).symm e).val.map (Function.Embedding.subtype _) ⊆
        ((K.vertexFaceEquiv 3).symm z).val.map (Function.Embedding.subtype _)
      rw [K.vertexFaceEquiv_symm_map, K.vertexFaceEquiv_symm_map]
      exact hwz
    have hcoef := boundary2_ker_coordinates_of_common_edge L hcofaces c hc
      ((K.vertexFaceEquiv 2).symm e) ((K.vertexFaceEquiv 3).symm u)
      ((K.vertexFaceEquiv 3).symm z) heu hez
    change c (Pi.single ((K.vertexFaceEquiv 3).symm u) 1) =
      c (Pi.single ((K.vertexFaceEquiv 3).symm z) 1)
    convert hcoef using 1
    · congr 1
      funext i
      by_cases hi : i = (K.vertexFaceEquiv 3).symm u <;> simp [hi]
    · congr 1
      funext i
      by_cases hi : i = (K.vertexFaceEquiv 3).symm z <;> simp [hi]
  have hq : {p.val} ⊆ (K.vertexFaceEquiv 3 q).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨p, hpq, rfl⟩
  have hr : {p.val} ⊆ (K.vertexFaceEquiv 3 r).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨p, hpr, rfl⟩
  have h := K.triangle_coface_constancy_of_link a hpure (s := {p.val})
    (by simp) hlink hnext (K.vertexFaceEquiv 3 q) (K.vertexFaceEquiv 3 r) hq hr
  simpa only [a, Equiv.symm_apply_apply] using h

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.FiniteChainCoordinates
section
/-!
# Actual finite coordinates identify chains with their coefficient functions

The standard coordinate basis gives an explicit linear equivalence
with the dual. Evaluation uses the original single-coordinate vector.
See Dehn derivation 018 and Hatcher pp. 104--107 and 189--190.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable (κ : Type*) [Finite κ]

/-- The fixed original coordinate basis gives the actual coefficient
chain, including the empty-index case. See Dehn derivation 018. -/
noncomputable def coordinateChainEquiv :
    (κ → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (κ → ZMod 2) := by
  classical
  exact (Pi.basisFun (ZMod 2) κ).toDualEquiv

open Classical in
/-- The coefficient at an original index is retained literally.
See Dehn derivation 018. -/
theorem coordinateChainEquiv_single (f : κ → ZMod 2) (q : κ) :
    coordinateChainEquiv κ f (Pi.single q 1) = f q := by
  change (Pi.basisFun (ZMod 2) κ).toDual f (Pi.single q 1) = f q
  simpa only [Pi.basisFun_apply, Pi.basisFun_repr] using
    (Pi.basisFun (ZMod 2) κ).toDual_apply_left f q

open Classical in
/-- The inverse reads precisely the original single-coordinate value.
See Dehn derivation 018. -/
theorem coordinateChainEquiv_symm_apply
    (c : Module.Dual (ZMod 2) (κ → ZMod 2)) (q : κ) :
    (coordinateChainEquiv κ).symm c q = c (Pi.single q 1) := by
  have h := coordinateChainEquiv_single κ ((coordinateChainEquiv κ).symm c) q
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

open Classical in
/-- Equality at every actual finite coordinate determines the whole
chain. No support truncation is used. See Dehn derivation 018. -/
theorem chain_eq_of_single
    (c d : Module.Dual (ZMod 2) (κ → ZMod 2))
    (h : ∀ q : κ, c (Pi.single q 1) = d (Pi.single q 1)) : c = d := by
  apply (Pi.basisFun (ZMod 2) κ).ext
  intro q
  simpa only [Pi.basisFun_apply] using h q

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.VertexPotentialCycles
section
/-!
# Vertex potentials give actual triangle cycles

A closed vertex potential is constant on every original simplex.
The two cofaces of each original edge therefore cancel in the chain
whose triangle coefficient is its potential value. See Dehn018 and
Hatcher pp. 104--107 and 235--239.
-/

set_option autoImplicit false

namespace PreAbstractSimplicialComplex.ModTwoCochains

variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)

/-- Zero original edge incidence equates the potential values at
any two vertices of one original face. See Dehn derivation 018. -/
theorem vertex_potential_eq_on_face (a : ι → ZMod 2)
    (ha : vertexCoboundary A a = 0) {s : Finset ι} (hs : s ∈ A.faces)
    {u v : ι} (hu : u ∈ s) (hv : v ∈ s) : a u = a v := by
  classical
  by_cases huv : u = v
  · rw [huv]
  · have hface := pair_mem_faces A hs hu hv
    have hz := congrFun ha (pairEdge A u v hface huv)
    rw [vertexCoboundary_pair] at hz
    exact CharTwo.add_eq_zero.mp hz

variable [Fintype ι]

/-- The full original two-coface formula makes the chosen triangle
potential coefficients an actual cycle. See Dehn derivation 018. -/
theorem vertex_potential_triangle_cycle
    (hcofaces : ∀ e : Edge A, (triangleCofaces A e).card = 2)
    (v : Triangle A → ι) (hv : ∀ t, v t ∈ t.val)
    (a : ι → ZMod 2) (ha : vertexCoboundary A a = 0) :
    (edgeCoboundary A).dualMap
      (coordinateChainEquiv (Triangle A) (fun t => a (v t))) = 0 := by
  classical
  have hcoordinate (q : Triangle A) :
      coordinateChainEquiv (Triangle A) (fun t => a (v t)) (Pi.single q 1) = a (v q) := by
    convert coordinateChainEquiv_single (Triangle A) (fun t => a (v t)) q using 1
    congr 1
    funext t
    by_cases ht : t = q <;> simp [ht]
  apply (Pi.basisFun (ZMod 2) (Edge A)).ext
  intro e
  rw [Pi.basisFun_apply]
  change (edgeCoboundary A).dualMap
    (coordinateChainEquiv (Triangle A) (fun t => a (v t))) (Pi.single e 1) = 0
  obtain ⟨q, r, hqr, hpair⟩ := Finset.card_eq_two.mp (hcofaces e)
  have heq : e.val ⊆ q.val := (Finset.mem_filter.mp
    (show q ∈ triangleCofaces A e by rw [hpair]; simp)).2
  have her : e.val ⊆ r.val := (Finset.mem_filter.mp
    (show r ∈ triangleCofaces A e by rw [hpair]; simp)).2
  obtain ⟨p, hpe⟩ := Finset.card_pos.mp (show 0 < e.val.card by rw [e.property.2]; decide)
  rw [boundary2_single_eq_sum_coordinates, hpair, Finset.sum_pair hqr,
    hcoordinate, hcoordinate]
  rw [vertex_potential_eq_on_face A a ha q.property.1 (hv q) (heq hpe),
    vertex_potential_eq_on_face A a ha r.property.1 (hv r) (her hpe)]
  exact CharTwo.add_self_eq_zero (a p)

end PreAbstractSimplicialComplex.ModTwoCochains
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.BoundaryTopCycleEquiv
section
/-!
# Top cycles of the entire original boundary and closed vertex potentials

Fixed original incident triangles and vertices give inverse linear maps.
Complete vertex links prove the needed local coefficient agreement.
The whole boundary may be disconnected. See Dehn derivation 018 and
Hatcher pp. 235--239.
-/

set_option autoImplicit false

open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]

local notation "L" => K.vertexAbstractComplex.toPreAbstractSimplicialComplex

open Classical in
/-- Actual triangular purity, two-coface incidence and full vertex
links identify the two entire kernels without a connectedness premise.
See Dehn derivation 018. -/
noncomputable def boundaryTopCycleEquiv
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hcofaces : ∀ e : Edge L, (triangleCofaces L e).card = 2)
    (hlinks : ∀ p : K.vertices,
      (K.faceLink {p.val}).vertexAbstractComplex.edgeGraph.Preconnected) :
    LinearMap.ker (vertexCoboundary L) ≃ₗ[ZMod 2]
      LinearMap.ker (edgeCoboundary L).dualMap := by
  classical
  have hface (s : Finset K.vertices) (hs : s ∈ K.vertexAbstractComplex.faces) :
      ∃ q : Triangle L, s ⊆ q.val := by
    obtain ⟨q, hq, hsq, hqc⟩ := hpure _ hs
    let qg : Triangle K.toPreAbstractSimplicialComplex := ⟨q, hq, hqc⟩
    refine ⟨(K.vertexFaceEquiv 3).symm qg, ?_⟩
    apply Finset.map_subset_map.mp
    change s.map (Function.Embedding.subtype _) ⊆
      ((K.vertexFaceEquiv 3).symm qg).val.map (Function.Embedding.subtype _)
    rw [K.vertexFaceEquiv_symm_map]
    exact hsq
  have htriangle (p : K.vertices) : ∃ q : Triangle L, p ∈ q.val := by
    obtain ⟨q, hq⟩ := hface {p} (K.vertexAbstractComplex.singleton_mem p)
    exact ⟨q, hq (Finset.mem_singleton_self p)⟩
  choose t ht using htriangle
  have hvertex (q : Triangle L) : ∃ p : K.vertices, p ∈ q.val :=
    Finset.card_pos.mp (by rw [q.property.2]; decide)
  choose v hv using hvertex
  have hcoordinate (b : Triangle L → ZMod 2) (q : Triangle L) :
      coordinateChainEquiv (Triangle L) b (Pi.single q 1) = b q := by
    convert coordinateChainEquiv_single (Triangle L) b q using 1
    congr 1
    funext s
    by_cases hs : s = q <;> simp [hs]
  have hforward (a : LinearMap.ker (vertexCoboundary L)) :
      (edgeCoboundary L).dualMap
        (coordinateChainEquiv (Triangle L) (fun q => a.val (v q))) = 0 :=
    vertex_potential_triangle_cycle L hcofaces v hv a.val a.property
  have hreverse (c : LinearMap.ker (edgeCoboundary L).dualMap) :
      vertexCoboundary L (fun p => c.val (Pi.single (t p) 1)) = 0 := by
    funext e
    rw [vertexCoboundary_apply]
    obtain ⟨u, w, huw, he⟩ := Finset.card_eq_two.mp e.property.2
    obtain ⟨q, heq⟩ := hface e.val e.property.1
    have huq : u ∈ q.val := heq (by rw [he]; simp)
    have hwq : w ∈ q.val := heq (by rw [he]; simp)
    have hu := K.boundary2_ker_coordinates_of_common_vertex hpure
      (fun e => (hcofaces e).le) u (hlinks u) c.val c.property (t u) q (ht u) huq
    have hw := K.boundary2_ker_coordinates_of_common_vertex hpure
      (fun e => (hcofaces e).le) w (hlinks w) c.val c.property (t w) q (ht w) hwq
    rw [he, Finset.sum_pair huw, hu, hw]
    exact CharTwo.add_self_eq_zero (c.val (Pi.single q 1))
  refine {
    toFun := fun a => ⟨coordinateChainEquiv (Triangle L) (fun q => a.val (v q)), hforward a⟩
    invFun := fun c => ⟨fun p => c.val (Pi.single (t p) 1), hreverse c⟩
    left_inv := by
      intro a
      apply Subtype.ext
      funext p
      change coordinateChainEquiv (Triangle L) (fun q => a.val (v q))
        (Pi.single (t p) 1) = a.val p
      rw [hcoordinate]
      exact vertex_potential_eq_on_face L a.val a.property (t p).property.1 (hv (t p)) (ht p)
    right_inv := by
      intro c
      apply Subtype.ext
      apply (Pi.basisFun (ZMod 2) (Triangle L)).ext
      intro q
      rw [Pi.basisFun_apply]
      change coordinateChainEquiv (Triangle L)
        (fun s => c.val (Pi.single (t (v s)) 1)) (Pi.single q 1) =
          c.val (Pi.single q 1)
      rw [hcoordinate]
      exact K.boundary2_ker_coordinates_of_common_vertex hpure
        (fun e => (hcofaces e).le) (v q) (hlinks (v q)) c.val c.property
        (t (v q)) q (ht (v q)) (hv q)
    map_add' := by
      intro a b
      apply Subtype.ext
      exact (coordinateChainEquiv (Triangle L)).map_add
        (fun q => a.val (v q)) (fun q => b.val (v q))
    map_smul' := by
      intro r a
      apply Subtype.ext
      exact (coordinateChainEquiv (Triangle L)).map_smul r (fun q => a.val (v q)) }

/-- Both whole-boundary kernels have the same finite dimension,
including all components at once. See Dehn derivation 018. -/
theorem finrank_boundary2_ker_eq_vertex_ker
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (hcofaces : ∀ e : Edge L, (triangleCofaces L e).card = 2)
    (hlinks : ∀ p : K.vertices,
      (K.faceLink {p.val}).vertexAbstractComplex.edgeGraph.Preconnected) :
    Module.finrank (ZMod 2) (LinearMap.ker (edgeCoboundary L).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (vertexCoboundary L)) :=
  (K.boundaryTopCycleEquiv hpure hcofaces hlinks).finrank_eq.symm

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.OriginalBoundaryHomeomorph
section
/-!
# The literal original frontier in a marked finite model

Restrict the given model and its inverse to the complete marked
boundary. The boundary identification is constructed from the
literal membership criterion. See PrimeReduction006, section1.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76

/-- The original model restricts to a homeomorphism of its entire
boundary mark with the original frontier, with both literal map
formulas retained. See PrimeReduction006, section1. -/
theorem exists_original_boundary_homeomorph
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {R : Set X} {A T : Set E} (hAT : A ⊆ T) (hFR : frontier R ⊆ R)
    (H : R ≃ₜ T) (g : E → R)
    (hg : ∀ z : T, (g z : X) = (H.symm z : X))
    (hboundary : ∀ z ∈ T, (g z : X) ∈ frontier R ↔ z ∈ A) :
    ∃ HB : A ≃ₜ frontier R,
      (∀ z : A, (HB z : X) = (g z : X)) ∧
      ∀ x : frontier R, (HB.symm x : E) = (H ⟨x, hFR x.property⟩ : E) := by
  have hgm (x : R) : g (H x) = x := by
    apply Subtype.ext
    rw [hg (H x), H.symm_apply_apply]
  let f : A → frontier R := fun z =>
    ⟨H.symm (Set.inclusion hAT z), by
      rw [← hg (Set.inclusion hAT z)]
      exact (hboundary z (hAT z.property)).mpr z.property⟩
  let k : frontier R → A := fun x =>
    ⟨H ⟨x, hFR x.property⟩, by
      apply (hboundary _ (H ⟨x, hFR x.property⟩).property).mp
      rw [hgm]
      exact x.property⟩
  let HB : A ≃ₜ frontier R :=
    { toFun := f
      invFun := k
      left_inv := by
        intro z
        apply Subtype.ext
        change (H (H.symm (Set.inclusion hAT z)) : E) = (z : E)
        exact congrArg (fun y : T => (y : E)) (H.apply_symm_apply (Set.inclusion hAT z))
      right_inv := by
        intro x
        apply Subtype.ext
        change (H.symm (H ⟨x, hFR x.property⟩) : X) = (x : X)
        exact congrArg (fun y : R => (y : X)) (H.symm_apply_apply ⟨x, hFR x.property⟩)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp
          (H.symm.continuous.comp (continuous_inclusion hAT))
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp
          (H.continuous.comp (continuous_inclusion hFR)) }
  exact ⟨HB, fun z => (hg (Set.inclusion hAT z)).symm, fun _ => rfl⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FullSimplexBasis
section
/-!
# Affine bases supplied by full-dimensional finite simplices

An independent finite set of the ambient dimension plus one is an
affine basis, retaining its original vertex labels. See Cairns 1940,
pp. 804--806 and M76 derivation 69.
-/

set_option autoImplicit false

open Set Affine

namespace AffineIndependent

variable {𝕜 E P : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AffineSpace E P] [FiniteDimensional 𝕜 E] {s : Finset P}

/-- A full-dimensional independent finite set gives an affine
basis indexed by its original vertices. See Cairns pp. 804--806
and M76 derivation 69. -/
noncomputable def affineBasisOfCard (hs : AffineIndependent 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) : AffineBasis s 𝕜 P where
  toFun := Subtype.val
  ind' := hs
  tot' := hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hcard)

/-- The full-simplex basis uses the original point of each
vertex subtype. See Cairns pp. 804--806 and M76 derivation 69. -/
@[simp] theorem affineBasisOfCard_apply (hs : AffineIndependent 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) (i : s) :
    hs.affineBasisOfCard hcard i = (i : P) := rfl

/-- The range of the full-simplex basis is the original finite
vertex set. See Cairns pp. 804--806 and M76 derivation 69. -/
@[simp] theorem range_affineBasisOfCard (hs : AffineIndependent 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) :
    range (hs.affineBasisOfCard hcard) = (s : Set P) := Subtype.range_coe

end AffineIndependent
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.ReplacedSimplexCoordinates
section
/-!
# Coordinates after replacing one simplex vertex

Explicit barycentric weights describe the hull after changing one
vertex of a full affine basis. This supports the paired-facet
coverage argument for Cairns 1940, pp. 804--806; see M76 derivation 68.
-/

set_option autoImplicit false

open Set

namespace AffineBasis

variable {ι E : Type*} [Finite ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

/-- Nonnegative replacement weights put a point in the convex
hull after one vertex is changed. The distinguished coordinate
of the new vertex must be nonzero. See Cairns pp. 804--806 and
M76 derivation 68. -/
theorem mem_convexHull_update_of_coord (b : AffineBasis ι ℝ E) (i : ι) (q y : E)
    (hqi : b.coord i q ≠ 0) (hc : 0 ≤ b.coord i y / b.coord i q)
    (hw : ∀ j, j ≠ i → 0 ≤ b.coord j y - (b.coord i y / b.coord i q) * b.coord j q) :
    y ∈ convexHull ℝ (range (Function.update b i q)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let c := b.coord i y / b.coord i q
  let d : ι → ℝ := fun j => b.coord j y - c * b.coord j q
  have hdi : d i = 0 := by
    dsimp only [d, c]
    rw [div_mul_cancel₀ _ hqi, sub_self]
  let w : ι → ℝ := fun j => d j + if j = i then c else 0
  have hsumd : ∑ j, d j = 1 - c := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
  have hsumw : ∑ j, w j = 1 := by
    simp only [w, Finset.sum_add_distrib, hsumd, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [w, hdi, ite_true, zero_add] using hc
    · simpa only [w, if_neg hji, add_zero] using hw j hji
  have he (j : ι) : w j • Function.update b i q j =
      d j • b j + if j = i then c • q else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [w, hdi, ite_true, zero_add, zero_smul, Function.update_self]
    · simp only [w, if_neg hji, add_zero, Function.update_of_ne hji]
  have hsum : ∑ j, w j • Function.update b i q j = y := by
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [d, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      b.linear_combination_coord_eq_self, sub_add_cancel]
  exact mem_convexHull_of_exists_fintype w (Function.update b i q) hw0 hsumw
    (fun j => mem_range_self j) hsum

end AffineBasis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexFacetNeighborhood
section
/-!
# Neighborhoods covered by simplices on opposite sides of a facet

Barycentric coordinates and the replacement formula give an ambient
neighborhood at every relative-interior point of the shared facet.
See Cairns 1940, pp. 804--806 and M76 derivation 68.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace AffineBasis

variable {ι E : Type*} [Finite ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Opposite simplices cover a neighborhood of a point whose
common-facet coordinates are all strictly positive. See Cairns
pp. 804--806 and M76 derivation 68. -/
theorem mem_interior_union_convexHull_update (b : AffineBasis ι ℝ E) (i : ι) (q x : E)
    (hqi : b.coord i q < 0) (hxi : b.coord i x = 0)
    (hx : ∀ j, j ≠ i → 0 < b.coord j x) :
    x ∈ interior (convexHull ℝ (range b) ∪ convexHull ℝ (range (Function.update b i q))) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional
  let V : Set E := {y | ∀ j ∈ Finset.univ.erase i,
    0 < b.coord j y ∧ 0 < b.coord j y - (b.coord i y / b.coord i q) * b.coord j q}
  have hcoord (j : ι) : Continuous (b.coord j) := continuous_barycentric_coord b j
  have hV : IsOpen V := by
    have he : V = ⋂ j ∈ Finset.univ.erase i, {y |
        0 < b.coord j y ∧ 0 < b.coord j y - (b.coord i y / b.coord i q) * b.coord j q} := by
      ext y
      simp only [V, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_biInter_finset (fun j _ =>
      (isOpen_lt continuous_const (hcoord j)).inter
        (isOpen_lt continuous_const ((hcoord j).sub
          (((hcoord i).div_const _).mul_const _))))
  have hxV : x ∈ V := by
    intro j hj
    have hjpos := hx j (Finset.ne_of_mem_erase hj)
    simpa only [hxi, zero_div, zero_mul, sub_zero] using And.intro hjpos hjpos
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hV.mem_nhds hxV)
  intro y hy
  by_cases hiy : 0 ≤ b.coord i y
  · left
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases hji : j = i
    · simpa only [hji] using hiy
    · exact (hy j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).1.le
  · right
    apply b.mem_convexHull_update_of_coord i q y hqi.ne
      (div_nonneg_of_nonpos (not_le.mp hiy).le hqi.le)
    intro j hji
    exact (hy j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).2.le

end AffineBasis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexOppositeApices
section
/-!
# Opposite apices at an embedded common facet

Two full simplices meeting only on their shared facet have their
apices on opposite sides. Their union therefore contains a neighborhood
at each point with strictly positive facet coordinates. See Cairns
1940, pp. 804--806 and M76 derivation 68.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace AffineBasis

variable {ι E : Type*} [Finite ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement spanning the ambient affine space cannot have
zero coordinate in the replaced direction. See Cairns pp. 804--806
and M76 derivation 68. -/
theorem coord_ne_zero_of_affineSpan_update_eq_top (b : AffineBasis ι ℝ E)
    (i : ι) (q : E) (hfull : affineSpan ℝ (range (Function.update b i q)) = ⊤) :
    b.coord i q ≠ 0 := by
  intro hzero
  let S := affineSpan ℝ (b '' {j | j ≠ i})
  have hq : q ∈ S := (b.mem_affineSpan_image_iff_coord_eq_zero _ q).mpr (by
    intro j hj
    have hji : j = i := by simpa using hj
    simpa only [hji] using hzero)
  have hspan : affineSpan ℝ (range (Function.update b i q)) ≤ S := by
    apply affineSpan_le.mpr
    rintro _ ⟨j, rfl⟩
    change Function.update b i q j ∈ S
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hq
    · rw [Function.update_of_ne hji]
      exact subset_affineSpan ℝ _ (mem_image_of_mem b hji)
  have hbi : b i ∈ S := hspan (by rw [hfull]; trivial)
  have hz := b.coord_eq_zero_of_mem_affineSpan_image (s := {j | j ≠ i})
    (i := i) (by simp) hbi
  simp at hz

/-- Exact intersection on the common hyperplane forces the
second apex to the negative side. See Cairns pp. 804--806 and
M76 derivation 68. -/
theorem coord_neg_of_common_facet_intersection (b : AffineBasis ι ℝ E)
    (i : ι) (q x : E) (hqi : b.coord i q ≠ 0)
    (hxi : b.coord i x = 0) (hx : ∀ j, j ≠ i → 0 < b.coord j x)
    (hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0) :
    b.coord i q < 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℝ E := b.finiteDimensional
  rcases lt_or_gt_of_ne hqi with hneg | hpos
  · exact hneg
  exfalso
  let V : Set ℝ := {t | ∀ j ∈ Finset.univ.erase i,
    0 < b.coord j (AffineMap.lineMap x q t)}
  have hV : IsOpen V := by
    have he : V = ⋂ j ∈ Finset.univ.erase i,
        {t | 0 < b.coord j (AffineMap.lineMap x q t)} := by
      ext t
      simp only [V, mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isOpen_biInter_finset (fun j _ => isOpen_lt continuous_const
      ((continuous_barycentric_coord b j).comp AffineMap.lineMap_continuous))
  have hzV : 0 ∈ V := by
    intro j hj
    simpa only [AffineMap.lineMap_apply_zero] using hx j (Finset.ne_of_mem_erase hj)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzV)
  let t : ℝ := min (δ / 2) (1 / 2)
  have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have ht1 : t ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have htV : t ∈ V := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht] using htδ)
  let y := AffineMap.lineMap x q t
  have hyi : b.coord i y = t * b.coord i q := by
    change b.coord i (AffineMap.lineMap x q t) = _
    rw [AffineMap.apply_lineMap]
    simp only [hxi, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul]
  have hyold : y ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases hji : j = i
    · subst j
      exact hyi ▸ (mul_pos ht hpos).le
    · exact (htV j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)).le
  have hxnew : x ∈ convexHull ℝ (range (Function.update b i q)) := by
    apply b.mem_convexHull_update_of_coord i q x hqi
    · simp only [hxi, zero_div, le_refl]
    · intro j hji
      simpa only [hxi, zero_div, zero_mul, sub_zero] using (hx j hji).le
  have hqnew : q ∈ convexHull ℝ (range (Function.update b i q)) :=
    subset_convexHull ℝ _ ⟨i, Function.update_self i q b⟩
  have hynew : y ∈ convexHull ℝ (range (Function.update b i q)) :=
    (convex_convexHull ℝ _).lineMap_mem hxnew hqnew ⟨ht.le, ht1⟩
  have hz := hinter y ⟨hyold, hynew⟩
  rw [hyi] at hz
  exact (mul_pos ht hpos).ne' hz

/-- Full-dimensional embedded simplices with a common facet
cover its relative interior by ambient neighborhoods. See Cairns
pp. 804--806 and M76 derivation 68. -/
theorem mem_interior_union_of_common_facet_intersection (b : AffineBasis ι ℝ E)
    (i : ι) (q x : E) (hfull : affineSpan ℝ (range (Function.update b i q)) = ⊤)
    (hxi : b.coord i x = 0) (hx : ∀ j, j ≠ i → 0 < b.coord j x)
    (hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0) :
    x ∈ interior (convexHull ℝ (range b) ∪
      convexHull ℝ (range (Function.update b i q))) :=
  b.mem_interior_union_convexHull_update i q x
    (b.coord_neg_of_common_facet_intersection i q x
      (b.coord_ne_zero_of_affineSpan_update_eq_top i q hfull) hxi hx hinter) hxi hx

end AffineBasis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexRelativeInteriorCoordinates
section
/-!
# Positive coordinates on a face's relative interior

Moving a short distance away from a face vertex proves strict
positivity of its barycentric coordinate at every intrinsic-interior
point. See Cairns 1940, pp. 804--806 and M76 derivation 68.
-/

set_option autoImplicit false

open Set

namespace AffineBasis

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every coordinate belonging to a face is positive at its
intrinsic-interior points. See Cairns pp. 804--806 and M76
derivation 68. -/
theorem coord_pos_of_mem_intrinsicInterior_convexHull_image (b : AffineBasis ι ℝ E)
    {s : Set ι} {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (b '' s)))
    {j : ι} (hj : j ∈ s) : 0 < b.coord j x := by
  have hxC := intrinsicInterior_subset hx
  have hjC := subset_convexHull ℝ (b '' s) (mem_image_of_mem b hj)
  have hnonneg := ((b.mem_convexHull_image_iff_coord s x).mp hxC).1 j
  by_contra hpos
  have hzero : b.coord j x = 0 := le_antisymm (not_lt.mp hpos) hnonneg
  have hl : x - b j ∈ (affineSpan ℝ (convexHull ℝ (b '' s))).direction :=
    (affineSpan ℝ _).vsub_mem_direction (subset_affineSpan ℝ _ hxC)
      (subset_affineSpan ℝ _ hjC)
  obtain ⟨r, hr, hmove⟩ := Set.exists_pos_smul_add_mem_of_intrinsicInterior hx hl
  have hmove0 := ((b.mem_convexHull_image_iff_coord s _).mp hmove).1 j
  have he : b.coord j (r • (x - b j) + x) = -r := by
    change b.coord j (r • (x -ᵥ b j) +ᵥ x) = -r
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub, hzero, b.coord_apply_eq]
    simp
  rw [he] at hmove0
  linarith

/-- Full-simplex intrinsic interior is ambient interior.
See Cairns pp. 804--806 and M76 derivation 68. -/
theorem mem_interior_convexHull_of_mem_intrinsicInterior (b : AffineBasis ι ℝ E)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range b))) :
    x ∈ interior (convexHull ℝ (range b)) := by
  rw [b.interior_convexHull]
  intro j
  exact b.coord_pos_of_mem_intrinsicInterior_convexHull_image
    (s := univ) (by simpa using hx) (mem_univ j)

end AffineBasis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialFacetInterior
section
/-!
# Interior points of full faces and paired facets

The complex intersection law supplies opposite apices at every shared
facet of two distinct full-dimensional simplices. See Cairns 1940,
pp. 804--806 and M76 derivation 69.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Intrinsic-interior points of a full face are interior points
of the carrier. See Cairns pp. 804--806 and M76 derivation 69. -/
theorem mem_interior_space_of_full_face (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = Module.finrank ℝ E + 1)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    x ∈ interior K.space := by
  let b := (K.indep hs).affineBasisOfCard hcard
  have h : x ∈ interior (convexHull ℝ (range b)) :=
    b.mem_interior_convexHull_of_mem_intrinsicInterior (by simpa [b] using hx)
  exact interior_mono (by simpa [b] using K.convexHull_subset_space hs) h

/-- The relative interior of a common facet of two distinct
full cofaces lies in the ambient interior of their union.
See Cairns pp. 804--806 and M76 derivations 69, 258. -/
theorem mem_interior_union_of_paired_facet (K : SimplicialComplex ℝ E)
    {f t u : Finset E} (hfcard : f.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hft : f ⊆ t) (hfu : f ⊆ u) (htu : t ≠ u)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set E))) :
    x ∈ interior (convexHull ℝ (t : Set E) ∪ convexHull ℝ (u : Set E)) := by
  classical
  obtain ⟨p, hpf, hpt⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hft (show f.card + 1 = t.card by omega))
  obtain ⟨q, hqf, hqu⟩ := Finset.exists_eq_insert_iff.mpr
    (And.intro hfu (show f.card + 1 = u.card by omega))
  have hpq : p ≠ q := by
    intro he
    apply htu
    rw [← hpt, ← hqu, he]
  have hpmem : p ∈ t := by rw [← hpt]; exact Finset.mem_insert_self p f
  let i : t := ⟨p, hpmem⟩
  let b := (K.indep ht).affineBasisOfCard htcard
  have hfimage : b '' {j : t | j ≠ i} = (f : Set E) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      change (j : E) ∈ f
      have hjp : (j : E) ≠ p := fun he => hj (Subtype.ext he)
      have hjt := (Finset.ext_iff.mp hpt (j : E)).mpr j.property
      exact (Finset.mem_insert.mp hjt).resolve_left hjp
    · intro hy
      refine ⟨⟨y, hft hy⟩, ?_, rfl⟩
      intro he
      have he' : y = p := congrArg Subtype.val he
      exact hpf (he' ▸ (show y ∈ f from hy))
  have hrange : range b = (t : Set E) := (K.indep ht).range_affineBasisOfCard htcard
  have hrangeq : range (Function.update b i q) = (u : Set E) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hji : j = i
      · subst j
        rw [Function.update_self, ← hqu]
        exact Finset.mem_insert_self q f
      · rw [Function.update_of_ne hji]
        have hjf : b j ∈ (f : Set E) := by
          rw [← hfimage]
          exact mem_image_of_mem b hji
        exact hfu hjf
    · intro hy
      rw [← hqu] at hy
      rcases Finset.mem_insert.mp hy with he | hyf
      · exact ⟨i, by simpa only [Function.update_self] using he.symm⟩
      · change y ∈ (f : Set E) at hyf
        rw [← hfimage] at hyf
        obtain ⟨j, hj, rfl⟩ := hyf
        exact ⟨j, Function.update_of_ne hj q b⟩
  have hfull : affineSpan ℝ (range (Function.update b i q)) = ⊤ := by
    rw [hrangeq]
    simpa using ((K.indep hu).affineBasisOfCard hucard).tot
  have hximage : x ∈ intrinsicInterior ℝ (convexHull ℝ (b '' {j : t | j ≠ i})) := by
    rw [hfimage]
    exact hx
  have hxi : b.coord i x = 0 := b.coord_eq_zero_of_mem_affineSpan_image
    (s := {j : t | j ≠ i}) (by simp)
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset hximage))
  have hxpos : ∀ j, j ≠ i → 0 < b.coord j x := fun j hj =>
    b.coord_pos_of_mem_intrinsicInterior_convexHull_image hximage hj
  have htuinter : t ∩ u = f := by
    ext y
    simp only [← hpt, ← hqu, Finset.mem_inter, Finset.mem_insert]
    aesop
  have hinter : ∀ y ∈ convexHull ℝ (range b) ∩
      convexHull ℝ (range (Function.update b i q)), b.coord i y = 0 := by
    intro y hy
    rw [hrange, hrangeq] at hy
    have hyf := K.inter_subset_convexHull ht hu hy
    rw [← Finset.coe_inter, htuinter, ← hfimage] at hyf
    exact b.coord_eq_zero_of_mem_affineSpan_image (s := {j : t | j ≠ i}) (by simp)
      (convexHull_subset_affineSpan _ hyf)
  have hxint := b.mem_interior_union_of_common_facet_intersection i q x hfull hxi hxpos hinter
  rw [hrange, hrangeq] at hxint
  exact hxint

/-- The relative interior of a facet with two distinct full
cofaces is contained in the carrier's ambient interior. See
Cairns pp. 804--806 and M76 derivation 69. -/
theorem mem_interior_space_of_paired_facet (K : SimplicialComplex ℝ E)
    {f t u : Finset E} (hfcard : f.card = Module.finrank ℝ E)
    (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (htcard : t.card = Module.finrank ℝ E + 1)
    (hucard : u.card = Module.finrank ℝ E + 1)
    (hft : f ⊆ t) (hfu : f ⊆ u) (htu : t ≠ u)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set E))) :
    x ∈ interior K.space :=
  interior_mono (union_subset (K.convexHull_subset_space ht)
    (K.convexHull_subset_space hu))
      (K.mem_interior_union_of_paired_facet hfcard ht hu htcard hucard hft hfu htu hx)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineIntrinsicFrontier
section
/-!
# Intrinsic frontiers under affine embeddings of the span

An affine map injective on the affine span preserves the intrinsic
frontier in finite dimension. Global injectivity is unnecessary for
barycentric synthesis. See Cairns 1940, pp. 803--805 and M76 derivation 64.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Injectivity on the affine span suffices to transport an
intrinsic frontier through an affine map. See Cairns pp. 803--805
and M76 derivation 64. -/
theorem intrinsicFrontier_image_of_injOn (f : E →ᵃ[ℝ] F) (s : Set E)
    (hf : InjOn f (affineSpan ℝ s)) :
    intrinsicFrontier ℝ (f '' s) = f '' intrinsicFrontier ℝ s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  let A := affineSpan ℝ s
  let B := affineSpan ℝ (f '' s)
  let : Nonempty A := ⟨⟨hs.choose, subset_affineSpan ℝ s hs.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨f hs.choose,
    subset_affineSpan ℝ (f '' s) (mem_image_of_mem f hs.choose_spec)⟩⟩
  have hmap : A.map f = B := AffineSubspace.map_span f s
  let g : A →ᵃ[ℝ] B := f.restrict hmap.le
  have hginj : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hf x.property y.property (congrArg Subtype.val hxy))
  let e : A ≃ᵃ[ℝ] B := AffineEquiv.ofBijective
    ⟨hginj, AffineMap.restrict.surjective f hmap⟩
  let h := e.toContinuousAffineEquiv.toHomeomorph
  have hpre : h '' (Subtype.val ⁻¹' s : Set A) =
      (Subtype.val ⁻¹' (f '' s) : Set B) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨⟨x, subset_affineSpan ℝ s hx⟩, hx, ?_⟩
      exact Subtype.ext hxy
  change Subtype.val '' frontier (Subtype.val ⁻¹' (f '' s) : Set B) =
    f '' (Subtype.val '' frontier (Subtype.val ⁻¹' s : Set A))
  rw [← hpre, ← h.image_frontier, image_image, image_image]
  rfl

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexIntrinsicFrontier
section
/-!
# The intrinsic frontier of a geometric simplex

Barycentric synthesis is injective on the affine span of the standard
simplex. Transporting its frontier identifies the geometric frontier
with the proper faces. See Cairns 1940, pp. 803--805 and M76 derivation 64.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Barycentric synthesis is injective on the full affine span
of the simplex. See Cairns pp. 803--805 and M76 derivation 64. -/
theorem injOn_barycentricMap_affineSpan (v : ι → E) (hv : AffineIndependent ℝ v) :
    InjOn (barycentricMap v) (affineSpan ℝ (stdSimplex ℝ ι)) := by
  intro q hq r hr he
  have hqsum := sum_eq_one_of_mem_affineSpan_stdSimplexCore (η := 0) hq
  have hrsum := sum_eq_one_of_mem_affineSpan_stdSimplexCore (η := 0) hr
  funext i
  exact hv.eq_of_sum_eq_sum (hqsum.trans hrsum.symm)
    (by simpa only [barycentricMap_apply] using he) i (Finset.mem_univ i)

variable [Nonempty ι]

omit [Fintype ι] in
/-- The intrinsic frontier of a finite independent simplex is
the union of the convex hulls with one vertex omitted.
See Cairns pp. 803--805 and M76 derivation 64. -/
theorem intrinsicFrontier_convexHull_range [Finite ι] (v : ι → E)
    (hv : AffineIndependent ℝ v) :
    intrinsicFrontier ℝ (convexHull ℝ (range v)) =
      ⋃ i : ι, convexHull ℝ (v '' {j | j ≠ i}) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have himage : barycentricMap v '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
    simpa [barycentricFace] using image_barycentricFace v Finset.univ
  have hfront := (barycentricMap v).toLinearMap.toAffineMap.intrinsicFrontier_image_of_injOn
    (stdSimplex ℝ ι) (injOn_barycentricMap_affineSpan v hv)
  change intrinsicFrontier ℝ (barycentricMap v '' stdSimplex ℝ ι) =
    barycentricMap v '' intrinsicFrontier ℝ (stdSimplex ℝ ι) at hfront
  rw [himage] at hfront
  rw [hfront]
  have hbound : (Fintype.card ι : ℝ) * 0 < 1 := by simp
  have herase (i : ι) : ((Finset.univ.erase i : Finset ι) : Set ι) = {j | j ≠ i} := by
    ext j
    simp
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqs, i, hi⟩ := (mem_intrinsicFrontier_stdSimplexCore_iff hbound).mp hq
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have hqface : q ∈ barycentricFace (Finset.univ.erase i) := by
      refine ⟨hqs, fun j hj => ?_⟩
      have hji : j = i := by simpa using hj
      simpa only [hji] using hi
    have h := mem_image_of_mem (barycentricMap v) hqface
    rw [image_barycentricFace] at h
    simpa only [herase] using h
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hi' : x ∈ barycentricMap v '' barycentricFace (Finset.univ.erase i) := by
      rw [image_barycentricFace]
      simpa only [herase] using hi
    obtain ⟨q, hq, rfl⟩ := hi'
    refine ⟨q, (mem_intrinsicFrontier_stdSimplexCore_iff hbound).mpr ?_, rfl⟩
    exact ⟨hq.1, i, hq.2 i (Finset.notMem_erase i Finset.univ)⟩

end StdSimplexCore

namespace AffineIndependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A point lies in a geometric simplex's intrinsic frontier
exactly when it lies in the hull omitting some vertex.
See Cairns pp. 803--805 and M76 derivation 64. -/
theorem mem_intrinsicFrontier_convexHull_finset {s : Finset E} (hs : s.Nonempty)
    (hv : AffineIndependent ℝ ((↑) : s → E)) (x : E) :
    x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) ↔
      ∃ i ∈ s, x ∈ convexHull ℝ ((s.erase i : Finset E) : Set E) := by
  let : Nonempty s := hs.to_subtype
  have he (i : s) : ((↑) : s → E) '' {j | j ≠ i} = (s.erase i : Set E) := by
    ext y
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨fun h => hj (Subtype.ext h), j.property⟩
    · intro hy
      obtain ⟨hyi, hys⟩ := Finset.mem_erase.mp hy
      exact ⟨⟨y, hys⟩, fun h => hyi (congrArg Subtype.val h), rfl⟩
  have hfront := StdSimplexCore.intrinsicFrontier_convexHull_range ((↑) : s → E) hv
  have hrange : range ((↑) : s → E) = (s : Set E) := by ext; simp
  rw [hrange] at hfront
  simp only [he] at hfront
  rw [hfront, mem_iUnion]
  simp only [Subtype.exists, exists_prop]

omit [DecidableEq E] in
/-- The hull of every proper subface lies in the intrinsic
frontier of an independent simplex. See Cairns pp. 803--805
and M76 derivation 64. -/
theorem convexHull_subset_intrinsicFrontier {s t : Finset E}
    (hv : AffineIndependent ℝ ((↑) : s → E)) (ht : t ⊂ s) :
    convexHull ℝ (t : Set E) ⊆ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨i, hi, hit⟩ := Finset.exists_of_ssubset ht
  intro x hx
  apply (mem_intrinsicFrontier_convexHull_finset ⟨i, hi⟩ hv x).mpr
  refine ⟨i, hi, convexHull_mono ?_ hx⟩
  intro y hy
  exact Finset.mem_erase.mpr ⟨fun h => hit (h ▸ hy), ht.subset hy⟩

end AffineIndependent
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FiniteCarrierFaceInteriors
section
/-!
# Relative-interior faces containing carrier points

Every point of a finite complex belongs to the intrinsic interior of
a containing face of minimum cardinality. See Cairns 1940,
pp. 799, 804--806 and M76 derivations 66, 68.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A minimum containing face puts a carrier point in its
relative interior. See Cairns pp. 799, 804--806 and M76
derivations 66, 68. -/
theorem exists_face_intrinsicInterior_of_finite (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {x : E} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  classical
  let T := hfinite.toFinset.filter (fun s : Finset E => x ∈ convexHull ℝ (s : Set E))
  have hT : T.Nonempty := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨s, Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hxs⟩⟩
  obtain ⟨s, hsT, hmin⟩ := T.exists_min_image (fun t => t.card) hT
  obtain ⟨hsK', hxs⟩ := Finset.mem_filter.mp hsT
  have hsK := hfinite.mem_toFinset.mp hsK'
  refine ⟨s, hsK, ?_⟩
  by_contra hnot
  have hfront : x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [← intrinsicClosure_sdiff_intrinsicInterior]
    exact ⟨subset_intrinsicClosure hxs, hnot⟩
  obtain ⟨i, hi, hxi⟩ := ((K.indep hsK).mem_intrinsicFrontier_convexHull_finset
    (K.nonempty_of_mem_faces hsK) x).mp hfront
  have hne : (s.erase i).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hxi
  have heK := K.down_closed hsK (Finset.erase_subset i s) hne
  have heT : s.erase i ∈ T :=
    Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr heK, hxi⟩
  have hc := hmin (s.erase i) heT
  have hlt := Finset.card_erase_lt_of_mem hi
  omega

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineSubspaceAvoidance
section
/-!
# Paths avoiding affine subspaces of codimension at least two

Inside a convex open set, a generic intermediate point gives two
segments avoiding finitely many smaller affine subspaces. This
supports local polyhedral projection coverage in Cairns 1940,
pp. 804--806; see M76 derivation 67.
-/

set_option autoImplicit false

open Set AffineMap Module

namespace AffineSubspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A proper affine subspace has dense complement. See Cairns
pp. 804--806 and the general-position argument in M76 derivation 67. -/
theorem dense_compl_of_ne_top (A : AffineSubspace ℝ E) (hA : A ≠ ⊤) :
    Dense (A : Set E)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have htop := isOpen_interior.affineSpan_eq_top (Set.nonempty_iff_ne_empty.mpr h)
  have hle : affineSpan ℝ (interior (A : Set E)) ≤ A := affineSpan_le.mpr interior_subset
  exact hA (top_le_iff.mp (htop ▸ hle))

/-- A segment avoids an affine subspace if its first endpoint
misses the subspace and its second endpoint misses the span with
the first endpoint adjoined. See Cairns pp. 804--806 and M76 derivation 67. -/
theorem segment_subset_compl_of_notMem_span_insert (A : AffineSubspace ℝ E)
    {x z : E} (hx : x ∉ A) (hz : z ∉ affineSpan ℝ (insert x (A : Set E))) :
    segment ℝ x z ⊆ (A : Set E)ᶜ := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, _, rfl⟩ htA
  change lineMap x z t ∈ A at htA
  by_cases ht : t = 0
  · exact hx (by simpa only [ht, lineMap_apply_zero] using htA)
  · apply hz
    have hline := lineMap_mem (Q := affineSpan ℝ (insert x (A : Set E))) t⁻¹
      (subset_affineSpan ℝ _ (mem_insert x _))
      (subset_affineSpan ℝ _ (mem_insert_of_mem _ htA))
    simpa only [lineMap_lineMap_right, inv_mul_cancel₀ ht, lineMap_apply_one] using hline

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Adjoining one point to an affine subspace of codimension at
least two leaves a proper affine subspace. See Cairns pp. 804--806
and M76 derivation 67. -/
theorem span_insert_ne_top_of_finrank_lt (A : AffineSubspace ℝ E)
    (hA : Module.finrank ℝ A.direction + 1 < Module.finrank ℝ E) (x : E) :
    affineSpan ℝ (insert x (A : Set E)) ≠ ⊤ := by
  intro he
  have h := finrank_vectorSpan_insert_le A x
  rw [← direction_affineSpan, he, direction_top, finrank_top] at h
  omega

/-- The complement of finitely many proper affine subspaces is
dense. See Cairns pp. 804--806 and M76 derivation 67. -/
theorem dense_compl_iUnion {ι : Type*} [Finite ι] (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, A i ≠ ⊤) : Dense (⋃ i, (A i : Set E))ᶜ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [compl_iUnion]
  exact dense_iInter_of_isOpen (fun i => (A i).closed_of_finiteDimensional.isOpen_compl)
    (fun i => (A i).dense_compl_of_ne_top (hA i))

/-- Removing finitely many affine subspaces of codimension at
least two from a nonempty convex open set leaves a path-connected
set. See Cairns pp. 804--806 and M76 derivation 67. -/
theorem isPathConnected_sdiff_iUnion {ι : Type*} [Finite ι]
    (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty) :
    IsPathConnected (U \ ⋃ i, (A i : Set E)) := by
  have hproper : ∀ i, A i ≠ ⊤ := by
    intro i he
    have hi := hA i
    rw [he, direction_top, finrank_top] at hi
    omega
  obtain ⟨x, hxU, hxA⟩ := (dense_compl_iUnion A hproper).inter_open_nonempty U hU hne
  refine ⟨x, ⟨hxU, hxA⟩, ?_⟩
  intro y hy
  let B : Bool × ι → AffineSubspace ℝ E := fun j =>
    affineSpan ℝ (insert (if j.1 then x else y) (A j.2 : Set E))
  have hB : ∀ j, B j ≠ ⊤ := fun j =>
    (A j.2).span_insert_ne_top_of_finrank_lt (hA j.2) _
  obtain ⟨z, hzU, hzB⟩ := (dense_compl_iUnion B hB).inter_open_nonempty U hU hne
  have hz (b : Bool) (i : ι) : z ∉ B (b, i) := fun hi => hzB (mem_iUnion.mpr ⟨(b, i), hi⟩)
  have hsegx : segment ℝ x z ⊆ U \ ⋃ i, (A i : Set E) := by
    intro w hw
    refine ⟨hconv.segment_subset hxU hzU hw, ?_⟩
    intro hwA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwA
    exact (A i).segment_subset_compl_of_notMem_span_insert
      (fun h => hxA (mem_iUnion.mpr ⟨i, h⟩)) (hz true i) hw hi
  have hsegy : segment ℝ y z ⊆ U \ ⋃ i, (A i : Set E) := by
    intro w hw
    refine ⟨hconv.segment_subset hy.1 hzU hw, ?_⟩
    intro hwA
    obtain ⟨i, hi⟩ := mem_iUnion.mp hwA
    exact (A i).segment_subset_compl_of_notMem_span_insert
      (fun h => hy.2 (mem_iUnion.mpr ⟨i, h⟩)) (hz false i) hw hi
  exact (JoinedIn.of_segment_subset hsegx).trans (JoinedIn.of_segment_subset hsegy).symm

end AffineSubspace
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralCoverageCriterion
section
/-!
# A coverage criterion outside a smaller affine skeleton

A closed carrier fills a convex open set if it has interior there
and has no boundary outside finitely many affine subspaces of
codimension at least two. See Cairns 1940, pp. 804--806 and M76
derivation 67.
-/

set_option autoImplicit false

open Set Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Local interior away from finitely many subspaces of
codimension at least two forces a closed set to cover the convex
open region it meets in its interior. See Cairns pp. 804--806
and M76 derivation 67. -/
theorem IsClosed.covers_of_interior_off_affineSubspaces {C U : Set E}
    (hC : IsClosed C) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hmeet : (U ∩ interior C).Nonempty)
    {ι : Type*} [Finite ι] (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, Module.finrank ℝ (A i).direction + 1 < Module.finrank ℝ E)
    (hregular : ∀ x ∈ U, x ∈ C → x ∉ ⋃ i, (A i : Set E) → x ∈ interior C) :
    U ⊆ C := by
  have hproper : ∀ i, A i ≠ ⊤ := by
    intro i he
    have hi := hA i
    rw [he, AffineSubspace.direction_top, finrank_top] at hi
    omega
  have hdense := AffineSubspace.dense_compl_iUnion A hproper
  let S := U \ ⋃ i, (A i : Set E)
  have hconn : IsPreconnected S :=
    (AffineSubspace.isPathConnected_sdiff_iUnion A hA hU hconv
      (hmeet.mono inter_subset_left)).isConnected.isPreconnected
  have hinterior : (S ∩ interior C).Nonempty := by
    obtain ⟨x, hxU, hxA⟩ := hdense.inter_open_nonempty (U ∩ interior C)
      (hU.inter isOpen_interior) hmeet
    exact ⟨x, ⟨hxU.1, hxA⟩, hxU.2⟩
  have hSC : S ⊆ interior C := hconn.subset_of_closure_inter_subset isOpen_interior
    hinterior (fun x hx => hregular x hx.2.1
      ((closure_minimal interior_subset hC) hx.1) hx.2.2)
  have hclosure : U ⊆ closure S := by
    simpa only [S, sdiff_eq_compl_inter, inter_comm] using hdense.open_subset_closure_inter hU
  exact hclosure.trans (closure_minimal (hSC.trans interior_subset) hC)
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FaceLinkDimension
section
/-!
# Face dimensions and low-dimensional links

Disjoint-coface incidence bounds the size of link faces. Maximal-size
faces have empty links, and zero-dimensional links with two vertices
are exactly two singleton faces. See Cairns 1940, p. 807, and M76
derivation 42.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

section Combinatorial

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- A central face and a link face have disjoint vertices, so
their combined size obeys the original face-size bound.
See Cairns pp. 800, 807 and M76 derivation 42. -/
theorem card_add_card_le_of_mem_faceLink (K : SimplicialComplex 𝕜 E)
    {m : ℕ} (hbound : ∀ t ∈ K.faces, t.card ≤ m) (s : Finset E)
    {t : Finset E} (ht : t ∈ (K.faceLink s).faces) : s.card + t.card ≤ m := by
  have h := hbound (s ∪ t) ht.2.2
  rwa [Finset.card_union_of_disjoint ht.2.1] at h

/-- A face attaining the global face-size bound has empty link.
See Cairns p. 807 and M76 derivation 42. -/
theorem faceLink_faces_eq_empty_of_card_eq (K : SimplicialComplex 𝕜 E)
    {m : ℕ} (hbound : ∀ t ∈ K.faces, t.card ≤ m) {s : Finset E} (hs : s.card = m) :
    (K.faceLink s).faces = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have h := K.card_add_card_le_of_mem_faceLink hbound s ht
  have htpos := Finset.card_pos.mpr ((K.faceLink s).nonempty_of_mem_faces ht)
  omega

omit [DecidableEq E] in
/-- A complex with singleton faces and exactly two vertices
consists of exactly those two distinct singleton faces.
See Cairns p. 807 and M76 derivation 42. -/
theorem exists_faces_eq_two_singletons (K : SimplicialComplex 𝕜 E)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 1) (hvertices : K.vertices.ncard = 2) :
    ∃ u v : E, u ≠ v ∧ K.faces = {({u} : Finset E), {v}} := by
  classical
  obtain ⟨u, v, huv, he⟩ := Set.ncard_eq_two.mp hvertices
  refine ⟨u, v, huv, ?_⟩
  ext t
  constructor
  · intro ht
    have htpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces ht)
    have htle := hbound t ht
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
    have hx : x ∈ K.vertices := ht
    rw [he] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · change u ∈ K.vertices
      rw [he]
      exact Or.inl rfl
    · change v ∈ K.vertices
      rw [he]
      exact Or.inr rfl

end Combinatorial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual direction space of an independent face has one
less dimension than its number of vertices.
See Cairns pp. 800, 807 and M76 derivation 42. -/
theorem finrank_faceDirection_of_card (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {n : ℕ} (hcard : s.card = n + 1) :
    Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction = n := by
  have h := (K.indep hs).finrank_vectorSpan (n := n) (by simpa using hcard)
  have hrange : range ((↑) : s → E) = (s : Set E) := by
    ext x
    simp
  rw [hrange] at h
  rw [direction_affineSpan]
  exact h

end Geometry.SimplicialComplex
end
