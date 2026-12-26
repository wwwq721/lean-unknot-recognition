-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Lattice
import Mathlib.Topology.Closure
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL017
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.MarkedPolygonArcs
section
/-!
# The two actual arcs between marked polygon points

Distinct points on a simple polygon split its complete boundary
into two finite PL intervals with exactly those common endpoints.
The proof allows adjacent marked vertices and collinear edges.
See Erickson, Simple Polygons, pp. 8--9, Hudson 1969,
pp. 15--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ}

/-- The two consecutive edge strings between distinct marked
vertices are actual finite PL intervals. Their complete carriers
cover the polygon and intersect exactly at the two marks.
Adjacent vertices are permitted. See M76 derivation 248. -/
theorem exists_arcs_at_vertices (P : Polygon E (N + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (a b : Fin (N + 3)) (hab : a ≠ b) :
    ∃ U V : Set E, IsFinitePLBallPair ℝ U {P a, P b} ∧
      IsFinitePLBallPair ℝ V {P a, P b} ∧
      U ∪ V = P.boundary ℝ ∧ U ∩ V = {P a, P b} := by
  classical
  obtain ⟨m, n, e, he, hea, heb⟩ := Fin.exists_cyclic_marked_split a b hab
  let u : Fin (m + 1) → E := fun i => P (e (i.castAdd (n + 1)))
  let v : Fin (n + 1) → E := fun i => P (e (Fin.natAdd (m + 1) i))
  let Q : Polygon E ((m + 1) + (n + 1)) := mk (Fin.append u v)
  let p : Fin (m + 2) → E := Fin.snoc u (v 0)
  let q : Fin (n + 2) → E := Fin.snoc v (u 0)
  have hfun : Fin.append u v = P ∘ e := by
    funext i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> rfl
  have hpoly : Q = P.reindex e := congrArg mk hfun
  have hQ : Q.HasSimplicialEdges := by
    rw [hpoly]
    exact P.hasSimplicialEdges_reindex hP e he
  have hQi : Function.Injective Q := by
    change Function.Injective (Fin.append u v)
    rw [hfun]
    exact hinj.comp e.injective
  have hboundary : Q.boundary ℝ = P.boundary ℝ := by
    rw [hpoly, P.boundary_reindex e he]
  have hrange : range Q = range P := by
    change range (Fin.append u v) = _
    rw [hfun]
    exact e.surjective.range_comp P
  have hu0 : u 0 = P a := congrArg P hea
  have hv0 : v 0 = P b := congrArg P heb
  have hleft (i : Fin (m + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) = Q.edgeSet ℝ (i.castAdd (n + 1)) := by
    have hi := edgeSet_split_left u v i
    have hrot : finRotate ((m + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simpa only [edgeSet, hrot, affineSegment_eq_segment] using hi
  have hright (i : Fin (n + 1)) :
      segment ℝ (q i.castSucc) (q i.succ) = Q.edgeSet ℝ (Fin.natAdd (m + 1) i) := by
    have hi := edgeSet_split_right u v i
    have hrot : finRotate ((n + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simpa only [edgeSet, hrot, affineSegment_eq_segment] using hi
  have hleftEnd (i : Fin (m + 1)) :
      (Q.edgeVertices (i.castAdd (n + 1)) : Set E) = {p i.castSucc, p i.succ} := by
    change ((mk (Fin.append u v)).edgeVertices (i.castAdd (n + 1)) : Set E) = _
    rw [← edgeVertices_split_left u v i]
    have hrot : finRotate ((m + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simp only [edgeVertices, hrot, Finset.coe_pair, p]
  have hrightEnd (i : Fin (n + 1)) :
      (Q.edgeVertices (Fin.natAdd (m + 1) i) : Set E) = {q i.castSucc, q i.succ} := by
    change ((mk (Fin.append u v)).edgeVertices (Fin.natAdd (m + 1) i) : Set E) = _
    rw [← edgeVertices_split_right u v i]
    have hrot : finRotate ((n + 1) + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    simp only [edgeVertices, hrot, Finset.coe_pair, q]
  obtain ⟨hpi, hqi⟩ := injective_split u v hQi
  have hU : IsFinitePLBallPair ℝ (pathCarrier p) {P a, P b} := by
    have h := Set.isFinitePLBallPair_linear_chain p hpi (fun i j => by
      rw [hleft, hleft, ← hleftEnd, ← hleftEnd]
      exact hQ _ _)
    simpa only [pathCarrier, p, Fin.snoc_apply_zero, Fin.snoc_last, hu0, hv0] using h
  have hV : IsFinitePLBallPair ℝ (pathCarrier q) {P a, P b} := by
    have h := Set.isFinitePLBallPair_linear_chain q hqi (fun i j => by
      rw [hright, hright, ← hrightEnd, ← hrightEnd]
      exact hQ _ _)
    simpa only [pathCarrier, q, Fin.snoc_apply_zero, Fin.snoc_last, hu0, hv0, pair_comm] using h
  refine ⟨pathCarrier p, pathCarrier q, hU, hV, ?_, ?_⟩
  · rw [← hboundary]
    ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨i.castAdd (n + 1), hleft i ▸ hi⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, hright i ▸ hi⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      induction i using Fin.addCases with
      | left i => exact Or.inl (mem_iUnion.mpr ⟨i, (hleft i).symm ▸ hi⟩)
      | right i => exact Or.inr (mem_iUnion.mpr ⟨i, (hright i).symm ▸ hi⟩)
  · apply Subset.antisymm
    · rintro x ⟨hxU, hxV⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxV
      rw [hleft] at hi
      rw [hright] at hj
      have hxv : x ∈ range P := by
        by_contra hx
        have hiP : x ∈ P.edgeSet ℝ (e (i.castAdd (n + 1))) := by
          rwa [hpoly, P.edgeSet_reindex e he] at hi
        have hjP : x ∈ P.edgeSet ℝ (e (Fin.natAdd (m + 1) j)) := by
          rwa [hpoly, P.edgeSet_reindex e he] at hj
        have heq := e.injective (P.eq_of_mem_edgeSets_of_not_vertex hP hinj hx hiP hjP)
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        have := i.isLt
        omega
      obtain ⟨k, hk⟩ := hrange.symm ▸ hxv
      have hxend (l : Fin ((m + 1) + (n + 1))) (hl : x ∈ Q.edgeSet ℝ l) :
          x ∈ (Q.edgeVertices l : Set E) := by
        have hkl := (Q.vertex_mem_edgeSet_iff hQ hQi k l).mp (hk.symm ▸ hl)
        simp only [edgeVertices, Finset.coe_pair, mem_insert_iff, mem_singleton_iff]
        rcases hkl with hkl | hkl
        · exact Or.inl (hk.symm.trans (congrArg Q hkl))
        · exact Or.inr (hk.symm.trans (congrArg Q hkl))
      have hxleft : x ∈ range p := by
        have hx := hxend _ hi
        rw [hleftEnd] at hx
        rcases hx with hx | hx
        · exact ⟨i.castSucc, hx.symm⟩
        · exact ⟨i.succ, hx.symm⟩
      have hxright : x ∈ range q := by
        have hx := hxend _ hj
        rw [hrightEnd] at hx
        rcases hx with hx | hx
        · exact ⟨j.castSucc, hx.symm⟩
        · exact ⟨j.succ, hx.symm⟩
      have hx : x ∈ ({u 0, v 0} : Set E) :=
        (range_split_inter u v hQi).subset ⟨hxleft, hxright⟩
      simpa only [hu0, hv0] using hx
    · intro x hx
      exact ⟨hU.1 hx, hV.1 hx⟩

/-- Two distinct actual points of a simple polygon boundary
split that exact boundary into two marked finite PL intervals
with complete endpoint-only intersection. No vertex assumption
on the marks remains. See M76 derivation 248. -/
theorem exists_arcs_at_marks (P : Polygon E (N + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {a b : E} (ha : a ∈ P.boundary ℝ) (hb : b ∈ P.boundary ℝ) (hab : a ≠ b) :
    ∃ U V : Set E, IsFinitePLBallPair ℝ U {a, b} ∧
      IsFinitePLBallPair ℝ V {a, b} ∧
      U ∪ V = P.boundary ℝ ∧ U ∩ V = {a, b} := by
  obtain ⟨M, Q, hQ, hQi, hboundary, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    P.exists_subdivision_at_marks hP hinj ha hb
  have hij : i ≠ j := fun h => hab (hi.symm.trans ((congrArg Q h).trans hj))
  simpa only [hi, hj, hboundary] using Q.exists_arcs_at_vertices hQ hQi i j hij

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallNormalization
section
/-!
# Finite PL homeomorphisms between ball pairs

Normalize both convex models to one cube, then compose their
charts. This constructs the entire boundary-preserving map
without a preselected boundary homeomorphism. See Hudson 1969,
pp. 15--19, Alexander 1924, p. 7 and M76 derivation 132.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A finite PL ball pair has a finite PL cubical chart
preserving its specified boundary. Coordinates are supplied on
the model space. See M76 derivation 132. -/
theorem IsFinitePLBallPair.exists_cube_chart {s b : Set X}
    (hs : IsFinitePLBallPair E s b) {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ e : s ≃ₜ Metric.closedBall (0 : ι → ℝ) 1, e.IsFinitePL ∧
      ∀ x : s, (x : X) ∈ b ↔
        (e x : ι → ℝ) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1) := by
  obtain ⟨_, C, hC, hcv, hne, e, he, heb⟩ := hs
  have hcopy := he.symm
  obtain ⟨_, ⟨K, hK, hspace, _⟩, _⟩ := hcopy
  obtain ⟨H, hH, hHb⟩ := hC.exists_finitePL_cube_homeomorph hcv hne K hK hspace c
  exact ⟨e.trans H, he.trans hH, fun x => (heb x).trans (hHb (e x))⟩

/-- Two finite PL ball pairs with the same positive-dimensional
model allow a finite PL homeomorphism identifying their entire
boundaries. See Hudson pp. 15--19 and M76 derivation 132. -/
theorem IsFinitePLBallPair.exists_homeomorph [Nontrivial E]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t d : Set Y} (hs : IsFinitePLBallPair E s b)
    (ht : IsFinitePLBallPair E t d) :
    ∃ e : s ≃ₜ t, e.IsFinitePL ∧ ∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ d := by
  let n := Module.finrank ℝ E
  have hn : 0 < n := Module.finrank_pos
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  obtain ⟨e, he, heb⟩ := hs.exists_cube_chart c
  obtain ⟨f, hf, hfd⟩ := ht.exists_cube_chart c
  refine ⟨e.trans f.symm, he.trans hf.symm, fun x => ?_⟩
  have h := hfd (f.symm (e x))
  rw [f.apply_symm_apply] at h
  exact (heb x).trans h.symm

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolygonDiskModel
section
/-!
# Triangle disk models and cyclic relabeling

Independent triangles supply the base of the disk-pair induction.
Cyclic relabeling retains the carrier and boundary simultaneously.
See Erickson pp. 8--10 and M76 derivation 118.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- An independent planar triangle with its exact frontier
is a ball pair. See M76 derivation 118. -/
theorem isUnitBallPair_convexHull_triangle (P : Polygon (ℝ × ℝ) 3)
    (hP : AffineIndependent ℝ P) :
    IsUnitBallPair (ℝ × ℝ) (convexHull ℝ (range P)) (frontier (convexHull ℝ (range P))) := by
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hP,
    hP.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  exact isUnitBallPair_of_compact_convex ((finite_range P).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ⟨_, b.centroid_mem_interior_convexHull⟩

/-- The canonical closed region of a simple triangle, with
its polygon boundary, is a disk pair. See derivation 118. -/
theorem isUnitBallPair_triangle (P : Polygon (ℝ × ℝ) 3)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    IsUnitBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  rw [← P.frontier_closure_inside hP hinj, P.closure_inside_triangle hP hinj]
  exact P.isUnitBallPair_convexHull_triangle (P.affineIndependent_triangle hP hinj)

/-- A disk model of a cyclic relabeling is a disk model of
the original polygon, including its boundary. See derivation 118. -/
theorem isUnitBallPair_of_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i))
    (h : IsUnitBallPair (ℝ × ℝ) (closure (P.reindex e).inside) ((P.reindex e).boundary ℝ)) :
    IsUnitBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  simpa only [P.inside_reindex e he, P.boundary_reindex e he] using h

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolygonFinitePLDiskModel
section
/-!
# Finite PL triangle disk models and cyclic relabeling

An independent triangle is its own finite PL convex-body model.
Cyclic relabeling preserves the exact carrier and boundary.
See Erickson pp. 8--10 and M76 derivation 121.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- An independent planar triangle is a finite PL ball pair
with its whole frontier. See M76 derivation 121. -/
theorem isFinitePLBallPair_convexHull_triangle (P : Polygon (ℝ × ℝ) 3)
    (hP : AffineIndependent ℝ P) :
    IsFinitePLBallPair (ℝ × ℝ) (convexHull ℝ (range P))
      (frontier (convexHull ℝ (range P))) := by
  classical
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨P, hP,
    hP.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let V := Finset.univ.image P
  have hV : (V : Set (ℝ × ℝ)) = range P := by simp [V]
  have hVi : AffineIndependent ℝ ((↑) : V → ℝ × ℝ) := by
    change AffineIndependent ℝ ((↑) : ↥(V : Set (ℝ × ℝ)) → ℝ × ℝ)
    rw [hV]
    exact hP.range
  have hne : (interior (convexHull ℝ (V : Set (ℝ × ℝ)))).Nonempty := by
    rw [hV]
    exact ⟨_, b.centroid_mem_interior_convexHull⟩
  simpa only [hV] using isFinitePLBallPair_convexHull_finset V hVi hne

/-- The canonical closed inside of a simple triangle is a
finite PL disk with the given polygon boundary.
See Erickson pp. 8--10 and M76 derivation 121. -/
theorem isFinitePLBallPair_triangle (P : Polygon (ℝ × ℝ) 3)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  rw [← P.frontier_closure_inside hP hinj, P.closure_inside_triangle hP hinj]
  exact P.isFinitePLBallPair_convexHull_triangle (P.affineIndependent_triangle hP hinj)

/-- Cyclic relabeling preserves finite PL disk models of the
canonical polygon regions. See M76 derivation 121. -/
theorem isFinitePLBallPair_of_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (P : Polygon E n) (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i))
    (h : IsFinitePLBallPair (ℝ × ℝ) (closure (P.reindex e).inside) ((P.reindex e).boundary ℝ)) :
    IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  simpa only [P.inside_reindex e he, P.boundary_reindex e he] using h

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.AlexanderComplexityOrdinaryDiskBoundary
section
/-!
# The exact polygonal rim of a finite PL disk

A boundary-preserving finite PL chart from a reference triangle
produces a simple polygon for the specified rim. This supplies
ordinary cap sections in Alexander 1924, p. 7; see derivation 246.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The specified boundary of a finite PL disk pair is exactly
a simple simplicial polygon after subdivision. The actual given
boundary is retained. See Hudson pp. 15--19, Alexander p. 7
and derivation 246. -/
theorem IsFinitePLBallPair.exists_polygon_boundary {d b : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d b) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)),
      Function.Injective P ∧ P.HasSimplicialEdges ∧ P.boundary ℝ = b := by
  let T := Polygon.referenceTriangle 0
  let P := Polygon.subdividedTriangle 0
  let C : Set (ℝ × ℝ) := convexHull ℝ (range T)
  have hT : AffineIndependent ℝ T := Polygon.affineIndependent_referenceTriangle 0
  have hC : IsFinitePLBallPair (ℝ × ℝ) C (frontier C) :=
    T.isFinitePLBallPair_convexHull_triangle hT
  have hPb : P.boundary ℝ = frontier C :=
    Polygon.boundary_subdividedTriangle_eq_frontier 0
  have hPC : P.boundary ℝ ⊆ C := by
    rw [hPb]
    exact ((finite_range T).isCompact_convexHull ℝ).isClosed.frontier_subset
  obtain ⟨e, he, heb⟩ := hC.exists_homeomorph hd
  obtain ⟨f, hf, hef⟩ := he
  have hfi : InjOn f C := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have himage : f '' P.boundary ℝ = b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hPC hx⟩]
      exact (heb ⟨x, hPC hx⟩).mp (hPb.subset hx)
    · intro hy
      let x : C := e.symm ⟨y, hd.1 hy⟩
      have hex : e x = ⟨y, hd.1 hy⟩ := e.apply_symm_apply _
      have hx : (x : ℝ × ℝ) ∈ P.boundary ℝ := by
        rw [hPb]
        apply (heb x).mpr
        simpa only [hex] using hy
      refine ⟨x, hx, ?_⟩
      rw [← hef x, hex]
  obtain ⟨n, Q, hQi, hQe, hQb⟩ := P.exists_polygon_finitePL_image
    (Polygon.hasSimplicialEdges_subdividedTriangle 0)
    (Polygon.injective_subdividedTriangle 0) hf hPC (hfi.mono hPC)
  exact ⟨n, Q, hQi, hQe, hQb.trans himage⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLCircleArcs
section
/-!
# Marked arcs and signed halves of actual finite PL circles

The specified rim of a disk has two actual marked interval
arcs. A continuous scalar with exactly the two marked zeros
and both signs identifies the two arcs with its closed signed
halves. See Alexander 1924, pp. 6--8, Hudson 1969,
pp. 15--19 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Two distinct points of the actual specified disk rim
split that rim into two PL intervals with exactly those common
endpoints. See Hudson pp. 15--19 and M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_boundary_arcs {d c : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d c) {a b : E}
    (ha : a ∈ c) (hb : b ∈ c) (hab : a ≠ b) :
    ∃ U V : Set E, IsFinitePLBallPair ℝ U {a, b} ∧
      IsFinitePLBallPair ℝ V {a, b} ∧ U ∪ V = c ∧ U ∩ V = {a, b} := by
  obtain ⟨n, P, hPi, hP, hPc⟩ := hd.exists_polygon_boundary
  simpa only [hPc] using
    P.exists_arcs_at_marks hP hPi (hPc.symm ▸ ha) (hPc.symm ▸ hb) hab

omit [FiniteDimensional ℝ E] in
/-- Two actual marked interval arcs covering a circle are
its closed negative and positive halves when a continuous
scalar has exactly the two marked zeros and both strict signs.
Both sign witnesses are necessary. See M76 derivation 248. -/
theorem isFinitePLBallPair_signed_halves_of_arcs {U V c : Set E} {a b : E}
    (hU : IsFinitePLBallPair ℝ U {a, b}) (hV : IsFinitePLBallPair ℝ V {a, b})
    (hUV : U ∪ V = c) (A : E → ℝ) (hA : ContinuousOn A c)
    (hzero : c ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ c, A x < 0) (hpos : ∃ x ∈ c, 0 < A x) :
    IsFinitePLBallPair ℝ (c ∩ {x | A x ≤ 0}) {a, b} ∧
      IsFinitePLBallPair ℝ (c ∩ {x | 0 ≤ A x}) {a, b} := by
  have hmark (x : E) (hx : x ∈ ({a, b} : Set E)) : A x = 0 :=
    (hzero.symm.subset hx).2
  have hUs : U ⊆ c := subset_union_left.trans hUV.subset
  have hVs : V ⊆ c := subset_union_right.trans hUV.subset
  have hnonzero {W : Set E} (hW : W ⊆ c) :
      ∀ x ∈ W \ {a, b}, A x ≠ 0 := by
    intro x hx hax
    exact hx.2 (hzero.subset ⟨hW hx.1, hax⟩)
  have hsignU := hU.isConnected_sdiff.isPreconnected.mapsTo_Ioi_or_Iio
    (hA.mono (sdiff_subset.trans hUs)) (hnonzero hUs)
  have hsignV := hV.isConnected_sdiff.isPreconnected.mapsTo_Ioi_or_Iio
    (hA.mono (sdiff_subset.trans hVs)) (hnonzero hVs)
  have hrecognize {W Z : Set E}
      (hW : IsFinitePLBallPair ℝ W {a, b}) (hZ : IsFinitePLBallPair ℝ Z {a, b})
      (hWZ : W ∪ Z = c) (hWneg : MapsTo A (W \ {a, b}) (Iio 0))
      (hZpos : MapsTo A (Z \ {a, b}) (Ioi 0)) :
      IsFinitePLBallPair ℝ (c ∩ {x | A x ≤ 0}) {a, b} ∧
        IsFinitePLBallPair ℝ (c ∩ {x | 0 ≤ A x}) {a, b} := by
    have hWeq : W = c ∩ {x | A x ≤ 0} := by
      ext x
      constructor
      · intro hx
        refine ⟨hWZ.subset (Or.inl hx), ?_⟩
        by_cases hm : x ∈ ({a, b} : Set E)
        · exact (hmark x hm).le
        · exact (show A x < 0 from hWneg ⟨hx, hm⟩).le
      · rintro ⟨hx, hax⟩
        rcases hWZ.symm.subset hx with hxW | hxZ
        · exact hxW
        · by_cases hm : x ∈ ({a, b} : Set E)
          · exact hW.1 hm
          · exact (not_lt_of_ge (show A x ≤ 0 from hax)
              (show 0 < A x from hZpos ⟨hxZ, hm⟩)).elim
    have hZeq : Z = c ∩ {x | 0 ≤ A x} := by
      ext x
      constructor
      · intro hx
        refine ⟨hWZ.subset (Or.inr hx), ?_⟩
        by_cases hm : x ∈ ({a, b} : Set E)
        · exact (hmark x hm).ge
        · exact (show 0 < A x from hZpos ⟨hx, hm⟩).le
      · rintro ⟨hx, hax⟩
        rcases hWZ.symm.subset hx with hxW | hxZ
        · by_cases hm : x ∈ ({a, b} : Set E)
          · exact hZ.1 hm
          · exact (not_lt_of_ge (show 0 ≤ A x from hax)
              (show A x < 0 from hWneg ⟨hxW, hm⟩)).elim
        · exact hxZ
    exact ⟨hWeq ▸ hW, hZeq ▸ hZ⟩
  rcases hsignU with hUpos | hUneg
  · rcases hsignV with hVpos | hVneg
    · obtain ⟨x, hx, hax⟩ := hneg
      have hm : x ∉ ({a, b} : Set E) := fun h => hax.ne (hmark x h)
      rcases hUV.symm.subset hx with hxU | hxV
      · exact (lt_asymm hax (hUpos ⟨hxU, hm⟩)).elim
      · exact (lt_asymm hax (hVpos ⟨hxV, hm⟩)).elim
    · exact hrecognize hV hU (union_comm V U |>.trans hUV) hVneg hUpos
  · rcases hsignV with hVpos | hVneg
    · exact hrecognize hU hV hUV hUneg hVpos
    · obtain ⟨x, hx, hax⟩ := hpos
      have hm : x ∉ ({a, b} : Set E) := fun h => hax.ne' (hmark x h)
      rcases hUV.symm.subset hx with hxU | hxV
      · exact (lt_asymm hax (hUneg ⟨hxU, hm⟩)).elim
      · exact (lt_asymm hax (hVneg ⟨hxV, hm⟩)).elim

end Set

namespace Polygon

/-- A simple polygon with exactly two marked zeros and both
strict signs has actual PL interval closed height halves.
See Alexander pp. 6--8 and M76 derivation 248. -/
theorem isFinitePLBallPair_signed_halves {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (A : E → ℝ) (hA : ContinuousOn A (P.boundary ℝ))
    {a b : E} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | A x = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, A x < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < A x) :
    IsFinitePLBallPair ℝ (P.boundary ℝ ∩ {x | A x ≤ 0}) {a, b} ∧
      IsFinitePLBallPair ℝ (P.boundary ℝ ∩ {x | 0 ≤ A x}) {a, b} := by
  have ha : a ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hb : b ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  obtain ⟨U, V, hU, hV, hUV, _⟩ := P.exists_arcs_at_marks hP hinj ha hb hab
  exact Set.isFinitePLBallPair_signed_halves_of_arcs hU hV hUV A hA hzero hneg hpos

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallConnected
section
/-!
# Connectedness of finite PL ball carriers

The convex ball model supplies connectedness in the actual
ambient subspace topology. See Hudson 1969, pp. 15--19,
Alexander 1924, pp. 7--8 and M76 derivation 234.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite PL ball carrier is connected, including in model
dimension zero. See Hudson pp. 15--19 and derivation 234. -/
theorem IsFinitePLBallPair.isConnected {d b : Set X}
    (hd : IsFinitePLBallPair E d b) : IsConnected d := by
  obtain ⟨_, C, _, hcv, hne, e, _, _⟩ := hd
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (hcv.isConnected (hne.mono interior_subset))))

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLPrescribedBoundaryArc
section
/-!
# Complements of prescribed actual disk-rim intervals

An interval contained in another interval with the same
endpoints fills it. Connectedness then identifies a prescribed
disk-rim interval with one of the actual complementary circle
arcs. See Hudson 1969, pp. 15--19, Alexander 1924, pp. 6--8
and M76 derivation 286d.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite PL interval contained in another with the same
two distinct endpoints is that entire actual interval.
The inverse interval coordinate and the intermediate value
theorem retain both actual endpoints. See Hudson pp. 15--19
and M76 derivation 286d. -/
theorem IsFinitePLBallPair.eq_of_subset_with_same_endpoints
    {U V : Set E} {a b : E}
    (hU : IsFinitePLBallPair ℝ U {a, b})
    (hV : IsFinitePLBallPair ℝ V {a, b})
    (hUV : U ⊆ V) (hab : a ≠ b) : U = V := by
  obtain ⟨e, _, hea, heb⟩ := hV.exists_unitInterval_chart_with_endpoints hab
  let f : U → ℝ := fun x => (e.symm ⟨x, hUV x.property⟩ : ℝ)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => hUV x.property))
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hU.isConnected
  have hcoordinate (t : Icc (0 : ℝ) 1) (ht : (e t : E) ∈ U) :
      (t : ℝ) ∈ range f := by
    refine ⟨⟨e t, ht⟩, ?_⟩
    change ((e.symm (e t) : Icc (0 : ℝ) 1) : ℝ) = t
    rw [e.symm_apply_apply]
  have hzero : (0 : ℝ) ∈ range f :=
    hcoordinate ⟨0, ⟨le_rfl, zero_le_one⟩⟩ (hea.symm ▸ hU.1 (by simp))
  have hone : (1 : ℝ) ∈ range f :=
    hcoordinate ⟨1, ⟨zero_le_one, le_rfl⟩⟩ (heb.symm ▸ hU.1 (by simp))
  have hall : Icc (0 : ℝ) 1 ⊆ range f :=
    (isPreconnected_range hf).Icc_subset hzero hone
  apply Subset.antisymm hUV
  intro x hx
  obtain ⟨u, hu⟩ := hall (e.symm ⟨x, hx⟩).property
  have heq : e.symm ⟨u, hUV u.property⟩ = e.symm ⟨x, hx⟩ := Subtype.ext hu
  have hux : (u : E) = x := congrArg Subtype.val (e.symm.injective heq)
  exact hux ▸ u.property

/-- A prescribed actual PL interval on a disk rim has a
complementary PL interval, with the whole original rim as
union and exactly the two named endpoints as intersection.
See Alexander pp. 6--8, Hudson pp. 15--19 and
M76 derivation 286d. -/
theorem IsFinitePLBallPair.exists_boundary_arc_complement
    {s q U : Set E} {a b : E}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (hU : IsFinitePLBallPair ℝ U {a, b})
    (hUq : U ⊆ q) (hab : a ≠ b) :
    ∃ V : Set E, IsFinitePLBallPair ℝ V {a, b} ∧
      U ∪ V = q ∧ U ∩ V = {a, b} := by
  obtain ⟨V, W, hV, hW, hVW, hinter⟩ := hs.exists_boundary_arcs
    (hUq (hU.1 (by simp))) (hUq (hU.1 (by simp))) hab
  have hcover : U \ {a, b} ⊆ V ∪ W := sdiff_subset.trans (hUq.trans hVW.symm.subset)
  have hside : U ⊆ V ∨ U ⊆ W := by
    by_cases hsub : U \ {a, b} ⊆ V
    · left
      intro x hx
      by_cases hm : x ∈ ({a, b} : Set E)
      · exact hV.1 hm
      · exact hsub ⟨hx, hm⟩
    · right
      obtain ⟨x, hx, hxV⟩ := not_subset.mp hsub
      have hxW : x ∈ W := (hcover hx).resolve_left hxV
      intro y hy
      by_cases hym : y ∈ ({a, b} : Set E)
      · exact hW.1 hym
      · by_contra hyW
        have hyV : y ∈ V := (hcover ⟨hy, hym⟩).resolve_right hyW
        obtain ⟨z, hz, hzVW⟩ :=
          isPreconnected_closed_iff.mp hU.isConnected_sdiff.isPreconnected V W
            hV.isCompact.isClosed hW.isCompact.isClosed hcover
            ⟨y, ⟨hy, hym⟩, hyV⟩ ⟨x, hx, hxW⟩
        exact hz.2 (hinter.subset hzVW)
  rcases hside with hUV | hUW
  · have heq := hU.eq_of_subset_with_same_endpoints hV hUV hab
    exact ⟨W, hW, heq.symm ▸ hVW, heq.symm ▸ hinter⟩
  · have heq := hU.eq_of_subset_with_same_endpoints hW hUW hab
    refine ⟨V, hV, ?_, ?_⟩
    · rw [heq, union_comm]
      exact hVW
    · rw [heq, inter_comm]
      exact hinter

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.TriangleDiskRegions
section
/-!
# Fixed convex triangle regions for gluing disks

Two oppositely placed triangles share a vertical edge. Explicit
convex-hull inequalities identify their intersection and union.
These are the target models in Erickson's polygon disk induction,
pp. 8--10. See M76 derivation 118.
-/

set_option autoImplicit false

open Set

namespace TriangleDiskModel

/-- The right triangle, with the common edge directed downward.
See M76 derivation 118. -/
def rightTriangle : Polygon (ℝ × ℝ) 3 := ⟨![(0, 0), (1, 0), (0, 1)]⟩

/-- The left triangle, with the common edge directed upward.
See M76 derivation 118. -/
def leftTriangle : Polygon (ℝ × ℝ) 3 := ⟨![(0, 1), (-1, 0), (0, 0)]⟩

/-- The outer convex triangle formed by the two pieces.
See M76 derivation 118. -/
def wholeTriangle : Polygon (ℝ × ℝ) 3 := ⟨![(-1, 0), (1, 0), (0, 1)]⟩

private theorem independent_horizontal {a b : ℝ} (hab : a ≠ b) :
    AffineIndependent ℝ ![(a, (0 : ℝ)), (b, 0), (0, 1)] := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  have h : AffineIndependent ℝ ![(a, (0 : ℝ)), (0, 1), (b, 0)] := by
    apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
    · simpa only [ne_eq, Prod.mk.injEq, and_true] using hab
    · simp [S]
    · simp [S]
    · simp [S]
  exact h.comm_right

/-- The right target triangle is nondegenerate.
See M76 derivation 118. -/
theorem independent_rightTriangle : AffineIndependent ℝ rightTriangle :=
  independent_horizontal (by norm_num)

/-- The left target triangle is nondegenerate.
See M76 derivation 118. -/
theorem independent_leftTriangle : AffineIndependent ℝ leftTriangle :=
  (independent_horizontal (a := -1) (b := 0) (by norm_num)).comm_right.comm_left

/-- The whole target triangle is nondegenerate.
See M76 derivation 118. -/
theorem independent_wholeTriangle : AffineIndependent ℝ wholeTriangle :=
  independent_horizontal (by norm_num)

private theorem hull_le (P : Polygon (ℝ × ℝ) 3) (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ i, L (P i) ≤ r) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range P)) : L x ≤ r :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) ((convex_Iic r).linear_preimage L) hx

private theorem hull_ge (P : Polygon (ℝ × ℝ) 3) (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (r : ℝ)
    (h : ∀ i, r ≤ L (P i)) {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ (range P)) : r ≤ L x :=
  convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) ((convex_Ici r).linear_preimage L) hx

/-- Exact halfspace inequalities for the right closed triangle.
See M76 derivation 118. -/
theorem mem_right_region_iff (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range rightTriangle) ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨hull_ge _ (LinearMap.fst ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [rightTriangle]) hx,
      hull_ge _ (LinearMap.snd ℝ ℝ ℝ) 0
        (by intro i; fin_cases i <;> norm_num [rightTriangle]) hx,
      hull_le _ (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [rightTriangle]) hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype ![1 - x.1 - x.2, x.1, x.2] rightTriangle
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, rightTriangle]

/-- Exact halfspace inequalities for the left closed triangle.
See M76 derivation 118. -/
theorem mem_left_region_iff (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range leftTriangle) ↔ x.1 ≤ 0 ∧ 0 ≤ x.2 ∧ x.2 - x.1 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨hull_le _ (LinearMap.fst ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [leftTriangle]) hx,
      hull_ge _ (LinearMap.snd ℝ ℝ ℝ) 0
        (by intro i; fin_cases i <;> norm_num [leftTriangle]) hx,
      hull_le _ (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [leftTriangle]) hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype ![x.2, -x.1, 1 + x.1 - x.2] leftTriangle
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
      ring
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, leftTriangle]

/-- Exact halfspace inequalities for the whole closed triangle.
See M76 derivation 118. -/
theorem mem_whole_region_iff (x : ℝ × ℝ) :
    x ∈ convexHull ℝ (range wholeTriangle) ↔
      0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 ∧ x.2 - x.1 ≤ 1 := by
  constructor
  · intro hx
    exact ⟨hull_ge _ (LinearMap.snd ℝ ℝ ℝ) 0
      (by intro i; fin_cases i <;> norm_num [wholeTriangle]) hx,
      hull_le _ (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [wholeTriangle]) hx,
      hull_le _ (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) 1
        (by intro i; fin_cases i <;> norm_num [wholeTriangle]) hx⟩
  · rintro ⟨hy, hp, hm⟩
    apply mem_convexHull_of_exists_fintype
      ![(1 - x.2 - x.1) / 2, (1 - x.2 + x.1) / 2, x.2] wholeTriangle
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
      ring
    · exact mem_range_self
    · apply Prod.ext <;> simp [Fin.sum_univ_succ, wholeTriangle]
      ring

/-- The common vertical edge is described by its height.
See M76 derivation 118. -/
theorem mem_common_edge_iff (x : ℝ × ℝ) :
    x ∈ segment ℝ (0, 1) (0, 0) ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    change a * 0 + b * 0 = 0 ∧ 0 ≤ a * 1 + b * 0 ∧ a * 1 + b * 0 ≤ 1
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨x.2, 1 - x.2, hy, by linarith, by ring, ?_⟩
    apply Prod.ext <;> simp [hx]

/-- The open common edge excludes both endpoints.
See M76 derivation 118. -/
theorem mem_open_common_edge_iff (x : ℝ × ℝ) :
    x ∈ openSegment ℝ (0, 1) (0, 0) ↔ x.1 = 0 ∧ 0 < x.2 ∧ x.2 < 1 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    change a * 0 + b * 0 = 0 ∧ 0 < a * 1 + b * 0 ∧ a * 1 + b * 0 < 1
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨x.2, 1 - x.2, hy, by linarith, by ring, ?_⟩
    apply Prod.ext <;> simp [hx]

/-- The two closed target pieces cover exactly the whole
convex target triangle. See M76 derivation 118. -/
theorem region_union : convexHull ℝ (range rightTriangle) ∪ convexHull ℝ (range leftTriangle) =
    convexHull ℝ (range wholeTriangle) := by
  ext x
  simp only [mem_union, mem_right_region_iff, mem_left_region_iff, mem_whole_region_iff]
  constructor
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩) <;> exact ⟨hy, by linarith, by linarith⟩
  · rintro ⟨hy, hp, hm⟩
    rcases le_total 0 x.1 with hx | hx
    · exact Or.inl ⟨hx, hy, hp⟩
    · exact Or.inr ⟨hx, hy, hm⟩

/-- The two closed target pieces meet precisely in their
common vertical edge. See M76 derivation 118. -/
theorem region_inter : convexHull ℝ (range rightTriangle) ∩ convexHull ℝ (range leftTriangle) =
    segment ℝ (0, 1) (0, 0) := by
  ext x
  simp only [mem_inter_iff, mem_right_region_iff, mem_left_region_iff, mem_common_edge_iff]
  constructor
  · rintro ⟨⟨hx, hy, hp⟩, ⟨hx', _, hm⟩⟩
    exact ⟨by linarith, hy, by linarith⟩
  · rintro ⟨hx, hy, hy'⟩
    exact ⟨⟨by linarith, hy, by linarith⟩, ⟨by linarith, hy, by linarith⟩⟩

end TriangleDiskModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FrontierPieceMembership
section
/-!
# Frontier membership on a contained piece

When the part of a smaller frontier away from the larger frontier
lies inside the larger set, removing precisely that interior part
recovers the larger frontier on the smaller piece. This is the
boundary invariant for Erickson's polygon gluing, pp. 8--10;
see M76 derivation 118.
-/

set_option autoImplicit false

open Set

/-- On a contained piece, the outer frontier is the piece's
frontier minus its designated interior attachment part.
No closedness or regularity assumption is needed.
See M76 derivation 118. -/
theorem frontier_mem_iff_of_subset {X : Type*} [TopologicalSpace X]
    {s t d : Set X} (hts : t ⊆ s) (hfront : frontier t ⊆ frontier s ∪ d)
    (hd : d ⊆ interior s) {x : X} (hx : x ∈ t) :
    x ∈ frontier s ↔ x ∈ frontier t ∧ x ∉ d := by
  constructor
  · intro hxs
    exact ⟨⟨subset_closure hx, fun hxt => hxs.2 (interior_mono hts hxt)⟩,
      fun hxd => hxs.2 (hd hxd)⟩
  · rintro ⟨hxt, hxd⟩
    exact (hfront hxt).resolve_right hxd
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.TriangleDiskPartition
section
/-!
# The outer boundary of the two target triangles

The open common edge lies inside the whole triangle. The outer
frontier on each piece is its frontier minus this open edge,
with both endpoints retained. See Erickson pp. 8--10 and M76
derivation 118.
-/

set_option autoImplicit false

open Set

namespace TriangleDiskModel

/-- The open attachment edge is inside the convex union of
the target pieces. See M76 derivation 118. -/
theorem open_common_edge_subset_interior : openSegment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
    interior (convexHull ℝ (range wholeTriangle)) := by
  let O : Set (ℝ × ℝ) := {x | 0 < x.2 ∧ x.1 + x.2 < 1 ∧ x.2 - x.1 < 1}
  have ho : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const))
  have hs : O ⊆ convexHull ℝ (range wholeTriangle) := fun x hx =>
    (mem_whole_region_iff x).mpr ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  intro x hx
  apply interior_maximal hs ho
  obtain ⟨hx0, hy, hy'⟩ := (mem_open_common_edge_iff x).mp hx
  exact ⟨hy, by simpa [hx0] using hy', by simpa [hx0] using hy'⟩

private theorem right_frontier : frontier (convexHull ℝ (range rightTriangle)) =
    segment ℝ (0, 0) (1, 0) ∪ segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (0, 0) := by
  rw [rightTriangle.frontier_convexHull_triangle independent_rightTriangle]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, rightTriangle, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]

private theorem left_frontier : frontier (convexHull ℝ (range leftTriangle)) =
    segment ℝ (0, 1) (-1, 0) ∪ segment ℝ (-1, 0) (0, 0) ∪ segment ℝ (0, 0) (0, 1) := by
  rw [leftTriangle.frontier_convexHull_triangle independent_leftTriangle]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, leftTriangle, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]

private theorem whole_frontier : frontier (convexHull ℝ (range wholeTriangle)) =
    segment ℝ (-1, 0) (1, 0) ∪ segment ℝ (1, 0) (0, 1) ∪ segment ℝ (0, 1) (-1, 0) := by
  rw [wholeTriangle.frontier_convexHull_triangle independent_wholeTriangle]
  ext x
  simp [Polygon.boundary, Polygon.edgeSet, wholeTriangle, Fin.exists_fin_succ,
    affineSegment_eq_segment, or_assoc]

private theorem origin_mem_base : ((0, 0) : ℝ × ℝ) ∈ segment ℝ (-1, 0) (1, 0) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext <;> norm_num

private theorem common_edge_subset_frontier_union_open :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range wholeTriangle)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [whole_frontier, ← insert_endpoints_openSegment]
  rintro x (rfl | rfl | hx)
  · exact Or.inl (Or.inl (Or.inr (right_mem_segment ℝ _ _)))
  · exact Or.inl (Or.inl (Or.inl origin_mem_base))
  · exact Or.inr hx

private theorem right_frontier_subset : frontier (convexHull ℝ (range rightTriangle)) ⊆
    frontier (convexHull ℝ (range wholeTriangle)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [right_frontier]
  rintro x ((hx | hx) | hx)
  · left
    rw [whole_frontier]
    exact Or.inl (Or.inl ((convex_segment (𝕜 := ℝ) (-1, 0) (1, 0)).segment_subset
      origin_mem_base (right_mem_segment ℝ _ _) hx))
  · left
    rw [whole_frontier]
    exact Or.inl (Or.inr hx)
  · exact common_edge_subset_frontier_union_open hx

private theorem left_frontier_subset : frontier (convexHull ℝ (range leftTriangle)) ⊆
    frontier (convexHull ℝ (range wholeTriangle)) ∪ openSegment ℝ (0, 1) (0, 0) := by
  rw [left_frontier]
  rintro x ((hx | hx) | hx)
  · left
    rw [whole_frontier]
    exact Or.inr hx
  · left
    rw [whole_frontier]
    exact Or.inl (Or.inl ((convex_segment (𝕜 := ℝ) (-1, 0) (1, 0)).segment_subset
      (left_mem_segment ℝ _ _) origin_mem_base hx))
  · exact common_edge_subset_frontier_union_open (by rwa [segment_symm])

/-- The outer frontier on either target piece is precisely
its own frontier with the open common edge removed.
See M76 derivation 118. -/
theorem frontier_membership :
    (∀ x ∈ convexHull ℝ (range rightTriangle),
      x ∈ frontier (convexHull ℝ (range wholeTriangle)) ↔
        x ∈ frontier (convexHull ℝ (range rightTriangle)) ∧ x ∉ openSegment ℝ (0, 1) (0, 0)) ∧
    (∀ x ∈ convexHull ℝ (range leftTriangle),
      x ∈ frontier (convexHull ℝ (range wholeTriangle)) ↔
        x ∈ frontier (convexHull ℝ (range leftTriangle)) ∧ x ∉ openSegment ℝ (0, 1) (0, 0)) := by
  have hR : convexHull ℝ (range rightTriangle) ⊆ convexHull ℝ (range wholeTriangle) := by
    rw [← region_union]
    exact subset_union_left
  have hL : convexHull ℝ (range leftTriangle) ⊆ convexHull ℝ (range wholeTriangle) := by
    rw [← region_union]
    exact subset_union_right
  exact ⟨fun _ hx => frontier_mem_iff_of_subset hR right_frontier_subset
    open_common_edge_subset_interior hx,
    fun _ hx => frontier_mem_iff_of_subset hL left_frontier_subset
      open_common_edge_subset_interior hx⟩

end TriangleDiskModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.TriangleDiskAttachmentModel
section
/-!
# The complete target pair for attaching two PL disks

The fixed opposite triangles have one common PL interval. Their complementary
boundary arcs form exactly the frontier of the whole convex triangle, including
both endpoints of the common interval. This is the planar attachment used in
Putman's surface classification, Theorem 5.1, pp. 15--16, reconstructed in
M76 Dehn derivation 021, section 4.
-/

set_option autoImplicit false

open Set

namespace TriangleDiskModel

/-- The common edge of the two fixed triangles is a finite PL interval with
its two actual endpoints. See Dehn derivation 021, section 4. -/
theorem isFinitePLBallPair_common_edge :
    IsFinitePLBallPair ℝ (segment ℝ ((0, 1) : ℝ × ℝ) (0, 0)) {(0, 1), (0, 0)} := by
  have h := isFinitePLBallPair_affine_interval zero_lt_one
    (ContinuousAffineMap.lineMap ((0, 1) : ℝ × ℝ) (0, 0))
    (AffineMap.lineMap_injective ℝ (by norm_num)).injOn
  simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h

private theorem common_edge_subset_right_frontier :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range rightTriangle)) := by
  rw [rightTriangle.frontier_convexHull_triangle independent_rightTriangle]
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨2, by simpa [Polygon.edgeSet, rightTriangle, affineSegment_eq_segment] using hx⟩

private theorem common_edge_subset_left_frontier :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) ⊆
      frontier (convexHull ℝ (range leftTriangle)) := by
  rw [leftTriangle.frontier_convexHull_triangle independent_leftTriangle]
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨2, by
    simpa [Polygon.edgeSet, leftTriangle, affineSegment_eq_segment, segment_symm] using hx⟩

private theorem common_edge_sdiff_endpoints :
    segment ℝ ((0, 1) : ℝ × ℝ) (0, 0) \ {(0, 1), (0, 0)} =
      openSegment ℝ (0, 1) (0, 0) := by
  ext x
  simp only [mem_sdiff, mem_common_edge_iff, mem_open_common_edge_iff, mem_insert_iff,
    mem_singleton_iff, Prod.ext_iff]
  constructor
  · rintro ⟨⟨hx, hy, hy'⟩, hne⟩
    refine ⟨hx, lt_of_le_of_ne hy ?_, lt_of_le_of_ne hy' ?_⟩
    · intro h
      exact hne (Or.inr ⟨hx, h.symm⟩)
    · intro h
      exact hne (Or.inl ⟨hx, h⟩)
  · rintro ⟨hx, hy, hy'⟩
    refine ⟨⟨hx, hy.le, hy'.le⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact (ne_of_lt hy') h
    · exact (ne_of_gt hy) h

/-- Complementary arcs of the fixed triangle rims give actual disk pairs
whose union has exactly their outer arcs as its boundary. The shared interval
and both endpoints remain literal. See Dehn derivation 021, section 4. -/
theorem exists_disk_attachment_model :
    ∃ b c : Set (ℝ × ℝ),
      IsFinitePLBallPair (ℝ × ℝ) (convexHull ℝ (range rightTriangle))
        (b ∪ segment ℝ (0, 1) (0, 0)) ∧
      IsFinitePLBallPair (ℝ × ℝ) (convexHull ℝ (range leftTriangle))
        (c ∪ segment ℝ (0, 1) (0, 0)) ∧
      IsFinitePLBallPair ℝ b {(0, 1), (0, 0)} ∧
      IsFinitePLBallPair ℝ c {(0, 1), (0, 0)} ∧
      b ∩ segment ℝ (0, 1) (0, 0) = {(0, 1), (0, 0)} ∧
      c ∩ segment ℝ (0, 1) (0, 0) = {(0, 1), (0, 0)} ∧
      IsFinitePLBallPair (ℝ × ℝ)
        (convexHull ℝ (range rightTriangle) ∪ convexHull ℝ (range leftTriangle))
        (b ∪ c) := by
  have hR := rightTriangle.isFinitePLBallPair_convexHull_triangle independent_rightTriangle
  have hL := leftTriangle.isFinitePLBallPair_convexHull_triangle independent_leftTriangle
  have hW := wholeTriangle.isFinitePLBallPair_convexHull_triangle independent_wholeTriangle
  obtain ⟨b, hb, hIb, hiIb⟩ := hR.exists_boundary_arc_complement
    isFinitePLBallPair_common_edge common_edge_subset_right_frontier (by norm_num)
  obtain ⟨c, hc, hIc, hiIc⟩ := hL.exists_boundary_arc_complement
    isFinitePLBallPair_common_edge common_edge_subset_left_frontier (by norm_num)
  have hbR : b ⊆ convexHull ℝ (range rightTriangle) :=
    fun _ hx => hR.1 (hIb ▸ Or.inr hx)
  have hcL : c ⊆ convexHull ℝ (range leftTriangle) :=
    fun _ hx => hL.1 (hIc ▸ Or.inr hx)
  have hbmem (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (range rightTriangle)) :
      x ∈ b ↔ x ∈ frontier (convexHull ℝ (range wholeTriangle)) := by
    rw [frontier_membership.1 x hx, ← hIb, ← common_edge_sdiff_endpoints]
    have hends : x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) → x ∈ b := fun hx => hb.1 hx
    have hmeet : x ∈ segment ℝ (0, 1) (0, 0) → x ∈ b →
        x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) :=
      fun hi hb' => hiIb.subset ⟨hi, hb'⟩
    simp only [mem_union, mem_sdiff]
    tauto
  have hcmem (x : ℝ × ℝ) (hx : x ∈ convexHull ℝ (range leftTriangle)) :
      x ∈ c ↔ x ∈ frontier (convexHull ℝ (range wholeTriangle)) := by
    rw [frontier_membership.2 x hx, ← hIc, ← common_edge_sdiff_endpoints]
    have hends : x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) → x ∈ c := fun hx => hc.1 hx
    have hmeet : x ∈ segment ℝ (0, 1) (0, 0) → x ∈ c →
        x ∈ ({(0, 1), (0, 0)} : Set (ℝ × ℝ)) :=
      fun hi hc' => hiIc.subset ⟨hi, hc'⟩
    simp only [mem_union, mem_sdiff]
    tauto
  have hboundary : b ∪ c = frontier (convexHull ℝ (range wholeTriangle)) := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact (hbmem x (hbR hx)).mp hx
      · exact (hcmem x (hcL hx)).mp hx
    · intro x hx
      have hcarrier := hW.1 hx
      rw [← region_union] at hcarrier
      rcases hcarrier with hxr | hxl
      · exact Or.inl ((hbmem x hxr).mpr hx)
      · exact Or.inr ((hcmem x hxl).mpr hx)
  refine ⟨b, c, ?_, ?_, hb, hc, ?_, ?_, ?_⟩
  · rwa [union_comm, hIb]
  · rwa [union_comm, hIc]
  · rwa [inter_comm]
  · rwa [inter_comm]
  · rwa [region_union, hboundary]

end TriangleDiskModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedralIntersections
section
/-!
# Exact finite triangulations of polyhedral intersections

Intersect the first complex with the affine inequalities of each
face of the second, then triangulate their finite union. This
supplies the shared disk boundaries in Alexander's attachment
argument, p. 7. See Hudson 1969, pp. 12--19 and derivation 126.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The intersection of two finite geometric carriers has an
actual finite triangulation, without compatibility of their
original faces. See Hudson pp. 12--14 and derivation 126. -/
theorem exists_finite_triangulation_inter (K J : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = K.space ∩ J.space := by
  classical
  let : Finite J.faces := hJ.to_subtype
  choose H hH using fun t : J.faces =>
    t.val.exists_affine_halfspaces_convexHull (J.indep t.property)
  choose R hR hspace using fun t : J.faces =>
    K.exists_finite_triangulation_inter_halfspaces hK (H t)
  obtain ⟨L, hL, hLspace, _⟩ := exists_finite_triangulation_iUnion R hR
  refine ⟨L, hL, hLspace.trans ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t, hxt⟩ := mem_iUnion.mp hx
    rw [hspace t, ← hH t] at hxt
    exact ⟨hxt.1, J.convexHull_subset_space t.property hxt.2⟩
  · rintro ⟨hxK, hxJ⟩
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxJ
    apply mem_iUnion.mpr
    refine ⟨⟨t, ht⟩, ?_⟩
    rw [hspace, ← hH]
    exact ⟨hxK, hxt⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBoundaryPieceGluing
section
/-!
# Gluing a prescribed PL boundary piece to its complementary ball

Extend along the exact common boundary and paste, retaining the
marked piece pointwise and identifying both pieces. See Alexander
1924, p. 7, Hudson 1969, pp. 15--19 and M76 derivation 133.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A prescribed finite PL map of one piece extends over a
union when the complementary pieces are PL balls and meet it
exactly in their specified boundaries. Both pieces are retained
as marked sets. See Alexander p. 7 and M76 derivation 133. -/
theorem IsFinitePLBallPair.exists_union_homeomorph_of_boundary_piece
    {b d q : Set X} {B D Q : Set Y}
    (hb : IsFinitePLBallPair V b q) (hB : IsFinitePLBallPair V B Q)
    (hinter : b ∩ d = q) (hInter : B ∩ D = Q)
    (e : d ≃ₜ D) (he : e.IsFinitePL)
    (hmem : ∀ x : d, (x : X) ∈ q ↔ (e x : Y) ∈ Q) :
    ∃ H : (b ∪ d : Set X) ≃ₜ (B ∪ D : Set Y), H.IsFinitePL ∧
      (∀ x : d, H ⟨x, Or.inr x.property⟩ = ⟨e x, Or.inr (e x).property⟩) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ d ↔ (H x : Y) ∈ D) := by
  have hbcopy := hb
  have hecopy := he
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKb, _⟩, _⟩, _⟩ := hbcopy
  obtain ⟨_, ⟨J, hJ, hJd, _⟩, _⟩ := hecopy
  obtain ⟨L, hL, hLq⟩ := K.exists_finite_triangulation_inter J hK hJ
  rw [hKb, hJd, hinter] at hLq
  have hqd : q ⊆ d := by rw [← hinter]; exact inter_subset_right
  have hQD : Q ⊆ D := by rw [← hInter]; exact inter_subset_right
  let eq := e.restrictSubsets hqd hQD hmem
  have heq : eq.IsFinitePL := he.restrictSubsets hqd hQD hmem L hL hLq
  obtain ⟨eb, heb, hebq, hebmem⟩ := hb.exists_extension hB eq heq
  have hoverlap (x : b) : (x : X) ∈ d ↔ (eb x : Y) ∈ D := by
    have hx : (x : X) ∈ d ↔ (x : X) ∈ q := by
      rw [← hinter]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (eb x : Y) ∈ Q ↔ (eb x : Y) ∈ D := by
      rw [← hInter]
      simp only [mem_inter_iff, (eb x).property, true_and]
    exact hx.trans ((hebmem x).trans hy)
  have hagree (x : X) (hxb : x ∈ b) (hxd : x ∈ d) :
      (eb ⟨x, hxb⟩ : Y) = e ⟨x, hxd⟩ := by
    have hxq : x ∈ q := hinter ▸ And.intro hxb hxd
    exact congrArg (fun y : B => (y : Y)) (hebq ⟨x, hxq⟩)
  obtain ⟨H, hH, hHb, hHd⟩ := Homeomorph.exists_union_finitePL eb e heb he hoverlap hagree
  have hkeep (x : d) : H ⟨x, Or.inr x.property⟩ =
      ⟨e x, Or.inr (e x).property⟩ := Subtype.ext (hHd x)
  exact ⟨H, hH, hkeep,
    H.mem_subset_iff_of_extension eb subset_union_left subset_union_left
      (fun x => Subtype.ext (hHb x)),
    H.mem_subset_iff_of_extension e subset_union_right subset_union_right hkeep⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLMarkedBallExtension
section
/-!
# Extending a prescribed map of a marked PL ball boundary

Extend the shared-boundary map across the complementary disk,
paste the complete boundary map and extend across the ball. The
prescribed piece is retained pointwise. See Alexander 1924, p. 7,
Hudson 1969, pp. 15--19 and M76 derivations 127, 133.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V W X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A prescribed finite PL map of one boundary piece extends
across a ball when the complementary boundary pieces are finite
PL balls, retaining both pieces exactly. See Alexander p. 7,
Hudson pp. 15--19 and M76 derivation 127. -/
theorem IsFinitePLBallPair.exists_extension_of_boundary_piece
    {s b d c : Set X} {t B D C : Set Y}
    (hs : IsFinitePLBallPair V s (b ∪ d)) (ht : IsFinitePLBallPair V t (B ∪ D))
    (hb : IsFinitePLBallPair W b c) (hB : IsFinitePLBallPair W B C)
    (hinter : b ∩ d = c) (hInter : B ∩ D = C)
    (e : d ≃ₜ D) (he : e.IsFinitePL)
    (hmem : ∀ x : d, (x : X) ∈ c ↔ (e x : Y) ∈ C) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ x : d, H ⟨x, hs.1 (Or.inr x.property)⟩ =
        ⟨e x, ht.1 (Or.inr (e x).property)⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
      (∀ x : s, (x : X) ∈ d ↔ (H x : Y) ∈ D) := by
  obtain ⟨E, hE, hEd, hEbmem, hEdmem⟩ :=
    hb.exists_union_homeomorph_of_boundary_piece hB hinter hInter e he hmem
  obtain ⟨H, hH, hHE, hHmem⟩ := hs.exists_extension ht E hE
  have hHd (x : d) : H ⟨x, hs.1 (Or.inr x.property)⟩ =
      ⟨e x, ht.1 (Or.inr (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : t => (y : Y)) (hHE ⟨x, Or.inr x.property⟩)).trans
      (congrArg (fun y : (B ∪ D : Set Y) => (y : Y)) (hEd x))
  have hpiece (a : Set X) (A : Set Y) (ha : a ⊆ b ∪ d) (hA : A ⊆ B ∪ D)
      (hEa : ∀ x : (b ∪ d : Set X), (x : X) ∈ a ↔ (E x : Y) ∈ A) (x : s) :
      (x : X) ∈ a ↔ (H x : Y) ∈ A := by
    constructor
    · intro hx
      have hv := congrArg (fun y : t => (y : Y)) (hHE ⟨x, ha hx⟩)
      rw [hv]
      exact (hEa ⟨x, ha hx⟩).mp hx
    · intro hx
      have hxb := (hHmem x).mpr (hA hx)
      have hv := congrArg (fun y : t => (y : Y)) (hHE ⟨x, hxb⟩)
      exact (hEa ⟨x, hxb⟩).mpr (hv ▸ hx)
  exact ⟨H, hH, hHd,
    hpiece b B subset_union_left subset_union_left hEbmem,
    hpiece d D subset_union_right subset_union_right hEdmem⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundaryUnionMembership
section
/-!
# Outer-boundary membership in an attached pair

On one ball, the other ball's outer boundary contributes only
points already in the first outer boundary, because the carriers
meet in the attachment disk and its boundary is shared. See
Alexander 1924, p. 7 and M76 derivation 129.
-/

set_option autoImplicit false

namespace Set

/-- On one carrier, the other boundary piece adds no points
outside the first boundary piece when their overlap is confined
to the shared attachment boundary. See M76 derivation 129. -/
theorem mem_union_iff_of_intersections {X : Type*} {s u b c d q : Set X}
    (hcu : c ⊆ u) (hqb : q ⊆ b) (hsu : s ∩ u = d) (hcd : c ∩ d = q)
    {x : X} (hx : x ∈ s) : x ∈ b ∪ c ↔ x ∈ b := by
  constructor
  · rintro (hxb | hxc)
    · exact hxb
    · have hxd : x ∈ d := hsu ▸ And.intro hx (hcu hxc)
      exact hqb (hcd ▸ And.intro hxc hxd)
  · exact Or.inl

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.FinitePLDiskAttachment
section
/-!
# Attaching actual PL disks along a complete boundary interval

One marked interval map extends across both disks to the fixed opposite
triangles. Exact overlap permits finite PL gluing, and the complete outer rim
is retained. This supplies the actual disk induction in Putman, Theorem 5.1,
pp. 15--16; see M76 Dehn derivation 021, section 4.
-/

set_option autoImplicit false

open Set TriangleDiskModel

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Two actual finite PL disks with complementary rim intervals glue along
their whole common interval to a disk with exactly the remaining rim arcs.
The interval map is constructed and extended on both sides. See Dehn
derivation 021, section 4, and Putman, Theorem 5.1, pp. 15--16. -/
theorem IsFinitePLBallPair.union_of_interval_attachment {s u b c d q : Set X}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s (b ∪ d))
    (hu : IsFinitePLBallPair (ℝ × ℝ) u (c ∪ d))
    (hb : IsFinitePLBallPair ℝ b q) (hc : IsFinitePLBallPair ℝ c q)
    (hd : IsFinitePLBallPair ℝ d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d) :
    IsFinitePLBallPair (ℝ × ℝ) (s ∪ u) (b ∪ c) := by
  obtain ⟨B, C, hR, hL, hB, hC, hBI, hCI, htarget⟩ := exists_disk_attachment_model
  obtain ⟨e, he, heq⟩ := hd.exists_homeomorph isFinitePLBallPair_common_edge
  obtain ⟨H, hH, hHd, hHb, hHD⟩ := hs.exists_extension_of_boundary_piece hR
    hb hB hbd hBI e he heq
  obtain ⟨G, hG, hGd, hGc, _⟩ := hu.exists_extension_of_boundary_piece hL
    hc hC hcd hCI e he heq
  have hoverlap (x : s) : (x : X) ∈ u ↔
      (H x : ℝ × ℝ) ∈ convexHull ℝ (range leftTriangle) := by
    have hx : (x : X) ∈ u ↔ (x : X) ∈ d := by
      rw [← hsu]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (H x : ℝ × ℝ) ∈ segment ℝ (0, 1) (0, 0) ↔
        (H x : ℝ × ℝ) ∈ convexHull ℝ (range leftTriangle) := by
      rw [← region_inter]
      simp only [mem_inter_iff, (H x).property, true_and]
    exact hx.trans ((hHD x).trans hy)
  have hagree (x : X) (hxs : x ∈ s) (hxu : x ∈ u) :
      (H ⟨x, hxs⟩ : ℝ × ℝ) = G ⟨x, hxu⟩ := by
    have hxd : x ∈ d := hsu ▸ And.intro hxs hxu
    exact (congrArg (fun y : convexHull ℝ (range rightTriangle) => (y : ℝ × ℝ))
      (hHd ⟨x, hxd⟩)).trans
      (congrArg (fun y : convexHull ℝ (range leftTriangle) => (y : ℝ × ℝ))
        (hGd ⟨x, hxd⟩)).symm
  obtain ⟨E, hE, hEH, hEG⟩ := Homeomorph.exists_union_finitePL H G hH hG hoverlap hagree
  have hbs : b ⊆ s := fun _ hx => hs.1 (Or.inl hx)
  have hcu : c ⊆ u := fun _ hx => hu.1 (Or.inl hx)
  have hBR : B ⊆ convexHull ℝ (range rightTriangle) := fun _ hx => hR.1 (Or.inl hx)
  have hCL : C ⊆ convexHull ℝ (range leftTriangle) := fun _ hx => hL.1 (Or.inl hx)
  apply htarget.of_homeomorph (union_subset_union hbs hcu) E hE
  intro x
  rcases x.property with hxs | hxu
  · have hval : (E x : ℝ × ℝ) = H ⟨x, hxs⟩ := hEH ⟨x, hxs⟩
    rw [hval]
    exact (mem_union_iff_of_intersections hcu hb.1 hsu hcd hxs).trans
      ((hHb ⟨x, hxs⟩).trans
        (mem_union_iff_of_intersections hCL hB.1 region_inter hCI
          (H ⟨x, hxs⟩).property).symm)
  · have hval : (E x : ℝ × ℝ) = G ⟨x, hxu⟩ := hEG ⟨x, hxu⟩
    rw [hval, union_comm b c, union_comm B C]
    have hus : u ∩ s = d := by rwa [inter_comm]
    have hLR : convexHull ℝ (range leftTriangle) ∩ convexHull ℝ (range rightTriangle) =
        segment ℝ (0, 1) (0, 0) := by rw [inter_comm, region_inter]
    exact (mem_union_iff_of_intersections hbs hc.1 hus hbd hxu).trans
      ((hGc ⟨x, hxu⟩).trans
        (mem_union_iff_of_intersections hBR hC.1 hLR hBI (G ⟨x, hxu⟩).property).symm)

/-- Attaching two actual PL disks along an entire rim interval removes
exactly the open interval from the union of their rims. Both prescribed
endpoints remain on the whole output boundary. See Dehn derivation 021,
section 4, and Putman, Theorem 5.1, pp. 15--16. -/
theorem IsFinitePLBallPair.union_of_boundary_interval {s u b c d : Set X} {a z : X}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s b)
    (hu : IsFinitePLBallPair (ℝ × ℝ) u c)
    (hd : IsFinitePLBallPair ℝ d {a, z}) (hdb : d ⊆ b) (hdc : d ⊆ c)
    (haz : a ≠ z) (hsu : s ∩ u = d) :
    IsFinitePLBallPair (ℝ × ℝ) (s ∪ u) ((b ∪ c) \ (d \ {a, z})) := by
  obtain ⟨b', hb', hdb', hiDb⟩ := hs.exists_boundary_arc_complement hd hdb haz
  obtain ⟨c', hc', hdc', hiDc⟩ := hu.exists_boundary_arc_complement hd hdc haz
  have hs' : IsFinitePLBallPair (ℝ × ℝ) s (b' ∪ d) := by rwa [union_comm, hdb']
  have hu' : IsFinitePLBallPair (ℝ × ℝ) u (c' ∪ d) := by rwa [union_comm, hdc']
  have hb'd : b' ∩ d = {a, z} := by rwa [inter_comm]
  have hc'd : c' ∩ d = {a, z} := by rwa [inter_comm]
  have hboundary : (b ∪ c) \ (d \ {a, z}) = b' ∪ c' := by
    ext x
    have hendsb : x ∈ ({a, z} : Set X) → x ∈ b' := fun hx => hb'.1 hx
    have hendsc : x ∈ ({a, z} : Set X) → x ∈ c' := fun hx => hc'.1 hx
    have hmeetb : x ∈ d → x ∈ b' → x ∈ ({a, z} : Set X) :=
      fun hx hb => hiDb.subset ⟨hx, hb⟩
    have hmeetc : x ∈ d → x ∈ c' → x ∈ ({a, z} : Set X) :=
      fun hx hc => hiDc.subset ⟨hx, hc⟩
    rw [← hdb', ← hdc']
    simp only [mem_sdiff, mem_union]
    tauto
  rw [hboundary]
  exact hs'.union_of_interval_attachment hu' hb' hc' hd hb'd hc'd hsu

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.LeafFields.Mathlib.DualLeafAttachment
section
/-!
# Attaching an actual leaf block with its complete outer rim

A vertex having one neighbor in the retained full vertex set meets that
union in one complete dual interval. Both interval endpoints lie in the
remaining blocks, and no other interval point does. The checked planar
attachment therefore constructs the enlarged disk with its whole outer
mark. See Putman, Theorem 5.1, pp. 15--16, and M76 Dehn derivation 021,
section 5.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

private theorem face_of_mem_vertex_dualBlocks {p q x : E}
    (hp : x ∈ (K.barycentricDualBlock {p}).space)
    (hq : x ∈ (K.barycentricDualBlock {q}).space) : ({p, q} : Finset E) ∈ K.faces := by
  by_contra h
  have hx := (K.vertex_dualBlocks_space_inter p q).subset ⟨hp, hq⟩
  rw [K.barycentricDualBlock_space_eq_empty_of_not_face (Finset.insert_nonempty p {q}) h]
    at hx
  exact hx

/-- A block with exactly one original neighbor in a retained vertex set
meets its entire union in precisely that neighbor edge's whole dual block.
See Dehn derivation 021, section 5. -/
theorem vertexDualUnion_inter_leaf_block
    {S : Set K.vertices} {p q : K.vertices} (hq : q ∈ S)
    (hleaf : ∀ r ∈ S, ({p.val, r.val} : Finset E) ∈ K.faces → r = q) :
    K.vertexDualUnion S ∩ (K.barycentricDualBlock {p.val}).space =
      (K.barycentricDualBlock {p.val, q.val}).space := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx.1
    have he := hleaf r hr (K.face_of_mem_vertex_dualBlocks hx.2 hxr)
    subst r
    exact (K.vertex_dualBlocks_space_inter p.val q.val).subset ⟨hx.2, hxr⟩
  · intro x hx
    have hpair := (K.vertex_dualBlocks_space_inter p.val q.val).symm.subset hx
    exact ⟨mem_iUnion₂.mpr ⟨q, hq, hpair.2⟩, hpair.1⟩

variable [FiniteDimensional ℝ E]

/-- The actual leaf attachment constructs a PL disk on the enlarged union,
retaining the entire complementary-block interface as its rim. All interval
and endpoint geometry is derived from the original surface and unique leaf
neighbor; only the preceding smaller disk is the induction hypothesis.
See Dehn derivation 021, section 5. -/
theorem isFinitePLBallPair_vertexDualUnion_insert_of_leaf
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {S : Set K.vertices} {p q : K.vertices} (hp : p ∉ S) (hq : q ∈ S)
    (hedge : ({p.val, q.val} : Finset E) ∈ K.faces)
    (hleaf : ∀ r ∈ S, ({p.val, r.val} : Finset E) ∈ K.faces → r = q)
    (hS : IsFinitePLBallPair (ℝ × ℝ) (K.vertexDualUnion S) (K.vertexDualRim S)) :
    IsFinitePLBallPair (ℝ × ℝ) (K.vertexDualUnion (insert p S))
      (K.vertexDualRim (insert p S)) := by
  classical
  have hpq : p.val ≠ q.val := by
    intro h
    have he : p = q := Subtype.ext h
    exact hp (he.symm ▸ hq)
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  obtain ⟨t, _, u, _, _, _, _, _, hcent, hI, _, hcontact⟩ :=
    K.exists_surface_dual_edge_interval hbound hcofaces hpq hedge
  have hinter := K.vertexDualUnion_inter_leaf_block hq hleaf
  have hpI := K.dualEdge_space_subset_vertex_links p.property q.property hpq
  have hIold : (K.barycentricDualBlock {p.val, q.val}).space ⊆ K.vertexDualRim S := by
    intro x hx
    have hpair := hinter.symm.subset hx
    exact ⟨hpair.1, mem_iUnion₂.mpr ⟨p, hp, hpair.2⟩⟩
  have hInew : (K.barycentricDualBlock {p.val, q.val}).space ⊆
      (K.barycentricSubdivision.link p.val).space := fun _ hx => (hpI hx).1
  have hremain : (K.barycentricDualBlock {p.val, q.val}).space ∩
        K.vertexDualUnion (insert p S)ᶜ = {t.centroid ℝ id, u.centroid ℝ id} := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx.2
      have hrv : r.val ∈ K.vertices \ ({p.val, q.val} : Set E) := by
        refine ⟨r.property, ?_⟩
        rintro (h | h)
        · exact hr (Or.inl (Subtype.ext h))
        · have he : r = q := Subtype.ext h
          exact hr (Or.inr (he.symm ▸ hq))
      exact hcontact.subset ⟨hx.1, mem_iUnion₂.mpr ⟨r.val, hrv, hxr⟩⟩
    · intro x hx
      have hwhole := hcontact.symm.subset hx
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hwhole.2
      let rK : K.vertices := ⟨r, hr.1⟩
      have hrout : rK ∉ insert p S := by
        rintro (hrp | hrS)
        · exact hr.2 (Or.inl (congrArg Subtype.val hrp))
        · have hxp := (K.vertex_dualBlocks_space_inter p.val q.val).symm.subset hwhole.1
          have he := hleaf rK hrS (K.face_of_mem_vertex_dualBlocks hxp.1 hxr)
          exact hr.2 (Or.inr (congrArg Subtype.val he))
      exact ⟨hwhole.1, mem_iUnion₂.mpr ⟨rK, hrout, hxr⟩⟩
  have hpDisk := K.isFinitePLBallPair_barycentricDualBlock_vertex
    hpure hcofaces p.property (hlinks p.val p.property)
  have hglue := hS.union_of_boundary_interval hpDisk hI hIold hInew hcent hinter
  have hcarrier : K.vertexDualUnion (insert p S) =
      K.vertexDualUnion S ∪ (K.barycentricDualBlock {p.val}).space := by
    rw [K.vertexDualUnion_insert, union_comm]
  rw [hcarrier, K.vertexDualRim_insert_of_contact hp hinter hremain]
  exact hglue

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.DualTreeDisk
section
/-!
# The whole dual-block union of an induced finite tree is a PL disk

Remove a genuine graph leaf, retain the induced tree on the remaining actual
vertices, and apply the actual full-interval attachment. The induction keeps
the entire complementary-block interface as its rim. See Putman,
Theorem 5.1, pp. 15--16, and M76 Dehn derivation 021, section 5.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

private noncomputable def induceEraseIso {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (p : (S : Set V)) :
    (G.induce (S : Set V)).induce ({p}ᶜ : Set (S : Set V)) ≃g
      G.induce (S.erase p.val : Set V) where
  toEquiv :=
    { toFun := fun q => ⟨q.val.val, Finset.mem_erase.mpr
        ⟨fun h => q.property (mem_singleton_iff.mpr (Subtype.ext h)), q.val.property⟩⟩
      invFun := fun q => ⟨⟨q.val, (Finset.mem_erase.mp q.property).2⟩, by
        intro h
        exact (Finset.mem_erase.mp q.property).1
          (congrArg Subtype.val (mem_singleton_iff.mp h))⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := by intros; rfl

end SimpleGraph

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The actual union over any finite induced tree of original surface
vertices is a finite PL disk with its entire complementary-block interface
as rim. The proof constructs every attachment from the original surface;
there is no disk or regular-neighborhood supplier. See Dehn 021, section 5. -/
theorem isFinitePLBallPair_vertexDualUnion_of_induced_tree
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (S : Finset K.vertices)
    (htree : (K.vertexAbstractComplex.edgeGraph.induce (S : Set K.vertices)).IsTree) :
    IsFinitePLBallPair (ℝ × ℝ) (K.vertexDualUnion (S : Set K.vertices))
      (K.vertexDualRim (S : Set K.vertices)) := by
  classical
  revert htree
  refine S.strongInductionOn ?_
  intro A ih hA
  rcases subsingleton_or_nontrivial (A : Set K.vertices) with hsub | hnt
  · let : Subsingleton (A : Set K.vertices) := hsub
    obtain ⟨p⟩ := hA.connected.nonempty
    have hset : (A : Set K.vertices) = {p.val} := by
      ext v
      constructor
      · intro hv
        exact mem_singleton_iff.mpr
          (congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : (A : Set K.vertices)) p))
      · rintro rfl
        exact p.property
    rw [hset, K.vertexDualUnion_singleton, K.vertexDualRim_singleton]
    exact K.isFinitePLBallPair_barycentricDualBlock_vertex hpure hcofaces
      p.val.property (hlinks p.val.val p.val.property)
  · let : Nontrivial (A : Set K.vertices) := hnt
    obtain ⟨p, hp⟩ := hA.exists_vert_degree_one_of_nontrivial
    obtain ⟨q, hpq, hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hp
    have hrem : (K.vertexAbstractComplex.edgeGraph.induce
        (A.erase p.val : Set K.vertices)).IsTree := by
      apply (SimpleGraph.induceEraseIso K.vertexAbstractComplex.edgeGraph A p).isTree_iff.mp
      exact ⟨hA.connected.induce_compl_singleton_of_degree_eq_one hp,
        hA.isAcyclic.induce {p}ᶜ⟩
    have hsmall := ih (A.erase p.val) (Finset.erase_ssubset p.property) hrem
    have hq : q.val ∈ A.erase p.val := Finset.mem_erase.mpr
      ⟨fun h => hpq.ne (Subtype.ext h.symm), q.property⟩
    have hedge : ({p.val.val, q.val.val} : Finset E) ∈ K.faces := by
      have h := hpq.2
      change ({p.val, q.val} : Finset K.vertices).map (Function.Embedding.subtype _) ∈
        K.faces at h
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using h
    have hleaf (r : K.vertices) (hr : r ∈ A.erase p.val)
        (hpr : ({p.val.val, r.val} : Finset E) ∈ K.faces) : r = q.val := by
      let rA : (A : Set K.vertices) := ⟨r, (Finset.mem_erase.mp hr).2⟩
      have hadj : (K.vertexAbstractComplex.edgeGraph.induce (A : Set K.vertices)).Adj p rA := by
        refine ⟨?_, ?_⟩
        · intro h
          have he : p.val = r := h
          exact (Finset.mem_erase.mp hr).1 he.symm
        · change ({p.val, r} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
          simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
            using hpr
      exact congrArg Subtype.val (hunique rA hadj)
    have hnew := K.isFinitePLBallPair_vertexDualUnion_insert_of_leaf hpure hcofaces hlinks
      (S := (A.erase p.val : Set K.vertices)) (Finset.notMem_erase p.val A)
      hq hedge hleaf hsmall
    have hset : insert p.val (A.erase p.val : Set K.vertices) = (A : Set K.vertices) := by
      rw [← Finset.coe_insert, Finset.insert_erase p.property]
    rwa [hset] at hnew

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TriangularRoof
section
/-!
# A finite PL roof over the standard triangle

The minimum of the three triangle coordinates is nonnegative on
the closed triangle, positive in its interior and zero exactly on
its frontier. Its finite affine formulas provide the cap disks
used in Alexander's attachment, p. 7. See M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- The three affine coordinates of the standard planar triangle.
See M76 derivation 128. -/
def coordinates : Fin 3 → (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  ![(LinearMap.fst ℝ ℝ ℝ).toAffineMap, (LinearMap.snd ℝ ℝ ℝ).toAffineMap,
    AffineMap.const ℝ (ℝ × ℝ) 1 - (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap]

/-- The closed triangle serving as the common attachment disk.
See M76 derivation 128. -/
def base : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ coordinates i p}

/-- The height of the three-piece affine cap over the triangle.
See M76 derivation 128. -/
def roof (p : ℝ × ℝ) : ℝ := min p.1 (min p.2 (1 - p.1 - p.2))

/-- The coordinate inequalities define the actual standard
triangle convex hull. See M76 derivation 128. -/
theorem base_eq_triangle :
    base = convexHull ℝ (range TriangleDiskModel.rightTriangle) := by
  ext p
  rw [TriangleDiskModel.mem_right_region_iff]
  simp only [base, mem_ofPred_eq, coordinates, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2) ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1)
  constructor <;> rintro ⟨hx, hy, hz⟩ <;> exact ⟨hx, hy, by linarith⟩

/-- The triangular attachment base is compact.
See M76 derivation 128. -/
theorem isCompact_base : IsCompact base := by
  rw [base_eq_triangle]
  exact (finite_range _).isCompact_convexHull ℝ

/-- The attachment base is a finite PL disk with its entire
frontier. See M76 derivation 128. -/
theorem isFinitePLBallPair_base : IsFinitePLBallPair (ℝ × ℝ) base (frontier base) := by
  rw [base_eq_triangle]
  exact TriangleDiskModel.rightTriangle.isFinitePLBallPair_convexHull_triangle
    TriangleDiskModel.independent_rightTriangle

/-- Nonnegative roof height is equivalent to base membership.
See M76 derivation 128. -/
theorem roof_nonneg_iff (p : ℝ × ℝ) : 0 ≤ roof p ↔ p ∈ base := by
  simp [roof, base, coordinates, Fin.forall_fin_succ]

/-- The interior of the base is exactly the positive-roof region.
See M76 derivation 128. -/
theorem interior_base : interior base = {p | 0 < roof p} := by
  have hnonzero (i : Fin 3) : (-(coordinates i)).linear ≠ 0 := by
    intro h
    have hv := LinearMap.congr_fun h ((1, 1) : ℝ × ℝ)
    fin_cases i <;> norm_num [coordinates] at hv
  have hbase : base = {p | ∀ i, (-(coordinates i)) p ≤ 0} := by
    ext p
    simp [base]
  rw [hbase, interior_finite_affine_halfspaces _ hnonzero]
  ext p
  simp [roof, coordinates, Fin.forall_fin_succ]

/-- The whole base frontier is exactly the zero-roof set.
See M76 derivation 128. -/
theorem frontier_base : frontier base = {p | roof p = 0} := by
  rw [frontier, isCompact_base.isClosed.closure_eq, interior_base]
  ext p
  change (p ∈ base ∧ ¬ 0 < roof p) ↔ roof p = 0
  constructor
  · rintro ⟨hp, hn⟩
    exact le_antisymm (not_lt.mp hn) ((roof_nonneg_iff p).mpr hp)
  · intro hp
    exact ⟨(roof_nonneg_iff p).mp hp.ge, by simp [hp]⟩

/-- The roof lies below each of the three affine coordinates.
See M76 derivation 128. -/
theorem roof_le_coordinate (p : ℝ × ℝ) (i : Fin 3) : roof p ≤ coordinates i p := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

/-- The roof has an actual finite piecewise-affine certificate
on its whole triangular base. See M76 derivation 128. -/
theorem finitePiecewiseAffineOn_roof : FinitePiecewiseAffineOn roof base := by
  have hbase := isFinitePLBallPair_base
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hspace, _⟩, _⟩, _⟩ := hbase
  rw [← hspace]
  apply K.finitePiecewiseAffineOn_of_affine_minimum hK coordinates
  intro p _
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => coordinates i p)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (roof_le_coordinate p i) ?_, roof_le_coordinate p⟩
  exact le_min (hi 0 (Finset.mem_univ _))
    (le_min (hi 1 (Finset.mem_univ _)) (hi 2 (Finset.mem_univ _)))

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.FinitePLGraphs
section
/-!
# Finite PL graph embeddings

The identity in the first coordinate makes every graph map
injective. Its affine formulas transport finite PL ball pairs
with their complete specified boundaries. See Hudson 1969,
pp. 15--19 and the attachment caps in M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The graph map of a finite piecewise-affine map is finite
piecewise-affine on the same exact domain. See Hudson pp. 15--17
and M76 derivation 128. -/
theorem FinitePiecewiseAffineOn.graph {f : E → F} {s : Set E}
    (hf : FinitePiecewiseAffineOn f s) :
    FinitePiecewiseAffineOn (fun x => (x, f x)) s := by
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  refine ⟨K, hK, rfl, fun r hr => ?_⟩
  obtain ⟨a, ha⟩ := hfaces r hr
  exact ⟨(ContinuousAffineMap.id ℝ E).prod a, fun x hx => Prod.ext rfl (ha hx)⟩

end Geometry

namespace Set

/-- Graph inclusion transports a finite PL ball pair with the
exact graph of its boundary. See Hudson pp. 15--19 and the cap
construction in M76 derivation 128. -/
theorem IsFinitePLBallPair.graph {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {s b : Set E} (hs : IsFinitePLBallPair V s b)
    {f : E → F} (hf : FinitePiecewiseAffineOn f s) :
    IsFinitePLBallPair V ((fun x => (x, f x)) '' s) ((fun x => (x, f x)) '' b) :=
  hs.image hf.graph (fun _ _ _ _ h => congrArg Prod.fst h)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.TriangularCapDisks
section
/-!
# Explicit finite PL cap disks for ball attachment

Signed graphs of the triangular roof give cap disks sharing
exactly the rim of the planar attachment disk. All three disks
retain finite PL ball-pair certificates. See Alexander 1924,
p. 7, Hudson 1969, pp. 15--19 and M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- The standard planar attachment disk in three-space.
See M76 derivation 128. -/
def disk : Set ((ℝ × ℝ) × ℝ) := (fun x : ℝ × ℝ => (x, (0 : ℝ))) '' base

/-- Its entire triangular rim, as a subset of three-space.
See M76 derivation 128. -/
def rim : Set ((ℝ × ℝ) × ℝ) := (fun x : ℝ × ℝ => (x, (0 : ℝ))) '' frontier base

/-- The cap at signed height `h` over the standard triangular
base. Every parameter gives an embedded disk. See derivation 128. -/
def cap (h : ℝ) : Set ((ℝ × ℝ) × ℝ) := (fun x => (x, h * roof x)) '' base

/-- Exact point membership in the planar attachment disk.
See M76 derivation 128. -/
theorem mem_disk (p : (ℝ × ℝ) × ℝ) : p ∈ disk ↔ p.1 ∈ base ∧ p.2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, hp, Prod.ext rfl hz.symm⟩

/-- Exact point membership in the common rim.
See M76 derivation 128. -/
theorem mem_rim (p : (ℝ × ℝ) × ℝ) : p ∈ rim ↔ roof p.1 = 0 ∧ p.2 = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa only [frontier_base, mem_ofPred_eq] using hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, by rwa [frontier_base], Prod.ext rfl hz.symm⟩

/-- Exact point membership in a signed cap disk.
See M76 derivation 128. -/
theorem mem_cap (h : ℝ) (p : (ℝ × ℝ) × ℝ) :
    p ∈ cap h ↔ p.1 ∈ base ∧ p.2 = h * roof p.1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hp, hz⟩
    exact ⟨p.1, hp, Prod.ext rfl hz.symm⟩

/-- The planar attachment disk is a finite PL two-ball with
its exact rim. See M76 derivation 128. -/
theorem isFinitePLBallPair_disk : IsFinitePLBallPair (ℝ × ℝ) disk rim := by
  let a := (ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) (0 : ℝ))
  exact isFinitePLBallPair_base.affine_image a (fun _ _ _ _ h => congrArg Prod.fst h)

/-- Every signed cap is a finite PL two-ball with the same
specified rim, including the flat cap. See derivation 128. -/
theorem isFinitePLBallPair_cap (h : ℝ) : IsFinitePLBallPair (ℝ × ℝ) (cap h) rim := by
  let a : ℝ →ᴬ[ℝ] ℝ := (h • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hf : FinitePiecewiseAffineOn (fun x => h * roof x) base :=
    finitePiecewiseAffineOn_roof.postcomp a
  have hb : (fun x => (x, h * roof x)) '' frontier base = rim := by
    apply image_congr
    intro x hx
    have hx0 : roof x = 0 := by simpa only [frontier_base, mem_ofPred_eq] using hx
    exact Prod.ext rfl (by rw [hx0, mul_zero])
  have hpair := isFinitePLBallPair_base.graph hf
  rwa [hb] at hpair

/-- A nonflat cap meets the planar attachment disk precisely
in their common rim. See Alexander p. 7 and derivation 128. -/
theorem cap_inter_disk {h : ℝ} (hh : h ≠ 0) : cap h ∩ disk = rim := by
  ext p
  rw [mem_inter_iff, mem_cap, mem_disk, mem_rim]
  constructor
  · rintro ⟨⟨_, hp⟩, ⟨_, hz⟩⟩
    exact ⟨(mul_eq_zero.mp (hp.symm.trans hz)).resolve_left hh, hz⟩
  · rintro ⟨hp, hz⟩
    have hb := (roof_nonneg_iff p.1).mp hp.ge
    exact ⟨⟨hb, by rw [hz, hp, mul_zero]⟩, hb, hz⟩

/-- Caps with distinct signed heights meet precisely in the
common triangular rim. See Alexander p. 7 and derivation 128. -/
theorem cap_inter_cap {h k : ℝ} (hhk : h ≠ k) : cap h ∩ cap k = rim := by
  ext p
  rw [mem_inter_iff, mem_cap, mem_cap, mem_rim]
  constructor
  · rintro ⟨⟨_, hp⟩, ⟨_, hq⟩⟩
    have heq : (h - k) * roof p.1 = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr (hp.symm.trans hq)
    have hz := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hhk)
    exact ⟨hz, by simpa only [hz, mul_zero] using hp⟩
  · rintro ⟨hp, hz⟩
    have hb := (roof_nonneg_iff p.1).mp hp.ge
    exact ⟨⟨hb, by rw [hz, hp, mul_zero]⟩, hb, by rw [hz, hp, mul_zero]⟩

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.TriangularHalfBalls
section
/-!
# The two standard tetrahedral attachment balls

Four affine inequalities describe each half-ball. Its frontier
is the roof cap together with the common triangular disk, with
compactness and nonempty ambient interior explicit. See Alexander
1924, p. 7, Hudson 1969, pp. 12--19 and M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- The region between the attachment plane and a signed cap;
the parameters used for attachment are `1` and `-1`.
See M76 derivation 128. -/
def halfBall (h : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ h * p.2 ∧ h * p.2 ≤ roof p.1}

/-- Four affine nonpositive constraints defining a signed
half-ball. See M76 derivation 128. -/
def halfBallForms (h : ℝ) : Fin 4 → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  Fin.cases (-(h • (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap)) fun i =>
    h • (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap -
      (coordinates i).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap

/-- Exact finite halfspace description of each half-ball.
See M76 derivation 128. -/
theorem halfBall_eq_halfspaces (h : ℝ) :
    halfBall h = {p | ∀ i, halfBallForms h i p ≤ 0} := by
  ext p
  simp [halfBall, halfBallForms, roof, coordinates, Fin.forall_fin_succ]

/-- Every defining half-ball form is nonconstant when the
height parameter is nonzero. See M76 derivation 128. -/
theorem halfBallForms_linear_ne_zero {h : ℝ} (hh : h ≠ 0) (i : Fin 4) :
    (halfBallForms h i).linear ≠ 0 := by
  intro hzero
  have hz := LinearMap.congr_fun hzero (((0, 0), 1) : (ℝ × ℝ) × ℝ)
  apply hh
  have hz0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
  cases i using Fin.cases <;> simpa [halfBallForms, hz0] using hz

/-- A half-ball is closed, including degenerate height
parameters. See M76 derivation 128. -/
theorem isClosed_halfBall (h : ℝ) : IsClosed (halfBall h) := by
  rw [halfBall_eq_halfspaces]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (halfBallForms h i).continuous_of_finiteDimensional
    continuous_const

/-- Interior points satisfy both height bounds strictly.
See M76 derivation 128. -/
theorem interior_halfBall {h : ℝ} (hh : h ≠ 0) :
    interior (halfBall h) = {p | 0 < h * p.2 ∧ h * p.2 < roof p.1} := by
  rw [halfBall_eq_halfspaces, interior_finite_affine_halfspaces _
    (halfBallForms_linear_ne_zero hh)]
  ext p
  simp [halfBallForms, roof, coordinates, Fin.forall_fin_succ]

/-- The entire frontier is the cap disk union the common
planar disk for either attachment sign. See derivation 128. -/
theorem frontier_halfBall {h : ℝ} (hh : h = 1 ∨ h = -1) :
    frontier (halfBall h) = cap h ∪ disk := by
  have hsq : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hn : h ≠ 0 := by intro hz; simp [hz] at hsq
  rw [frontier, (isClosed_halfBall h).closure_eq, interior_halfBall hn]
  ext p
  change ((0 ≤ h * p.2 ∧ h * p.2 ≤ roof p.1) ∧
    ¬ (0 < h * p.2 ∧ h * p.2 < roof p.1)) ↔ p ∈ cap h ∪ disk
  rw [mem_union, mem_cap, mem_disk]
  constructor
  · rintro ⟨hp, hstrict⟩
    have hb := (roof_nonneg_iff p.1).mp (hp.1.trans hp.2)
    by_cases hz : h * p.2 = 0
    · exact Or.inr ⟨hb, (mul_eq_zero.mp hz).resolve_left hn⟩
    · have hpos : 0 < h * p.2 := lt_of_le_of_ne hp.1 (fun he => hz he.symm)
      have htop : h * p.2 = roof p.1 :=
        le_antisymm hp.2 (not_lt.mp (fun ht => hstrict ⟨hpos, ht⟩))
      left
      refine ⟨hb, ?_⟩
      calc
        p.2 = h * (h * p.2) := by rw [← mul_assoc, hsq, one_mul]
        _ = h * roof p.1 := by rw [htop]
  · rintro (⟨hb, hz⟩ | ⟨hb, hz⟩)
    · have htop : h * p.2 = roof p.1 := by rw [hz, ← mul_assoc, hsq, one_mul]
      exact ⟨⟨htop.symm ▸ (roof_nonneg_iff p.1).mpr hb, htop.le⟩,
        fun hstrict => (ne_of_lt hstrict.2) htop⟩
    · refine ⟨⟨by simp [hz], ?_⟩, ?_⟩
      · simpa [hz] using (roof_nonneg_iff p.1).mpr hb
      · intro hstrict
        simpa [hz] using hstrict.1

/-- Each of the two signed half-balls is compact in the
three-dimensional ambient space. See M76 derivation 128. -/
theorem isCompact_halfBall {h : ℝ} (hh : h = 1 ∨ h = -1) : IsCompact (halfBall h) := by
  have hc : IsCompact (Icc (((0, 0), -1) : (ℝ × ℝ) × ℝ) ((1, 1), 1)) := isCompact_Icc
  apply hc.of_isClosed_subset (isClosed_halfBall h)
  intro p hp
  change 0 ≤ h * p.2 ∧ h * p.2 ≤ roof p.1 at hp
  have hb := (roof_nonneg_iff p.1).mp (hp.1.trans hp.2)
  rw [base_eq_triangle] at hb
  obtain ⟨hx, hy, hxy⟩ := (TriangleDiskModel.mem_right_region_iff p.1).mp hb
  have hr : roof p.1 ≤ 1 := (roof_le_coordinate p.1 0).trans (by
    change p.1.1 ≤ 1
    linarith)
  have hz : -1 ≤ p.2 ∧ p.2 ≤ 1 := by
    rcases hh with rfl | rfl
    · simp only [one_mul] at hp
      constructor <;> linarith [hp.1, hp.2]
    · simp only [neg_one_mul] at hp
      constructor <;> linarith [hp.1, hp.2]
  exact ⟨⟨⟨hx, hy⟩, hz.1⟩, ⟨⟨by linarith, by linarith⟩, hz.2⟩⟩

/-- The signed half-balls have nonempty ambient interiors.
See M76 derivation 128. -/
theorem interior_halfBall_nonempty {h : ℝ} (hh : h = 1 ∨ h = -1) :
    (interior (halfBall h)).Nonempty := by
  have hsq : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hn : h ≠ 0 := by intro hz; simp [hz] at hsq
  refine ⟨((1 / 3, 1 / 3), h * (1 / 6)), ?_⟩
  rw [interior_halfBall hn]
  change 0 < h * (h * (1 / 6)) ∧ h * (h * (1 / 6)) < roof (1 / 3, 1 / 3)
  rw [← mul_assoc, hsq, one_mul]
  norm_num [roof]

/-- Each signed half-ball is an actual finite PL three-ball,
with its complete boundary decomposed into the cap and common
disk. See Alexander p. 7 and M76 derivation 128. -/
theorem isFinitePLBallPair_halfBall {h : ℝ} (hh : h = 1 ∨ h = -1) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (halfBall h) (cap h ∪ disk) := by
  classical
  let H := Finset.univ.image (halfBallForms h)
  have hrep : halfBall h = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [halfBall_eq_halfspaces]
    ext p
    simp [H]
  have hpair := isFinitePLBallPair_of_affine_halfspaces (isCompact_halfBall hh)
    H hrep (interior_halfBall_nonempty hh)
  rwa [frontier_halfBall hh] at hpair

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TriangularBipyramid
section
/-!
# The convex union of the standard attachment balls

The two tetrahedral halves form a compact convex bipyramid. Its
frontier is exactly the union of the cap disks and their overlap
is the planar attachment disk. See Alexander 1924, p. 7, Hudson
1969, pp. 12--19 and M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- The standard convex bipyramid used as the glued-ball model.
See M76 derivation 128. -/
def wholeBall : Set ((ℝ × ℝ) × ℝ) := {p | |p.2| ≤ roof p.1}

/-- The six affine constraints defining the whole bipyramid.
See M76 derivation 128. -/
def wholeBallForms : (Bool × Fin 3) → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ := fun i =>
  (if i.1 then (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
    else -(LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap) -
      (coordinates i.2).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap

private theorem le_roof_iff (p : ℝ × ℝ) (r : ℝ) :
    r ≤ roof p ↔ ∀ i, r ≤ coordinates i p := by
  simp [roof, coordinates, Fin.forall_fin_succ]

private theorem lt_roof_iff (p : ℝ × ℝ) (r : ℝ) :
    r < roof p ↔ ∀ i, r < coordinates i p := by
  simp [roof, coordinates, Fin.forall_fin_succ]

/-- Exact finite affine halfspace description of the bipyramid.
See M76 derivation 128. -/
theorem wholeBall_eq_halfspaces : wholeBall = {p | ∀ i, wholeBallForms i p ≤ 0} := by
  ext p
  change |p.2| ≤ roof p.1 ↔ ∀ i, wholeBallForms i p ≤ 0
  simp only [Prod.forall, Bool.forall_bool]
  change |p.2| ≤ roof p.1 ↔
    (∀ i, -p.2 - coordinates i p.1 ≤ 0) ∧ (∀ i, p.2 - coordinates i p.1 ≤ 0)
  simp only [sub_nonpos, ← le_roof_iff, abs_le]
  constructor <;> rintro ⟨hm, hp⟩ <;> exact ⟨by linarith, hp⟩

/-- Every defining form of the bipyramid is nonconstant.
See M76 derivation 128. -/
theorem wholeBallForms_linear_ne_zero (i : Bool × Fin 3) :
    (wholeBallForms i).linear ≠ 0 := by
  intro hz
  have hv := LinearMap.congr_fun hz (((0, 0), 1) : (ℝ × ℝ) × ℝ)
  rcases i with ⟨b, i⟩
  have hz0 : ((0, 0) : ℝ × ℝ) = 0 := rfl
  cases b <;> simp [wholeBallForms, hz0] at hv

/-- The interior of the whole bipyramid is the strict roof
region. See M76 derivation 128. -/
theorem interior_wholeBall : interior wholeBall = {p | |p.2| < roof p.1} := by
  rw [wholeBall_eq_halfspaces, interior_finite_affine_halfspaces _ wholeBallForms_linear_ne_zero]
  ext p
  change (∀ i, wholeBallForms i p < 0) ↔ |p.2| < roof p.1
  simp only [Prod.forall, Bool.forall_bool]
  change ((∀ i, -p.2 - coordinates i p.1 < 0) ∧ (∀ i, p.2 - coordinates i p.1 < 0)) ↔
    |p.2| < roof p.1
  simp only [sub_lt_zero, ← lt_roof_iff, abs_lt]
  constructor <;> rintro ⟨hm, hp⟩ <;> exact ⟨by linarith, hp⟩

/-- The two signed half-balls cover exactly the whole bipyramid.
See Alexander p. 7 and M76 derivation 128. -/
theorem wholeBall_eq_union : wholeBall = halfBall 1 ∪ halfBall (-1) := by
  ext p
  change |p.2| ≤ roof p.1 ↔
    (0 ≤ 1 * p.2 ∧ 1 * p.2 ≤ roof p.1) ∨ (0 ≤ -1 * p.2 ∧ -1 * p.2 ≤ roof p.1)
  simp only [one_mul, neg_one_mul]
  constructor
  · intro hp
    by_cases hz : 0 ≤ p.2
    · exact Or.inl ⟨hz, by rwa [abs_of_nonneg hz] at hp⟩
    · have hz' := (not_le.mp hz).le
      exact Or.inr ⟨neg_nonneg.mpr hz', by rwa [abs_of_nonpos hz'] at hp⟩
  · rintro (⟨hz, hp⟩ | ⟨hz, hp⟩)
    · rwa [abs_of_nonneg hz]
    · rwa [abs_of_nonpos (neg_nonneg.mp hz)]

/-- The two halves meet precisely in the full planar disk.
See Alexander p. 7 and M76 derivation 128. -/
theorem halfBall_inter : halfBall 1 ∩ halfBall (-1) = disk := by
  ext p
  rw [mem_inter_iff, mem_disk]
  change ((0 ≤ 1 * p.2 ∧ 1 * p.2 ≤ roof p.1) ∧
    (0 ≤ -1 * p.2 ∧ -1 * p.2 ≤ roof p.1)) ↔ p.1 ∈ base ∧ p.2 = 0
  simp only [one_mul, neg_one_mul]
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨(roof_nonneg_iff p.1).mp (hp.1.trans hp.2), by linarith [hp.1, hq.1]⟩
  · rintro ⟨hb, hz⟩
    have hr := (roof_nonneg_iff p.1).mpr hb
    simpa [hz] using And.intro hr hr

/-- The whole bipyramid is compact.
See M76 derivation 128. -/
theorem isCompact_wholeBall : IsCompact wholeBall := by
  rw [wholeBall_eq_union]
  exact (isCompact_halfBall (Or.inl rfl)).union (isCompact_halfBall (Or.inr rfl))

/-- The entire frontier of the bipyramid is the two outer cap
disks. The common disk's interior is absent from this frontier.
See Alexander p. 7 and M76 derivation 128. -/
theorem frontier_wholeBall : frontier wholeBall = cap 1 ∪ cap (-1) := by
  rw [frontier, isCompact_wholeBall.isClosed.closure_eq, interior_wholeBall]
  ext p
  change (|p.2| ≤ roof p.1 ∧ ¬ |p.2| < roof p.1) ↔ p ∈ cap 1 ∪ cap (-1)
  rw [mem_union, mem_cap, mem_cap]
  simp only [one_mul, neg_one_mul]
  constructor
  · rintro ⟨hp, hn⟩
    have heq := le_antisymm hp (not_lt.mp hn)
    have hb := (roof_nonneg_iff p.1).mp ((abs_nonneg p.2).trans hp)
    by_cases hz : 0 ≤ p.2
    · exact Or.inl ⟨hb, by rwa [abs_of_nonneg hz] at heq⟩
    · right
      refine ⟨hb, ?_⟩
      rw [abs_of_nonpos (not_le.mp hz).le] at heq
      linarith
  · rintro (⟨hb, hz⟩ | ⟨hb, hz⟩)
    · have heq : |p.2| = roof p.1 := by
        rw [hz, abs_of_nonneg ((roof_nonneg_iff p.1).mpr hb)]
      exact ⟨heq.le, not_lt.mpr heq.ge⟩
    · have heq : |p.2| = roof p.1 := by
        rw [hz, abs_neg, abs_of_nonneg ((roof_nonneg_iff p.1).mpr hb)]
      exact ⟨heq.le, not_lt.mpr heq.ge⟩

/-- The glued target has nonempty three-dimensional interior.
See M76 derivation 128. -/
theorem interior_wholeBall_nonempty : (interior wholeBall).Nonempty := by
  refine ⟨((1 / 3, 1 / 3), 0), ?_⟩
  rw [interior_wholeBall]
  norm_num [roof]

/-- The union of the two explicit half-balls is a finite PL
three-ball with precisely the two outer caps as its boundary.
See Alexander p. 7 and M76 derivation 128. -/
theorem isFinitePLBallPair_wholeBall :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) wholeBall (cap 1 ∪ cap (-1)) := by
  classical
  let H := Finset.univ.image wholeBallForms
  have hrep : wholeBall = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [wholeBall_eq_halfspaces]
    ext p
    constructor
    · intro hp A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact hp i
    · intro hp i
      exact hp (wholeBallForms i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hpair := isFinitePLBallPair_of_affine_halfspaces isCompact_wholeBall
    H hrep interior_wholeBall_nonempty
  rwa [frontier_wholeBall] at hpair

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.PLBallAttachment
section
/-!
# Attaching finite PL three-balls along a prescribed disk

Extend the common disk map to opposite standard half-balls,
then paste the extensions with exact overlap and boundary
correspondence. See Alexander 1924, p. 7, Hamilton 1976, p. 66,
Hudson 1969, pp. 15--19 and M76 derivation 129.
-/

set_option autoImplicit false

open Set Geometry TriangularRoofModel

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Two finite PL three-balls meeting exactly along a common
disk form a finite PL three-ball when the remaining boundary
pieces are finite PL disks and a prescribed finite PL chart of
the attachment disk identifies its entire rim. The resulting
boundary is exactly the two remaining pieces. See Alexander p. 7
and M76 derivation 129. -/
theorem IsFinitePLBallPair.union_of_disk_attachment {s u b c d q : Set X}
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hu : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) u (c ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d)
    (e : d ≃ₜ disk) (he : e.IsFinitePL)
    (hq : ∀ x : d, (x : X) ∈ q ↔ (e x : (ℝ × ℝ) × ℝ) ∈ rim) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (s ∪ u) (b ∪ c) := by
  have hpos := isFinitePLBallPair_halfBall (h := 1) (Or.inl rfl)
  have hneg := isFinitePLBallPair_halfBall (h := -1) (Or.inr rfl)
  have hpi : cap 1 ∩ disk = rim := cap_inter_disk one_ne_zero
  have hni : cap (-1) ∩ disk = rim := cap_inter_disk (by norm_num)
  obtain ⟨H, hH, hHd, hHb, hHD⟩ := hs.exists_extension_of_boundary_piece hpos
    hb (isFinitePLBallPair_cap 1) hbd hpi e he hq
  obtain ⟨G, hG, hGd, hGc, _⟩ := hu.exists_extension_of_boundary_piece hneg
    hc (isFinitePLBallPair_cap (-1)) hcd hni e he hq
  have hoverlap (x : s) : (x : X) ∈ u ↔
      (H x : (ℝ × ℝ) × ℝ) ∈ halfBall (-1) := by
    have hx : (x : X) ∈ u ↔ (x : X) ∈ d := by
      rw [← hsu]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (H x : (ℝ × ℝ) × ℝ) ∈ disk ↔
        (H x : (ℝ × ℝ) × ℝ) ∈ halfBall (-1) := by
      rw [← halfBall_inter]
      simp only [mem_inter_iff, (H x).property, true_and]
    exact hx.trans ((hHD x).trans hy)
  have hagree (x : X) (hxs : x ∈ s) (hxu : x ∈ u) :
      (H ⟨x, hxs⟩ : (ℝ × ℝ) × ℝ) = G ⟨x, hxu⟩ := by
    have hxd : x ∈ d := hsu ▸ And.intro hxs hxu
    exact (congrArg (fun y : halfBall 1 => (y : (ℝ × ℝ) × ℝ)) (hHd ⟨x, hxd⟩)).trans
      (congrArg (fun y : halfBall (-1) => (y : (ℝ × ℝ) × ℝ)) (hGd ⟨x, hxd⟩)).symm
  obtain ⟨E, hE, hEH, hEG⟩ := Homeomorph.exists_union_finitePL H G hH hG hoverlap hagree
  have ht : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (halfBall 1 ∪ halfBall (-1)) (cap 1 ∪ cap (-1)) := by
    rw [← wholeBall_eq_union]
    exact isFinitePLBallPair_wholeBall
  have hbs : b ⊆ s := fun _ hx => hs.1 (Or.inl hx)
  have hcu : c ⊆ u := fun _ hx => hu.1 (Or.inl hx)
  have hP : cap 1 ⊆ halfBall 1 := fun _ hx => hpos.1 (Or.inl hx)
  have hN : cap (-1) ⊆ halfBall (-1) := fun _ hx => hneg.1 (Or.inl hx)
  apply ht.of_homeomorph (union_subset_union hbs hcu) E hE
  intro x
  rcases x.property with hxs | hxu
  · have hval : (E x : (ℝ × ℝ) × ℝ) = H ⟨x, hxs⟩ := hEH ⟨x, hxs⟩
    rw [hval]
    exact (mem_union_iff_of_intersections hcu hb.1 hsu hcd hxs).trans
      ((hHb ⟨x, hxs⟩).trans
        (mem_union_iff_of_intersections hN (isFinitePLBallPair_cap 1).1
          halfBall_inter hni (H ⟨x, hxs⟩).property).symm)
  · have hval : (E x : (ℝ × ℝ) × ℝ) = G ⟨x, hxu⟩ := hEG ⟨x, hxu⟩
    rw [hval, union_comm b c, union_comm (cap 1) (cap (-1))]
    have hus : u ∩ s = d := by rwa [inter_comm]
    have hnp : halfBall (-1) ∩ halfBall 1 = disk := by rw [inter_comm, halfBall_inter]
    exact (mem_union_iff_of_intersections hbs hc.1 hus hbd hxu).trans
      ((hGc ⟨x, hxu⟩).trans
        (mem_union_iff_of_intersections hP (isFinitePLBallPair_cap (-1)).1
          hnp hpi (G ⟨x, hxu⟩).property).symm)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.PLDiskSurgeryModels
section
/-!
# Standard sphere and ball models for disk surgery

Two disks joined exactly at their common boundary have a finite
PL sphere model. Three-ball attachment needs only a certificate
for its shared PL disk. See Alexander 1924, p. 7, Hamilton 1976,
p. 66 and M76 derivation 133.
-/

set_option autoImplicit false

open Set Geometry TriangularRoofModel

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Two finite PL disks meeting exactly in their common
boundary form a finite PL sphere, modeled on the whole frontier
of the standard half-ball. Both disks correspond exactly to its
two standard boundary pieces. See Alexander p. 7 and derivation 133. -/
theorem IsFinitePLBallPair.exists_sphere_model_of_disk_union {b d q : Set X}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hinter : b ∩ d = q) :
    ∃ H : (b ∪ d : Set X) ≃ₜ frontier (halfBall 1), H.IsFinitePL ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ b ↔ (H x : (ℝ × ℝ) × ℝ) ∈ cap 1) ∧
      (∀ x : (b ∪ d : Set X), (x : X) ∈ d ↔ (H x : (ℝ × ℝ) × ℝ) ∈ disk) := by
  obtain ⟨e, he, heb⟩ := hd.exists_homeomorph isFinitePLBallPair_disk
  obtain ⟨H, hH, _, hHb, hHd⟩ := hb.exists_union_homeomorph_of_boundary_piece
    (isFinitePLBallPair_cap 1) hinter (cap_inter_disk one_ne_zero) e he heb
  have hfront : cap 1 ∪ disk = frontier (halfBall 1) :=
    (frontier_halfBall (Or.inl rfl)).symm
  let G := (Homeomorph.setCongr (rfl : b ∪ d = b ∪ d)).trans
    (H.trans (Homeomorph.setCongr hfront))
  exact ⟨G, hH.setCongr rfl hfront, hHb, hHd⟩

/-- Attaching finite PL three-balls along a finite PL disk
with complementary PL boundary disks gives a PL three-ball with
the exact outer boundary. The shared disk's standard chart is
constructed internally. See Alexander p. 7 and derivation 133. -/
theorem IsFinitePLBallPair.union_of_ball_disk_attachment {s u b c d q : Set X}
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hu : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) u (c ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q) (hsu : s ∩ u = d) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (s ∪ u) (b ∪ c) := by
  obtain ⟨e, he, heb⟩ := hd.exists_homeomorph isFinitePLBallPair_disk
  exact hs.union_of_disk_attachment hu hb hc hbd hcd hsu e he heb

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ComplementaryTreeDiskHalves
section
/-!
# Two actual disk halves from complementary induced surface trees

Apply the full-rim tree induction to both literal complementary vertex
sets. Their unions cover the entire surface and meet in the same complete
rim. The checked disk gluing then gives a finite PL sphere model on the
whole carrier. See Putman, Theorem 5.1, pp. 15--16, and M76 Dehn
derivation 021, sections 5--6.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Finite K.faces]

/-- Complementary induced trees construct two actual PL disks whose union
is the whole original surface and whose intersection is their entire common
rim. No disk-half premise is used. See Dehn derivation 021, sections 5--6. -/
theorem exists_disk_halves_of_complementary_induced_trees
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (S : Finset K.vertices)
    (htree : (K.vertexAbstractComplex.edgeGraph.induce (S : Set K.vertices)).IsTree)
    (hcomp : (K.vertexAbstractComplex.edgeGraph.induce (S : Set K.vertices)ᶜ).IsTree) :
    ∃ D₀ D₁ Q : Set E, D₀ ∪ D₁ = K.space ∧ D₀ ∩ D₁ = Q ∧
      IsFinitePLBallPair (ℝ × ℝ) D₀ Q ∧ IsFinitePLBallPair (ℝ × ℝ) D₁ Q := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces (Set.toFinite _)).fintype
  let T := Finset.univ \ S
  have hT : (T : Set K.vertices) = (S : Set K.vertices)ᶜ := by
    ext p
    change p ∈ (Finset.univ : Finset K.vertices) \ S ↔ p ∉ S
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hD₀ := K.isFinitePLBallPair_vertexDualUnion_of_induced_tree
    hpure hcofaces hlinks S htree
  have hD₁ := K.isFinitePLBallPair_vertexDualUnion_of_induced_tree
    hpure hcofaces hlinks T (by rw [hT]; exact hcomp)
  have hrim : K.vertexDualRim (T : Set K.vertices) =
      K.vertexDualRim (S : Set K.vertices) := by
    simp only [vertexDualRim, hT, compl_compl, inter_comm]
  refine ⟨K.vertexDualUnion (S : Set K.vertices), K.vertexDualUnion (S : Set K.vertices)ᶜ,
    K.vertexDualRim (S : Set K.vertices), ?_, rfl, hD₀, ?_⟩
  · rw [← K.vertexDualUnion_union, union_compl_self, K.vertexDualUnion_univ]
  · rw [hrim] at hD₁
    simpa only [hT] using hD₁

/-- The complete original surface has an actual finite PL sphere model
once its two complementary induced trees are given. Both whole disk halves
are constructed by leaf attachment. See Dehn derivation 021, section 6. -/
theorem exists_sphere_model_of_complementary_induced_trees
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (S : Finset K.vertices)
    (htree : (K.vertexAbstractComplex.edgeGraph.induce (S : Set K.vertices)).IsTree)
    (hcomp : (K.vertexAbstractComplex.edgeGraph.induce (S : Set K.vertices)ᶜ).IsTree) :
    ∃ H : K.space ≃ₜ frontier (TriangularRoofModel.halfBall 1), H.IsFinitePL := by
  obtain ⟨D₀, D₁, Q, hcover, hinter, hD₀, hD₁⟩ :=
    K.exists_disk_halves_of_complementary_induced_trees hpure hcofaces hlinks S htree hcomp
  obtain ⟨H, hH, _, _⟩ := hD₀.exists_sphere_model_of_disk_union hD₁ hinter
  exact ⟨(Homeomorph.setCongr hcover.symm).trans H, hH.setCongr hcover rfl⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Spheres.Mathlib.PrimalDualSurfaceSphere
section
/-!
# Actual whole surface disks and sphere from primal and dual trees

The original finite surface supplies the complete derived links and
paired cofaces. Its literal complementary trees then construct two
actual PL disks with one entire common rim, covering the unchanged
original carrier. See Putman, Theorem 5.1, pp. 15--16, reconstructed in
Dehn derivation 021, sections 1--6, within the complete tower proof 022.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Finite K.faces]

/-- Two actual finite PL disks cover the original whole surface and
meet in their entire common rim. The disks are constructed from the
original primal and complementary trees. See Dehn 021, sections 1--6. -/
theorem exists_disk_halves_of_primal_complementary_trees
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.vertexAbstractComplex.edgeGraph)
    (hprimal : T.IsTree)
    (hdual : (complementaryTriangleGraph
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ D₀ D₁ Q : Set E, D₀ ∪ D₁ = K.space ∧ D₀ ∩ D₁ = Q ∧
      IsFinitePLBallPair (ℝ × ℝ) D₀ Q ∧ IsFinitePLBallPair (ℝ × ℝ) D₁ Q := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  have hbound (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, ht, hst⟩ := hpure s hs
    exact (Finset.card_le_card hst).trans_eq ht
  obtain ⟨S, hS, hSc⟩ := K.exists_complementary_barycentric_trees
    hbound hcofaces T hT hprimal hdual
  let : Fintype K.barycentricSubdivision.faces := K.barycentricSubdivision_finite.fintype
  obtain ⟨D₀, D₁, Q, hcover, hinter, hD₀, hD₁⟩ :=
    K.barycentricSubdivision.exists_disk_halves_of_complementary_induced_trees
      (K.barycentricSubdivision_pure_triangles hpure)
      (K.barycentricSubdivision_two_triangle_cofaces hbound hcofaces)
      (fun _ hp => K.isConnected_barycentric_vertex_link_of_pure_triangles hpure hlinks hp)
      S hS hSc
  exact ⟨D₀, D₁, Q, hcover.trans K.barycentricSubdivision_isSubdivision.space_eq,
    hinter, hD₀, hD₁⟩

/-- The unchanged entire original surface has an actual finite PL sphere
model constructed from its original primal and complementary trees.
No disk, sphere or regular-neighborhood supplier is assumed.
See Dehn derivation 021, section 6, and the terminal step of 022. -/
theorem exists_sphere_model_of_primal_complementary_trees
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (T : SimpleGraph K.vertices) (hT : T ≤ K.vertexAbstractComplex.edgeGraph)
    (hprimal : T.IsTree)
    (hdual : (complementaryTriangleGraph
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ H : K.space ≃ₜ frontier (TriangularRoofModel.halfBall 1), H.IsFinitePL := by
  obtain ⟨D₀, D₁, Q, hcover, hinter, hD₀, hD₁⟩ :=
    K.exists_disk_halves_of_primal_complementary_trees hpure hcofaces hlinks T hT hprimal hdual
  obtain ⟨H, hH, _, _⟩ := hD₀.exists_sphere_model_of_disk_union hD₁ hinter
  exact ⟨(Homeomorph.setCongr hcover.symm).trans H, hH.setCongr hcover rfl⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Spheres.Mathlib.ComponentSurfaceSphere
section
/-!
# Whole original component spheres from their actual trees

The selected component retains every original coface and its full
original vertex links. Applying the actual two-disk construction
therefore gives a finite PL sphere on this unchanged component carrier.
See Putman, Theorem 5.1, pp. 15--16, and Dehn derivations 019 and 021.
-/

set_option autoImplicit false

open Set PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] (K : SimplicialComplex ℝ E)

/-- The entire selected original component is an actual finite PL sphere.
The same original cofaces and full links supply all local geometry for
the disk construction. See Dehn derivation 021, section 6. -/
theorem exists_edgeComponent_sphere_model
    (hK : K.faces.Finite) (C : K.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (hcofaces : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.faceLink {p}).space)
    (T : SimpleGraph (K.edgeComponentComplex C).vertices)
    (hT : T ≤ (K.edgeComponentComplex C).vertexAbstractComplex.edgeGraph)
    (hprimal : T.IsTree)
    (hdual : (complementaryTriangleGraph
      (K.edgeComponentComplex C).vertexAbstractComplex.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ H : (K.edgeComponentComplex C).space ≃ₜ frontier (TriangularRoofModel.halfBall 1),
      H.IsFinitePL := by
  classical
  let J := K.edgeComponentComplex C
  have hJ : J.faces.Finite := hK.subset (K.edgeComponentComplex_le C)
  let : Fintype J.faces := hJ.fintype
  apply J.exists_sphere_model_of_primal_complementary_trees _ _ _ T hT hprimal hdual
  · intro s hs
    obtain ⟨t, ht, hst, htc⟩ := K.edgeComponentComplex_pure C hpure s hs
    exact ⟨t, ht, htc, hst⟩
  · intro e he hec
    rw [K.edgeComponentComplex_cofaces C he 3]
    exact hcofaces e (K.edgeComponentComplex_le C he) hec
  · intro p hp
    rw [← J.faceLink_singleton_eq_link, K.edgeComponentComplex_vertex_link C hp]
    exact hlinks p (K.edgeComponentComplex_le C hp)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Spheres.OriginalStageBoundarySpheres
section
/-!
# Actual PL spheres on the original terminal boundary components

The same terminal stage, original chart stars, complete boundary mark
and actual rim point supply the incidence, exactness and complementary
trees. The two actual disk halves then construct a finite PL sphere
on each whole unchanged boundary component. See Hatcher, Theorem 3.1,
pp. 45--46, and Dehn derivations 019, 021 and 022, section 4.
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

/-- Every whole boundary component of the actual terminal region has
an actual finite PL sphere model. The original stage and its complete
marked chart geometry construct all disk and tree data internally.
See Hatcher pp. 45--46 and Dehn derivations 021 and 022. -/
theorem Stage.relative_region_boundary_spheres (st : Stage e S f r C)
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
    ∃ L : (A.edgeComponentComplex c).space ≃ₜ frontier (TriangularRoofModel.halfBall 1),
      L.IsFinitePL := by
  classical
  have hA : A.faces.Finite := hK.subset hAK
  have hboundary (x : G) (hx : x ∈ K.space) :
      (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
    rw [hAs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨x, hx⟩
  obtain ⟨hpure, hcounts, hlinks⟩ := PoincareMT.M76.original_boundary_surface_incidence
    K A hK hAK hN.frontier_subset J g hg hboundary hstars
  obtain ⟨T, hT, hprimal, hdual⟩ := st.relative_region_boundary_trees
    hN hDN hNR hu hfu a H ha K hK A hAK hfull J F g hJF hg hAs hstars hterminal c
  apply A.exists_edgeComponent_sphere_model hA c hpure _ hlinks T hT hprimal hdual
  intro s hs hsc
  have hlink : (A.faceLink s).vertices.ncard =
      {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
    simpa only [hsc] using A.ncard_faceLink_vertices_eq_cofaces s
  exact hlink.symm.trans (hcounts s hs hsc)

end Geometry.OriginalPLTower
end
