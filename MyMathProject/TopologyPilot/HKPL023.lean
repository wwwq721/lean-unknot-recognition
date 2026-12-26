-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL022

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GraphWalkOriginalEdges
section
/-!
# The selected walk is the concatenation of its original ordered edges

The exact getVert list recovers the whole finite walk. Its actual
realized path is homotopic to the finite concatenation of those
original directed edges, with only the displayed endpoint casts.
See Dehn derivation 025, section 4.
-/

set_option autoImplicit false

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

private theorem length_concatSequence_single {n : ℕ} (p : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) :
    (concatSequence p (fun i => Walk.cons (h i) .nil)).length = n := by
  induction n with
  | zero => rw [concatSequence_zero, length_nil]
  | succ n ih =>
    erw [concatSequence_succ, length_append, ih, length_cons, length_nil]

private theorem getVert_concatSequence_single {n : ℕ} (p : Fin (n + 1) → V)
    (h : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ)) (i : Fin (n + 1)) :
    (concatSequence p (fun i => Walk.cons (h i) .nil)).getVert i.val = p i := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.ext (by have hlt := i.isLt; omega)
    subst i
    rw [concatSequence_zero]
    rfl
  | succ n ih =>
    erw [concatSequence_succ, getVert_append', length_concatSequence_single]
    by_cases hi : i.val ≤ n
    · rw [if_pos hi]
      exact ih (p ∘ Fin.castSucc) (fun j => h j.castSucc) ⟨i.val, by omega⟩
    · rw [if_neg hi]
      have hval : i.val = n + 1 := by omega
      have hlast : i = Fin.last (n + 1) := Fin.ext hval
      subst i
      simp only [Fin.val_last]
      rw [show n + 1 - n = 1 from by omega]
      rfl

/-- The actual getVert sequence and its original edges recover
the entire selected walk, with both literal endpoint equalities.
No path or class equivalence is assumed. See Dehn025, section 4. -/
theorem concatSequence_original_edges {u v : V} (w : G.Walk u v) :
    concatSequence (fun i : Fin (w.length + 1) => w.getVert i.val)
      (fun i : Fin w.length => Walk.cons (w.adj_getVert_succ i.isLt) .nil) =
        w.copy w.getVert_zero.symm w.getVert_length.symm := by
  apply ext_getVert_le_length
  · erw [length_concatSequence_single, length_copy]
  · intro k hk
    rw [length_concatSequence_single] at hk
    erw [getVert_copy]
    exact getVert_concatSequence_single _ _ ⟨k, by omega⟩

private theorem realizePath_copy_endpoints {X : Type*} [TopologicalSpace X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v u' v' : V} (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    realizePath a edge (w.copy hu hv) =
      (realizePath a edge w).cast (congrArg a hu.symm) (congrArg a hv.symm) := by
  subst u'
  subst v'
  rfl

/-- The actual selected walk realizes the same based path class
as its finite original edge list. This comparison works in the
given path space, retaining every endpoint. See Dehn025, section 4. -/
theorem realizePath_homotopic_original_edges {X : Type*} [TopologicalSpace X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v : V} (w : G.Walk u v) :
    ((realizePath a edge w).cast (congrArg a w.getVert_zero)
      (congrArg a w.getVert_length)).Homotopic
        (_root_.Path.concat (fun i : Fin (w.length + 1) => a (w.getVert i.val))
          (fun i : Fin w.length => edge (w.adj_getVert_succ i.isLt))) := by
  let p : Fin (w.length + 1) → V := fun i => w.getVert i.val
  let h (i : Fin w.length) := w.adj_getVert_succ i.isLt
  have hreal := Path.Homotopic.Quotient.eq.mp
    (realizePath_concatSequence a edge p (fun i => Walk.cons (h i) .nil))
  erw [concatSequence_original_edges, realizePath_copy_endpoints] at hreal
  exact hreal.trans (Path.Homotopic.concat_hcomp (a ∘ p)
    (fun i => realizePath a edge (Walk.cons (h i) .nil)) (fun i => edge (h i))
    (fun i => Path.Homotopic.trans_refl (edge (h i))))

end SimpleGraph.Walk
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.PolygonCycleLoopComparison
section
/-!
# Compare the literal polygon loop with its selected original cycle

The full ordered list retains the repeated final vertex. Mapping
its actual boundary edges into the original image complex agrees
with the original getVert edge list, including its closing edge.
The retained endpoints give the same based class before applying
the original marking. See Dehn derivation 025, section 4.
-/

set_option autoImplicit false

open Set

namespace Path

private theorem map_finite_concat {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (f : C(X, Y)) (a : Fin (n + 1) → X)
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ)) :
    (concat a p).map f.continuous =
      concat (f ∘ a) (fun i => (p i).map f.continuous) := by
  induction n with
  | zero => rw [concat_zero, concat_zero]; rfl
  | succ n ih =>
    erw [concat_succ, concat_succ, map_trans, ih]
    rfl

private theorem map_concat_of_edge_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (f : C(X, Y))
    (a : Fin (n + 1) → X) (b : Fin (n + 1) → Y) (h : ∀ i, f (a i) = b i)
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ))
    (q : (i : Fin n) → Path (b i.castSucc) (b i.succ))
    (hp : ∀ i, (p i).map f.continuous = (q i).cast (h i.castSucc) (h i.succ)) :
    (concat a p).map f.continuous = (concat b q).cast (h 0) (h (Fin.last n)) := by
  have hb : f ∘ a = b := funext h
  subst b
  have hp' : (fun i => (p i).map f.continuous) = q := funext hp
  rw [map_finite_concat, hp']
  rfl

end Path

namespace SimpleGraph.Walk

private theorem realizePath_homotopic_edges_of_length
    {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    {u v : V} (w : G.Walk u v) {n : ℕ} (hn : n = w.length) :
    ((realizePath a edge w).cast (congrArg a w.getVert_zero)
      (congrArg a (show w.getVert n = v by rw [hn, w.getVert_length]))).Homotopic
        (_root_.Path.concat (fun i : Fin (n + 1) => a (w.getVert i.val))
          (fun i : Fin n => edge (w.adj_getVert_succ (by
            change i.val < w.length
            exact i.isLt.trans_eq hn)))) := by
  subst n
  exact realizePath_homotopic_original_edges a edge w

end SimpleGraph.Walk

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- The full polygon traversal represents its original selected
cycle in the unchanged image complex, with the literal based
endpoint equality. Every original vertex and closed edge is
retained. See Dehn025, section 4. -/
theorem polygon_boundaryLoop_homotopic_geometricWalk {v : K.vertices}
    (w : K.vertexAbstractComplex.edgeGraph.Walk v v) {n : ℕ}
    (P : Polygon E (n + 3)) (hlen : n + 3 = w.length)
    (hvertices : ∀ i : Fin (n + 3), P i = (w.getVert i.val : E))
    (hbase : P 0 = (v : E)) (hsub : P.boundary ℝ ⊆ K.space) :
    ((P.boundaryLoop.map (continuous_inclusion hsub)).cast
      (Subtype.ext hbase.symm) (Subtype.ext hbase.symm)).Homotopic
        (K.geometricWalkPath w) := by
  let incl : C(P.boundary ℝ, K.space) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let a : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
  let b : Fin (n + 4) → K.space := fun i => a (w.getVert i.val)
  let q (i : Fin (n + 3)) :=
    K.geometricEdgePath (w.adj_getVert_succ (show i.val < w.length by omega))
  have hpoint (i : Fin (n + 4)) :
      (P.closedBoundaryVertices i : E) = (w.getVert i.val : E) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [P.closedBoundaryVertices_last]
      change P 0 = (w.getVert (n + 3) : E)
      have hlast : w.getVert (n + 3) = v := by rw [hlen, w.getVert_length]
      exact hbase.trans (congrArg Subtype.val hlast).symm
    · rw [P.closedBoundaryVertices_castSucc]
      exact hvertices j
  have hb (i : Fin (n + 4)) : incl (P.closedBoundaryVertices i) = b i :=
    Subtype.ext (hpoint i)
  have hq (i : Fin (n + 3)) :
      (P.closedBoundaryEdgePath i).map incl.continuous =
        (q i).cast (hb i.castSucc) (hb i.succ) := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change AffineMap.lineMap (P.closedBoundaryVertices i.castSucc : E)
        (P.closedBoundaryVertices i.succ : E) (t : ℝ) =
      AffineMap.lineMap (w.getVert i.val : E) (w.getVert (i.val + 1) : E) (t : ℝ)
    rw [hpoint, hpoint]
    rfl
  have hconcat := Path.map_concat_of_edge_eq incl P.closedBoundaryVertices b hb
    P.closedBoundaryEdgePath q hq
  have hwalk := SimpleGraph.Walk.realizePath_homotopic_edges_of_length a
    (fun h => K.geometricEdgePath h) w hlen
  have h := hwalk.symm.pathCast (hb 0) (hb (Fin.last (n + 3)))
  erw [← hconcat] at h
  have hstart : a v = incl (P.closedBoundaryVertices 0) := by
    rw [P.closedBoundaryVertices_zero]
    exact Subtype.ext hbase.symm
  have hend : a v = incl (P.closedBoundaryVertices (Fin.last (n + 3))) := by
    rw [P.closedBoundaryVertices_last]
    exact Subtype.ext hbase.symm
  exact h.pathCast hstart hend

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedPolygonDiskNormalization
section
/-!
# The normalized actual polygon disk retains the original marked class

The prescribed whole square rim first has its based homotopy in
the complete polygon boundary. Its original edge list then gives
the same selected cycle in the unchanged image complex. Applying
the actual marking preserves exclusion from the same subgroup,
with the original whisker changed only by its literal endpoint cast.
See Dehn derivation 025, sections 3--5.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- Normalize the actual polygon disk and retain its excluded
class in the original marked space. The whole rim, exact image,
embedding and original whisker values are retained. This disk
still lies on the terminal boundary. See Dehn025, sections 3--5. -/
theorem exists_marked_normalized_polygon_disk
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] [TopologicalSpace X] (K : SimplicialComplex ℝ E)
    {v : K.vertices} (w : K.vertexAbstractComplex.edgeGraph.Walk v v)
    {n : ℕ} (P : Polygon E (n + 3)) (hlen : n + 3 = w.length)
    (hvertices : ∀ i : Fin (n + 3), P i = (w.getVert i.val : E))
    (hbase : P 0 = (v : E)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hsub : P.boundary ℝ ⊆ K.space)
    {b : Set E} (hb : IsFinitePLBallPair (ℝ × ℝ) b (P.boundary ℝ))
    (mark : C(K.space, X)) {base : X}
    (p : Path base (mark ⟨v, K.vertices_subset_space v.property⟩))
    (J : Subgroup (FundamentalGroup X base))
    (houtside : p.whiskeredLoopClass ((K.geometricWalkPath w).map mark.continuous) ∉ J) :
    ∃ (e : Q ≃ₜ P.boundary ℝ) (d : V2 → E) (rim : C(Q, X))
      (p' : Path base (rim squareRimBase)),
      e.IsFinitePL ∧ FinitePiecewiseAffineOn d D ∧
      Topology.IsEmbedding (fun x : D => d x) ∧ d '' D = b ∧
      (∀ x : Q, d x = (e x : E)) ∧
      (∀ x : D, d x ∈ P.boundary ℝ ↔ (x : V2) ∈ Q) ∧
      (∀ x : Q, rim x = mark ⟨e x, hsub (e x).property⟩) ∧
      (∀ t, p' t = p t) ∧ p'.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J := by
  obtain ⟨e, d, he, hd, hemb, himage, hrim, hiff, he0, hformula⟩ :=
    exists_normalized_polygon_disk P hP hinj hb
  let incl : C(P.boundary ℝ, K.space) := ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  let rim : C(Q, X) := mark.comp (incl.comp ⟨e, e.continuous⟩)
  have hq0 : rim squareRimBase = mark ⟨v, K.vertices_subset_space v.property⟩ :=
    congrArg mark (Subtype.ext (he0.trans hbase))
  let p' : Path base (rim squareRimBase) := p.cast rfl hq0
  have heq0 : e squareRimBase = (⟨P 0, P.vertex_mem_boundary 0⟩ : P.boundary ℝ) :=
    Subtype.ext he0
  let sigma := (squareRimLoop.map e.continuous).cast heq0.symm heq0.symm
  have hsigma : sigma.Homotopic P.boundaryLoop :=
    P.homotopic_boundaryLoop_of_uniform sigma (fun i u s hs => hformula i u s hs)
  have hcycle := K.polygon_boundaryLoop_homotopic_geometricWalk
    w P hlen hvertices hbase hsub
  have hmarked := (((hsigma.map incl).pathCast
    (Subtype.ext hbase.symm) (Subtype.ext hbase.symm)).trans hcycle).map mark
  have hloop : ((squareRimLoop.map rim.continuous).cast hq0.symm hq0.symm).Homotopic
      ((K.geometricWalkPath w).map mark.continuous) := hmarked
  have hclass : p'.whiskeredLoopClass (squareRimLoop.map rim.continuous) =
      p.whiskeredLoopClass ((K.geometricWalkPath w).map mark.continuous) :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr
      (((Path.Homotopic.refl p).hcomp hloop).hcomp (Path.Homotopic.refl p.symm)))
  refine ⟨e, d, rim, p', he, hd, hemb, himage, hrim, hiff,
    fun _ => rfl, fun _ => rfl, ?_⟩
  rw [hclass]
  exact houtside

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polyhedra.Mathlib.PolyhedralPLComposition
section
/-!
# Finite PL precomposition in the original target charts

Pull each relative target patch back along the actual finite
source map and compose the whole coordinate formulas there.
See Hudson 1969, pp.12--19 and rigidity derivation 007.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F V M ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V} {f : F → M} {S : Set F}

/-- Precomposition by an actual finite PL map preserves full
chartwise polyhedral certificates. Every source patch remains
inside the original complete carrier. See derivation 007. -/
theorem PolyhedralPLInCharts.comp_finitePiecewiseAffineOn
    (hf : PolyhedralPLInCharts e f S)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → F} (hg : FinitePiecewiseAffineOn g K.space)
    (hmap : MapsTo g K.space S) :
    PolyhedralPLInCharts e (f ∘ g) K.space := by
  refine ⟨hf.continuousOn.comp hg.continuousOn hmap, ?_⟩
  intro x
  obtain ⟨i, J, V0, _, _, hV0, hgxV, hVJ, hfJ, hcoords⟩ :=
    hf.coordinates ⟨g x, hmap x.property⟩
  let gS : K.space → S := fun y => ⟨g y, hmap y.property⟩
  have hgS : Continuous gS := hg.continuousOn.domRestrict.subtype_mk _
  let O : Set K.space := gS ⁻¹' V0
  have hO : IsOpen O := hV0.preimage hgS
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO hgxV
  have hgNJ : MapsTo g N.space J.space := by
    intro y hy
    exact hVJ ⟨gS ⟨y, hNK hy⟩,
      hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy), rfl⟩
  exact ⟨i, N, W, hN, hNK, hW, hxW, hWN,
    fun y hy => hfJ (hgNJ hy),
    hcoords.comp (hg.restrict N hN hNK) hgNJ⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalStageBoundaryDisk
section
/-!
# The actual marked disk in the original terminal boundary

The same original stage constructs the image cycle, whole boundary
component, polygon disk and prescribed square normalization. Return
through its literal inverse model to obtain one embedded chartwise
PL disk with the entire original marked rim and excluded class.
The disk is still in the terminal frontier, before the supported
inward push. See Stallings p. 11 and Dehn derivation 025.
-/

set_option autoImplicit false

universe v w z

open Set Metric Geometry
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {G : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual terminal geometry produces one embedded PL boundary
disk with the prescribed whole marked rim and original subgroup
exclusion. Neither a cycle, sphere nor disk is an extra supplier.
The full image remains in frontier N until the next inward push.
See Dehn025, sections 1--5, and complete022, sections 6--7. -/
theorem Stage.exists_marked_terminal_boundary_disk (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (Fmark : Set M) (hFmark : Fmark ⊆ frontier R) (gamma : C(Q, Fmark))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (F : st.Carrier → G)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (Jmodel : N ≃ₜ K.space) (g : G → N)
    (hJF : ∀ x : N, (Jmodel x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (Jmodel.symm z : st.Carrier))
    (hgPL : PolyhedralPLInCharts st.charts (fun z => (g z : st.Carrier)) K.space)
    (hAs : A.space = F '' frontier N)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hterminal : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    {base : Fmark} (p : Path base (gamma squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (houtside : p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) ∉ J) :
    ∃ (j : V2 → st.Carrier) (rim : C(Q, Fmark)) (q : Path base (rim squareRimBase)),
      PolyhedralPLInCharts st.charts j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (frontier N) ∧
      (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
      (∀ x : D, j x ∈ j '' Q ↔ (x : V2) ∈ Q) ∧
      q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J := by
  classical
  obtain ⟨L, hLA, mark, _, hmark, _, _, B, hLB, v, c, q, hc, hout⟩ :=
    st.exists_original_marked_cycle hSD hN hDN hNR Fmark hFmark gamma hpair
      F hFPL K A hK hAK Jmodel hJF hAs p J houtside
  obtain ⟨n, P, hlen, hvertices, hbase, hinj, hP, _, hPL⟩ :=
    L.exists_polygon_of_geometric_cycle c hc
  have hu : (squareRimBase : V2) ∈ S.space :=
    hSD.symm.subset (sphere_subset_closedBall squareRimBase.property)
  have hfu : f squareRimBase ∈ frontier R := by
    rw [hpair squareRimBase]
    exact hFmark (gamma squareRimBase).property
  obtain ⟨b, b', hb, _, hbb', _⟩ := st.relative_region_polygon_disks
    hN hDN hNR hu hfu a H ha K hK A hAK hfull Jmodel F g hJF hg hAs hstars
    hterminal B P hP hinj (hPL.trans hLB)
  obtain ⟨eb, d, rim, q', _, hd, hemb, himage, hrim, _, hmarkrim, _, hout'⟩ :=
    exists_marked_normalized_polygon_disk L c P hlen hvertices hbase hP hinj hPL
      hb mark q J hout
  have hbA : b ⊆ A.space := (subset_union_left.trans hbb'.subset).trans
    (SimplicialComplex.space_subset_of_le (A.edgeComponentComplex_le B))
  have hdA : MapsTo d D A.space :=
    fun x hx => hbA (himage.subset (mem_image_of_mem d hx))
  have hdK : MapsTo d D K.space :=
    fun x hx => SimplicialComplex.space_subset_of_le hAK (hdA hx)
  let j : V2 → st.Carrier := fun x => g (d x)
  have hjPL : PolyhedralPLInCharts st.charts j D := by
    obtain ⟨T, hT, hTs, hTf⟩ := hd
    have hdT : FinitePiecewiseAffineOn d T.space := ⟨T, hT, rfl, hTf⟩
    have h := hgPL.comp_finitePiecewiseAffineOn T hT hdT
      (fun x hx => hdK (hTs.subset hx))
    exact hTs ▸ h
  have hginj : InjOn (fun z => (g z : st.Carrier)) K.space := by
    intro x hx y hy heq
    have hback : Jmodel.symm ⟨x, hx⟩ = Jmodel.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (heq.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (Jmodel.symm.injective hback)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  have hjemb : Topology.IsEmbedding (fun x : D => j x) :=
    (hjPL.continuousOn.domRestrict.isClosedEmbedding (fun x y hxy =>
      hemb.injective (hginj (hdK x.property) (hdK y.property) hxy))).isEmbedding
  have hfront (z : G) (hz : z ∈ K.space) :
      (g z : st.Carrier) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact PoincareMT.M76.original_model_mem_image_iff Jmodel F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  refine ⟨j, rim, q', hjPL, hjemb, fun x hx => (hfront _ (hdK hx)).mpr (hdA hx),
    ?_, ?_, hout'⟩
  · intro x
    rw [hmarkrim x, hmark]
    change st.projection (g (d x)) = st.projection (Jmodel.symm _)
    rw [hrim x]
    exact congrArg st.projection (hg ⟨eb x,
      SimplicialComplex.space_subset_of_le hAK (hLA (hPL (eb x).property))⟩)
  · intro x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hxy : (⟨y, sphere_subset_closedBall hy⟩ : D) = x := hjemb.injective heq
      exact (congrArg Subtype.val hxy) ▸ hy
    · intro hx
      exact mem_image_of_mem j hx

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedraSubcomplexes
section
/-!
# One subdivision retaining finitely many actual polyhedra

Align all simplex halfspaces in one finite family. Each original
polyhedron is then the exact carrier of a retained subcomplex.
See Hudson 1969, pp.12--19 and M76 derivation355.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]

/-- A single ambient subdivision retains every member of a finite
family of actual subpolyhedra. The carriers are unchanged, including
empty members. See Hudson pp.12--14 and M76 derivation355. -/
theorem exists_subdivision_with_finite_polyhedra
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : ι → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      ∀ i, L i ≤ R ∧ (L i).space = (J i).space := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (J i).faces := (hJ i).fintype
  choose H hH using fun t : Σ i, (J i).faces =>
    t.2.val.exists_affine_halfspaces_convexHull ((J t.1).indep t.2.property)
  let Htotal := Finset.univ.biUnion H
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨R, hR, hRK, _, hRH⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hK hn Htotal
  let L (i : ι) : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ R.faces ∧ convexHull ℝ (s : Set E) ⊆ (J i).space}
      indep := fun hs => R.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨R.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨R.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => R.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨R, L, hR, hRK, fun i => ⟨fun _ hs => hs.1, ?_⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  · intro hx
    have hxR : x ∈ R.space := hRK.space_eq.symm ▸ hJK i hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    let j : Σ i, (J i).faces := ⟨i, t, ht⟩
    have hHi : ∀ A ∈ H j, R.RespectsAffineHyperplane A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hA⟩)
    have hxH : ∀ A ∈ H j, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H j, A y ≤ 0}
      rw [← hH j]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.exists_face_in_halfspaces (H j) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH j]
      exact hsH v hv
    have hsJ : convexHull ℝ (s : Set E) ⊆ (J i).space :=
      (convexHull_min hst (convex_convexHull ℝ _)).trans ((J i).convexHull_subset_space ht)
    exact mem_space_iff.mpr ⟨s, ⟨hs, hsJ⟩, hxs⟩

/-- One finite subdivision makes all prescribed polyhedra full
subcomplexes simultaneously. It still subdivides the given ambient
complex, so any previous mesh bound is retained. See Hudson pp.8--9,
12--19 and M76 derivation355. -/
theorem exists_subdivision_with_finite_full_polyhedra
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : ι → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      ∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces := by
  classical
  obtain ⟨R, L, hR, hRK, hL⟩ :=
    K.exists_subdivision_with_finite_polyhedra hK J hJ hJK
  let : Fintype R.faces := hR.fintype
  let (i : ι) : Fintype (L i).faces := (hR.subset (hL i).1).fintype
  refine ⟨R.barycentricSubdivision, fun i => (L i).barycentricSubdivision,
    R.barycentricSubdivision_finite, R.barycentricSubdivision_isSubdivision.trans hRK,
    fun i => ⟨(L i).barycentricSubdivision_mono (hL i).1,
      (L i).barycentricSubdivision_isSubdivision.space_eq.trans (hL i).2, ?_⟩⟩
  exact fun s hs hv => R.barycentricSubdivision_full (hL i).1 hs hv

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLSubpolyhedronZeroSet
section
/-!
# A finite PL height vanishing on an entire subpolyhedron

One full subdivision and vertex interpolation give the exact zero
carrier, including its whole faces. The marked boundary push uses
this height to fix the entire prescribed disk. See Hudson1969,
pp.12--19 and M76 derivation356.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite subpolyhedron is the exact zero set of a finite PL
height on the original carrier, with any prescribed positive bound.
See the full-subcomplex construction in derivation356. -/
theorem exists_finitePL_subpolyhedron_zero_set
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → ℝ, FinitePiecewiseAffineOn f K.space ∧
      ∀ x ∈ K.space, f x ∈ Icc 0 r ∧ (f x = 0 ↔ x ∈ J.space) := by
  classical
  obtain ⟨R, L, hR, hRK, hL⟩ := K.exists_subdivision_with_finite_full_polyhedra
    hK (fun _ : Unit => J) (fun _ => hJ) (fun _ => hJK)
  let N := L ()
  have hNR : N ≤ R := (hL ()).1
  have hNJ : N.space = J.space := (hL ()).2.1
  have hfull := (hL ()).2.2
  obtain ⟨f, hf, hfv⟩ := R.exists_affineOnFaces_eqOn_vertices
    (fun x => if x ∈ N.vertices then (0 : ℝ) else r)
  have hfN : N.AffineOnFaces f := fun s hs => hf s (hNR hs)
  have hzeroN : EqOn f (fun _ => 0) N.space := by
    apply hfN.eqOn_of_eqOn_vertices
      (N.affineOnFaces_affine (ContinuousAffineMap.const ℝ E (0 : ℝ)))
    intro v hv
    change f v = 0
    simpa only [if_pos hv] using hfv (hNR hv)
  refine ⟨f, ⟨R, hR, hRK.space_eq, hf⟩, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hRK.space_eq.symm ▸ hx)
  obtain ⟨a, ha⟩ := hf s hs
  have hav (v : E) (hv : v ∈ s) : a v = if v ∈ N.vertices then 0 else r :=
    (ha (subset_convexHull ℝ _ hv)).symm.trans
      (hfv (R.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))
  have hbounds (v : E) (hv : v ∈ s) : a v ∈ Icc 0 r := by
    rw [hav v hv]
    split_ifs <;> constructor <;> linarith
  have hxbound : a x ∈ Icc (0 : ℝ) r :=
    convexHull_min (fun v hv => hbounds v hv)
      (Convex.affine_preimage a.toAffineMap (convex_Icc 0 r)) hxs
  refine ⟨ha hxs ▸ hxbound, ?_⟩
  constructor
  · intro hxzero
    have hz := s.mem_convexHull_zero_vertices a.toAffineMap
      (fun v hv => (hbounds v hv).1) hxs ((ha hxs).symm.trans hxzero)
    let t := s.filter (fun v => v ∈ N.vertices)
    have ht : (t : Set E) = (s : Set E) ∩ {v | a v = 0} := by
      ext v
      simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hv, hvN⟩
        exact ⟨hv, by rw [hav v hv, if_pos hvN]⟩
      · rintro ⟨hv, hz⟩
        refine ⟨hv, ?_⟩
        by_contra hn
        rw [hav v hv, if_neg hn] at hz
        exact hr.ne' hz
    have hxt : x ∈ convexHull ℝ (t : Set E) := ht.symm ▸ hz
    have htne : t.Nonempty := by
      by_contra hn
      have hte := Finset.not_nonempty_iff_eq_empty.mp hn
      simp only [hte, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxt
    have htR : t ∈ R.faces := R.down_closed hs (Finset.filter_subset _ _) htne
    have htN : t ∈ N.faces := hfull t htR (fun v hv => (Finset.mem_filter.mp hv).2)
    exact hNJ ▸ N.convexHull_subset_space htN hxt
  · intro hxJ
    exact hzeroN (hNJ.symm ▸ hxJ)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionPLInterior
section
/-!
# Interior openness of finite PL convex-body embeddings

Paired full-dimensional cofaces survive the actual injective
face-affine image. Finite pure coverage gives ambient image
interior. Applied to a ball chart, this proves that its specified
boundary complement is ambient interior in equal dimensions.
See Cairns 1940, pp. 804--806, Hudson 1969, pp. 60--61 and
M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An injective face-affine map on a finite convex carrier
takes each source interior point to an ambient image interior
point when the dimensions agree. See Cairns pp. 804--806 and
M76 derivation 247. -/
theorem AffineOnFaces.mem_interior_image_of_convex_space
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.AffineOnFaces f)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f K.space) {x : E} (hx : x ∈ interior K.space) :
    f x ∈ interior (f '' K.space) := by
  classical
  let L := hf.embeddedImage hinj
  have hfaces : L.faces = (fun s : Finset E => s.image f) '' K.faces :=
    hf.embeddedImage_faces hinj
  have hspace : L.space = f '' K.space := hf.embeddedImage_space hinj
  have hcard : ∀ s ∈ K.faces, (s.image f).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (hinj.mono (K.subset_space hs))
  have hfacesinj : InjOn (fun s : Finset E => s.image f) K.faces := by
    intro s hs t ht he
    apply Finset.coe_injective
    apply (hinj.image_eq_image_iff (K.subset_space hs) (K.subset_space ht)).mp
    simpa only [Finset.coe_image] using congrArg (fun r : Finset F => (r : Set F)) he
  have hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1 := by
    intro s hs
    rw [hfaces] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨w, hw, hvw, hwcard⟩ :=
      K.exists_full_coface_of_convex_space hK hcv ⟨x, hx⟩ hv
    refine ⟨w.image f, hfaces ▸ mem_image_of_mem _ hw,
      Finset.image_subset_image hvw, ?_⟩
    rw [hcard w hw, hwcard, hdim]
  have hxL : f x ∈ L.space := hspace ▸ mem_image_of_mem f (interior_subset hx)
  have hresult := L.mem_interior_space_of_paired_facets_at
    (hf.embeddedImage_finite hinj hK) hpure hxL
  rw [hspace] at hresult
  apply hresult
  intro s hs hscard hxs
  rw [hfaces] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  have hvcard : v.card = Module.finrank ℝ E := by
    rw [hcard v hv, ← hdim] at hscard
    exact hscard
  have hxv : x ∈ convexHull ℝ (v : Set E) := by
    rw [Finset.coe_image, ← hf.image_convexHull hv] at hxs
    obtain ⟨y, hyv, hyx⟩ := hxs
    have he := hinj (K.convexHull_subset_space hv hyv) (interior_subset hx) hyx
    exact he ▸ hyv
  obtain ⟨t, ht, u, hu, hvt, hvu, htcard, hucard, htu⟩ :=
    K.hasTwoFullCofaces_of_hull_meets_interior hK hcv hv hvcard ⟨x, hxv, hx⟩
  refine ⟨t.image f, hfaces ▸ mem_image_of_mem _ ht,
    u.image f, hfaces ▸ mem_image_of_mem _ hu,
    Finset.image_subset_image hvt, Finset.image_subset_image hvu, ?_, ?_, ?_⟩
  · rw [hcard t ht, htcard, hdim]
  · rw [hcard u hu, hucard, hdim]
  · exact fun he => htu (hfacesinj ht hu he)

end Geometry.SimplicialComplex

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- The specified boundary complement of a finite PL ball
is contained in its ambient interior in the model dimension.
No ambient-interior claim is made in higher codimension.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.sdiff_subset_interior_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : s \ b ⊆ interior s := by
  obtain ⟨_, C, _, hcv, _, e, he, heb⟩ := hs
  obtain ⟨f, ⟨K, hK, hKC, hfK⟩, hfv⟩ := he.symm
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hKC.subset hx⟩ = e.symm ⟨y, hKC.subset hy⟩ :=
      Subtype.ext ((hfv ⟨x, hKC.subset hx⟩).trans
        (hxy.trans (hfv ⟨y, hKC.subset hy⟩).symm))
    exact congrArg Subtype.val (e.symm.injective h)
  have himage : f '' K.space = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hfv ⟨y, hKC.subset hy⟩ ▸ (e.symm ⟨y, hKC.subset hy⟩).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, hKC.symm.subset (e ⟨x, hx⟩).property, ?_⟩
      rw [← hfv, e.symm_apply_apply]
  rintro x ⟨hxs, hxb⟩
  have hxC : (e ⟨x, hxs⟩ : E) ∈ interior C := by
    by_contra hnot
    exact hxb ((heb ⟨x, hxs⟩).mpr ⟨subset_closure (e ⟨x, hxs⟩).property, hnot⟩)
  have hcvK : Convex ℝ K.space := by rwa [hKC]
  have hxK : (e ⟨x, hxs⟩ : E) ∈ interior K.space := by rwa [hKC]
  have hfx : f (e ⟨x, hxs⟩) = x := (hfv _).symm.trans
    (congrArg Subtype.val (e.symm_apply_apply ⟨x, hxs⟩))
  have hout := hfK.mem_interior_image_of_convex_space hK hcvK hdim hinj hxK
  rw [himage, hfx] at hout
  exact hout

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexPolyhedralNeighborhood
section
/-!
# Compact convex polyhedral neighborhoods

A sufficiently large coordinate cube contains any compact set
in its interior. Its finite halfspace description supplies an
exact finite triangulation. See Hudson 1969, pp. 12--14 and
M76 derivation 144, for ambient cap deformations in Alexander p. 7.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every compact set has a convex finite geometric carrier
containing it in its interior. Empty sets and dimension zero
are included. See Hudson pp. 12--14 and M76 derivation 144. -/
theorem IsCompact.exists_finite_convex_neighborhood {S : Set E} (hS : IsCompact S) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
      S ⊆ interior K.space := by
  classical
  let ι := Fin (Module.finrank ℝ E)
  let c : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  obtain ⟨R, hR, hbound⟩ := (hS.image c.continuous).isBounded.exists_pos_norm_lt
  let C : Set E := c ⁻¹' closedBall (0 : ι → ℝ) R
  have hC : IsCompact C := c.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hcv : Convex ℝ C := (convex_closedBall (0 : ι → ℝ) R).linear_preimage c.toLinearMap
  have hSC : S ⊆ interior C := by
    intro x hx
    change x ∈ interior (c.toHomeomorph ⁻¹' closedBall (0 : ι → ℝ) R)
    rw [← c.toHomeomorph.preimage_interior]
    apply ball_subset_interior_closedBall
    change c x ∈ ball (0 : ι → ℝ) R
    rw [mem_ball, dist_zero_right]
    exact hbound (c x) (mem_image_of_mem c hx)
  let A : ι ⊕ ι → E →ᵃ[ℝ] ℝ := fun i =>
    ((signedCubeCoordinate i).comp c.toLinearMap).toAffineMap - AffineMap.const ℝ E R
  let H := Finset.univ.image A
  have hrep : C = {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    change dist (c x) 0 ≤ R ↔ ∀ a ∈ H, a x ≤ 0
    rw [dist_zero_right]
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      change signedCubeCoordinate i (c x) - R ≤ 0
      exact sub_nonpos.mpr ((signedCubeCoordinate_le_norm i (c x)).trans hx)
    · intro hx
      apply (pi_norm_le_iff_of_nonneg hR.le).mpr
      intro i
      have hp : c x i - R ≤ 0 := hx (A (.inl i)) (Finset.mem_image.mpr ⟨.inl i, by simp, rfl⟩)
      have hn : -(c x i) - R ≤ 0 := hx (A (.inr i)) (Finset.mem_image.mpr ⟨.inr i, by simp, rfl⟩)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨K, hK, hKC⟩ := hC.exists_finite_triangulation_of_halfspaces H hrep
  exact ⟨K, hK, hKC.symm ▸ hcv, hKC.symm ▸ hSC⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.BoundedRegionConvexNeighborhood
section
/-!
# Small finite convex neighborhoods

Shrink a compact convex polyhedral neighborhood by a positive
homothety around the desired point. This localizes the finite
PL interior-openness argument. See Hudson 1969, pp. 12--19,
60--61, Cairns 1940, pp. 804--806 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every point of an open set has a finite convex polyhedral
neighborhood contained in that open set. See Hudson pp. 12--19
and M76 derivation 247. -/
theorem IsOpen.exists_finite_convex_neighborhood {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
      x ∈ interior K.space ∧ K.space ⊆ U := by
  obtain ⟨K, hK, hcv, hxK⟩ :=
    (isCompact_singleton : IsCompact ({x} : Set E)).exists_finite_convex_neighborhood
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hcompact := (K.isCompact_space_of_finite hK).image
    (continuous_id.sub continuous_const : Continuous (fun y : E => y - x))
  obtain ⟨R, hR, hbound⟩ := hcompact.isBounded.exists_pos_norm_lt
  let t := ε / (R + 1)
  have ht : 0 < t := div_pos hε (by linarith)
  let H :=
    (AffineEquiv.homothetyUnitsMulHom x (Units.mk0 t ht.ne')).toContinuousAffineEquiv
  have hHval (y : E) : H y = t • (y - x) + x := rfl
  have hHx : H x = x := by rw [hHval]; simp
  have hf := K.affineOnFaces_affine H.toContinuousAffineMap
  let L := hf.embeddedImage H.injective.injOn
  have hspace : L.space = H '' K.space := hf.embeddedImage_space H.injective.injOn
  refine ⟨L, hf.embeddedImage_finite H.injective.injOn hK, ?_, ?_, ?_⟩
  · rw [hspace]
    exact hcv.affine_image H.toAffineEquiv.toAffineMap
  · rw [hspace]
    exact H.toHomeomorph.isOpenMap.image_interior_subset K.space
      ⟨x, hxK (mem_singleton x), hHx⟩
  · rw [hspace]
    rintro _ ⟨y, hy, rfl⟩
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hHval, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hyR := hbound (y - x) (mem_image_of_mem (fun z : E => z - x) hy)
    have hmul : t * (R + 1) = ε := div_mul_cancel₀ _ (by linarith : R + 1 ≠ 0)
    nlinarith

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionPLLocalInterior
section
/-!
# Local interior openness of a finite PL injection

Restrict to an actual small convex polyhedral neighborhood in
the source interior. The convex-image theorem then supplies a
target neighborhood. See Cairns 1940, pp. 804--806, Hudson 1969,
pp. 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A finite PL injection on a convex carrier of the same
dimension preserves ambient interior points. See Cairns
pp. 804--806 and M76 derivation 247. -/
theorem FinitePiecewiseAffineOn.mem_interior_image_of_convex
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hcv : Convex ℝ S) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f S) {x : E} (hx : x ∈ interior S) :
    f x ∈ interior (f '' S) := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  exact hfK.mem_interior_image_of_convex_space hK hcv hdim hinj hx

/-- A finite PL injection is open at every ambient interior
point of its carrier when source and target dimensions agree.
The carrier itself need not be convex. See Cairns pp. 804--806,
Hudson pp. 60--61 and M76 derivation 247. -/
theorem FinitePiecewiseAffineOn.mem_interior_image
    {f : E → F} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f S) {x : E} (hx : x ∈ interior S) :
    f x ∈ interior (f '' S) := by
  obtain ⟨K, hK, hcv, hxK, hKS⟩ := isOpen_interior.exists_finite_convex_neighborhood hx
  have hsub : K.space ⊆ S := hKS.trans interior_subset
  have hlocal := (hf.restrict K hK hsub).mem_interior_image_of_convex
    hcv hdim (hinj.mono hsub) hxK
  exact interior_mono (image_mono hsub) hlocal

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLInterior
section
/-!
# Ambient interiors under finite PL carrier homeomorphisms

The actual finite affine representative is injective on
its full source and has exactly the target as image.
The checked interior-image theorem and the finite PL inverse
therefore preserve ambient interiors in both directions.
See Cairns 1940, pp. 804--806, Hudson 1969, pp. 60--61
and M76 derivations 247--248.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {T : Set F} {e : S ≃ₜ T}

/-- An actual finite PL carrier homeomorphism preserves
ambient interior points in equal dimensions. Neither carrier
needs to be convex. See Cairns pp. 804--806 and
M76 derivations 247--248. -/
theorem IsFinitePL.mem_interior (he : e.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {x : S} (hx : (x : E) ∈ interior S) : (e x : F) ∈ interior T := by
  obtain ⟨f, hf, hef⟩ := he
  have hinj : InjOn f S := by
    intro y hy z hz hyz
    have h : e ⟨y, hy⟩ = e ⟨z, hz⟩ := by
      apply Subtype.ext
      simpa only [hef] using hyz
    exact congrArg Subtype.val (e.injective h)
  have himage : f '' S = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hef ⟨z, hz⟩]
      exact (e ⟨z, hz⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have h := hf.mem_interior_image hdim hinj hx
  rwa [himage, ← hef x] at h

/-- Finite PL homeomorphisms between carriers in equal
ambient dimensions reflect as well as preserve every
interior point. See Cairns pp. 804--806 and
M76 derivations 247--248. -/
theorem IsFinitePL.mem_interior_iff (he : e.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (x : S) :
    (e x : F) ∈ interior T ↔ (x : E) ∈ interior S := by
  constructor
  · intro hx
    simpa only [e.symm_apply_apply] using he.symm.mem_interior hdim.symm hx
  · exact he.mem_interior hdim

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Handles.HamiltonPLAtlasNeighborhood
section
/-!
# Finite certificates for local PL atlas transitions

Finite affine formulas on a polyhedron give local PL formulas
on open subsets of its carrier interior. Such local certificates
recognize the actual coordinate groupoid used in Hamilton's
atlas induction. See Hamilton 1976, p. 69, Hudson 1969,
pp. 15--19 and M76 derivation 258.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite PL formulas yield local PL formulas on an open set
contained in the carrier interior. Boundary points of the finite
carrier are not included without further neighborhood data.
See Hamilton p. 69 and M76 derivation 258. -/
theorem FinitePiecewiseAffineOn.locallyPiecewiseAffineOn_of_subset_interior
    {f : E → F} {s U : Set E} (hf : FinitePiecewiseAffineOn f s)
    (hU : IsOpen U) (hUs : U ⊆ interior s) : LocallyPiecewiseAffineOn f U := by
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  intro x hx
  obtain ⟨R, hR, hxR, hRU, hfR⟩ := hfK.exists_finite_neighborhood hK
    isCompact_singleton hU (singleton_subset_iff.mpr ⟨hUs hx, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRU hy).2, hfR⟩

end Geometry

namespace OpenPartialHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Finite affine neighborhoods of every point of the actual
transition source suffice for PL groupoid membership. Inverse
regularity follows from the existing local inverse theorem.
See Hamilton p. 69 and M76 derivation 258. -/
theorem mem_piecewiseAffineGroupoid_of_local_finitePL
    (e : OpenPartialHomeomorph E E)
    (he : ∀ x ∈ e.source, ∃ s : Set E,
      x ∈ interior s ∧ FinitePiecewiseAffineOn (e : E → E) s) :
    e ∈ piecewiseAffineGroupoid E := by
  apply (mem_piecewiseAffineGroupoid_iff_forward e).mpr
  intro x hx
  obtain ⟨s, hxs, K, hK, rfl, hfK⟩ := he x hx
  obtain ⟨R, hR, hxR, hRU, hfR⟩ := hfK.exists_finite_neighborhood hK
    isCompact_singleton e.open_source (singleton_subset_iff.mpr ⟨hxs, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRU hy).2, hfR⟩

/-- One finite certificate containing a transition source in
its carrier interior certifies the whole coordinate change.
See Hamilton p. 69 and M76 derivation 258. -/
theorem mem_piecewiseAffineGroupoid_of_finitePL_neighborhood
    (e : OpenPartialHomeomorph E E) {s : Set E}
    (he : FinitePiecewiseAffineOn (e : E → E) s)
    (hs : e.source ⊆ interior s) : e ∈ piecewiseAffineGroupoid E :=
  e.mem_piecewiseAffineGroupoid_of_local_finitePL fun _ hx => ⟨s, hs hx, he⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLInteriorChart
section
/-!
# Open ambient charts from finite PL carrier maps

Equal-dimensional finite PL homeomorphisms preserve actual
ambient interiors. Their same forward and inverse formulas
therefore define an open partial homeomorphism, locally PL
in both directions. See Cairns 1940, pp. 801--802,
Hudson 1969, pp. 15--19 and M76 derivation 248c.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The actual carrier interiors have an open PL ambient
chart using precisely the original map and inverse values.
No convexity or nonemptiness premise is required. The finite
certificates on the whole original carriers are retained.
See Cairns pp. 801--802 and M76 derivation 248c. -/
theorem IsFinitePL.exists_interior_chart {C : Set E} {T : Set F}
    {e : C ≃ₜ T} (he : e.IsFinitePL)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ H : OpenPartialHomeomorph E F,
      H.source = interior C ∧ H.target = interior T ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      FinitePiecewiseAffineOn (H : E → F) C ∧
      FinitePiecewiseAffineOn (H.symm : F → E) T ∧
      (∀ x : C, H x = (e x : F)) ∧
      ∀ y : T, H.symm y = (e.symm y : E) := by
  obtain ⟨g, hg, heg⟩ := he.symm
  obtain ⟨f, hf, hef⟩ := he
  have hPL : e.IsFinitePL := ⟨f, hf, hef⟩
  have hmap : MapsTo f (interior C) (interior T) := by
    intro x hx
    rw [← hef ⟨x, interior_subset hx⟩]
    exact hPL.mem_interior hdim (x := ⟨x, interior_subset hx⟩) hx
  have hinvmap : MapsTo g (interior T) (interior C) := by
    intro y hy
    rw [← heg ⟨y, interior_subset hy⟩]
    exact hPL.symm.mem_interior hdim.symm (x := ⟨y, interior_subset hy⟩) hy
  have hleft : LeftInvOn g f (interior C) := by
    intro x hx
    rw [← hef ⟨x, interior_subset hx⟩, ← heg, e.symm_apply_apply]
  have hright : LeftInvOn f g (interior T) := by
    intro y hy
    rw [← heg ⟨y, interior_subset hy⟩, ← hef, e.apply_symm_apply]
  let H : OpenPartialHomeomorph E F :=
    { toFun := f
      invFun := g
      source := interior C
      target := interior T
      map_source' := hmap
      map_target' := hinvmap
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := hf.continuousOn.mono interior_subset
      continuousOn_invFun := hg.continuousOn.mono interior_subset
      open_source := isOpen_interior
      open_target := isOpen_interior }
  exact ⟨H, rfl, rfl,
    hf.locallyPiecewiseAffineOn_of_subset_interior isOpen_interior Subset.rfl,
    hg.locallyPiecewiseAffineOn_of_subset_interior isOpen_interior Subset.rfl,
    hf, hg, fun x => (hef x).symm, fun y => (heg y).symm⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneConeExtension
section
/-!
# The actual radial map in the index-one surface chart

Cone a prescribed finite PL map of two convex frontiers while retaining
its value on every radial segment. This is the map used to send the
complete complementary-domain surface star to a plane, not merely its
boundary polygon. See Hamilton 1976, pp.67--68, Hudson 1969, pp.15--19,
and M76 derivation338, the complementary PL domain section.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.HamiltonIndexOne

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The convex-body extension retains the actual cone formula, including
the center. This is the radial map used in the complete surface-star
flattening of derivation338. -/
theorem exists_radial_convex_extension
    {C : Set E} {D : Set F} {e : frontier C ≃ₜ frontier D}
    (he : e.IsFinitePL) (hC : IsCompact C) (hD : IsCompact D)
    (hcvC : Convex ℝ C) (hcvD : Convex ℝ D)
    (hC0 : (0 : E) ∈ interior C) (hD0 : (0 : F) ∈ interior D) :
    ∃ (g : E → F) (H : C ≃ₜ D), H.IsFinitePL ∧
      (∀ x : C, (H x : F) = g x) ∧ g 0 = 0 ∧
      ∀ (x : E) (hx : x ∈ frontier C) (t : ℝ), t ∈ Icc 0 1 →
        g (t • x) = t • (e ⟨x, hx⟩ : F) := by
  classical
  obtain ⟨f, ⟨K, hK, hKs, hf⟩, hef⟩ := he
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hKs ▸ hx⟩ = e ⟨y, hKs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hf.embeddedImage hinj
  have hLs : L.space = frontier D := by
    rw [hf.embeddedImage_space, hKs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have hlinK := K.linearIndependent_faces_of_space_subset_frontier hcvC hC0 hKs.subset
  have hradK : InjOn (NormedSpace.normalize : E → E) K.space := by
    rw [hKs]
    exact hcvC.injOn_normalize_frontier hC0
  have hlinL := L.linearIndependent_faces_of_space_subset_frontier hcvD hD0 hLs.subset
  have hradL : InjOn (NormedSpace.normalize : F → F) L.space := by
    rw [hLs]
    exact hcvD.injOn_normalize_frontier hD0
  have hconeK := K.coneAtZero_space_of_frontier hlinK hradK hC hcvC hC0 hKs
  have hconeL := L.coneAtZero_space_of_frontier hlinL hradL hD hcvD hD0 hLs
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hf.exists_cone_extension_affine hinj hK hlinK hradK hlinL hradL
  let G := (Homeomorph.setCongr hconeK.symm).trans
    (H.trans (Homeomorph.setCongr hconeL))
  have hG (x : C) : (G x : F) = g x := hH ⟨x, hconeK.symm ▸ x.property⟩
  have hGPL : G.IsFinitePL := by
    refine ⟨g, ?_, hG⟩
    have h := hg.finitePiecewiseAffineOn
      (SimplicialComplex.finite_coneAtZero_faces hK hlinK hradK)
    rwa [hconeK] at h
  refine ⟨g, G, hGPL, hG, hg0, ?_⟩
  intro x hx t ht
  rw [hg.cone_extension_smul hg0 hbase (hKs.symm ▸ hx) ht, ← hef ⟨x, hx⟩]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The same radial extension carries the full cone on a marked subset
to the full cone on its prescribed boundary image. This exact range
identity is used for the complete surface section in derivation338. -/
theorem radial_extension_image_convexJoin
    {C : Set E} {D : Set F} (e : frontier C ≃ₜ frontier D)
    (g : E → F)
    (hrad : ∀ (x : E) (hx : x ∈ frontier C) (t : ℝ), t ∈ Icc 0 1 →
      g (t • x) = t • (e ⟨x, hx⟩ : F))
    {q : Set E} (hq : q ⊆ frontier C) :
    g '' convexJoin ℝ {0} q =
      convexJoin ℝ {0} ((fun x : frontier C => (e x : F)) ''
        ((Subtype.val : frontier C → E) ⁻¹' q)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, t, ht, rfl⟩ := (mem_convexJoin_zero_iff q x).mp hx
    rw [hrad z (hq hz) t ht]
    exact (mem_convexJoin_zero_iff _ _).mpr
      ⟨e ⟨z, hq hz⟩, ⟨⟨z, hq hz⟩, hz, rfl⟩, t, ht, rfl⟩
  · intro hy
    obtain ⟨z, ⟨w, hw, rfl⟩, t, ht, rfl⟩ :=
      (mem_convexJoin_zero_iff _ y).mp hy
    refine ⟨t • (w : E), (mem_convexJoin_zero_iff q _).mpr
      ⟨w, hw, t, ht, rfl⟩, ?_⟩
    exact hrad w w.property t ht

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionBallInterior
section
/-!
# Actual ambient regions of equal-dimensional finite PL balls

Finite PL openness in both chart directions identifies the
ambient interior with the complement of the specified boundary.
This supplies the actual open connected region, dense closure
and frontier used in bounded-region incidence.
See Alexander 1924, p. 7, Hudson 1969, pp. 60--61 and
M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A finite PL ball in its model dimension has precisely
its prescribed boundary complement as ambient interior.
The equality includes the zero-dimensional case.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.interior_eq_sdiff_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : interior s = s \ b := by
  apply Subset.antisymm _ (hs.sdiff_subset_interior_of_finrank_eq hdim)
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hs
  obtain ⟨f, hf, hfv⟩ := he
  have hinj : InjOn f s := by
    intro x hx y hy hxy
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective h)
  have hmap : f '' s ⊆ C := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfv ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  intro x hx
  refine ⟨interior_subset hx, ?_⟩
  intro hxb
  have hfx : f x ∈ interior C :=
    interior_mono hmap (hf.mem_interior_image hdim.symm hinj hx)
  have hboundary := (heb ⟨x, interior_subset hx⟩).mp hxb
  rw [hfv] at hboundary
  exact hboundary.2 hfx

/-- The actual ambient frontier of a finite PL ball in its
model dimension is its specified boundary.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.frontier_eq_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : frontier s = b := by
  rw [frontier, hs.isCompact.isClosed.closure_eq, hs.interior_eq_sdiff_of_finrank_eq hdim]
  ext x
  change (x ∈ s ∧ ¬ (x ∈ s ∧ x ∉ b)) ↔ x ∈ b
  constructor
  · intro hx
    by_contra hxb
    exact hx.2 ⟨hx.1, hxb⟩
  · intro hx
    exact ⟨hs.1 hx, fun h => h.2 hx⟩

/-- The ambient interior of a finite PL ball in its model
dimension is dense in the whole ball carrier.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.closure_interior_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : closure (interior s) = s := by
  rw [hs.interior_eq_sdiff_of_finrank_eq hdim]
  exact hs.closure_sdiff

/-- The ambient interior of a finite PL ball in its model
dimension is connected and nonempty.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.isConnected_interior_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : IsConnected (interior s) := by
  rw [hs.interior_eq_sdiff_of_finrank_eq hdim]
  exact hs.isConnected_sdiff

/-- The ambient open region inside a finite PL ball has
exactly the specified boundary as its frontier.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.frontier_interior_of_finrank_eq
    {s b : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) :
    frontier (interior s) = b := by
  rw [frontier, hs.closure_interior_of_finrank_eq hdim, interior_interior]
  have hfront := hs.frontier_eq_of_finrank_eq hdim
  rwa [frontier, hs.isCompact.isClosed.closure_eq] at hfront

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.NestedPLBallRelativeInterior
section
/-!
# Exact relative interiors of nested finite PL balls

Two balls with the same model dimension have their expected
relative interiors when the smaller one avoids the larger
ball's entire rim. One actual model chart transports the
equal-dimensional ambient interior calculation.
See Hudson 1969, pp. 60--61 and M76 derivation 248f.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The interior of a finite PL ball relative to a containing
ball of the same model dimension is exactly its prescribed
rim complement, provided its entire carrier avoids the outer
rim. See Hudson pp. 60--61 and M76 derivation 248f. -/
theorem IsFinitePLBallPair.interior_preimage_subball {a b d q : Set E}
    (hd : IsFinitePLBallPair F d q) (ha : IsFinitePLBallPair F a b)
    (had : a ⊆ d \ q) :
    interior ((Subtype.val : d → E) ⁻¹' a) = (Subtype.val : d → E) ⁻¹' (a \ b) := by
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hd
  obtain ⟨f, hf, hef⟩ := he
  have has : a ⊆ d := had.trans sdiff_subset
  have hfinj : InjOn f d := by
    intro x hx y hy hxy
    have h : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
      Subtype.ext ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.injective h)
  have hfa : IsFinitePLBallPair F (f '' a) (f '' b) :=
    ha.image_of_subset hf has hfinj
  have hinside : f '' a ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have hfront : (e ⟨x, has hx⟩ : F) ∈ frontier C := by
      refine ⟨subset_closure (e ⟨x, has hx⟩).property, ?_⟩
      rwa [hef]
    exact (had hx).2 ((heb ⟨x, has hx⟩).mpr hfront)
  have hpre (s : Set E) (hs : s ⊆ d) :
      (Subtype.val : d → E) ⁻¹' s =
        e ⁻¹' ((Subtype.val : C → F) ⁻¹' (f '' s)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, (hef x).symm⟩
    · rintro ⟨y, hy, hyx⟩
      have heq : y = (x : E) := hfinj (hs hy) x.property (hyx.trans (hef x))
      change (x : E) ∈ s
      exact heq ▸ hy
  calc
    interior ((Subtype.val : d → E) ⁻¹' a) =
        e ⁻¹' ((Subtype.val : C → F) ⁻¹' interior (f '' a)) := by
      rw [hpre a has, ← e.preimage_interior,
        interior_preimage_val_of_subset_interior hinside]
    _ = e ⁻¹' ((Subtype.val : C → F) ⁻¹' (f '' (a \ b))) := by
      rw [hfa.interior_eq_sdiff_of_finrank_eq rfl, (hfinj.mono has).image_sdiff_subset ha.1]
    _ = (Subtype.val : d → E) ⁻¹' (a \ b) :=
      (hpre (a \ b) (sdiff_subset.trans has)).symm

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexSphereDiskComplement
section
/-!
# The actual complement of a disk on a convex two-sphere

A pole-avoiding large disk chart supplies the given disk's
exact sphere-relative interior. The checked polygon cut then
gives its entire complementary disk with the same actual rim.
See Alexander 1924, p. 7 and M76 derivation 248f.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite PL disk on a finite convex two-sphere has its
specified rim complement as exact relative interior whenever
an actual sphere point lies outside it. See M76 derivation 248f. -/
theorem interior_preimage_convex_sphere_disk (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (hspace : K.space = frontier C)
    (hdim : Module.finrank ℝ E = 3) {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (hdC : d ⊆ frontier C)
    (hout : (frontier C \ d).Nonempty) :
    interior ((Subtype.val : frontier C → E) ⁻¹' d) =
      (Subtype.val : frontier C → E) ⁻¹' (d \ q) := by
  obtain ⟨p, hpC, hpd⟩ := hout
  obtain ⟨G, r, hG, hGC, hdG, _, hopen⟩ :=
    K.exists_convex_frontier_disk_of_compact_with_open_interior hK hC hcv hne hspace
      (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim)
      ⟨p, hpC⟩ hd.isCompact hdC hpd
  have hint := hG.interior_preimage_subball hd hdG
  exact interior_preimage_val_of_open_neighborhood hGC (hdG.trans sdiff_subset)
    sdiff_subset hopen (sdiff_subset.trans hdG) sdiff_subset hint

/-- The complete complementary region of an actual finite PL
disk on a convex two-sphere is another finite PL disk with
the same entire rim. The outside-point premise is retained.
See Alexander p. 7 and M76 derivation 248f. -/
theorem isFinitePLBallPair_convex_sphere_disk_complement (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (hspace : K.space = frontier C)
    (hdim : Module.finrank ℝ E = 3) {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (hdC : d ⊆ frontier C)
    (hout : (frontier C \ d).Nonempty) :
    IsFinitePLBallPair (ℝ × ℝ) (frontier C \ (d \ q)) q := by
  have hint := K.interior_preimage_convex_sphere_disk hK hC hcv hne hspace hdim hd hdC hout
  obtain ⟨n, P, hPi, hPe, hPq⟩ := hd.exists_polygon_boundary
  have hdP : IsFinitePLBallPair (ℝ × ℝ) d (P.boundary ℝ) := by rwa [hPq]
  have hintP : interior ((Subtype.val : frontier C → E) ⁻¹' d) =
      (Subtype.val : frontier C → E) ⁻¹' (d \ P.boundary ℝ) := by rwa [hPq]
  have h := K.isFinitePLBallPair_convex_sphere_complement hK hC hcv hne hspace hdim
    P hPe hPi hdP hdC hintP hout
  rwa [hPq] at h

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.PLBallBoundaryDiskComplement
section
/-!
# The actual complementary disk on a three-ball boundary

The original ball model transports the complete complementary
disk from its convex frontier and restores the literal original
boundary with only the given disk interior removed.
See Alexander 1924, pp. 6--8 and M76 derivation 284.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A disk on the specified boundary of an actual finite PL
three-ball has a full complementary disk with the same rim.
An actual outside boundary point is required; the ambient
dimension is unrestricted. See Alexander pp. 6--8 and
M76 derivation 284. -/
theorem IsFinitePLBallPair.boundary_disk_complement
    {B S d q : Set X} (hB : IsFinitePLBallPair V B S)
    (hdim : Module.finrank ℝ V = 3) (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hdS : d ⊆ S) (hout : (S \ d).Nonempty) :
    IsFinitePLBallPair (ℝ × ℝ) (S \ (d \ q)) q := by
  obtain ⟨hSB, C, hC, hcv, hne, e, he, heb⟩ := hB
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hgf : LeftInvOn g f B := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have hfmap : MapsTo f B C := by
    intro x hx
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hfS : f '' S = frontier C := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← heval ⟨x, hSB hx⟩]
      exact (heb ⟨x, hSB hx⟩).mp hx
    · intro y hy
      let x := e.symm ⟨y, hC.isClosed.frontier_subset hy⟩
      have hex : (e x : V) = y := congrArg Subtype.val (e.apply_symm_apply _)
      have hxS : (x : X) ∈ S := (heb x).mpr (hex.symm ▸ hy)
      exact ⟨x, hxS, (heval x).symm.trans hex⟩
  have hback (U : Set X) (hU : U ⊆ B) : g '' (f '' U) = U := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hgf (hU hx)]
    · intro x hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hU hx)⟩
  have hgS : g '' frontier C = S := by rw [← hfS, hback S hSB]
  have hdB : d ⊆ B := hdS.trans hSB
  have hqB : q ⊆ B := hd.1.trans hdB
  have hd' := hd.image_of_subset hf hdB hgf.injOn
  have hdf : f '' d ⊆ frontier C := (image_mono hdS).trans hfS.subset
  obtain ⟨p, hpS, hpd⟩ := hout
  have hout' : (frontier C \ f '' d).Nonempty := by
    refine ⟨f p, hfS.subset (mem_image_of_mem f hpS), ?_⟩
    rintro ⟨x, hx, hxp⟩
    exact hpd (hgf.injOn (hdB hx) (hSB hpS) hxp ▸ hx)
  have hgcopy := hg
  obtain ⟨K, hK, hKC, _⟩ := hgcopy
  have hcomp := (K.frontierSubcomplex C).isFinitePLBallPair_convex_sphere_disk_complement
    (K.frontierSubcomplex_finite C hK) hC hcv hne
    (K.frontierSubcomplex_space hC.isClosed hcv hne hKC) hdim hd' hdf hout'
  have hcompC : frontier C \ (f '' d \ f '' q) ⊆ C :=
    sdiff_subset.trans hC.isClosed.frontier_subset
  have hresult := hcomp.image_of_subset hg hcompC hfg.injOn
  have hremove : g '' (f '' d \ f '' q) = d \ q := by
    rw [(hfg.injOn.mono (hdf.trans hC.isClosed.frontier_subset)).image_sdiff_subset
      (image_mono hd.1), hback d hdB, hback q hqB]
  have hcarrier : g '' (frontier C \ (f '' d \ f '' q)) = S \ (d \ q) := by
    rw [(hfg.injOn.mono hC.isClosed.frontier_subset).image_sdiff_subset
      (sdiff_subset.trans hdf), hgS, hremove]
  rwa [hcarrier, hback q hqB] at hresult

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.AlexanderBaseProductTriangulation
section
/-!
# Finite product triangulations for filling prisms

Products of original simplices are compact finite halfspace
regions. Triangulating their finite union retains containment
in the original product cells. This supplies actual prism
triangulations in Alexander's ball sweep. See Hudson 1969,
pp. 12--19, Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Two finite geometric carriers have a finite triangulated
product, with every new simplex in an original product cell.
No purity, nonemptiness or full dimension is required.
See Hudson pp. 12--14 and M76 derivation 248. -/
theorem exists_finite_triangulation_prod (K : SimplicialComplex ℝ E)
    (J : SimplicialComplex ℝ F) (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧ L.space = K.space ×ˢ J.space ∧
      ∀ q ∈ L.faces, ∃ s ∈ K.faces, ∃ t ∈ J.faces,
        convexHull ℝ (q : Set (E × F)) ⊆
          convexHull ℝ (s : Set E) ×ˢ convexHull ℝ (t : Set F) := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype J.faces := hJ.fintype
  let π₁ : E × F →ᵃ[ℝ] E := (LinearMap.fst ℝ E F).toAffineMap
  let π₂ : E × F →ᵃ[ℝ] F := (LinearMap.snd ℝ E F).toAffineMap
  have hcell (i : K.faces × J.faces) :
      ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧
        L.space = convexHull ℝ (i.1.val : Set E) ×ˢ convexHull ℝ (i.2.val : Set F) := by
    obtain ⟨H₁, hH₁⟩ := i.1.val.exists_affine_halfspaces_convexHull (K.indep i.1.property)
    obtain ⟨H₂, hH₂⟩ := i.2.val.exists_affine_halfspaces_convexHull (J.indep i.2.property)
    let H := H₁.image (fun a => a.comp π₁) ∪ H₂.image (fun a => a.comp π₂)
    have hrep : convexHull ℝ (i.1.val : Set E) ×ˢ convexHull ℝ (i.2.val : Set F) =
        {x | ∀ a ∈ H, a x ≤ 0} := by
      rw [hH₁, hH₂]
      ext x
      change ((∀ a ∈ H₁, a x.1 ≤ 0) ∧ (∀ a ∈ H₂, a x.2 ≤ 0)) ↔ _
      constructor
      · rintro ⟨hx, hy⟩ a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact hx b hb
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact hy b hb
      · intro hx
        exact ⟨fun a ha => hx (a.comp π₁)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)),
          fun a ha => hx (a.comp π₂)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))⟩
    exact ((i.1.val.finite_toSet.isCompact_convexHull ℝ).prod
      (i.2.val.finite_toSet.isCompact_convexHull ℝ)).exists_finite_triangulation_of_halfspaces
      H hrep
  choose C hC hspace using hcell
  obtain ⟨L, hL, hLs, hfaces⟩ := exists_finite_triangulation_iUnion C hC
  refine ⟨L, hL, hLs.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [hspace i] at hi
      exact ⟨K.convexHull_subset_space i.1.property hi.1,
        J.convexHull_subset_space i.2.property hi.2⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.2
      refine mem_iUnion.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
      rw [hspace]
      exact ⟨hxs, hxt⟩
  · intro q hq
    obtain ⟨i, r, hr, hqr⟩ := hfaces q hq
    refine ⟨i.1.val, i.1.property, i.2.val, i.2.property, ?_⟩
    exact (hqr.trans ((C i).convexHull_subset_space hr)).trans (hspace i).subset

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.AlexanderBaseProductBall
section
/-!
# Products of finite PL ball pairs

Products of finite PL maps are finite PL on a triangulation
of the whole product. Products of ball models retain their
complete boundary, including both end faces of a disk prism.
See Hudson 1969, pp. 12--19, Alexander 1924, pp. 6--7 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Products of finite PL maps are finite PL on their exact
product domain, using a common product-cell triangulation.
See Hudson pp. 15--19 and M76 derivation 248. -/
theorem FinitePiecewiseAffineOn.prodMap {f : E → G} {g : F → H} {s : Set E} {t : Set F}
    (hf : FinitePiecewiseAffineOn f s) (hg : FinitePiecewiseAffineOn g t) :
    FinitePiecewiseAffineOn (Prod.map f g) (s ×ˢ t) := by
  obtain ⟨K, hK, rfl, hfa⟩ := hf
  obtain ⟨J, hJ, rfl, hga⟩ := hg
  obtain ⟨L, hL, hspace, hcells⟩ := K.exists_finite_triangulation_prod J hK hJ
  refine ⟨L, hL, hspace, ?_⟩
  intro q hq
  obtain ⟨s, hs, t, ht, hqt⟩ := hcells q hq
  obtain ⟨a, ha⟩ := hfa s hs
  obtain ⟨b, hb⟩ := hga t ht
  refine ⟨a.prodMap b, fun x hx => ?_⟩
  exact Prod.ext (ha (hqt hx).1) (hb (hqt hx).2)

end Geometry

namespace Homeomorph

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The product homeomorphism of two finite PL subset maps
is finite PL on the ambient product subset.
See Hudson pp. 15--19 and M76 derivation 248. -/
theorem IsFinitePL.prod {s : Set E} {t : Set F} {u : Set G} {v : Set H}
    {e : s ≃ₜ u} {d : t ≃ₜ v} (he : e.IsFinitePL) (hd : d.IsFinitePL) :
    ((Homeomorph.Set.prod s t).trans
      ((e.prodCongr d).trans (Homeomorph.Set.prod u v).symm)).IsFinitePL := by
  obtain ⟨f, hf, heval⟩ := he
  obtain ⟨g, hg, hdval⟩ := hd
  refine ⟨Prod.map f g, hf.prodMap hg, fun p => ?_⟩
  exact Prod.ext (heval ⟨(p : E × F).1, p.property.1⟩)
    (hdval ⟨(p : E × F).2, p.property.2⟩)

end Homeomorph

namespace Set

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Products of finite PL balls have the complete product
boundary. In particular a disk times an interval has its
lateral rim cylinder and both whole endpoint disks.
See Hudson pp. 15--19 and M76 derivation 248. -/
theorem IsFinitePLBallPair.prod {s b : Set X} {t c : Set Y}
    (hs : IsFinitePLBallPair E s b) (ht : IsFinitePLBallPair F t c) :
    IsFinitePLBallPair (E × F) (s ×ˢ t) ((b ×ˢ t) ∪ (s ×ˢ c)) := by
  obtain ⟨hbs, C, hC, hCcv, hCne, e, he, heb⟩ := hs
  obtain ⟨hct, D, hD, hDcv, hDne, d, hd, hdc⟩ := ht
  let H := (Homeomorph.Set.prod s t).trans
    ((e.prodCongr d).trans (Homeomorph.Set.prod C D).symm)
  have hne : (interior (C ×ˢ D)).Nonempty := by
    rw [interior_prod_eq]
    exact hCne.prod hDne
  refine ⟨union_subset (prod_mono hbs Subset.rfl) (prod_mono Subset.rfl hct),
    C ×ˢ D, hC.prod hD, hCcv.prod hDcv, hne, H, he.prod hd, ?_⟩
  intro p
  let x : s := ⟨(p : X × Y).1, p.property.1⟩
  let y : t := ⟨(p : X × Y).2, p.property.2⟩
  change (((p : X × Y).1 ∈ b ∧ (p : X × Y).2 ∈ t) ∨
    ((p : X × Y).1 ∈ s ∧ (p : X × Y).2 ∈ c)) ↔
      ((e x : E), (d y : F)) ∈ frontier (C ×ˢ D)
  rw [frontier_prod_eq, hC.isClosed.closure_eq, hD.isClosed.closure_eq]
  change (((x : X) ∈ b ∧ (y : Y) ∈ t) ∨ ((x : X) ∈ s ∧ (y : Y) ∈ c)) ↔
    (((e x : E) ∈ C ∧ (d y : F) ∈ frontier D) ∨
      ((e x : E) ∈ frontier C ∧ (d y : F) ∈ D))
  simp only [x.property, y.property, (e x).property, (d y).property,
    true_and, and_true, ← heb x, ← hdc y]
  exact or_comm

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalBall
section
/-!
# Finite PL balls in a horizontal spherical face

The injective affine top-face inclusion transports the whole
ball and its exact boundary, with no change of model dimension.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Embedding a finite PL ball in a horizontal face retains
its model dimension and its whole explicit boundary.
See Alexander p. 7 and M76 derivation 247. -/
theorem IsFinitePLBallPair.prod_singleton {s b : Set E}
    (hs : IsFinitePLBallPair V s b) (z : F) :
    IsFinitePLBallPair V (s ×ˢ {z}) (b ×ˢ {z}) := by
  let a : E →ᴬ[ℝ] E × F :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E z)
  have ha : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have hball := hs.affine_image a ha.injOn
  change IsFinitePLBallPair V ((fun x : E => (x, z)) '' s)
    ((fun x : E => (x, z)) '' b) at hball
  simpa only [← Set.prod_singleton] using hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CoordinateHalfBoxes
section
/-!
# The exact two-ball partition of a coordinate box

Positive-radius interval products give a box, its two
half-box balls, and their complete common planar disk.
All outer and central boundaries are literal product sets.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19
and M76 derivation 248c.
-/

set_option autoImplicit false

open Set Geometry

namespace CoordinateHalfBoxes

/-- The square base of the coordinate box.
See M76 derivation 248c. -/
def base (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

/-- The complete four-edge boundary of the base square.
See M76 derivation 248c. -/
def baseBoundary (r : ℝ) : Set (ℝ × ℝ) :=
  ({-r, r} ×ˢ Icc (-r) r) ∪ (Icc (-r) r ×ˢ {-r, r})

/-- The whole centered coordinate box.
See M76 derivation 248c. -/
def box (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ Icc (-r) r

/-- The complete outer boundary of the coordinate box.
See M76 derivation 248c. -/
def boxBoundary (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (baseBoundary r ×ˢ Icc (-r) r) ∪ (base r ×ˢ {-r, r})

/-- The upper half of the actual box.
See M76 derivation 248c. -/
def upper (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ Icc 0 r

/-- The lower half of the actual box.
See M76 derivation 248c. -/
def lower (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ Icc (-r) 0

/-- The whole central planar disk, including its rim.
See M76 derivation 248c. -/
def disk (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := base r ×ˢ {0}

/-- The full boundary of the central planar disk.
See M76 derivation 248c. -/
def rim (r : ℝ) : Set ((ℝ × ℝ) × ℝ) := baseBoundary r ×ˢ {0}

/-- The upper lateral faces and upper endpoint face.
See M76 derivation 248c. -/
def upperOuter (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (baseBoundary r ×ˢ Icc 0 r) ∪ (base r ×ˢ {r})

/-- The lower lateral faces and lower endpoint face.
See M76 derivation 248c. -/
def lowerOuter (r : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (baseBoundary r ×ˢ Icc (-r) 0) ∪ (base r ×ˢ {-r})

/-- The base is a finite PL disk with the stated whole rim.
See Hudson pp. 15--19 and M76 derivation 248c. -/
theorem base_ballPair {r : ℝ} (hr : 0 < r) :
    IsFinitePLBallPair (ℝ × ℝ) (base r) (baseBoundary r) :=
  (isFinitePLBallPair_Icc (show -r < r by linarith)).prod
    (isFinitePLBallPair_Icc (show -r < r by linarith))

/-- The complete box is a finite PL three-ball.
See Hudson pp. 15--19 and M76 derivation 248c. -/
theorem box_ballPair {r : ℝ} (hr : 0 < r) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (box r) (boxBoundary r) :=
  (base_ballPair hr).prod (isFinitePLBallPair_Icc (show -r < r by linarith))

/-- The upper half-box has precisely its central disk and
its outer faces as complete boundary. See derivation 248c. -/
theorem upper_ballPair {r : ℝ} (hr : 0 < r) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (upper r) (disk r ∪ upperOuter r) := by
  have h := (base_ballPair hr).prod (isFinitePLBallPair_Icc hr)
  have hb : (baseBoundary r ×ˢ Icc 0 r) ∪ (base r ×ˢ {0, r}) =
      disk r ∪ upperOuter r := by
    ext p
    simp only [disk, upperOuter, mem_prod, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [hb] at h

/-- The lower half-box has precisely its central disk and
its outer faces as complete boundary. See derivation 248c. -/
theorem lower_ballPair {r : ℝ} (hr : 0 < r) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (lower r) (disk r ∪ lowerOuter r) := by
  have h := (base_ballPair hr).prod
    (isFinitePLBallPair_Icc (show -r < 0 by linarith))
  have hb : (baseBoundary r ×ˢ Icc (-r) 0) ∪ (base r ×ˢ {-r, 0}) =
      disk r ∪ lowerOuter r := by
    ext p
    simp only [disk, lowerOuter, mem_prod, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [hb] at h

/-- The complete central disk is a finite PL two-ball in
the three-dimensional ambient space. See derivation 248c. -/
theorem disk_ballPair {r : ℝ} (hr : 0 < r) :
    IsFinitePLBallPair (ℝ × ℝ) (disk r) (rim r) :=
  (base_ballPair hr).prod_singleton 0

/-- The two half-boxes cover the whole box.
See M76 derivation 248c. -/
theorem upper_union_lower {r : ℝ} (hr : 0 ≤ r) : upper r ∪ lower r = box r := by
  ext p
  change ((p.1 ∈ base r ∧ p.2 ∈ Icc 0 r) ∨
    (p.1 ∈ base r ∧ p.2 ∈ Icc (-r) 0)) ↔
      p.1 ∈ base r ∧ p.2 ∈ Icc (-r) r
  constructor
  · rintro (⟨hp, ht⟩ | ⟨hp, ht⟩)
    · exact ⟨hp, by linarith [ht.1], ht.2⟩
    · exact ⟨hp, ht.1, by linarith [ht.2]⟩
  · rintro ⟨hp, ht⟩
    rcases le_total 0 p.2 with h | h
    · exact Or.inl ⟨hp, h, ht.2⟩
    · exact Or.inr ⟨hp, ht.1, h⟩

/-- The complete half-box intersection is the central disk.
See M76 derivation 248c. -/
theorem upper_inter_lower {r : ℝ} (hr : 0 ≤ r) : upper r ∩ lower r = disk r := by
  ext p
  change ((p.1 ∈ base r ∧ p.2 ∈ Icc 0 r) ∧
    (p.1 ∈ base r ∧ p.2 ∈ Icc (-r) 0)) ↔ p.1 ∈ base r ∧ p.2 = 0
  constructor
  · rintro ⟨⟨hp, ht⟩, ⟨_, hu⟩⟩
    exact ⟨hp, le_antisymm hu.2 ht.1⟩
  · rintro ⟨hp, ht⟩
    rw [ht]
    exact ⟨⟨hp, le_rfl, hr⟩, hp, neg_nonpos.mpr hr, le_rfl⟩

/-- The literal last-coordinate plane cuts out exactly
the central disk from the whole box. See derivation 248c. -/
theorem box_inter_plane {r : ℝ} (hr : 0 ≤ r) :
    box r ∩ {p | p.2 = 0} = disk r := by
  ext p
  change ((p.1 ∈ base r ∧ p.2 ∈ Icc (-r) r) ∧ p.2 = 0) ↔
    p.1 ∈ base r ∧ p.2 = 0
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hp, ht⟩
    rw [ht]
    exact ⟨⟨hp, neg_nonpos.mpr hr, hr⟩, rfl⟩

/-- In the max product norm the whole coordinate box is
the complete closed metric ball. See derivation 248c. -/
theorem box_eq_closedBall (r : ℝ) : box r = Metric.closedBall 0 r := by
  ext p
  simp only [box, base, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]

/-- A positive box contains an ambient neighborhood of zero.
See M76 derivation 248c. -/
theorem zero_mem_interior_box {r : ℝ} (hr : 0 < r) :
    (0 : (ℝ × ℝ) × ℝ) ∈ interior (box r) := by
  rw [box_eq_closedBall]
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hr)

/-- Every actual open neighborhood of zero contains a
positive-radius complete box. See M76 derivation 248c. -/
theorem exists_box_subset {U : Set ((ℝ × ℝ) × ℝ)} (hU : IsOpen U)
    (hzero : (0 : (ℝ × ℝ) × ℝ) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ box r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rw [box_eq_closedBall]
  exact (Metric.closedBall_subset_ball (by linarith)).trans hεU

end CoordinateHalfBoxes
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexTwoStandardPrism
section
/-!
# The literal square prisms in the index-two placement

Interval products and the checked complementary-boundary-disk theorem
give the whole standard middle ball and both complete outer cap disks.
See Hamilton 1976, pp.67--68 and M76 derivation338.
-/

set_option autoImplicit false

open Set Geometry CoordinateHalfBoxes

namespace PoincareMT.M76.HamiltonIndexTwoStandard

local notation "P" => ((ℝ × ℝ) × ℝ)

/-- The actual square prism. See Hamilton pp.67--68 and derivation338. -/
def prism (a b : ℝ) : Set P := base 1 ×ˢ Icc a b

/-- The full lateral patch of the prism. See derivation338. -/
def band (a b : ℝ) : Set P := baseBoundary 1 ×ˢ Icc a b

/-- A complete marked end disk. See derivation338. -/
def endDisk (a : ℝ) : Set P := base 1 ×ˢ {a}

/-- The complete square rim of an end disk. See derivation338. -/
def endRim (a : ℝ) : Set P := baseBoundary 1 ×ˢ {a}

/-- The lower outer disk, including all lateral faces. See derivation338. -/
def lowerOuter (a b : ℝ) : Set P := band a b ∪ endDisk a

/-- The upper outer disk, including all lateral faces. See derivation338. -/
def upperOuter (a b : ℝ) : Set P := band a b ∪ endDisk b

private theorem base_boundary_subset : baseBoundary 1 ⊆ base 1 :=
  (base_ballPair (by norm_num : (0 : ℝ) < 1)).1

/-- The whole prism has its full side and both marked end disks as
boundary. See Hudson pp.15--19 and derivation338. -/
theorem prism_ballPair {a b : ℝ} (hab : a < b) :
    IsFinitePLBallPair P (prism a b) ((band a b ∪ endDisk a) ∪ endDisk b) := by
  have h := (base_ballPair (by norm_num : (0 : ℝ) < 1)).prod
    (isFinitePLBallPair_Icc hab)
  have heq : (baseBoundary 1 ×ˢ Icc a b) ∪ (base 1 ×ˢ {a, b}) =
      (band a b ∪ endDisk a) ∪ endDisk b := by
    ext x
    simp only [band, endDisk, mem_prod, mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  rwa [heq] at h

/-- The complete planar end disk is a finite PL disk with its exact
square rim. See Hudson pp.15--19 and derivation338. -/
theorem endDisk_ballPair (a : ℝ) :
    IsFinitePLBallPair (ℝ × ℝ) (endDisk a) (endRim a) :=
  (base_ballPair (by norm_num : (0 : ℝ) < 1)).prod_singleton a

/-- Removing the upper end's relative interior leaves precisely the
whole lower outer disk. See Alexander pp.6--8 and derivation338. -/
theorem lowerOuter_ballPair {a b : ℝ} (hab : a < b) :
    IsFinitePLBallPair (ℝ × ℝ) (lowerOuter a b) (endRim b) := by
  have hdS : endDisk b ⊆ (band a b ∪ endDisk a) ∪ endDisk b :=
    subset_union_right
  have hout : (((band a b ∪ endDisk a) ∪ endDisk b) \ endDisk b).Nonempty := by
    refine ⟨((0, 0), a), Or.inl (Or.inr ?_), ?_⟩
    · norm_num [endDisk, base]
    · intro hx
      have hx' : a = b := hx.2
      exact hab.ne hx'
  have h := (prism_ballPair hab).boundary_disk_complement
    (by simp [Module.finrank_prod]) (endDisk_ballPair b) hdS hout
  have heq : ((band a b ∪ endDisk a) ∪ endDisk b) \ (endDisk b \ endRim b) =
      lowerOuter a b := by
    ext x
    change ((((x.1 ∈ baseBoundary 1 ∧ x.2 ∈ Icc a b) ∨
      (x.1 ∈ base 1 ∧ x.2 = a)) ∨ (x.1 ∈ base 1 ∧ x.2 = b)) ∧
      ¬ ((x.1 ∈ base 1 ∧ x.2 = b) ∧ ¬ (x.1 ∈ baseBoundary 1 ∧ x.2 = b))) ↔
      (x.1 ∈ baseBoundary 1 ∧ x.2 ∈ Icc a b) ∨ (x.1 ∈ base 1 ∧ x.2 = a)
    constructor
    · rintro ⟨(hx | hx) | hx, hnot⟩
      · exact Or.inl hx
      · exact Or.inr hx
      · have hq : x.1 ∈ baseBoundary 1 := by
          by_contra hn
          exact hnot ⟨hx, fun h => hn h.1⟩
        refine Or.inl ⟨hq, ?_⟩
        rw [hx.2]
        exact ⟨hab.le, le_rfl⟩
    · rintro (hx | hx)
      · exact ⟨Or.inl (Or.inl hx), fun h => h.2 ⟨hx.1, h.1.2⟩⟩
      · refine ⟨Or.inl (Or.inr hx), ?_⟩
        intro h
        exact hab.ne (hx.2.symm.trans h.1.2)
  rwa [heq] at h

/-- Removing the lower end's relative interior leaves precisely the
whole upper outer disk. See Alexander pp.6--8 and derivation338. -/
theorem upperOuter_ballPair {a b : ℝ} (hab : a < b) :
    IsFinitePLBallPair (ℝ × ℝ) (upperOuter a b) (endRim a) := by
  have hdS : endDisk a ⊆ (band a b ∪ endDisk a) ∪ endDisk b :=
    (subset_union_right : endDisk a ⊆ band a b ∪ endDisk a).trans subset_union_left
  have hout : (((band a b ∪ endDisk a) ∪ endDisk b) \ endDisk a).Nonempty := by
    refine ⟨((0, 0), b), Or.inr ?_, ?_⟩
    · norm_num [endDisk, base]
    · intro hx
      have hx' : b = a := hx.2
      exact hab.ne hx'.symm
  have h := (prism_ballPair hab).boundary_disk_complement
    (by simp [Module.finrank_prod]) (endDisk_ballPair a) hdS hout
  have heq : ((band a b ∪ endDisk a) ∪ endDisk b) \ (endDisk a \ endRim a) =
      upperOuter a b := by
    ext x
    change ((((x.1 ∈ baseBoundary 1 ∧ x.2 ∈ Icc a b) ∨
      (x.1 ∈ base 1 ∧ x.2 = a)) ∨ (x.1 ∈ base 1 ∧ x.2 = b)) ∧
      ¬ ((x.1 ∈ base 1 ∧ x.2 = a) ∧ ¬ (x.1 ∈ baseBoundary 1 ∧ x.2 = a))) ↔
      (x.1 ∈ baseBoundary 1 ∧ x.2 ∈ Icc a b) ∨ (x.1 ∈ base 1 ∧ x.2 = b)
    constructor
    · rintro ⟨(hx | hx) | hx, hnot⟩
      · exact Or.inl hx
      · have hq : x.1 ∈ baseBoundary 1 := by
          by_contra hn
          exact hnot ⟨hx, fun h => hn h.1⟩
        refine Or.inl ⟨hq, ?_⟩
        rw [hx.2]
        exact ⟨le_rfl, hab.le⟩
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨Or.inl (Or.inl hx), fun h => h.2 ⟨hx.1, h.1.2⟩⟩
      · refine ⟨Or.inr hx, ?_⟩
        intro h
        exact hab.ne (h.1.2.symm.trans hx.2)
  rwa [heq] at h

private theorem finitePL_identity_of_ball {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s b : Set E} (h : IsFinitePLBallPair V s b) :
    FinitePiecewiseAffineOn (id : E → E) s := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := h
  exact ⟨K, hK, hKs, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)⟩

/-- The whole side annulus has a finite triangulation obtained from
the exact square frontier and the interval. See derivation338. -/
theorem band_identity_finitePL {a b : ℝ} (hab : a < b) :
    FinitePiecewiseAffineOn (id : P → P) (band a b) := by
  have hbase := base_ballPair (by norm_num : (0 : ℝ) < 1)
  obtain ⟨K, hK, hspace, _⟩ := finitePL_identity_of_ball hbase
  let J := K.frontierSubcomplex (base 1)
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite (base 1) hK
  have hJspace : J.space = baseBoundary 1 :=
    (K.frontierSubcomplex_space hbase.isCompact.isClosed
      ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
      (hbase.isConnected_interior_of_finrank_eq rfl).nonempty hspace).trans
      (hbase.frontier_eq_of_finrank_eq rfl)
  have hq : FinitePiecewiseAffineOn (id : (ℝ × ℝ) → (ℝ × ℝ)) (baseBoundary 1) :=
    ⟨J, hJ, hJspace, J.affineOnFaces_affine (ContinuousAffineMap.id ℝ (ℝ × ℝ))⟩
  exact (hq.prodMap (finitePL_identity_of_ball (isFinitePLBallPair_Icc hab))).congr
    (fun _ _ => rfl)

end PoincareMT.M76.HamiltonIndexTwoStandard
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexConeIncidence
section
/-!
# Exact incidence of cones from a convex interior point

Positive normalized rays meet a convex frontier only once.
This identifies every cone's contact with that frontier and
the intersection of two cones, including their shared apex.
Compactness gives the cone over the complete body frontier.
See Cairns 1940, pp. 801--802 and M76 derivation 248f.
-/

set_option autoImplicit false

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A cone from an interior origin meets the convex frontier
exactly in its prescribed base. Empty bases are allowed.
See M76 derivation 248f. -/
theorem Convex.convexJoin_zero_inter_frontier {Q d : Set E} (hQ : Convex ℝ Q)
    (hzero : (0 : E) ∈ interior Q) (hd : d ⊆ frontier Q) :
    convexJoin ℝ {0} d ∩ frontier Q = d := by
  apply Subset.antisymm
  · rintro x ⟨hxd, hxf⟩
    obtain ⟨y, hy, r, hr, hxy⟩ := (mem_convexJoin_zero_iff d x).mp hxd
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by
      intro he
      have hx0 : x = 0 := by simpa only [← he, zero_smul] using hxy
      exact hxf.2 (hx0 ▸ hzero))
    have hnorm : NormedSpace.normalize x = NormedSpace.normalize y := by
      rw [hxy, NormedSpace.normalize_smul_of_pos hrpos]
    have hxeq : x = y := hQ.injOn_normalize_frontier hzero hxf (hd hy) hnorm
    exact hxeq.symm ▸ hy
  · intro x hx
    exact ⟨subset_convexJoin_right (singleton_nonempty (0 : E)) hx, hd hx⟩

/-- Two frontier cones meet precisely along the cone over
their common base when that common base is nonempty. This
condition retains the shared apex. See M76 derivation 248f. -/
theorem Convex.convexJoin_zero_inter_of_nonempty {Q d e : Set E}
    (hQ : Convex ℝ Q) (hzero : (0 : E) ∈ interior Q)
    (hd : d ⊆ frontier Q) (he : e ⊆ frontier Q) (hne : (d ∩ e).Nonempty) :
    convexJoin ℝ {0} d ∩ convexJoin ℝ {0} e = convexJoin ℝ {0} (d ∩ e) := by
  apply Subset.antisymm
  · rintro x ⟨hxd, hxe⟩
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (mem_convexJoin_zero_iff _ _).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    obtain ⟨y, hy, r, hr, hxy⟩ := (mem_convexJoin_zero_iff d x).mp hxd
    obtain ⟨z, hz, t, ht, hxz⟩ := (mem_convexJoin_zero_iff e x).mp hxe
    have hrpos : 0 < r := lt_of_le_of_ne hr.1 (by
      intro heq
      exact hx0 (by simpa only [← heq, zero_smul] using hxy))
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
      intro heq
      exact hx0 (by simpa only [← heq, zero_smul] using hxz))
    have hyz : y = z := hQ.injOn_normalize_frontier hzero (hd hy) (he hz) (by
      have hh := congrArg (NormedSpace.normalize : E → E) (hxy.symm.trans hxz)
      rwa [NormedSpace.normalize_smul_of_pos hrpos,
        NormedSpace.normalize_smul_of_pos htpos] at hh)
    exact (mem_convexJoin_zero_iff _ _).mpr ⟨y, ⟨hy, hyz.symm ▸ hz⟩, r, hr, hxy⟩
  · exact fun _ hx => ⟨convexJoin_mono_right inter_subset_left hx,
      convexJoin_mono_right inter_subset_right hx⟩

/-- A compact convex body with interior origin and nonempty
frontier is the whole cone over that frontier. Nonemptiness
excludes the zero-dimensional empty-frontier case.
See Hudson 1969, p. 5 and M76 derivation 248f. -/
theorem IsCompact.convexJoin_zero_frontier_eq {Q : Set E} (hQ : IsCompact Q)
    (hcv : Convex ℝ Q) (hzero : (0 : E) ∈ interior Q)
    (hne : (frontier Q).Nonempty) : convexJoin ℝ {0} (frontier Q) = Q := by
  apply Subset.antisymm
  · exact convexJoin_subset (singleton_subset_iff.mpr (interior_subset hzero))
      hQ.isClosed.frontier_subset hcv
  · intro x hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact (mem_convexJoin_zero_iff _ _).mpr
        ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨y, hy, r, hr, hxy⟩ := hQ.exists_frontier_pos_smul hcv hzero hx hx0
      exact (mem_convexJoin_zero_iff _ _).mpr ⟨y, hy, r, ⟨hr.1.le, hr.2⟩, hxy⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneConeFlattening
section
/-!
# Straightening the whole cone on a marked surface link

Map the two actual convex-frontier disks to the two complete cube
hemispheres, using the same map on their shared polygon. The radial
extension then carries the entire conical surface section to the central
plane. See Hamilton 1976, pp.67--68, Alexander 1924, pp.6--8, and M76
derivation338, the complementary PL domain section.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V" => ((ℝ × ℝ) × ℝ)

private theorem upper_lower_outer_union :
    HamiltonIndexTwoStandard.upperOuter 0 1 ∪
      HamiltonIndexTwoStandard.lowerOuter (-1) 0 =
        frontier (CoordinateHalfBoxes.box 1) := by
  have hb := CoordinateHalfBoxes.box_ballPair (by norm_num : (0 : ℝ) < 1)
  have hfr := hb.frontier_eq_of_finrank_eq rfl
  rw [hfr]
  ext x
  change (((x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 ∈ Icc 0 1) ∨
      (x.1 ∈ CoordinateHalfBoxes.base 1 ∧ x.2 = 1)) ∨
    ((x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 ∈ Icc (-1) 0) ∨
      (x.1 ∈ CoordinateHalfBoxes.base 1 ∧ x.2 = -1))) ↔
    (x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 ∈ Icc (-1) 1) ∨
      (x.1 ∈ CoordinateHalfBoxes.base 1 ∧ x.2 ∈ ({-1, 1} : Set ℝ))
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl ⟨h.1, by linarith [h.2.1], h.2.2⟩
    · exact Or.inr ⟨h.1, Or.inr h.2⟩
    · exact Or.inl ⟨h.1, h.2.1, by linarith [h.2.2]⟩
    · exact Or.inr ⟨h.1, Or.inl h.2⟩
  · rintro (h | h)
    · rcases le_total 0 x.2 with hx | hx
      · exact Or.inl (Or.inl ⟨h.1, hx, h.2.2⟩)
      · exact Or.inr (Or.inl ⟨h.1, h.2.1, hx⟩)
    · rcases h.2 with hx | hx
      · exact Or.inr (Or.inr ⟨h.1, hx⟩)
      · exact Or.inl (Or.inr ⟨h.1, hx⟩)

private theorem upper_lower_outer_inter :
    HamiltonIndexTwoStandard.upperOuter 0 1 ∩
      HamiltonIndexTwoStandard.lowerOuter (-1) 0 =
        HamiltonIndexTwoStandard.endRim 0 := by
  ext x
  change (((x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 ∈ Icc 0 1) ∨
      (x.1 ∈ CoordinateHalfBoxes.base 1 ∧ x.2 = 1)) ∧
    ((x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 ∈ Icc (-1) 0) ∨
      (x.1 ∈ CoordinateHalfBoxes.base 1 ∧ x.2 = -1))) ↔
    x.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ x.2 = 0
  constructor
  · rintro ⟨h | h, k | k⟩
    · exact ⟨h.1, le_antisymm k.2.2 h.2.1⟩
    · linarith [h.2.1, k.2]
    · linarith [h.2, k.2.2]
    · linarith [h.2, k.2]
  · rintro ⟨hx, ht⟩
    rw [ht]
    exact ⟨Or.inl ⟨hx, le_rfl, zero_le_one⟩,
      Or.inl ⟨hx, by norm_num, le_rfl⟩⟩

/-- The complete disk partition of a convex frontier maps to the cube
frontier, with the actual common rim mapped exactly to the equator.
The second disk extension uses the first disk's entire boundary map.
See Alexander pp.6--8 and derivation338. -/
theorem exists_equator_frontier_map {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C d₀ d₁ q : Set E}
    (h₀ : IsFinitePLBallPair (ℝ × ℝ) d₀ q)
    (h₁ : IsFinitePLBallPair (ℝ × ℝ) d₁ q)
    (hcover : d₀ ∪ d₁ = frontier C) (hinter : d₀ ∩ d₁ = q) :
    ∃ e : frontier C ≃ₜ frontier (CoordinateHalfBoxes.box 1),
      e.IsFinitePL ∧ ∀ x : frontier C,
        (x : E) ∈ q ↔ (e x : V) ∈ CoordinateHalfBoxes.rim 1 := by
  obtain ⟨e₁, he₁, he₁q⟩ := h₁.exists_homeomorph
    (HamiltonIndexTwoStandard.lowerOuter_ballPair (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨H, hH, _, hH₀, hH₁⟩ := h₀.exists_union_homeomorph_of_boundary_piece
    (HamiltonIndexTwoStandard.upperOuter_ballPair (by norm_num : (0 : ℝ) < 1))
    hinter upper_lower_outer_inter e₁ he₁ he₁q
  let e := (Homeomorph.setCongr hcover.symm).trans
    (H.trans (Homeomorph.setCongr upper_lower_outer_union))
  refine ⟨e, hH.setCongr hcover upper_lower_outer_union, ?_⟩
  intro x
  change (x : E) ∈ q ↔
    (H ⟨x, hcover.symm ▸ x.property⟩ : V) ∈ HamiltonIndexTwoStandard.endRim 0
  rw [← hinter, ← upper_lower_outer_inter, mem_inter_iff, mem_inter_iff,
    hH₀ ⟨x, hcover.symm ▸ x.property⟩, hH₁ ⟨x, hcover.symm ▸ x.property⟩]

private theorem convexJoin_equator :
    convexJoin ℝ {(0 : V)} (CoordinateHalfBoxes.rim 1) =
      CoordinateHalfBoxes.disk 1 := by
  have hb := CoordinateHalfBoxes.base_ballPair (by norm_num : (0 : ℝ) < 1)
  have hfr := hb.frontier_eq_of_finrank_eq rfl
  have hcv : Convex ℝ (CoordinateHalfBoxes.base 1) :=
    (convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)
  have hzero : (0 : ℝ × ℝ) ∈ interior (CoordinateHalfBoxes.base 1) := by
    have hbball : CoordinateHalfBoxes.base 1 = Metric.closedBall (0 : ℝ × ℝ) 1 := by
      ext x
      simp only [CoordinateHalfBoxes.base, mem_prod, mem_Icc, Metric.mem_closedBall,
        dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]
    rw [hbball]
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))
  have hne : (frontier (CoordinateHalfBoxes.base 1)).Nonempty := by
    rw [hfr]
    exact ⟨(1, 0), by norm_num [CoordinateHalfBoxes.baseBoundary]⟩
  have hcone := hb.isCompact.convexJoin_zero_frontier_eq hcv hzero hne
  rw [hfr] at hcone
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, t, ht, rfl⟩ := (mem_convexJoin_zero_iff _ x).mp hx
    have hy' : y.1 ∈ CoordinateHalfBoxes.baseBoundary 1 ∧ y.2 = 0 := hy
    refine ⟨?_, ?_⟩
    · rw [← hcone]
      exact (mem_convexJoin_zero_iff _ _).mpr ⟨y.1, hy'.1, t, ht, rfl⟩
    · change t • y.2 = 0
      rw [hy'.2, smul_zero]
  · rintro ⟨hx, ht⟩
    change x.2 = 0 at ht
    have hx' : x.1 ∈ convexJoin ℝ {(0 : ℝ × ℝ)}
        (CoordinateHalfBoxes.baseBoundary 1) := hcone.symm ▸ hx
    obtain ⟨y, hy, t, ht', hxy⟩ := (mem_convexJoin_zero_iff _ _).mp hx'
    refine (mem_convexJoin_zero_iff _ _).mpr ⟨(y, 0), ⟨hy, rfl⟩, t, ht', ?_⟩
    apply Prod.ext
    · exact hxy
    · simpa only [Prod.smul_snd, smul_zero] using ht

/-- Cone the marked frontier map to an actual ambient finite PL chart.
The entire prescribed conical surface becomes the central coordinate
plane, including its center. See derivation338. -/
theorem exists_conical_surface_chart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {C S d₀ d₁ q : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    (h₀ : IsFinitePLBallPair (ℝ × ℝ) d₀ q)
    (h₁ : IsFinitePLBallPair (ℝ × ℝ) d₁ q)
    (hcover : d₀ ∪ d₁ = frontier C) (hinter : d₀ ∩ d₁ = q)
    (hsection : S ∩ C = convexJoin ℝ {0} q) :
    ∃ H : OpenPartialHomeomorph E V,
      H.source = interior C ∧ H.target = interior (CoordinateHalfBoxes.box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H 0 = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  obtain ⟨e, he, heq⟩ := exists_equator_frontier_map h₀ h₁ hcover hinter
  have hbox := CoordinateHalfBoxes.box_ballPair (by norm_num : (0 : ℝ) < 1)
  have hboxcv : Convex ℝ (CoordinateHalfBoxes.box 1) := by
    rw [CoordinateHalfBoxes.box_eq_closedBall]
    exact convex_closedBall (0 : V) 1
  obtain ⟨g, G, hG, hGg, hg0, hrad⟩ := exists_radial_convex_extension
    he hC hbox.isCompact hcv hboxcv hzero
    (CoordinateHalfBoxes.zero_mem_interior_box (by norm_num : (0 : ℝ) < 1))
  have hq : q ⊆ frontier C := fun x hx => hcover ▸ Or.inl (h₀.1 hx)
  have heimage : (fun x : frontier C => (e x : V)) ''
      ((Subtype.val : frontier C → E) ⁻¹' q) = CoordinateHalfBoxes.rim 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (heq x).mp hx
    · intro hy
      have hyfr : y ∈ frontier (CoordinateHalfBoxes.box 1) := by
        rw [← upper_lower_outer_union]
        exact Or.inl ((HamiltonIndexTwoStandard.upperOuter_ballPair
          (by norm_num : (0 : ℝ) < 1)).1 hy)
      refine ⟨e.symm ⟨y, hyfr⟩, ?_, ?_⟩
      · exact (heq _).mpr (by simpa only [e.apply_symm_apply] using hy)
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hyfr⟩)
  have himage : g '' (S ∩ C) = CoordinateHalfBoxes.disk 1 := by
    rw [hsection, radial_extension_image_convexJoin e g hrad hq,
      heimage, convexJoin_equator]
  obtain ⟨H, hHs, hHt, hHPL, hiHPL, _, _, hHG, _⟩ :=
    hG.exists_interior_chart (by simpa [Module.finrank_prod] using hdim)
  have hHg (x : E) (hx : x ∈ C) : H x = g x :=
    (hHG ⟨x, hx⟩).trans (hGg ⟨x, hx⟩)
  refine ⟨H, hHs, hHt, hHPL, hiHPL, (hHg 0 (interior_subset hzero)).trans hg0, ?_⟩
  intro x hx
  have hxC : x ∈ C := interior_subset (hHs ▸ hx)
  have hHx : H x ∈ CoordinateHalfBoxes.box 1 :=
    interior_subset (hHt ▸ H.map_source hx)
  have hplane : H x ∈ CoordinateHalfBoxes.disk 1 ↔ (H x).2 = 0 := by
    rw [← CoordinateHalfBoxes.box_inter_plane (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨fun h => h.2, fun h => ⟨hHx, h⟩⟩
  rw [← hplane]
  constructor
  · intro hxS
    rw [← himage, hHg x hxC]
    exact mem_image_of_mem g ⟨hxS, hxC⟩
  · intro hxs
    have hxs' : g x ∈ g '' (S ∩ C) := by
      rw [himage, ← hHg x hxC]
      exact hxs
    obtain ⟨y, hy, hyx⟩ := hxs'
    have hyx' : G ⟨y, hy.2⟩ = G ⟨x, hxC⟩ := by
      apply Subtype.ext
      simpa only [hGg] using hyx
    have hyxeq : y = x := congrArg Subtype.val (G.injective hyx')
    exact hyxeq ▸ hy.1

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.MinimalFaceRadialTransport
section
/-!
# Radial transport in the same original maximal face

A finite closed-hull exclusion fixes one ambient neighborhood
in which every original face meeting it contains the center.
Radial segments there retain the intrinsic interior of their
original maximal face, even when the center is not an original
vertex. See Cairns 1940, pp. 799, 801--802, Hudson 1969,
pp. 12--19 and M76 derivation 286au.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One ambient neighborhood of an arbitrary point meets
only original face hulls containing that same point. The
point need not be an original vertex or belong to the carrier.
See Cairns pp. 799, 801--802 and M76 derivation 286au. -/
theorem exists_open_face_hulls_contain_point
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (q : E) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧
      ∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ U).Nonempty →
        q ∈ convexHull ℝ (t : Set E) := by
  let T := {t : Finset E | t ∈ K.faces ∧ q ∉ convexHull ℝ (t : Set E)}
  have hT : T.Finite := hK.subset fun _ ht => ht.1
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (hT.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hqD : q ∉ D := by
    intro hq
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hq
    exact ht.2 hqt
  refine ⟨Dᶜ, hD.isOpen_compl, hqD, ?_⟩
  intro t ht hmeet
  by_contra hqt
  obtain ⟨p, hpt, hpD⟩ := hmeet
  exact hpD (mem_iUnion₂.mpr ⟨t, ⟨ht, hqt⟩, hpt⟩)

/-- A segment through the interior of an original maximal
face has its far endpoint in that same face interior when
every original endpoint face also contains the center.
The center need not be an original vertex. See Cairns
pp. 801--802 and M76 derivation 286au. -/
theorem mem_intrinsicInterior_of_segment_face_incidence
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s)
    {q a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hp : p ∈ K.space)
    (hface : ∀ t ∈ K.faces, p ∈ convexHull ℝ (t : Set E) →
      q ∈ convexHull ℝ (t : Set E))
    (hsegment : a ∈ segment ℝ q p) :
    q ∈ convexHull ℝ (s : Set E) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  obtain ⟨t, ht, hpt⟩ := K.exists_face_intrinsicInterior_of_finite hK hp
  have hqt := hface t ht (intrinsicInterior_subset hpt)
  have hat : a ∈ convexHull ℝ (t : Set E) :=
    (convex_convexHull ℝ _).segment_subset hqt (intrinsicInterior_subset hpt) hsegment
  have hts : t = s := hmax t ht (K.subset_of_mem_intrinsicInterior_face hs ht ha hat)
  exact hts ▸ ⟨hqt, hpt⟩

/-- An actual radial endpoint in an original face-incidence
neighborhood stays in the same original triangle interior.
Auxiliary star geometry may supply the endpoint; no vertex
or link premise is imposed on the original complex here.
See Alexander 1924, pp. 6--8 and M76 derivation 286au. -/
theorem mem_triangle_interior_of_radial_face_neighborhood
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ K.faces) (hcard : s.card = 3)
    {a p : E} (ha : a ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpK : p ∈ K.space) {C : Set E} (hpC : p ∈ C)
    (hfaceC : ∀ t ∈ K.faces, (convexHull ℝ (t : Set E) ∩ C).Nonempty →
      (0 : E) ∈ convexHull ℝ (t : Set E))
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hpa : p = ρ • a) :
    (0 : E) ∈ convexHull ℝ (s : Set E) ∧
      p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have hmax : ∀ t ∈ K.faces, s ⊆ t → t = s := by
    intro t ht hst
    exact (Finset.eq_of_subset_of_card_le hst
      (by simpa only [hcard] using hbound t ht)).symm
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  have hinv : ρ⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hρpos.le, (inv_le_one₀ hρpos).mpr hρ⟩
  have haeq : a = ρ⁻¹ • p := by rw [hpa, inv_smul_smul₀ hρpos.ne']
  have hsegment : a ∈ segment ℝ (0 : E) p := by
    rw [haeq]
    exact (convex_segment (0 : E) p).smul_mem_of_zero_mem
      (left_mem_segment ℝ 0 p) (right_mem_segment ℝ 0 p) hinv
  exact K.mem_intrinsicInterior_of_segment_face_incidence hK hs hmax ha hpK
    (fun t ht hpt => hfaceC t ht ⟨p, hpt, hpC⟩) hsegment

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CenteredOriginalEventBody
section
/-!
# Original event bodies before cut selection

An arbitrary point of the original finite triangular surface
becomes a vertex of an actual auxiliary surface with the same
carrier. A compact convex body retains original face incidence,
avoids the complete auxiliary link and cuts out exactly its star.
See Cairns 1940, pp. 799, 801--802, Hudson 1969, pp. 8--9,
12--19, Alexander 1924, pp. 6--8 and M76 derivation 286bg.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- At an unchanged original surface point, a prescribed open
neighborhood contains an actual centered convex event body.
The same body retains every original face incidence, the whole
auxiliary star section and its full frontier triangulation.
All this data precedes any cut marks. See Cairns pp. 801--802,
Alexander pp. 6--8 and M76 derivation 286bg. -/
theorem exists_centered_original_event_body
    {ι : Type*} [Finite ι] [Nonempty ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (hzeroK : (0 : E) ∈ K.space) {U : Set E} (hU : IsOpen U)
    (hzeroU : (0 : E) ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (M : SimplicialComplex ℝ E) (C : Set E)
      (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ) (J : SimplicialComplex ℝ E),
      M.faces.Finite ∧ M.space = K.space ∧ (0 : E) ∈ M.vertices ∧
      (∀ s ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ s ∈ M.faces, s.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
      (M.link 0).vertexAbstractComplex.edgeGraph.Connected ∧
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ U ∧
      Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.closedStar 0).space ∩ C ∧
      (∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (s : Set E)) ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C := by
  obtain ⟨M, hM, hMK, hzeroM, hpureM, hcofacesM, hlinkM⟩ :=
    K.exists_centered_derived_surface_at_carrier_point hK hpure hcofaces hlinks hzeroK
  obtain ⟨V, hV, hzeroV, hfaceV⟩ := K.exists_open_face_hulls_contain_point hK 0
  obtain ⟨C, L, J, hC, hconv, hzeroC, hCUV, hlinkC, hstarC, hL, hrep, hJ, hJC⟩ :=
    M.exists_small_closedStar_halfspace_neighborhood hM hzeroM
      (hU.inter hV) ⟨hzeroU, hzeroV⟩ c
  refine ⟨M, C, L, J, hM, hMK, hzeroM, hpureM, hcofacesM, hlinkM,
    hC, hconv, hzeroC, fun _ hx => (hCUV hx).1, hlinkC, hstarC, ?_,
    hL, hrep, hJ, hJC⟩
  intro s hs hmeet
  obtain ⟨x, hxs, hxC⟩ := hmeet
  exact hfaceV s hs ⟨x, hxs, (hCUV hxC).2⟩

end Geometry.SimplicialComplex
end
