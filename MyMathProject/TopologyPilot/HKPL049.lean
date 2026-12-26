-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL041
import MyMathProject.TopologyPilot.HKPL043
import MyMathProject.TopologyPilot.HKPL048

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalOrdinaryDoubleArcComponents
section
set_option maxHeartbeats 1200000
/-!
# Actual components and paired arcs of the ordinary double locus

The same original disk and full D2 equations construct the finite
source graph first. Its actual components are intervals or polygons.
The actual partner permutes their whole carriers, and an interval
cannot be its own partner. Every interval supplies synchronized source
parameters and an embedded physical arc with its full source preimage.
Empty and circle-only graphs require no selected arc. See signed-tube
revision2 A.8 and the reviewed ordinary-double-components construction.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open scoped Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

open Classical in
/-- Construct the actual finite component family and, for every interval
member, its distinct partner and proper physical arc. The graph, degrees,
component models and pairing are all constructed from this same disk.
Full D2 remains the explicit upstream hypothesis; no arc is asserted to
exist in an empty or circle-only family. See signed-tube A.8. -/
theorem Step.exists_original_ordinary_double_components
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (new : StageMarkedDisk t R Fmark base Jgroup)
    (hD2 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (T : OpenPartialHomeomorph s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∃ (G : SimplicialComplex ℝ V2) (partner : G.space ≃ₜ G.space),
      G.faces.Finite ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      partner.IsFinitePL ∧ partner.symm.IsFinitePL ∧
      Function.Involutive partner ∧ (∀ x : G.space, partner x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (partner x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (partner x : V2)) ∧
      (∀ x : G.space, (partner x : V2) ∈ Rim ↔ (x : V2) ∈ Rim) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard =
        if (v : V2) ∈ Rim then 1 else 2) ∧
      G.space ∩ Rim = (Subtype.val : G.vertices → V2) ''
        {v | (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1} ∧
      ∃ (pieces : G.vertexAbstractComplex.edgeGraph.ConnectedComponent → Set V2)
        (mate : Equiv.Perm G.vertexAbstractComplex.edgeGraph.ConnectedComponent),
        Finite G.vertexAbstractComplex.edgeGraph.ConnectedComponent ∧
        (∀ A, pieces A = A.toSimpleGraph.segmentCarrier (fun v => (v.val : V2))) ∧
        G.space = ⋃ A, pieces A ∧
        Pairwise (fun A B => Disjoint (pieces A) (pieces B)) ∧
        (∀ A, IsCompact (pieces A) ∧ IsConnected (pieces A) ∧
          IsClopen ((Subtype.val : G.space → V2) ⁻¹' pieces A)) ∧
        (∀ A, IsFinitePLBallPair ℝ (pieces A) (pieces A ∩ Rim) ∨
          ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
            P.HasSimplicialEdges ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Rim) ∧
        Function.Involutive mate ∧
        (∀ A (x : G.space), (x : V2) ∈ pieces A ↔
          (partner x : V2) ∈ pieces (mate A)) ∧
        (∀ A, (step.projection ∘ step.inclusion ∘ new.map) '' pieces (mate A) =
          (step.projection ∘ step.inclusion ∘ new.map) '' pieces A) ∧
        (∀ A B, A ≠ B → mate A ≠ B → Disjoint
          ((step.projection ∘ step.inclusion ∘ new.map) '' pieces A)
          ((step.projection ∘ step.inclusion ∘ new.map) '' pieces B)) ∧
        ∀ A, IsFinitePLBallPair ℝ (pieces A) (pieces A ∩ Rim) →
          mate A ≠ A ∧
          ∃ (alpha : I ≃ₜ pieces A) (beta : I ≃ₜ pieces (mate A)) (arc : ℝ → s.Carrier),
            alpha.IsFinitePL ∧ beta.IsFinitePL ∧
            (∀ u : I, ∃ hx : (alpha u : V2) ∈ G.space,
              (beta u : V2) = (partner ⟨alpha u, hx⟩ : V2)) ∧
            pieces A ∩ Rim = {(alpha 0 : V2), (alpha 1 : V2)} ∧
            pieces (mate A) ∩ Rim = {(beta 0 : V2), (beta 1 : V2)} ∧
            IsEmbedding (fun u : I => arc u) ∧
            PolyhedralPLInCharts s.charts arc (Icc (0 : ℝ) 1) ∧
            (∀ u : I, arc u = step.projection (step.inclusion (new.map (alpha u))) ∧
              arc u = step.projection (step.inclusion (new.map (beta u)))) ∧
            (∀ x ∈ D, step.projection (step.inclusion (new.map x)) ∈
              range (fun u : I => arc u) ↔ x ∈ pieces A ∪ pieces (mate A)) ∧
            (∀ u : I, arc u ∈ frontier (s.projection ⁻¹' R) ↔ u = 0 ∨ u = 1) ∧
            ∀ u : I, u ≠ 0 → u ≠ 1 → arc u ∈ interior (s.projection ⁻¹' R) := by
  classical
  obtain ⟨G, partner, hG, hGs, hp, hpinv, hp2, hpfree, hpvalue, hpunique,
    hprim, _hgerms, hcard, hdegree, hrim⟩ :=
    step.exists_original_ordinary_double_graph new hD2
  let : Finite G.vertices := (G.finite_vertices_of_finite_faces hG).to_subtype
  let Γ := G.vertexAbstractComplex.edgeGraph
  let pieces := fun A : Γ.ConnectedComponent =>
    A.toSimpleGraph.segmentCarrier (fun v => (v.val : V2))
  have hedge {v w : G.vertices} (hvw : Γ.Adj v w) :
      ({(v : V2), (w : V2)} : Finset V2) ∈ G.faces := by
    have h := hvw.2
    change ({v, w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : G.vertices} (hvw : Γ.Adj v w) (hab : Γ.Adj a b) :
      segment ℝ (v : V2) (w : V2) ∩ segment ℝ (a : V2) (b : V2) ⊆
        convexHull ℝ (({(v : V2), (w : V2)} : Set V2) ∩ {(a : V2), (b : V2)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      G.inter_subset_convexHull (hedge hvw) (hedge hab)
  have hpositive (v : G.vertices) : 0 < (Γ.neighborSet v).ncard := by
    change 0 < (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard
    rw [hdegree]
    split_ifs <;> norm_num
  have hdegree2 (v : G.vertices) : (Γ.neighborSet v).ncard ≤ 2 := by
    change (G.vertexAbstractComplex.edgeGraph.neighborSet v).ncard ≤ 2
    rw [hdegree]
    split_ifs <;> norm_num
  have hvertex (A : Γ.ConnectedComponent) (v : A) : (v.val : V2) ∈ pieces A := by
    obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet v.val))).mp
      (hpositive v.val)
    have hw : w ∈ A.supp := A.mem_supp_of_adj_mem_supp v.property hvw
    exact ⟨v, ⟨w, hw⟩, hvw, left_mem_segment ℝ _ _⟩
  have hcarrier : Γ.segmentCarrier (Subtype.val : G.vertices → V2) = G.space := by
    apply subset_antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      exact G.convexHull_subset_space (hedge hvw)
        (by simpa only [Finset.coe_pair, convexHull_pair] using hx)
    · intro x hx
      obtain ⟨face, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hf)
      rcases (show face.card = 1 ∨ face.card = 2 by have := hcard face hf; omega) with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hxv : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxf
        subst x
        obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet ⟨v, hf⟩))).mp
          (hpositive ⟨v, hf⟩)
        exact ⟨⟨v, hf⟩, w, hvw, left_mem_segment ℝ _ _⟩
      · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp h2
        have hv := G.face_subset_vertices hf (Finset.mem_insert_self _ _)
        have hw := G.face_subset_vertices hf (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        have hadj : Γ.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
          refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
          change ({(⟨v, hv⟩ : G.vertices), ⟨w, hw⟩} : Finset G.vertices).map
            (Function.Embedding.subtype _) ∈ G.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hf
        exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj,
          by simpa only [Finset.coe_pair, convexHull_pair] using hxf⟩
  have hcover : G.space = ⋃ A, pieces A :=
    hcarrier.symm.trans (Γ.segmentCarrier_eq_iUnion_components _)
  have hsub (A : Γ.ConnectedComponent) : pieces A ⊆ G.space :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨A, hx⟩)
  have hdisj : Pairwise (fun A B => Disjoint (pieces A) (pieces B)) :=
    Γ.pairwise_disjoint_component_segmentCarrier _ Subtype.val_injective
      (fun {_ _ _ _} h h' => hinter h h')
  have hsame {A B : Γ.ConnectedComponent} {x : V2}
      (hx : x ∈ pieces A) (hy : x ∈ pieces B) : A = B := by
    by_contra h
    exact disjoint_left.mp (hdisj h) hx hy
  have hboundary (A : Γ.ConnectedComponent) : pieces A ∩ Rim =
      (fun v : A => (v.val : V2)) ''
        {v | (A.toSimpleGraph.neighborSet v).ncard = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hvx⟩ := hrim.subset ⟨hsub A hx.1, hx.2⟩
      let B := Γ.connectedComponentMk v
      have hvB : v ∈ B.supp := rfl
      have hBA : B = A := hsame (hvertex B ⟨v, hvB⟩) (hvx.symm ▸ hx.1)
      have hvA : v ∈ A.supp := hBA ▸ hvB
      exact ⟨⟨v, hvA⟩, (A.ncard_neighborSet Γ ⟨v, hvA⟩).trans hv, hvx⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hvertex A v, ?_⟩
      exact (hrim.symm.subset ⟨v.val,
        (A.ncard_neighborSet Γ v).symm.trans hv, rfl⟩).2
  have hmodels (A : Γ.ConnectedComponent) :
      IsFinitePLBallPair ℝ (pieces A) (pieces A ∩ Rim) ∨
        ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
          P.HasSimplicialEdges ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Rim := by
    by_cases hleaf : ∃ v : A, (A.toSimpleGraph.neighborSet v).ncard = 1
    · left
      rw [hboundary]
      exact A.toSimpleGraph.isFinitePLBallPair_segmentCarrier_of_leaf
        (fun v => (v.val : V2)) A.connected_toSimpleGraph
        (fun v => (A.ncard_neighborSet Γ v).le.trans (hdegree2 v.val)) hleaf
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
    · have htwo (v : A) : (A.toSimpleGraph.neighborSet v).ncard = 2 := by
        have hpv := hpositive v.val
        have hb := hdegree2 v.val
        have heq := A.ncard_neighborSet Γ v
        have hn : (A.toSimpleGraph.neighborSet v).ncard ≠ 1 :=
          fun h => hleaf ⟨v, h⟩
        omega
      obtain ⟨n, P, hPi, hP, hPs⟩ := A.toSimpleGraph.exists_polygon_of_two_neighbors
        (fun v => (v.val : V2)) A.connected_toSimpleGraph htwo
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
      refine Or.inr ⟨n, P, hPi, hP, hPs, disjoint_iff_inter_eq_empty.mpr ?_⟩
      rw [hboundary]
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨v, hv, _⟩
      exact hleaf ⟨v, hv⟩
  have htop (A : Γ.ConnectedComponent) : IsCompact (pieces A) ∧ IsConnected (pieces A) := by
    rcases hmodels A with hball | ⟨n, P, hPi, hP, hPs, _⟩
    · exact ⟨hball.isCompact, hball.isConnected⟩
    · obtain ⟨eP⟩ := P.nonempty_boundary_homeomorph_circle hP hPi
      have hc : IsConnected (P.boundary ℝ) := isConnected_iff_connectedSpace.mpr
        (eP.connectedSpace_iff.mpr inferInstance)
      exact ⟨hPs ▸ P.isCompact_boundary, hPs ▸ hc⟩
  have htri (A : Γ.ConnectedComponent) : ∃ K : SimplicialComplex ℝ V2,
      K.faces.Finite ∧ K.space = pieces A := by
    rcases hmodels A with hball | ⟨n, P, _hPi, hP, hPs, _⟩
    · obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
      exact ⟨K, hK, hKs⟩
    · exact ⟨P.simplicialComplex hP, P.finite_simplicialComplex_faces hP,
        (P.simplicialComplex_space hP).trans hPs⟩
  have hclopen (A : Γ.ConnectedComponent) :
      IsClopen ((Subtype.val : G.space → V2) ⁻¹' pieces A) := by
    have hc : IsClosed ((Subtype.val : G.space → V2) ⁻¹' pieces A) :=
      (htop A).1.isClosed.preimage continuous_subtype_val
    have hcompl : ((Subtype.val : G.space → V2) ⁻¹' pieces A)ᶜ =
        ⋃ B : {B : Γ.ConnectedComponent // B ≠ A},
          (Subtype.val : G.space → V2) ⁻¹' pieces B.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨B, hxB⟩ := mem_iUnion.mp (hcover.subset x.property)
        exact mem_iUnion.mpr ⟨⟨B, fun h => hx (h ▸ hxB)⟩, hxB⟩
      · rintro hx hxA
        obtain ⟨B, hxB⟩ := mem_iUnion.mp hx
        exact B.property (hsame hxB hxA)
    refine ⟨hc, isClosed_compl_iff.mp ?_⟩
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun B =>
      (htop B.val).1.isClosed.preimage continuous_subtype_val
  obtain ⟨sigma, hsigma, hsigmaval⟩ := hp
  have hsigmaG {x : V2} (hx : x ∈ G.space) : sigma x ∈ G.space := by
    rw [← hsigmaval ⟨x, hx⟩]
    exact (partner ⟨x, hx⟩).property
  have hsigma2 {x : V2} (hx : x ∈ G.space) : sigma (sigma x) = x := by
    rw [← hsigmaval ⟨x, hx⟩, ← hsigmaval (partner ⟨x, hx⟩)]
    exact congrArg Subtype.val (hp2 ⟨x, hx⟩)
  have hmate : ∀ A : Γ.ConnectedComponent, ∃ B, sigma '' pieces A ⊆ pieces B := by
    intro A
    have hc := (htop A).2.image sigma (hsigma.continuousOn.mono (hsub A))
    obtain ⟨B, hB⟩ := hc.exists_closure_subset_of_finite_closed_cover pieces
      (fun B => (htop B).1.isClosed)
      (by rintro _ ⟨x, hx, rfl⟩; exact hcover.subset (hsigmaG (hsub A hx)))
      (g := ∅) (fun A B hAB => (disjoint_iff_inter_eq_empty.mp (hdisj hAB)).subset)
      (disjoint_empty _)
    exact ⟨B, subset_closure.trans hB⟩
  choose mate hmate using hmate
  have hmate2 (A : Γ.ConnectedComponent) : mate (mate A) = A := by
    obtain ⟨x, hx⟩ := (htop A).2.nonempty
    have h1 := hmate A (mem_image_of_mem sigma hx)
    have h2 := hmate (mate A) (mem_image_of_mem sigma h1)
    rw [hsigma2 (hsub A hx)] at h2
    exact hsame h2 hx
  let perm : Equiv.Perm Γ.ConnectedComponent :=
    { toFun := mate, invFun := mate, left_inv := hmate2, right_inv := hmate2 }
  have hmem (A : Γ.ConnectedComponent) (x : G.space) :
      (x : V2) ∈ pieces A ↔ (partner x : V2) ∈ pieces (perm A) := by
    rw [hsigmaval]
    constructor
    · exact fun hx => hmate A (mem_image_of_mem sigma hx)
    · intro hx
      have h := hmate (mate A) (mem_image_of_mem sigma hx)
      rwa [hmate2, hsigma2 x.property] at h
  have hrestrict (A : Γ.ConnectedComponent) :
      (partner.restrictSubsets (hsub A) (hsub (perm A)) (hmem A)).IsFinitePL := by
    obtain ⟨K, hK, hKs⟩ := htri A
    exact (show partner.IsFinitePL from ⟨sigma, hsigma, hsigmaval⟩).restrictSubsets
      (hsub A) (hsub (perm A)) (hmem A) K hK hKs
  let lower := step.projection ∘ step.inclusion ∘ new.map
  have hlowerPL : PolyhedralPLInCharts s.charts lower D :=
    new.piecewiseAffine.project step.chartIndex
      (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ => congrFun (step.chart_forward k) x)
  have hlowersigma {x : V2} (hx : x ∈ G.space) : lower (sigma x) = lower x := by
    rw [← hsigmaval ⟨x, hx⟩]
    exact (hpvalue ⟨x, hx⟩).symm
  have himages (A : Γ.ConnectedComponent) : lower '' pieces (perm A) = lower '' pieces A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub (perm A) hx
      have hxA := (hmem A ⟨sigma x, hsigmaG hxG⟩).mpr (by
        rw [hsigmaval, hsigma2 hxG]
        exact hx)
      exact ⟨sigma x, hxA, hlowersigma hxG⟩
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub A hx
      refine ⟨sigma x, ?_, hlowersigma hxG⟩
      simpa only [hsigmaval] using (hmem A ⟨x, hxG⟩).mp hx
  have himageDisj (A B : Γ.ConnectedComponent) (hAB : A ≠ B) (hpAB : perm A ≠ B) :
      Disjoint (lower '' pieces A) (lower '' pieces B) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxG := hsub A hx
    have hzG := hsub B hz
    by_cases hxz : x = z
    · exact hAB (hsame hx (hxz.symm ▸ hz))
    · have heq := hpunique ⟨x, hxG⟩ z (hGs.subset hzG).1 hxz (hxy.trans hzy.symm)
      exact hpAB (hsame ((hmem A ⟨x, hxG⟩).mp hx) (heq ▸ hz))
  refine ⟨G, partner, hG, hGs, ⟨sigma, hsigma, hsigmaval⟩, hpinv, hp2, hpfree, hpvalue,
    hpunique, hprim, hcard, hdegree, hrim, pieces, perm, inferInstance,
    fun _ => rfl, hcover, hdisj, fun A => ⟨(htop A).1, (htop A).2, hclopen A⟩,
    hmodels, hmate2, hmem, himages, himageDisj, ?_⟩
  intro A hball
  obtain ⟨a, b, hab, habound⟩ := hball.exists_boundary_eq_pair
  have hball' : IsFinitePLBallPair ℝ (pieces A) {a, b} := by
    simpa only [habound] using hball
  obtain ⟨alpha, halpha, halpha0, halpha1⟩ := hball'.exists_unitInterval_chart_with_endpoints hab
  let d := partner.restrictSubsets (hsub A) (hsub (perm A)) (hmem A)
  have hd : d.IsFinitePL := hrestrict A
  have hne : perm A ≠ A := by
    intro heq
    have hm : ∀ x : G.space, (x : V2) ∈ pieces A ↔ (partner x : V2) ∈ pieces A := by
      intro x
      simpa only [heq] using hmem A x
    let d0 := partner.restrictSubsets (hsub A) (hsub A) hm
    obtain ⟨K, hK, hKs⟩ := htri A
    have hd0 : d0.IsFinitePL :=
      (show partner.IsFinitePL from ⟨sigma, hsigma, hsigmaval⟩).restrictSubsets
        (hsub A) (hsub A) hm K hK hKs
    let e0 := alpha.trans (d0.trans alpha.symm)
    obtain ⟨F, hF, hFval⟩ := halpha.trans (hd0.trans halpha.symm)
    have hFI : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro x hx
      rw [← hFval ⟨x, hx⟩]
      exact (e0 ⟨x, hx⟩).property
    obtain ⟨x, hx, hFx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      hF.continuousOn zero_le_one hFI
    have he0 : e0 ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((hFval ⟨x, hx⟩).trans hFx)
    have hd0fix : d0 (alpha ⟨x, hx⟩) = alpha ⟨x, hx⟩ := by
      have h := congrArg alpha he0
      change alpha (alpha.symm (d0 (alpha ⟨x, hx⟩))) = alpha ⟨x, hx⟩ at h
      simpa only [alpha.apply_symm_apply] using h
    exact hpfree ⟨alpha ⟨x, hx⟩, hsub A (alpha ⟨x, hx⟩).property⟩
      (Subtype.ext (congrArg (fun y : pieces A => (y : V2)) hd0fix))
  let beta := alpha.trans d
  have hbeta : beta.IsFinitePL := halpha.trans hd
  have hbetaval (u : I) : (beta u : V2) =
      (partner ⟨alpha u, hsub A (alpha u).property⟩ : V2) := rfl
  have halpharim : pieces A ∩ Rim = {(alpha 0 : V2), (alpha 1 : V2)} := by
    have h0 : (alpha (0 : I) : V2) = a := halpha0
    have h1 : (alpha (1 : I) : V2) = b := halpha1
    rw [h0, h1]
    exact habound
  have hbetarim : pieces (perm A) ∩ Rim = {(beta 0 : V2), (beta 1 : V2)} := by
    ext x
    constructor
    · intro hx
      let y : pieces A := d.symm ⟨x, hx.1⟩
      have hdx : (d y : V2) = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx.1⟩)
      have hyr : (y : V2) ∈ Rim := (hprim ⟨y, hsub A y.property⟩).mp (hdx.symm ▸ hx.2)
      rcases halpharim.subset ⟨y.property, hyr⟩ with h0 | h1
      · exact Or.inl (hdx.symm.trans (congrArg (fun z : pieces A => (d z : V2))
          (Subtype.ext h0)))
      · exact Or.inr (hdx.symm.trans (congrArg (fun z : pieces A => (d z : V2))
          (Subtype.ext h1)))
    · rintro (rfl | rfl)
      · exact ⟨(beta 0).property, (hprim ⟨alpha 0, hsub A (alpha 0).property⟩).mpr
          (halpharim.symm.subset (Or.inl rfl)).2⟩
      · exact ⟨(beta 1).property, (hprim ⟨alpha 1, hsub A (alpha 1).property⟩).mpr
          (halpharim.symm.subset (Or.inr rfl)).2⟩
  obtain ⟨l, hl, hlval⟩ := halpha
  have hlD : MapsTo l (Icc (0 : ℝ) 1) D := by
    intro u hu
    rw [← hlval ⟨u, hu⟩]
    exact (hGs.subset (hsub A (alpha ⟨u, hu⟩).property)).1
  let arc := lower ∘ l
  have harc (u : I) : arc u = lower (alpha u) := congrArg lower (hlval u).symm
  have hsync (u : I) : arc u = lower (beta u) :=
    (harc u).trans (hpvalue ⟨alpha u, hsub A (alpha u).property⟩)
  have harcPL : PolyhedralPLInCharts s.charts arc (Icc (0 : ℝ) 1) := by
    obtain ⟨K, hK, hKs, hlaff⟩ := hl
    have h := hlowerPL.comp_finitePiecewiseAffineOn K hK
      (show FinitePiecewiseAffineOn l K.space from
        ⟨K, hK, rfl, hlaff⟩) (by simpa only [hKs] using hlD)
    simpa only [hKs] using h
  have harci : Function.Injective (fun u : I => arc u) := by
    intro u v huv
    have huG := hsub A (alpha u).property
    have hvG := hsub A (alpha v).property
    by_cases heq : (alpha u : V2) = (alpha v : V2)
    · exact alpha.injective (Subtype.ext heq)
    · have hval : lower (alpha u) = lower (alpha v) := (harc u).symm.trans (huv.trans (harc v))
      have h := hpunique ⟨alpha u, huG⟩ (alpha v) (hGs.subset hvG).1 heq hval
      exact (disjoint_left.mp (hdisj hne) ((hmem A ⟨alpha u, huG⟩).mp (alpha u).property)
        (h ▸ (alpha v).property)).elim
  let : T2Space s.Carrier := s.t2
  have harcEmbedding : IsEmbedding (fun u : I => arc u) :=
    (harcPL.continuousOn.domRestrict.isClosedEmbedding harci).isEmbedding
  have hpreimage (x : V2) (hx : x ∈ D) : lower x ∈ range (fun u : I => arc u) ↔
      x ∈ pieces A ∪ pieces (perm A) := by
    constructor
    · rintro ⟨u, hu⟩
      by_cases hxu : (alpha u : V2) = x
      · exact Or.inl (hxu ▸ (alpha u).property)
      · have hval : lower (alpha u) = lower x := (harc u).symm.trans hu
        have h := hpunique ⟨alpha u, hsub A (alpha u).property⟩ x hx hxu hval
        exact Or.inr (h.symm ▸ (hmem A ⟨alpha u, hsub A (alpha u).property⟩).mp (alpha u).property)
    · rintro (hxA | hxB)
      · refine ⟨alpha.symm ⟨x, hxA⟩, ?_⟩
        change arc (alpha.symm ⟨x, hxA⟩) = lower x
        rw [harc, alpha.apply_symm_apply]
      · refine ⟨beta.symm ⟨x, hxB⟩, ?_⟩
        change arc (beta.symm ⟨x, hxB⟩) = lower x
        rw [hsync, beta.apply_symm_apply]
  have hproper (u : I) : arc u ∈ frontier (s.projection ⁻¹' R) ↔ u = 0 ∨ u = 1 := by
    have hxD := (hGs.subset (hsub A (alpha u).property)).1
    have h := new.whole_boundary_iff ⟨alpha u, hxD⟩
    rw [step.frontier_preimage R] at h
    have ht : lower (alpha u) ∈ frontier (s.projection ⁻¹' R) ↔
        (alpha u : V2) ∈ Rim := h
    rw [harc]
    change lower (alpha u) ∈ frontier (s.projection ⁻¹' R) ↔ _
    rw [ht]
    constructor
    · intro hu
      rcases halpharim.subset ⟨(alpha u).property, hu⟩ with h0 | h1
      · exact Or.inl (alpha.injective (Subtype.ext h0))
      · exact Or.inr (alpha.injective (Subtype.ext h1))
    · rintro (rfl | rfl)
      · exact (halpharim.symm.subset (Or.inl rfl)).2
      · exact (halpharim.symm.subset (Or.inr rfl)).2
  refine ⟨hne, alpha, beta, arc, ⟨l, hl, hlval⟩, hbeta,
    fun u => ⟨hsub A (alpha u).property, hbetaval u⟩, halpharim, hbetarim,
    harcEmbedding, harcPL, fun u => ⟨harc u, hsync u⟩, hpreimage, hproper, ?_⟩
  intro u hu0 hu1
  have hxD := (hGs.subset (hsub A (alpha u).property)).1
  have hin : arc u ∈ s.projection ⁻¹' R := by
    rw [harc]
    exact (step.region_preimage R).subset (new.inside hxD)
  have hn : arc u ∉ frontier (s.projection ⁻¹' R) := by
    rw [hproper]
    exact not_or.mpr ⟨hu0, hu1⟩
  exact (closure_sdiff_frontier (s.projection ⁻¹' R)).subset ⟨subset_closure hin, hn⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OriginalStageModel
section
set_option maxHeartbeats 1200000
/-!
# The initial ordinary model from an actual tower-stage disk

The original two-branch crossing equations construct the finite component
family and raw charts of the projected disk. The graph partner is moved
to the literal distinct-point double locus by the proved carrier equality.
-/

set_option autoImplicit false

open Set Metric Geometry Topology PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Construct the raw ordinary model from the unchanged original stage
crossing premise; no component, pairing, or chart family is supplied. -/
theorem Step.nonempty_ordinary_double_curve_model
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)}
    (new : StageMarkedDisk t R Fmark base J)
    (hD2 : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (T : OpenPartialHomeomorph s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    Nonempty (OrdinaryDoubleCurveModel s.charts
      (step.projection ∘ step.inclusion ∘ new.map) (s.projection ⁻¹' R)) := by
  classical
  obtain ⟨G, p, hG, hGs, hp, _, hp2, hpfree, hpvalue, hpunique, hprim,
    _, _, _, pieces, mate, hFinite, _, hcover, hdisj, htop, hmodels, hmate, hmem, _, _, _⟩ :=
    step.exists_original_ordinary_double_components new hD2
  let lower := step.projection ∘ step.inclusion ∘ new.map
  have hGs' : G.space = doubleLocusOn lower D2 := by
    rw [hGs]
    ext x
    simp only [doubleLocusOn, mem_ofPred_eq, lower, Function.comp_apply]
    exact and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_comm
  let E := Homeomorph.setCongr hGs'
  have hE : E.IsFinitePL := Homeomorph.isFinitePL_setCongr hGs' G hG rfl
  let q := E.symm.trans (p.trans E)
  have hq2 : Function.Involutive q := by
    intro x
    change E (p (E.symm (E (p (E.symm x))))) = x
    rw [E.symm_apply_apply, hp2, E.apply_symm_apply]
  refine ⟨{
    Index := G.vertexAbstractComplex.edgeGraph.ConnectedComponent
    finiteIndex := hFinite
    pieces := pieces
    mate := mate
    mate_involutive := hmate
    cover := hcover.symm.trans hGs'
    compact := fun i ↦ (htop i).1
    connected := fun i ↦ (htop i).2.1
    disjoint := hdisj
    models := hmodels
    partner := q
    partnerPL := hE.symm.trans (hp.trans hE)
    partner_involutive := hq2
    partner_value := ?_
    partner_free := ?_
    partner_rim := ?_
    unique_partner := ?_
    partner_component := ?_
    crossings := step.nonempty_raw_crossing_charts new hD2 }⟩
  · intro x
    exact (hpvalue (E.symm x)).symm
  · intro x h
    exact hpfree (E.symm x) (Subtype.ext h)
  · intro x
    exact hprim (E.symm x)
  · intro x y hy hxy hne
    exact hpunique (E.symm x) y hy hne hxy
  · intro i x hx
    exact (hmem i (E.symm x)).mp hx

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OrdinaryMarkedProjection
section
set_option maxHeartbeats 1200000
/-!
# Ordinary projected marked disks from the original premises

The original face history constructs one initial marked disk and finitely
many exceptional values. Repair each value inside its disjoint scheduling
window, compose the actual motions, and use the resulting whole crossings
to construct the finite ordinary double-curve model. No local repair,
schedule, or ordinary model is an input.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem Step.exists_ordinary_marked_projection
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup) :
    ∃ new : StageMarkedDisk t R Fmark base Jgroup,
      Nonempty (OrdinaryDoubleCurveModel s.charts
        (step.projection ∘ step.inclusion ∘ new.map) (s.projection ⁻¹' R)) := by
  classical
  let data := step.originalGeneralPositionData he hF hopen old
  obtain ⟨n, q, w, V, hV, hdis, _hpre, _hbranches⟩ := data.exists_exception_schedule
  let p := step.projection ∘ step.inclusion
  have repairs (k : Fin n) :
      ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (Small : Set t.Carrier),
        Continuous (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
        Continuous (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
        (∀ x, G 0 x = x) ∧
        (∀ i j, (t.charts i).symm.trans
          ((G 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
        (∀ u, (G u) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
        (∀ u, EqOn (G u) id (p ⁻¹' V k)ᶜ) ∧
        IsCompact Small ∧ Small ⊆ p ⁻¹' V k ∧
        (∀ u, EqOn (G u) id (data.initial.map '' D2 \ Small)) ∧
        (q k : s.Carrier) ∈ p '' Small ∧
        ∀ x y : D2, x ≠ y →
          p (G 1 (data.initial.map x)) = p (G 1 (data.initial.map y)) →
          p (G 1 (data.initial.map x)) ∈ p '' (Small ∪ G 1 '' Small) →
          ∃ B : ProjectedDiskCrossing s.charts p (G 1 ∘ data.initial.map)
            (s.projection ⁻¹' R) x y, B.chart.source ⊆ V k := by
    obtain ⟨hopenV, hqV, _hcompactV, _hwindow, _hisolate, a, b, hab,
      hex, _ha, _hb, hvalue⟩ := hV k
    have hpair : p (data.initial.map a) = p (data.initial.map b) :=
      (data.relation_space.subset (data.exceptional_eq.subset hex).1).2.2.1
    have haV : p (data.initial.map a) ∈ V k := by
      change step.projection (step.inclusion (data.initial.map a)) ∈ V k
      rw [hvalue]
      exact hqV
    rw [← hvalue]
    by_cases haRim : (a : V2) ∈ Q2
    · exact data.exists_boundary_exception_repair he hF hopen a b hab haRim
        hpair (V k) hopenV haV
    · exact data.exists_interior_exception_repair he hF hopen a b hab haRim
        hpair (V k) hopenV haV
  choose G Small hG hGinv hzero hPL hregion hmark hfix hSmall hSV hdisk hcenter hrepair
    using repairs
  let l : List (Fin n) := List.ofFn id
  have hl : l.Nodup := List.nodup_ofFn.mpr Function.injective_id
  have hmem (k : Fin n) : k ∈ l := by simp [l]
  have hdisV : Pairwise (fun k j ↦ Disjoint (V k) (V j)) :=
    fun k j hkj ↦ (hdis hkj).mono subset_closure subset_closure
  have hcover : ∀ z ∈ data.exceptional,
      p (data.initial.map z.1) ∈ ⋃ k ∈ l, p '' Small k := by
    intro z hz
    let point : (fun z : V2 × V2 ↦ p (data.initial.map z.1)) '' data.exceptional :=
      ⟨p (data.initial.map z.1), ⟨z, hz, rfl⟩⟩
    let k := q.symm point
    have hk : (q k : s.Carrier) = p (data.initial.map z.1) :=
      congrArg Subtype.val (q.apply_symm_apply point)
    exact mem_iUnion₂.mpr ⟨k, hmem k, hk ▸ hcenter k⟩
  obtain ⟨new, _eta, _hmap, _hvalues, _hbase, hcross⟩ :=
    data.exists_scheduled_crossed_marked_disk G hG hzero hPL hregion hmark
      V hfix hdisV Small hSmall hSV hdisk l hl hcover (fun k _ ↦ hrepair k)
  refine ⟨new, step.nonempty_ordinary_double_curve_model new ?_⟩
  intro x hx y hy hne hpair
  obtain ⟨B⟩ := hcross ⟨x, hx⟩ ⟨y, hy⟩
    (fun h ↦ hne (congrArg Subtype.val h)) hpair
  exact ⟨B.window, B.chart, B.labels, B.point, B.source, B.compatible,
    B.left_image, B.right_image, B.region⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.EmbeddedSourceNeighborhood
section
set_option maxHeartbeats 1200000
/-!
# Embedded finite source neighborhoods along a selected double arc

Local crossing embeddings and injectivity on a compact selected branch
give an injective open neighborhood in the full square. A finite
polyhedral neighborhood clipped to the square constructs a whole source
branch domain, including its boundary endpoints.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Every old double point has a relatively open injective branch
neighborhood, constructed from its actual partner and crossing chart. -/
theorem OrdinaryDoubleCurveModel.exists_injective_source_open
    {X ι : Type*} [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X V3}
    {f : V2 → X} {R : Set X} (old : OrdinaryDoubleCurveModel e f R)
    (x : doubleLocusOn f D2) :
    ∃ U : Set D2, IsOpen U ∧ (⟨x, x.property.1⟩ : D2) ∈ U ∧
      InjOn (fun y : D2 ↦ f y) U := by
  obtain ⟨C⟩ := old.crossings x x.property.1 (old.partner x) (old.partner x).property.1
    (Ne.symm (old.partner_free x)) (old.partner_value x).symm
  have hbranch (B : Set V2) (hBo : IsOpen ((Subtype.val : D2 → V2) ⁻¹' B))
      (hBi : IsEmbedding (fun y : B ↦ f y)) (hx : (x : V2) ∈ B) :
      ∃ U : Set D2, IsOpen U ∧ (⟨x, x.property.1⟩ : D2) ∈ U ∧
        InjOn (fun y : D2 ↦ f y) U := by
    refine ⟨Subtype.val ⁻¹' B, hBo, hx, ?_⟩
    intro a ha b hb hab
    exact Subtype.ext (congrArg (Subtype.val : B → V2) (hBi.injective
      (show (fun y : B ↦ f y) ⟨a, ha⟩ = (fun y : B ↦ f y) ⟨b, hb⟩ from hab)))
  rcases C.labels with h | h
  · exact hbranch C.left C.left_open C.left_embedding h.1
  · exact hbranch C.right C.right_open C.right_embedding h.1

/-- A compact injective part of the actual double locus admits a finite
embedded source neighborhood inside any prescribed relative open set.
The constructed branch remains chartwise finite PL in the original atlas. -/
theorem OrdinaryDoubleCurveModel.exists_finite_embedded_source_neighborhood
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {A W : Set V2}
    {region : Set X} (old : OrdinaryDoubleCurveModel e f region)
    (hf : PolyhedralPLInCharts e f D2) (hA : IsCompact A)
    (hAG : A ⊆ doubleLocusOn f D2) (hinj : InjOn f A)
    (hW : IsOpen ((Subtype.val : D2 → V2) ⁻¹' W)) (hAW : A ⊆ W) :
    ∃ (P : SimplicialComplex ℝ V2) (U : Set D2),
      P.faces.Finite ∧ P.space ⊆ D2 ∩ W ∧
      IsOpen U ∧ (Subtype.val : D2 → V2) ⁻¹' A ⊆ U ∧
      Subtype.val '' U ⊆ P.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ PolyhedralPLInCharts e f P.space := by
  have hAD : A ⊆ D2 := fun _ hx ↦ (hAG hx).1
  have hAimage : (Subtype.val : D2 → V2) '' ((Subtype.val : D2 → V2) ⁻¹' A) = A :=
    image_preimage_eq_iff.mpr (fun x hx ↦ ⟨⟨x, hAD hx⟩, rfl⟩)
  have hAc : IsCompact ((Subtype.val : D2 → V2) ⁻¹' A) :=
    IsEmbedding.subtypeVal.isCompact_iff.mpr (hAimage.symm ▸ hA)
  have hfc : Continuous (fun x : D2 ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  have hinj' : InjOn (fun x : D2 ↦ f x) ((Subtype.val : D2 → V2) ⁻¹' A) :=
    fun _ hx _ hy hxy ↦ Subtype.ext (hinj hx hy hxy)
  obtain ⟨V, hVo, hAV, hVi⟩ := hinj'.exists_isOpen_superset hAc
    (fun x _ ↦ hfc.continuousAt) (by
      intro x hx
      obtain ⟨U, hUo, hxU, hUi⟩ := old.exists_injective_source_open ⟨x, hAG hx⟩
      exact ⟨U, hUo.mem_nhds hxU, hUi⟩)
  obtain ⟨O, hOo, hOV⟩ := isOpen_induced_iff.mp (hVo.inter hW)
  have hAO : A ⊆ O := by
    intro x hx
    exact hOV.symm.subset ⟨hAV (show (⟨x, hAD hx⟩ : D2) ∈ Subtype.val ⁻¹' A from hx), hAW hx⟩
  obtain ⟨N, hN, hAN, hNO⟩ := SimplicialComplex.exists_finite_neighborhood_subset_normed hA hOo hAO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Q, hQ, hQs, _⟩, _⟩, _⟩ :=
    (isFinitePLBallPair_unit_cube : IsFinitePLBallPair V2 D2 (sphere (0 : V2) 1))
  obtain ⟨P, hP, hPs⟩ := N.exists_finite_triangulation_inter Q hN hQ
  have hPD : P.space ⊆ D2 := fun _ hx ↦ hQs ▸ (hPs.subset hx).2
  have hPV (x : P.space) : (⟨x, hPD x.property⟩ : D2) ∈ V ∩ Subtype.val ⁻¹' W :=
    hOV.subset (hNO (hPs.subset x.property).1)
  let U : Set D2 := Subtype.val ⁻¹' interior N.space
  have hUi : Subtype.val '' U ⊆ P.space := by
    rintro _ ⟨x, hx, rfl⟩
    exact hPs.symm.subset ⟨interior_subset hx, hQs.symm ▸ x.property⟩
  have hPL := hf.restrict_finite P hP hPD
  let : CompactSpace P.space := isCompact_iff_compactSpace.mp (P.isCompact_space_of_finite hP)
  refine ⟨P, U, hP, fun x hx ↦ ⟨hPD hx, (hPV ⟨x, hx⟩).2⟩,
    isOpen_interior.preimage continuous_subtype_val, fun x hx ↦ hAN hx, hUi, ?_, hPL⟩
  have hinjP : Function.Injective (fun x : P.space ↦ f x) := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : D2 → V2) (hVi (hPV x).1 (hPV y).1 hxy))
  exact ((hPL.continuousOn.comp_continuous continuous_subtype_val
    (fun x ↦ x.property)).isClosedEmbedding hinjP).isEmbedding

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.PairedSourceNeighborhoods
section
set_option maxHeartbeats 1200000
/-!
# Paired finite source neighborhoods

Actual local crossing embeddings produce two disjoint finite source
branches. Compactness then removes the image of the rest of the square,
so the resulting target neighborhood has its entire old-disk preimage
in the two constructed domains. This supplies the branch-domain inputs
of the original signed tube construction (Dehn039, section 8).
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Construct both embedded branch domains and a target neighborhood
with complete preimage control from the actual compact paired fibers. -/
theorem OrdinaryDoubleCurveModel.exists_paired_source_neighborhoods
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    {A B : Set V2} {T : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hAG : A ⊆ doubleLocusOn f D2) (hBG : B ⊆ doubleLocusOn f D2)
    (hAB : Disjoint A B) (hiA : InjOn f A) (hiB : InjOn f B)
    (hfull : ∀ x ∈ D2, f x ∈ T ↔ x ∈ A ∪ B) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' A ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' B ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      PolyhedralPLInCharts e f P.space ∧ PolyhedralPLInCharts e f Q.space ∧
      IsOpen O ∧ T ⊆ O ∧ ∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space := by
  obtain ⟨W, Z, hWo, hZo, hAW, hBZ, hWZ⟩ :=
    normal_separation hA.isClosed hB.isClosed hAB
  obtain ⟨P, U, hP, hPW, hUo, hAU, hUP, hPi, hPPL⟩ :=
    old.exists_finite_embedded_source_neighborhood hf hA hAG hiA
      (hWo.preimage continuous_subtype_val) hAW
  obtain ⟨Q, V, hQ, hQZ, hVo, hBV, hVQ, hQi, hQPL⟩ :=
    old.exists_finite_embedded_source_neighborhood hf hB hBG hiB
      (hZo.preimage continuous_subtype_val) hBZ
  have hfc : Continuous (fun x : D2 ↦ f x) :=
    hf.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
  let O : Set X := ((fun x : D2 ↦ f x) '' (U ∪ V)ᶜ)ᶜ
  have hOo : IsOpen O := (((hUo.union hVo).isClosed_compl.isCompact).image hfc).isClosed.isOpen_compl
  have hTO : T ⊆ O := by
    intro y hy
    rintro ⟨x, hx, hxy⟩
    have hxT : f x ∈ T := by
      rw [show f x = y from hxy]
      exact hy
    rcases (hfull x x.property).mp hxT with ha | hb
    · exact hx (Or.inl (hAU ha))
    · exact hx (Or.inr (hBV hb))
  refine ⟨P, Q, U, V, O, hP, hQ, fun _ hx ↦ (hPW hx).1,
    fun _ hx ↦ (hQZ hx).1, hWZ.mono (fun _ hx ↦ (hPW hx).2)
      (fun _ hx ↦ (hQZ hx).2), hUo, hVo, hAU, hBV, hUP, hVQ,
    hPi, hQi, hPPL, hQPL, hOo, hTO, ?_⟩
  intro x hx hfx
  have hUV : (⟨x, hx⟩ : D2) ∈ U ∪ V := by
    by_contra hn
    exact hfx ⟨⟨x, hx⟩, hn, rfl⟩
  exact hUV.elim (fun h ↦ Or.inl (hUP ⟨⟨x, hx⟩, h, rfl⟩))
    (fun h ↦ Or.inr (hVQ ⟨⟨x, hx⟩, h, rfl⟩))
end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.OrdinaryArcParameters
section
set_option maxHeartbeats 1200000
/-!
# Synchronized interval parameters for raw ordinary double curves

An interval component and its actual partner determine two finite PL
source charts and one embedded physical arc. Partner uniqueness gives
the entire disk preimage, and whole-frontier properness identifies the
two literal arc endpoints. No embedded raw disk is assumed.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- Every recorded ordinary component lies in the literal old double locus. -/
theorem OrdinaryDoubleCurveModel.piece_subset_double
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) :
    M.pieces i ⊆ doubleLocusOn f D2 := by
  rw [← M.cover]
  exact subset_iUnion _ i

/-- The partner sends precisely one entire recorded component to its
involutive mate, in both directions. -/
theorem OrdinaryDoubleCurveModel.partner_component_iff
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) (x : doubleLocusOn f D2) :
    (x : V2) ∈ M.pieces i ↔ (M.partner x : V2) ∈ M.pieces (M.mate i) := by
  constructor
  · exact M.partner_component i x
  · intro hx
    have h := M.partner_component (M.mate i) (M.partner x) hx
    simpa only [M.partner_involutive x, M.mate_involutive i] using h

/-- Every actual interval component has a distinct mate, synchronized
finite PL parameters, and an embedded physical arc with exact full
source preimage and complete endpoint/frontier control. -/
theorem OrdinaryDoubleCurveModel.exists_interval_arc_parameters
    [T2Space X] (M : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (hinside : MapsTo f D2 R)
    (hfrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hball : IsFinitePLBallPair ℝ (M.pieces i) (M.pieces i ∩ Q2)) :
    M.mate i ≠ i ∧
      ∃ (alpha : I01 ≃ₜ M.pieces i) (beta : I01 ≃ₜ M.pieces (M.mate i)) (arc : ℝ → X),
        alpha.IsFinitePL ∧ beta.IsFinitePL ∧
        (∀ u : I01, ∃ hx : (alpha u : V2) ∈ doubleLocusOn f D2,
          (beta u : V2) = (M.partner ⟨alpha u, hx⟩ : V2)) ∧
        M.pieces i ∩ Q2 = {(alpha 0 : V2), (alpha 1 : V2)} ∧
        M.pieces (M.mate i) ∩ Q2 = {(beta 0 : V2), (beta 1 : V2)} ∧
        IsEmbedding (fun u : I01 ↦ arc u) ∧ PolyhedralPLInCharts e arc (Icc (0 : ℝ) 1) ∧
        (∀ u : I01, arc u = f (alpha u) ∧ arc u = f (beta u)) ∧
        (∀ x ∈ D2, f x ∈ range (fun u : I01 ↦ arc u) ↔
          x ∈ M.pieces i ∪ M.pieces (M.mate i)) ∧
        (∀ u : I01, arc u ∈ frontier R ↔ u = 0 ∨ u = 1) ∧
        ∀ u : I01, u ≠ 0 → u ≠ 1 → arc u ∈ interior R := by
  have hsub := M.piece_subset_double
  have hmem := M.partner_component_iff
  have htri : ∃ K : SimplicialComplex ℝ V2, K.faces.Finite ∧ K.space = M.pieces i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
    exact ⟨K, hK, hKs⟩
  obtain ⟨a, b, hab, habound⟩ := hball.exists_boundary_eq_pair
  have hball' : IsFinitePLBallPair ℝ (M.pieces i) {a, b} := by
    simpa only [habound] using hball
  obtain ⟨alpha, halpha, halpha0, halpha1⟩ := hball'.exists_unitInterval_chart_with_endpoints hab
  let d := M.partner.restrictSubsets (hsub i) (hsub (M.mate i)) (hmem i)
  obtain ⟨K, hK, hKs⟩ := htri
  have hd : d.IsFinitePL := M.partnerPL.restrictSubsets
    (hsub i) (hsub (M.mate i)) (hmem i) K hK hKs
  have hne : M.mate i ≠ i := by
    intro heq
    have hm : ∀ x : doubleLocusOn f D2,
        (x : V2) ∈ M.pieces i ↔ (M.partner x : V2) ∈ M.pieces i := by
      intro x
      simpa only [heq] using hmem i x
    let d0 := M.partner.restrictSubsets (hsub i) (hsub i) hm
    have hd0 : d0.IsFinitePL := M.partnerPL.restrictSubsets (hsub i) (hsub i) hm K hK hKs
    let e0 := alpha.trans (d0.trans alpha.symm)
    obtain ⟨F, hF, hFval⟩ := halpha.trans (hd0.trans halpha.symm)
    have hFI : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro x hx
      rw [← hFval ⟨x, hx⟩]
      exact (e0 ⟨x, hx⟩).property
    obtain ⟨x, hx, hFx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      hF.continuousOn zero_le_one hFI
    have he0 : e0 ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((hFval ⟨x, hx⟩).trans hFx)
    have hd0fix : d0 (alpha ⟨x, hx⟩) = alpha ⟨x, hx⟩ := by
      have h := congrArg alpha he0
      change alpha (alpha.symm (d0 (alpha ⟨x, hx⟩))) = alpha ⟨x, hx⟩ at h
      simpa only [alpha.apply_symm_apply] using h
    exact M.partner_free ⟨alpha ⟨x, hx⟩, hsub i (alpha ⟨x, hx⟩).property⟩
      (congrArg (fun y : M.pieces i ↦ (y : V2)) hd0fix)
  let beta := alpha.trans d
  have hbeta : beta.IsFinitePL := halpha.trans hd
  have hbetaval (u : I01) : (beta u : V2) =
      (M.partner ⟨alpha u, hsub i (alpha u).property⟩ : V2) := rfl
  have halpharim : M.pieces i ∩ Q2 = {(alpha 0 : V2), (alpha 1 : V2)} := by
    have h0 : (alpha (0 : I01) : V2) = a := halpha0
    have h1 : (alpha (1 : I01) : V2) = b := halpha1
    rw [h0, h1]
    exact habound
  have hbetarim : M.pieces (M.mate i) ∩ Q2 = {(beta 0 : V2), (beta 1 : V2)} := by
    ext x
    constructor
    · intro hx
      let y : M.pieces i := d.symm ⟨x, hx.1⟩
      have hdx : (d y : V2) = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx.1⟩)
      have hyr : (y : V2) ∈ Q2 :=
        (M.partner_rim ⟨y, hsub i y.property⟩).mp (hdx.symm ▸ hx.2)
      rcases halpharim.subset ⟨y.property, hyr⟩ with h0 | h1
      · exact Or.inl (hdx.symm.trans (congrArg (fun z : M.pieces i ↦ (d z : V2))
          (Subtype.ext h0)))
      · exact Or.inr (hdx.symm.trans (congrArg (fun z : M.pieces i ↦ (d z : V2))
          (Subtype.ext h1)))
    · rintro (rfl | rfl)
      · exact ⟨(beta 0).property, (M.partner_rim ⟨alpha 0, hsub i (alpha 0).property⟩).mpr
          (halpharim.symm.subset (Or.inl rfl)).2⟩
      · exact ⟨(beta 1).property, (M.partner_rim ⟨alpha 1, hsub i (alpha 1).property⟩).mpr
          (halpharim.symm.subset (Or.inr rfl)).2⟩
  obtain ⟨l, hl, hlval⟩ := halpha
  have hlD : MapsTo l (Icc (0 : ℝ) 1) D2 := by
    intro u hu
    rw [← hlval ⟨u, hu⟩]
    exact (hsub i (alpha ⟨u, hu⟩).property).1
  let arc := f ∘ l
  have harc (u : I01) : arc u = f (alpha u) := congrArg f (hlval u).symm
  have hsync (u : I01) : arc u = f (beta u) :=
    (harc u).trans (M.partner_value ⟨alpha u, hsub i (alpha u).property⟩).symm
  have harcPL : PolyhedralPLInCharts e arc (Icc (0 : ℝ) 1) := by
    obtain ⟨J, hJ, hJs, hlaff⟩ := hl
    have h := hf.comp_finitePiecewiseAffineOn J hJ
      (show FinitePiecewiseAffineOn l J.space from ⟨J, hJ, rfl, hlaff⟩)
      (by simpa only [hJs] using hlD)
    simpa only [hJs] using h
  have harci : Function.Injective (fun u : I01 ↦ arc u) := by
    intro u v huv
    have huG := hsub i (alpha u).property
    have hvG := hsub i (alpha v).property
    by_cases heq : (alpha u : V2) = (alpha v : V2)
    · exact alpha.injective (Subtype.ext heq)
    · have hval : f (alpha u) = f (alpha v) := (harc u).symm.trans (huv.trans (harc v))
      have h := M.unique_partner ⟨alpha u, huG⟩ (alpha v) hvG.1 hval heq
      exact (disjoint_left.mp (M.disjoint hne)
        ((hmem i ⟨alpha u, huG⟩).mp (alpha u).property)
        (h ▸ (alpha v).property)).elim
  have harcEmbedding : IsEmbedding (fun u : I01 ↦ arc u) :=
    (harcPL.continuousOn.domRestrict.isClosedEmbedding harci).isEmbedding
  have hpreimage (x : V2) (hx : x ∈ D2) : f x ∈ range (fun u : I01 ↦ arc u) ↔
      x ∈ M.pieces i ∪ M.pieces (M.mate i) := by
    constructor
    · rintro ⟨u, hu⟩
      by_cases hxu : (alpha u : V2) = x
      · exact Or.inl (hxu ▸ (alpha u).property)
      · have hval : f (alpha u) = f x := (harc u).symm.trans hu
        have h := M.unique_partner ⟨alpha u, hsub i (alpha u).property⟩ x hx hval hxu
        exact Or.inr (h.symm ▸ (hmem i ⟨alpha u, hsub i (alpha u).property⟩).mp
          (alpha u).property)
    · rintro (hxA | hxB)
      · refine ⟨alpha.symm ⟨x, hxA⟩, ?_⟩
        change arc (alpha.symm ⟨x, hxA⟩) = f x
        rw [harc, alpha.apply_symm_apply]
      · refine ⟨beta.symm ⟨x, hxB⟩, ?_⟩
        change arc (beta.symm ⟨x, hxB⟩) = f x
        rw [hsync, beta.apply_symm_apply]
  have hproper (u : I01) : arc u ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    rw [harc, hfrontier _ (hsub i (alpha u).property).1]
    constructor
    · intro hu
      rcases halpharim.subset ⟨(alpha u).property, hu⟩ with h0 | h1
      · exact Or.inl (alpha.injective (Subtype.ext h0))
      · exact Or.inr (alpha.injective (Subtype.ext h1))
    · rintro (rfl | rfl)
      · exact (halpharim.symm.subset (Or.inl rfl)).2
      · exact (halpharim.symm.subset (Or.inr rfl)).2
  refine ⟨hne, alpha, beta, arc, ⟨l, hl, hlval⟩, hbeta,
    fun u ↦ ⟨hsub i (alpha u).property, hbetaval u⟩, halpharim, hbetarim,
    harcEmbedding, harcPL, fun u ↦ ⟨harc u, hsync u⟩, hpreimage, hproper, ?_⟩
  intro u hu0 hu1
  have hin : arc u ∈ R := by
    rw [harc]
    exact hinside (hsub i (alpha u).property).1
  have hn : arc u ∉ frontier R := by
    rw [hproper]
    exact not_or.mpr ⟨hu0, hu1⟩
  exact (closure_sdiff_frontier R).subset ⟨subset_closure hin, hn⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.PairedComponentNeighborhoods
section
set_option maxHeartbeats 1200000
/-!
# Neighborhoods of an actual paired double component

Distinct paired components allow disjoint finite embedded source branches.
Removing the compact images of all other components isolates their exact
physical intersection in an open target neighborhood.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- A component with a distinct mate is embedded by the raw map. -/
theorem OrdinaryDoubleCurveModel.injOn_piece_of_mate_ne
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) (hi : M.mate i ≠ i) :
    InjOn f (M.pieces i) := by
  intro x hx y hy hxy
  by_contra hne
  have hxG := M.piece_subset_double i hx
  have hpartner := M.unique_partner ⟨x, hxG⟩ y
    (M.piece_subset_double i hy).1 hxy hne
  exact disjoint_left.mp (M.disjoint hi)
    (M.partner_component i ⟨x, hxG⟩ hx) (hpartner ▸ hy)

/-- The full physical image has precisely the two actual component preimages. -/
theorem OrdinaryDoubleCurveModel.piece_image_preimage
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) (x : V2) (hx : x ∈ D2) :
    f x ∈ f '' M.pieces i ↔ x ∈ M.pieces i ∪ M.pieces (M.mate i) := by
  constructor
  · rintro ⟨y, hy, hfy⟩
    by_cases hyx : y = x
    · exact Or.inl (hyx ▸ hy)
    · have h := M.unique_partner ⟨y, M.piece_subset_double i hy⟩ x hx hfy hyx
      exact Or.inr (h.symm ▸ M.partner_component i ⟨y, M.piece_subset_double i hy⟩ hy)
  · rintro (hi | hm)
    · exact ⟨x, hi, rfl⟩
    · let z : doubleLocusOn f D2 := ⟨x, M.piece_subset_double (M.mate i) hm⟩
      have hz := M.partner_component (M.mate i) z hm
      rw [M.mate_involutive i] at hz
      exact ⟨M.partner z, hz, M.partner_value z⟩

/-- Paired components have the same literal physical image. -/
theorem OrdinaryDoubleCurveModel.piece_image_mate
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) :
    f '' M.pieces (M.mate i) = f '' M.pieces i := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (M.piece_image_preimage i x (M.piece_subset_double (M.mate i) hx).1).mpr
      (Or.inr hx)
  · rintro ⟨x, hx, rfl⟩
    apply (M.piece_image_preimage (M.mate i) x (M.piece_subset_double i hx).1).mpr
    right
    simpa only [M.mate_involutive i] using hx

/-- Construct finite embedded branches whose intersection in a target neighborhood
is exactly the selected physical component, with full disk-preimage control. -/
theorem OrdinaryDoubleCurveModel.exists_paired_component_neighborhoods
    [T2Space X] (M : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces i ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces (M.mate i) ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      M.pieces i ⊆ P.space ∧ M.pieces (M.mate i) ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      PolyhedralPLInCharts e f P.space ∧ PolyhedralPLInCharts e f Q.space ∧
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧
      (∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space) ∧
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.finiteIndex
  have him : M.mate (M.mate i) ≠ M.mate i := by
    rw [M.mate_involutive i]
    exact hi.symm
  obtain ⟨P, Q, U, V, O₀, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hPi, hQi, hPPL, hQPL, hO₀, hTO₀, hfull⟩ :=
    M.exists_paired_source_neighborhoods hf (M.compact i) (M.compact (M.mate i))
      (M.piece_subset_double i) (M.piece_subset_double (M.mate i))
      (M.disjoint hi.symm) (M.injOn_piece_of_mate_ne i hi)
      (M.injOn_piece_of_mate_ne (M.mate i) him) (M.piece_image_preimage i)
  have hiP : M.pieces i ⊆ P.space := by
    intro x hx
    exact hUP ⟨⟨x, (M.piece_subset_double i hx).1⟩, hiU hx, rfl⟩
  have hmQ : M.pieces (M.mate i) ⊆ Q.space := by
    intro x hx
    exact hVQ ⟨⟨x, (M.piece_subset_double (M.mate i) hx).1⟩, hmV hx, rfl⟩
  let C : Set V2 := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : IsCompact C := isCompact_iUnion (fun j ↦ M.compact j.val)
  have hCD : C ⊆ D2 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.piece_subset_double j.val hj).1
  have himageC : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := O₀ \ (f '' C)
  have hTO : f '' M.pieces i ⊆ O := by
    intro y hy
    refine ⟨hTO₀ hy, ?_⟩
    rintro ⟨x, hx, hxy⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxT : f x ∈ f '' M.pieces i := hxy.symm ▸ hy
    rcases (M.piece_image_preimage i x (M.piece_subset_double j.val hj).1).mp hxT with ha | hb
    · exact disjoint_left.mp (M.disjoint j.property.1) hj ha
    · exact disjoint_left.mp (M.disjoint j.property.2) hj hb
  refine ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV, hiU, hmV, hUP, hVQ,
    hiP, hmQ, hPi, hQi, hPPL, hQPL, hO₀.sdiff himageC, hTO,
    fun x hx hfx ↦ hfull x hx hfx.1, ?_⟩
  apply Set.Subset.antisymm
  · rintro y ⟨hyO, ⟨x, hxP, hxy⟩, z, hzQ, hzy⟩
    have hxz : x ≠ z := by
      rintro rfl
      exact disjoint_left.mp hPQ hxP hzQ
    have hxG : x ∈ doubleLocusOn f D2 := ⟨hPD hxP, z, hQD hzQ, hxy.trans hzy.symm, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.cover.symm ▸ hxG)
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxy⟩
    by_cases hjm : j = M.mate i
    · rw [← M.piece_image_mate i]
      exact ⟨x, hjm ▸ hj, hxy⟩
    · exact (hyO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxy⟩).elim
  · intro y hy
    refine ⟨hTO hy, image_mono hiP hy, ?_⟩
    exact image_mono hmQ (M.piece_image_mate i ▸ hy)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.OrderedCrossingChart
section
set_option maxHeartbeats 1200000
/-!
# Ordering the two source branches of a crossing chart

Exchanging the first two ambient coordinates preserves the frontier
coordinate and makes the chart labels agree with prescribed source
branches. The operation is an actual linear change of coordinates.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- Order the left and right branches by the two named source points. -/
theorem RawCrossingChart.exists_ordered
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : RawCrossingChart e f R x y) :
    ∃ D : RawCrossingChart e f R x y, x ∈ D.left ∧ y ∈ D.right := by
  rcases C.labels with h | h
  · exact ⟨C, h⟩
  let L : V3 ≃L[ℝ] V3 :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 3 ↦ ℝ) (Equiv.swap 0 1)
  have hL0 (z : V3) : L z 0 = z 1 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL1 (z : V3) : L z 1 = z 0 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hL2 (z : V3) : L z 2 = z 2 := by
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
      Equiv.swap_apply_def, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  let T := C.chart.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hTs : T.source = C.chart.source := by
    ext z
    simp [T]
  have hTv (z : X) : T z = L (C.chart z) := rfl
  have hPL (k : ι) : (e k).symm.trans T ∈ piecewiseAffineGroupoid V3 := by
    let W := (e k).symm.trans C.chart
    have hW : LocallyPiecewiseAffineOn W W.source :=
      (mem_piecewiseAffineGroupoid_iff_forward _).mp (C.compatible k)
    have hcomp := (locallyPiecewiseAffineOn_affine
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hW
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact hcomp.mono ((e k).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hTs.subset hz.2⟩, mem_univ _⟩)
  refine ⟨{
    chart := T
    left := C.right
    right := C.left
    left_subset := C.right_subset
    right_subset := C.left_subset
    left_open := C.right_open
    right_open := C.left_open
    disjoint := C.disjoint.symm
    labels := Or.inl h
    point := hTs.symm ▸ C.point
    left_embedding := C.right_embedding
    right_embedding := C.left_embedding
    whole_preimage := by rw [hTs, C.whole_preimage, union_comm]
    compatible := hPL
    left_image := by
      intro z hz
      rw [hTv, hL0]
      exact C.right_image z (hTs.subset hz)
    right_image := by
      intro z hz
      rw [hTv, hL1]
      exact C.left_image z (hTs.subset hz)
    region := by
      rcases C.region with hin | hout
      · exact Or.inl (hTs.subset.trans hin)
      · right
        constructor <;> intro z hz <;> rw [hTv, hL2]
        · exact hout.1 z (hTs.subset hz)
        · exact hout.2 z (hTs.subset hz)
  }, h⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.FiniteBranchCrossingCharts
section
set_option maxHeartbeats 1200000
/-!
# Crossing charts for entire finite branches

The raw crossing chart can be restricted so that its plane equations
describe the complete compact source branches. Their physical intersection
then has the literal two-coordinate axis equation in the same chart.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- A relatively open disk set has compact difference in any compact source subset. -/
theorem isCompact_sdiff_of_open_in_disk {P L : Set V2}
    (hP : IsCompact P) (hPD : P ⊆ D2)
    (hL : IsOpen ((Subtype.val : D2 → V2) ⁻¹' L)) : IsCompact (P \ L) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have ho : IsOpen ((Subtype.val : P → V2) ⁻¹' L) :=
    hL.preimage (continuous_subtype_val.subtype_mk (fun x ↦ hPD x.property))
  have heq : (Subtype.val : P → V2) '' ((Subtype.val : P → V2) ⁻¹' L)ᶜ = P \ L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact ho.isClosed_compl.isCompact.image continuous_subtype_val

/-- A raw crossing supplies a compatible chart for the full compact branches and
their exact physical intersection, preserving the whole frontier model. -/
theorem RawCrossingChart.exists_finite_branch_chart
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : RawCrossingChart e f R x y) (hf : PolyhedralPLInCharts e f D2)
    {P Q : Set V2} (hP : IsCompact P) (hQ : IsCompact Q)
    (hPD : P ⊆ D2) (hQD : Q ⊆ D2)
    (hiP : InjOn f P) (hiQ : InjOn f Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hxy : f x = f y) {O A : Set X} (hO : IsOpen O) (hxO : f x ∈ O)
    (hfull : ∀ z ∈ D2, f z ∈ O → z ∈ P ∪ Q)
    (hinter : O ∩ (f '' P ∩ f '' Q) = A) :
    ∃ T : OpenPartialHomeomorph X V3,
      f x ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ A ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) ∧
      ∃ D : RawCrossingChart e f R x y, x ∈ D.left ∧ y ∈ D.right ∧
        (T : X → V3) = D.chart ∧ T.source ⊆ D.chart.source := by
  obtain ⟨D, hxL, hyR⟩ := C.exists_ordered
  have hPc : IsClosed (f '' (P \ D.left)) :=
    ((isCompact_sdiff_of_open_in_disk hP hPD D.left_open).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hPD))).isClosed
  have hQc : IsClosed (f '' (Q \ D.right)) :=
    ((isCompact_sdiff_of_open_in_disk hQ hQD D.right_open).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hQD))).isClosed
  let W := O \ (f '' (P \ D.left) ∪ f '' (Q \ D.right))
  have hW : IsOpen W := hO.sdiff (hPc.union hQc)
  have hxW : f x ∈ W := by
    refine ⟨hxO, ?_⟩
    rintro (⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩)
    · exact ha.2 ((hiP ha.1 hx hfa).symm ▸ hxL)
    · exact ha.2 ((hiQ ha.1 hy (hfa.trans hxy)).symm ▸ hyR)
  have hPcut (z : V2) (hz : z ∈ P) (hzW : f z ∈ W) : z ∈ D.left := by
    by_contra hn
    exact hzW.2 (Or.inl ⟨z, ⟨hz, hn⟩, rfl⟩)
  have hQcut (z : V2) (hz : z ∈ Q) (hzW : f z ∈ W) : z ∈ D.right := by
    by_contra hn
    exact hzW.2 (Or.inr ⟨z, ⟨hz, hn⟩, rfl⟩)
  have hLim (z : X) (hz : z ∈ W) : z ∈ f '' P ↔ z ∈ f '' D.left := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, hPcut a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases hfull a (D.left_subset ha) hz.1 with hp | hq
      · exact ⟨a, hp, rfl⟩
      · exact (disjoint_left.mp D.disjoint ha (hQcut a hq hz)).elim
  have hRim (z : X) (hz : z ∈ W) : z ∈ f '' Q ↔ z ∈ f '' D.right := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, hQcut a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases hfull a (D.right_subset ha) hz.1 with hp | hq
      · exact (disjoint_left.mp D.disjoint (hPcut a hp hz) ha).elim
      · exact ⟨a, hq, rfl⟩
  let T := D.chart.restrOpen W hW
  have hleft (z : X) (hz : z ∈ T.source) :
      z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R :=
    (hLim z hz.2).trans (D.left_image z hz.1)
  have hright (z : X) (hz : z ∈ T.source) :
      z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R :=
    (hRim z hz.2).trans (D.right_image z hz.1)
  refine ⟨T, ⟨D.point, hxW⟩, fun _ hz ↦ hz.2.1, ?_, hleft, hright, ?_, ?_,
    D, hxL, hyR, rfl, fun _ hz ↦ hz.1⟩
  · intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (D.compatible k)).mono
      ((e k).symm.trans T).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [← hinter, mem_inter_iff, mem_inter_iff, hleft z hz, hright z hz]
    exact ⟨fun h ↦ ⟨h.2.1.2, h.2.1.1, h.2.2.1⟩,
      fun h ↦ ⟨hz.2.1, ⟨h.2.1, h.1⟩, h.2.2, h.1⟩⟩
  · rcases D.region with hin | ⟨hr, hfr⟩
    · exact Or.inl (fun _ hz ↦ hin hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hfr z hz.1⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.PairedComponentCharts
section
set_option maxHeartbeats 1200000
/-!
# Compatible chart families along a paired physical component

The actual partner involution chooses the two source branches at each
physical point. Their raw crossing charts give one compatible chart
family on the same constructed finite branch neighborhoods.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Construct both finite embedded branches and their complete compatible chart
family directly from a distinct pair in the raw ordinary model. -/
theorem OrdinaryDoubleCurveModel.exists_paired_component_charts
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (M : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (i : M.Index) (hi : M.mate i ≠ i) :
    ∃ (P Q : SimplicialComplex ℝ V2) (U V : Set D2) (O : Set X)
        (B : f '' M.pieces i → OpenPartialHomeomorph X V3),
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space ⊆ D2 ∧ Q.space ⊆ D2 ∧
      Disjoint P.space Q.space ∧ IsOpen U ∧ IsOpen V ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces i ⊆ U ∧
      (Subtype.val : D2 → V2) ⁻¹' M.pieces (M.mate i) ⊆ V ∧
      Subtype.val '' U ⊆ P.space ∧ Subtype.val '' V ⊆ Q.space ∧
      M.pieces i ⊆ P.space ∧ M.pieces (M.mate i) ⊆ Q.space ∧
      IsEmbedding (fun x : P.space ↦ f x) ∧ IsEmbedding (fun x : Q.space ↦ f x) ∧
      PolyhedralPLInCharts e f P.space ∧ PolyhedralPLInCharts e f Q.space ∧
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧
      (∀ x ∈ D2, f x ∈ O → x ∈ P.space ∪ Q.space) ∧
      O ∩ (f '' P.space ∩ f '' Q.space) = f '' M.pieces i ∧
      ∀ y : f '' M.pieces i,
        (y : X) ∈ (B y).source ∧ (B y).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B y) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ z ∈ (B y).source, z ∈ f '' P.space ↔ B y z 0 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source, z ∈ f '' Q.space ↔ B y z 1 = 0 ∧ z ∈ R) ∧
        (∀ z ∈ (B y).source,
          z ∈ f '' M.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
        ((B y).source ⊆ interior R ∨
          ((∀ z ∈ (B y).source, z ∈ R ↔ 0 ≤ B y z 2) ∧
            ∀ z ∈ (B y).source, z ∈ frontier R ↔ B y z 2 = 0)) := by
  classical
  obtain ⟨P, Q, U, V, O, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, hPPL, hQPL,
      hO, hTO, hfull, hinter⟩ := M.exists_paired_component_neighborhoods hf i hi
  have hiPf : InjOn f P.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hPi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hiQf : InjOn f Q.space := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hQi.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hcharts (y : f '' M.pieces i) : ∃ T : OpenPartialHomeomorph X V3,
      (y : X) ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P.space ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q.space ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' M.pieces i ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) := by
    obtain ⟨x, hx, hxy⟩ := y.property
    let a : doubleLocusOn f D2 := ⟨x, M.piece_subset_double i hx⟩
    have haQ : (M.partner a : V2) ∈ Q.space := hmQ (M.partner_component i a hx)
    have hne : x ≠ (M.partner a : V2) := (M.partner_free a).symm
    have hval : f x = f (M.partner a) := (M.partner_value a).symm
    obtain ⟨C⟩ := M.crossings x a.property.1 (M.partner a) (M.partner a).property.1 hne hval
    obtain ⟨T, hxT, hTO', hcompat, hleft, hright, haxis, hregion, _⟩ :=
      C.exists_finite_branch_chart hf (P.isCompact_space_of_finite hP)
        (Q.isCompact_space_of_finite hQ) hPD hQD hiPf hiQf (hiP hx) haQ hval
        hO (hTO ⟨x, hx, rfl⟩) hfull hinter
    exact ⟨T, hxy ▸ hxT, hTO', hcompat, hleft, hright, haxis, hregion⟩
  choose B hB using hcharts
  exact ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
    hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, hPPL, hQPL,
    hO, hTO, hfull, hinter, hB⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.SelectedChartStars
section
set_option maxHeartbeats 1200000
/-!
# Whole chart stars along a selected closed target set

Charts outside the selected set are restricted to its complement.
Consequently a refined star meeting the selected subcomplex must use
one of its prescribed charts. All finite marked carriers are retained.
-/

set_option autoImplicit false
open Set Geometry Topology

namespace PoincareMT.M76.Dehn

/-- Refine the whole common model while selecting prescribed compatible
charts on every star along one closed marked carrier. -/
theorem exists_selected_compatible_chart_stars
    {E V X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace X] [Finite κ]
    (e : ι → OpenPartialHomeomorph X V)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {A : Set X} (hA : IsClosed A)
    (G : ↥(K.space ∩ f ⁻¹' A) → OpenPartialHomeomorph X V)
    (hG : ∀ q i, (e i).symm.trans (G q) ∈ piecewiseAffineGroupoid V)
    (hpoint : ∀ q, f q ∈ (G q).source)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) (a : κ)
    (hJa : (J a).space = K.space ∩ f ⁻¹' A) :
    ∃ (N : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      N.faces.Finite ∧ N.IsSubdivision K ∧
      (∀ j, L j ≤ N ∧ (L j).space = (J j).space ∧
        ∀ s ∈ N.faces, (∀ v ∈ s, v ∈ (L j).vertices) → s ∈ (L j).faces) ∧
      ∀ p ∈ (L a).vertices, ∃ q : ↥(K.space ∩ f ⁻¹' A),
        MapsTo f (N.closedStar p).space (G q).source ∧
        (N.closedStar p).AffineOnFaces (G q ∘ f) := by
  classical
  choose idx hidx using hcover
  let H (q : K.space) : OpenPartialHomeomorph X V :=
    if h : f q ∈ A then G ⟨q, q.property, h⟩
    else (e (idx (f q))).restrOpen Aᶜ hA.isOpen_compl
  have hH (q : K.space) (i : ι) : (e i).symm.trans (H q) ∈ piecewiseAffineGroupoid V := by
    dsimp only [H]
    split_ifs with h
    · exact hG _ i
    · apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
      exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (he i (idx (f q)))).mono
        ((e i).symm.trans ((e (idx (f q))).restrOpen Aᶜ hA.isOpen_compl)).open_source
        (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  have hHp (q : K.space) : f q ∈ (H q).source := by
    dsimp only [H]
    split_ifs with h
    · exact hpoint _
    · exact ⟨hidx (f q), h⟩
  obtain ⟨N, L, hN, hNK, hL, hstars⟩ :=
    hf.exists_full_compatible_chart_stars K hK H hH hHp J hJ hJK
  refine ⟨N, L, hN, hNK, hL, ?_⟩
  intro p hp
  have hpN : p ∈ N.vertices := (hL a).1 hp
  have hpA : f p ∈ A := (hJa.subset ((hL a).2.1.subset ((L a).vertices_subset_space hp))).2
  have hpstar : p ∈ (N.closedStar p).space :=
    (N.closedStar p).vertices_subset_space ⟨hpN, by
      simpa only [Finset.pair_eq_singleton] using (show {p} ∈ N.faces from hpN)⟩
  obtain ⟨q, hmap, hface⟩ := hstars p hpN
  have hq : f q ∈ A := by
    by_contra hn
    have hpH := hmap hpstar
    dsimp only [H] at hpH
    rw [dif_neg hn] at hpH
    exact hpH.2 hpA
  refine ⟨⟨q, q.property, hq⟩, ?_⟩
  simpa only [H, dif_pos hq] using And.intro hmap hface

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeModel
section
set_option maxHeartbeats 1200000
/-!
# One original marked model for the signed double-arc tube

Retain the actual graph map's separation from every original point.
Construct the original region and frontier traces, and the complete
source clips of the actual finite parameterized marks, in that same
model. This is the common-model application in Dehn039b and the signed
tube note, Step B.2. See Hudson 1969, pp.12--19. No tube or block map is
an input or a conclusion of this intermediate construction.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

private theorem original_region_traces
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} (he : PLDomain e R)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {g : E → X} (hg : PolyhedralPLInCharts e g K.space) :
    ∃ P B : SimplicialComplex ℝ E, P.faces.Finite ∧ B.faces.Finite ∧
      P.space = K.space ∩ g ⁻¹' R ∧ B.space = K.space ∩ g ⁻¹' frontier R := by
  classical
  have hchart (x : K.space) : ∃ Q : OpenPartialHomeomorph X V3,
      g x ∈ Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (Q.source ⊆ interior R ∨ Q.source ⊆ Rᶜ ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3), ell.contLinear v = 1 ∧
          ∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)) := by
    by_cases hx : g x ∈ R
    · obtain ⟨Q, hxQ, hQ, hkind⟩ := he.exists_local_region_chart ⟨g x, hx⟩
      refine ⟨Q, hxQ, hQ, ?_⟩
      rcases hkind with hin | ⟨ell, v, hv, _, hhalf⟩
      · exact Or.inl (interior_maximal hin Q.open_source)
      · exact Or.inr (Or.inr ⟨ell, v, hv, hhalf⟩)
    · obtain ⟨i, hi⟩ := he.cover (g x)
      let Q := (e i).restrOpen Rᶜ he.closed.isOpen_compl
      refine ⟨Q, ⟨hi, hx⟩, ?_, Or.inr (Or.inl (fun _ hy => hy.2))⟩
      intro j
      apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
      exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (he.compatible j i)).mono
        ((e j).symm.trans Q).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
  have hlocal (x : K.space) :
      ∃ (N P B : SimplicialComplex ℝ E) (W : Set K.space),
        N.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧ Subtype.val '' W ⊆ N.space ∧
        P.faces.Finite ∧ B.faces.Finite ∧
        P.space = N.space ∩ g ⁻¹' R ∧ B.space = N.space ∩ g ⁻¹' frontier R := by
    obtain ⟨Q, hxQ, hQ, hkind⟩ := hchart x
    obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNQ, hcoords⟩ :=
      hg.exists_finite_compatible_chart_patch K hK Q hQ x hxQ
    have hbot : (⊥ : SimplicialComplex ℝ E).faces.Finite := by
      rw [SimplicialComplex.faces_bot]
      exact finite_empty
    rcases hkind with hin | hout | ⟨ell, v, hv, hhalf⟩
    · refine ⟨N, N, ⊥, W, hNK, hW, hxW, hWN, hN, hbot, ?_, ?_⟩
      · apply Subset.antisymm
        · intro z hz
          exact ⟨hz, show g z ∈ R from interior_subset (hin (hNQ hz))⟩
        · exact inter_subset_left
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact disjoint_left.mp disjoint_interior_frontier (hin (hNQ hz.1)) hz.2
    · refine ⟨N, ⊥, ⊥, W, hNK, hW, hxW, hWN, hbot, hbot, ?_, ?_⟩
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        exact eq_empty_iff_forall_notMem.mpr (fun z hz => hout (hNQ hz.1) hz.2)
      · rw [SimplicialComplex.space_bot]
        apply Eq.symm
        exact eq_empty_iff_forall_notMem.mpr
          (fun z hz => hout (hNQ hz.1) (he.closed.frontier_subset hz.2))
    · let a : V3 →ᵃ[ℝ] ℝ := ell.toAffineMap
      obtain ⟨P, hP, hPs⟩ := hcoords.exists_finite_halfspace_preimage {-a}
      obtain ⟨B, hB, hBs⟩ := hcoords.exists_finite_halfspace_preimage {a, -a}
      have ha : ell.toAffineMap.linear ≠ 0 := by
        intro hz
        have hzero : ell.contLinear v = 0 := congrFun (congrArg DFunLike.coe hz) v
        exact zero_ne_one (hzero.symm.trans hv)
      have hfront := Q.isImage_frontier_of_affine_nonneg ell ha hhalf
      refine ⟨N, P, B, W, hNK, hW, hxW, hWN, hP, hB, ?_, ?_⟩
      · rw [hPs]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq,
          mem_preimage]
        change (z ∈ N.space ∧ -ell (Q (g z)) ≤ 0) ↔ (z ∈ N.space ∧ g z ∈ R)
        exact and_congr_right fun hz => by rw [neg_nonpos, hhalf _ (hNQ hz)]
      · rw [hBs]
        ext z
        simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
          forall_eq_or_imp, forall_eq, mem_preimage]
        change (z ∈ N.space ∧ ell (Q (g z)) ≤ 0 ∧ -ell (Q (g z)) ≤ 0) ↔
          (z ∈ N.space ∧ g z ∈ frontier R)
        apply and_congr_right
        intro hz
        rw [neg_nonpos, ← hfront.apply_mem_iff (hNQ hz)]
        exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  choose N P B W hNK hW hxW hWN hP hB hPs hBs using hlocal
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  obtain ⟨P0, hP0, hP0s, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_iUnion (fun x : t => P x) (fun x => hP x)
  obtain ⟨B0, hB0, hB0s, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_iUnion (fun x : t => B x) (fun x => hB x)
  have hunion (J : K.space → SimplicialComplex ℝ E) (Z : Set X)
      (hJ : ∀ x, (J x).space = (N x).space ∩ g ⁻¹' Z) :
      (⋃ x : t, (J x).space) = K.space ∩ g ⁻¹' Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      rw [hJ x] at hx
      exact ⟨hNK x hx.1, hx.2⟩
    · intro hz
      obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨z, hz.1⟩ : K.space)))
      refine mem_iUnion.mpr ⟨⟨x, hxt⟩, ?_⟩
      rw [hJ x]
      exact ⟨hWN x (mem_image_of_mem Subtype.val hx), hz.2⟩
  exact ⟨P0, B0, hP0, hB0, hP0s.trans (hunion P R hPs),
    hB0s.trans (hunion B (frontier R) hBs)⟩

private theorem complete_finite_source_clip
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S : Set E} {f : E → F}
    (hf : FinitePiecewiseAffineOn f S)
    (K : SimplicialComplex ℝ F) (hK : K.faces.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧ T.space = S ∩ f ⁻¹' K.space := by
  classical
  let : Finite K.faces := hK.to_subtype
  have hpiece (s : K.faces) : ∃ T : SimplicialComplex ℝ E,
      T.faces.Finite ∧ T.space = S ∩ f ⁻¹' convexHull ℝ (s.val : Set F) := by
    obtain ⟨cuts, hcuts⟩ := s.val.exists_affine_halfspaces_convexHull (K.indep s.property)
    obtain ⟨T, hT, hTs⟩ := hf.exists_finite_halfspace_preimage cuts
    refine ⟨T, hT, hTs.trans ?_⟩
    rw [hcuts]
    rfl
  choose T hT hTs using hpiece
  obtain ⟨L, hL, hLs, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion T hT
  refine ⟨L, hL, hLs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp hz
    rw [hTs s] at hs
    exact ⟨hs.1, K.convexHull_subset_space s.property hs.2⟩
  · intro hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz.2
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, (hTs ⟨s, hs⟩).symm ▸ ⟨hz.1, hzs⟩⟩

open Classical in
/-- Construct the single original model for the signed tube, retaining
global separation and the entire source clip of every actual finite
parameterized mark. The original region and its old frontier become
full marks without a domain assumption on their intersection with C.
See Dehn039b and signed-tube Step B.2, Hudson pp.12--19. -/
theorem exists_original_signed_tube_model
    {X ι κ : Type*} [TopologicalSpace X] [T2Space X] [Finite κ]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} (he : PLDomain e R)
    {A O : Set X} (hA : IsCompact A) (hne : A.Nonempty)
    (hO : IsOpen O) (hAO : A ⊆ O)
    (E : κ → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]
    (P : ∀ i, SimplicialComplex ℝ (E i)) (hP : ∀ i, (P i).faces.Finite)
    (f : ∀ i, E i → X) (hf : ∀ i, PolyhedralPLInCharts e (f i) (P i).space) :
    ∃ (s : Finset A) (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (M : Sum Bool κ → SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (T : ∀ i, SimplicialComplex ℝ (E i)),
      IsCompact C ∧ A ⊆ interior C ∧ C ⊆ O ∧ Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧
      (∀ i, M i ≤ K ∧ (M i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces) ∧
      K.space = F '' C ∧
      (M (.inl false)).space = F '' (C ∩ R) ∧
      (M (.inl true)).space = F '' (C ∩ frontier R) ∧
      (∀ i, (M (.inr i)).space = F '' (C ∩ (f i '' (P i).space))) ∧
      (∀ i, (T i).faces.Finite ∧ (T i).space = (P i).space ∩ (f i) ⁻¹' C ∧
        FinitePiecewiseAffineOn (F ∘ f i) (T i).space ∧
        (F ∘ f i) '' (T i).space = (M (.inr i)).space) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, c, Q, F, _, hQe, hAQ, hFc, hF, hproj, hsep⟩ :=
    OpenPartialHomeomorph.exists_locallyPL_graph_separating_compact_core
      e he.compatible he.cover hA hO hAO
  let V : Set X := ⋃ i, interior (Q i)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_interior)
  have hVQ : V ⊆ ⋃ i, Q i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, interior_subset hxi⟩
  have hVO : V ⊆ O := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVQ hx)
    exact (hQe i hxi).2
  have hinj : InjOn F V := fun x hx _ _ hxy => hsep x (hVQ hx) _ hxy
  obtain ⟨C, K0, H0, hC, hAC, hCV, hK0, _, hHF⟩ :=
    OpenPartialHomeomorph.exists_compact_finitePL_image_neighborhood
      e F hFc he.cover hF hA hV hAQ hinj
  have hseparate : ∀ x ∈ C, ∀ y : X, F x = F y → x = y :=
    fun x hx => hsep x (hVQ (hCV hx))
  have hprojections (x : X) (hx : x ∈ C) :
      ∃ (i : ι) (U : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen U ∧ x ∈ U ∧ U ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) U := by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCV hx)
    let a : (s → ℝ × V3) →ᴬ[ℝ] V3 :=
      ((ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
    exact ⟨c i, interior (Q i), a, isOpen_interior, hxi,
      fun y hy => (hQe i (interior_subset hy)).1,
      fun y hy => congrArg Prod.snd (hproj i (interior_subset hy))⟩
  obtain ⟨x0, hx0⟩ := hne
  let z0 : C := ⟨x0, interior_subset (hAC hx0)⟩
  obtain ⟨g, hgc, hg, hgPL⟩ :=
    exists_polyhedral_PL_model_inverse e K0 hK0 H0 F (Subset.refl C) z0 hHF hprojections
  have hK0s : K0.space = F '' C := by
    apply Subset.antisymm
    · intro z hz
      refine ⟨H0.symm ⟨z, hz⟩, (H0.symm ⟨z, hz⟩).property, ?_⟩
      exact (hHF (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hHF ⟨x, hx⟩]
      exact (H0 ⟨x, hx⟩).property
  have hFmem (x : X) : F x ∈ K0.space ↔ x ∈ C := by
    rw [hK0s]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hseparate y hy x hyx ▸ hy
    · exact fun hx => ⟨x, hx, rfl⟩
  obtain ⟨P0, B0, hP0, hB0, hP0s, hB0s⟩ :=
    original_region_traces he K0 hK0 hgPL
  have htrace (Z : Set X) : K0.space ∩ (fun z => (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · intro hz
      refine ⟨g z, ⟨(g z).property, hz.2⟩, ?_⟩
      have h := congrArg F (hg ⟨z, hz.1⟩)
      exact h.trans ((hHF (H0.symm ⟨z, hz.1⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz.1⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK := (hFmem x).mpr hx.1
      refine ⟨hxK, ?_⟩
      have h := hg (H0 ⟨x, hx.1⟩)
      have hgFx : (g (F x) : X) = x := by
        simpa only [hHF, H0.symm_apply_apply] using h
      change (g (F x) : X) ∈ Z
      rw [hgFx]
      exact hx.2
  have hmarks (i : κ) : ∃ (T : SimplicialComplex ℝ (E i))
      (J : SimplicialComplex ℝ (s → ℝ × V3)),
      T.faces.Finite ∧ T.space = (P i).space ∩ (f i) ⁻¹' C ∧
      FinitePiecewiseAffineOn (F ∘ f i) T.space ∧ J.faces.Finite ∧
      J.space = (F ∘ f i) '' T.space ∧ J.space = F '' (C ∩ (f i '' (P i).space)) := by
    have hcoords := (hf i).finitePiecewiseAffineOn_comp (P i) (hP i) hF
    obtain ⟨T, hT, hTs⟩ := complete_finite_source_clip hcoords K0 hK0
    have hTs' : T.space = (P i).space ∩ (f i) ⁻¹' C := by
      rw [hTs]
      ext z
      exact and_congr_right fun _ => hFmem (f i z)
    have hTsub : T.space ⊆ (P i).space := hTs'.subset.trans inter_subset_left
    have hFT := hcoords.restrict T hT hTsub
    obtain ⟨J, hJ, hJs⟩ := hFT.exists_finite_triangulation_image
    refine ⟨T, J, hT, hTs', hFT, hJ, hJs, hJs.trans ?_⟩
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hTs'] at hy
      exact ⟨f i y, ⟨hy.2, ⟨y, hy.1, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, y, hy, hyx⟩, hFx⟩
      have hyC : f i y ∈ C := hyx.symm ▸ hxC
      refine ⟨y, hTs'.symm ▸ ⟨hy, hyC⟩, ?_⟩
      exact (congrArg F hyx).trans hFx
  choose T J hT hTs hFT hJ hJs hJimage using hmarks
  let marks : Sum Bool κ → SimplicialComplex ℝ (s → ℝ × V3) :=
    Sum.elim (fun b => if b then B0 else P0) J
  have hmarksfin : ∀ i, (marks i).faces.Finite := by
    intro i
    rcases i with b | i
    · cases b <;> assumption
    · exact hJ i
  have hmarkssub : ∀ i, (marks i).space ⊆ K0.space := by
    intro i
    rcases i with b | i
    · cases b
      · change P0.space ⊆ K0.space
        exact hP0s.subset.trans inter_subset_left
      · change B0.space ⊆ K0.space
        exact hB0s.subset.trans inter_subset_left
    · change (J i).space ⊆ K0.space
      rw [hJimage, hK0s]
      exact image_mono inter_subset_left
  obtain ⟨K, M, hK, hKK0, hM⟩ :=
    K0.exists_subdivision_with_finite_full_polyhedra hK0 marks hmarksfin hmarkssub
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  refine ⟨s, F, C, K, M, H, g, T, hC, hAC, hCV.trans hVO, hFc, hF,
    hseparate, hK, ?_, hKK0.space_eq.trans hK0s, ?_, ?_, ?_, ?_, hHF,
    hKK0.space_eq.symm ▸ hgc, ?_, hKK0.space_eq.symm ▸ hgPL, hprojections⟩
  · exact fun i => ⟨(hM i).1, hK.subset (hM i).1, (hM i).2.2⟩
  · exact (hM (.inl false)).2.1.trans (hP0s.trans (htrace R))
  · exact (hM (.inl true)).2.1.trans (hB0s.trans (htrace (frontier R)))
  · exact fun i => (hM (.inr i)).2.1.trans (hJimage i)
  · exact fun i => ⟨hT i, hTs i, hFT i, (hJs i).symm.trans (hM (.inr i)).2.1.symm⟩
  · exact fun z => hg ⟨z, hKK0.space_eq.subset z.property⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.MarkedModel
section
set_option maxHeartbeats 1200000
/-!
# The marked common model of an actual ordinary interval

The three source marks are the two constructed finite branches and the
selected interval component. One separating graph model retains their
entire source clips. Its refinement places a complete compatible crossing
chart on every closed star along the selected physical interval.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Actual finite branches, separating graph model, complete clips, and
whole crossing-chart stars for one selected ordinary interval. -/
structure OrdinaryIntervalMarkedModel {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (i : old.Index) where
  mate_ne : old.mate i ≠ i
  source : Fin 3 → SimplicialComplex ℝ V2
  source_finite : ∀ j, (source j).faces.Finite
  source_subset : ∀ j, (source j).space ⊆ D2
  source_PL : ∀ j, PolyhedralPLInCharts e f (source j).space
  selected_source : (source 2).space = old.pieces i
  left_contains : old.pieces i ⊆ (source 0).space
  right_contains : old.pieces (old.mate i) ⊆ (source 1).space
  disjoint : Disjoint (source 0).space (source 1).space
  left_embedding : IsEmbedding (fun x : (source 0).space ↦ f x)
  right_embedding : IsEmbedding (fun x : (source 1).space ↦ f x)
  left_open : Set D2
  right_open : Set D2
  left_isOpen : IsOpen left_open
  right_isOpen : IsOpen right_open
  left_neighborhood : (Subtype.val : D2 → V2) ⁻¹' old.pieces i ⊆ left_open
  right_neighborhood : (Subtype.val : D2 → V2) ⁻¹' old.pieces (old.mate i) ⊆ right_open
  left_open_subset : Subtype.val '' left_open ⊆ (source 0).space
  right_open_subset : Subtype.val '' right_open ⊆ (source 1).space
  target : Set X
  target_open : IsOpen target
  target_contains : f '' old.pieces i ⊆ target
  full_preimage : ∀ x ∈ D2, f x ∈ target → x ∈ (source 0).space ∪ (source 1).space
  intersection : target ∩ (f '' (source 0).space ∩ f '' (source 1).space) = f '' old.pieces i
  charts : f '' old.pieces i → OpenPartialHomeomorph X V3
  chart_point : ∀ y, (y : X) ∈ (charts y).source
  chart_subset : ∀ y, (charts y).source ⊆ target
  chart_compatible : ∀ y k, (e k).symm.trans (charts y) ∈ piecewiseAffineGroupoid V3
  chart_left : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 0).space ↔ charts y z 0 = 0 ∧ z ∈ R)
  chart_right : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' (source 1).space ↔ charts y z 1 = 0 ∧ z ∈ R)
  chart_axis : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  chart_region : ∀ y, (charts y).source ⊆ interior R ∨
    ((∀ z ∈ (charts y).source, z ∈ R ↔ 0 ≤ charts y z 2) ∧
      ∀ z ∈ (charts y).source, z ∈ frontier R ↔ charts y z 2 = 0)
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  marks : Sum Bool (Fin 3) → SimplicialComplex ℝ (sample → ℝ × V3)
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  clips : Fin 3 → SimplicialComplex ℝ V2
  core_compact : IsCompact core
  core_neighborhood : f '' old.pieces i ⊆ interior core
  core_subset : core ⊆ target
  graph_continuous : Continuous graph
  graph_PL : ∀ k, LocallyPiecewiseAffineOn (graph ∘ (e k).symm) (e k).target
  graph_separates : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  complex_finite : complex.faces.Finite
  marks_full : ∀ j, marks j ≤ complex ∧ (marks j).faces.Finite ∧
    ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ (marks j).vertices) → t ∈ (marks j).faces
  complex_image : complex.space = graph '' core
  region_image : (marks (.inl false)).space = graph '' (core ∩ R)
  frontier_image : (marks (.inl true)).space = graph '' (core ∩ frontier R)
  marks_image : ∀ j, (marks (.inr j)).space = graph '' (core ∩ (f '' (source j).space))
  clips_data : ∀ j, (clips j).faces.Finite ∧
    (clips j).space = (source j).space ∩ f ⁻¹' core ∧
    FinitePiecewiseAffineOn (graph ∘ f) (clips j).space ∧
    (graph ∘ f) '' (clips j).space = (marks (.inr j)).space
  homeomorph_value : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  inverse_continuous : ContinuousOn inverse complex.space
  inverse_value : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  inverse_PL : PolyhedralPLInCharts e (fun z ↦ (inverse z : X)) complex.space
  local_projections : ∀ x ∈ core, ∃ (k : ι) (V : Set X)
    (a : (sample → ℝ × V3) →ᴬ[ℝ] V3),
    IsOpen V ∧ x ∈ V ∧ V ⊆ (e k).source ∧ EqOn (a ∘ graph) (e k) V
  selected_stars : ∀ p ∈ (marks (.inr 2)).vertices,
    ∃ y : f '' old.pieces i,
      MapsTo (fun z ↦ (inverse z : X)) (complex.closedStar p).space (charts y).source ∧
      (complex.closedStar p).AffineOnFaces (charts y ∘ (fun z ↦ (inverse z : X)))

/-- Construct the full common marked model from the raw ordinary interval data. -/
theorem OrdinaryDoubleCurveModel.nonempty_interval_marked_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    (hball : IsFinitePLBallPair ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    Nonempty (OrdinaryIntervalMarkedModel old i) := by
  classical
  have hne := (old.exists_interval_arc_parameters hf hin hfront i hball).1
  obtain ⟨P, Q, U, V, O, B, hP, hQ, hPD, hQD, hPQ, hU, hV,
      hiU, hmV, hUP, hVQ, hiP, hmQ, hPi, hQi, hPPL, hQPL,
      hO, hAO, hfull, hinter, hB⟩ := old.exists_paired_component_charts hf i hne
  have htri : ∃ S : SimplicialComplex ℝ V2, S.faces.Finite ∧ S.space = old.pieces i := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨S, hS, hSs, _⟩, _⟩, _⟩ := hball
    exact ⟨S, hS, hSs⟩
  obtain ⟨S, hS, hSs⟩ := htri
  let source : Fin 3 → SimplicialComplex ℝ V2 := ![P, Q, S]
  have hsource : ∀ j, (source j).faces.Finite := by
    intro j
    fin_cases j <;> assumption
  have hSD : S.space ⊆ D2 := fun x hx ↦ (old.piece_subset_double i (hSs ▸ hx)).1
  have hsourceD : ∀ j, (source j).space ⊆ D2 := by
    intro j
    fin_cases j <;> assumption
  have hSPL := hf.restrict_finite S hS hSD
  have hsourcePL : ∀ j, PolyhedralPLInCharts e f (source j).space := by
    intro j
    fin_cases j <;> assumption
  have hAc : IsCompact (f '' old.pieces i) :=
    (old.compact i).image_of_continuousOn
      (hf.continuousOn.mono (fun x hx ↦ (old.piece_subset_double i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, hFPL, hsep, hK0,
      hJ, hK0s, hJR, hJF, hJimage, hT, hH0, hgc, hg, hgPL, hproj⟩ :=
    exists_original_signed_tube_model he hAc hAn hO hAO (fun _ : Fin 3 ↦ V2)
      source hsource (fun _ ↦ f) hsourcePL
  have htrace (Z : Set X) :
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' Z = F '' (C ∩ Z) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, ⟨(g z).property, hgz⟩, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxK : F x ∈ K0.space := hK0s.symm ▸ mem_image_of_mem F hx.1
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hx.1⟩)
      change (g (F x) : X) ∈ Z
      rw [hv]
      exact hx.2
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJa : (J (.inr 2)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [hJimage, htrace]
    change F '' (C ∩ (f '' S.space)) = _
    rw [hSs]
  have hJK (j : Sum Bool (Fin 3)) : (J j).space ⊆ K0.space := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hz
    exact K0.convexHull_subset_space ((hJ j).1 ht) hzt
  obtain ⟨K, L, hK, hKK0, hL, hstars⟩ := exists_selected_compatible_chart_stars
    e he.compatible he.cover K0 hK0 hgPL hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr 2) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  refine ⟨{
    mate_ne := hne
    source := source
    source_finite := hsource
    source_subset := hsourceD
    source_PL := hsourcePL
    selected_source := hSs
    left_contains := hiP
    right_contains := hmQ
    disjoint := hPQ
    left_embedding := hPi
    right_embedding := hQi
    left_open := U
    right_open := V
    left_isOpen := hU
    right_isOpen := hV
    left_neighborhood := hiU
    right_neighborhood := hmV
    left_open_subset := hUP
    right_open_subset := hVQ
    target := O
    target_open := hO
    target_contains := hAO
    full_preimage := hfull
    intersection := hinter
    charts := B
    chart_point := fun y ↦ (hB y).1
    chart_subset := fun y ↦ (hB y).2.1
    chart_compatible := fun y ↦ (hB y).2.2.1
    chart_left := fun y ↦ (hB y).2.2.2.1
    chart_right := fun y ↦ (hB y).2.2.2.2.1
    chart_axis := fun y ↦ (hB y).2.2.2.2.2.1
    chart_region := fun y ↦ (hB y).2.2.2.2.2.2
    sample := s
    graph := F
    core := C
    complex := K
    marks := L
    homeomorph := H
    inverse := g
    clips := T
    core_compact := hC
    core_neighborhood := hAC
    core_subset := hCO
    graph_continuous := hFc
    graph_PL := hFPL
    graph_separates := hsep
    complex_finite := hK
    marks_full := fun j ↦ ⟨(hL j).1, hK.subset (hL j).1, (hL j).2.2⟩
    complex_image := hKK0.space_eq.trans hK0s
    region_image := (hL (.inl false)).2.1.trans hJR
    frontier_image := (hL (.inl true)).2.1.trans hJF
    marks_image := fun j ↦ (hL (.inr j)).2.1.trans (hJimage j)
    clips_data := fun j ↦ ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1,
      (hT j).2.2.2.trans (hL (.inr j)).2.1.symm⟩
    homeomorph_value := hH0
    inverse_continuous := hKK0.space_eq.symm ▸ hgc
    inverse_value := fun z ↦ hg ⟨z, hKK0.space_eq.subset z.property⟩
    inverse_PL := hKK0.space_eq.symm ▸ hgPL
    local_projections := hproj
    selected_stars := ?_
  }⟩
  intro p hp
  obtain ⟨q, hq⟩ := hstars p hp
  exact ⟨⟨g q, q.property.2⟩, hq⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeBranchInverse
section
set_option maxHeartbeats 1200000
/-!
# The whole original branch inverses in the retained tube model

Use the same globally separating map and the complete two source clips
from the original marked model. Each entire sheet has one finite PL
inverse, with its original-atlas value retained. These are the inverses
composed with the prescribed tube diagonals in signed-note B.6 and
Dehn039d. See Hudson pp.15--19. No tube or inverse is supplied.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (Fin 2 → ℝ)

/-- Construct both whole clipped branch inverses in the same common
model. The literal original value is the retained model inverse; its
uniqueness uses global separation from every original point.
See signed-tube B.6 and Dehn039d, Hudson pp.15--19. -/
theorem exists_original_signed_tube_branch_inverses
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ P2)
    (M : Fin 2 → SimplicialComplex ℝ E)
    (f : Fin 2 → P2 → X)
    (hinj : ∀ i, InjOn (f i) (P i).space)
    (hclip : ∀ i, (T i).space = (P i).space ∩ (f i) ⁻¹' C)
    (hPL : ∀ i, FinitePiecewiseAffineOn (F ∘ f i) (T i).space)
    (himage : ∀ i, (F ∘ f i) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K) :
    ∃ u : ∀ i : Fin 2, (M i).space ≃ₜ (T i).space,
      (∀ i, (u i).IsFinitePL ∧ (u i).symm.IsFinitePL) ∧
      (∀ i (z : (M i).space), f i (u i z) = (g z : X)) ∧
      (∀ i (z : (M i).space), F (f i (u i z)) = z) ∧
      (∀ i (x : (T i).space), ((u i).symm x : E) = F (f i x)) ∧
      ∀ i (z : (M i).space) (x : P2),
        x ∈ (P i).space → f i x = (g z : X) → x = (u i z : P2) := by
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hfi (i : Fin 2) : InjOn (F ∘ f i) (T i).space := by
    intro x hx y hy hxy
    have hx' := (hclip i).subset hx
    have hy' := (hclip i).subset hy
    exact hinj i hx'.1 hy'.1 (hsep (f i x) hx'.2 (f i y) hxy)
  have hex (i : Fin 2) : ∃ q : (T i).space ≃ₜ (M i).space,
      q.IsFinitePL ∧ ∀ x : (T i).space, (q x : E) = F (f i x) := by
    obtain ⟨q, hq, hval⟩ := (hPL i).exists_homeomorph_image (hfi i)
    let q' := q.trans (Homeomorph.setCongr (himage i))
    refine ⟨q', ?_, hval⟩
    obtain ⟨a, ha, haval⟩ := hq
    exact ⟨a, ha, haval⟩
  choose q hq hval using hex
  let u (i : Fin 2) : (M i).space ≃ₜ (T i).space := (q i).symm
  have hvalue (i : Fin 2) (z : (M i).space) : F (f i (u i z)) = z := by
    rw [← hval i, Homeomorph.apply_symm_apply]
  have horiginal (i : Fin 2) (z : (M i).space) : f i (u i z) = (g z : X) := by
    apply (hsep (g z) (g z).property (f i (u i z)) ?_).symm
    exact (hFg z (SimplicialComplex.space_subset_of_le (hMK i) z.property)).trans
      (hvalue i z).symm
  refine ⟨u, fun i => ⟨(hq i).symm, hq i⟩, horiginal, hvalue, hval, ?_⟩
  intro i z x hx hfx
  exact hinj i hx ((hclip i).subset (u i z).property).1
    (hfx.trans (horiginal i z).symm)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.ModelParameters
section
set_option maxHeartbeats 1200000
/-!
# Exact interval parameters in the original common model

The finite PL image of the selected source interval gives its literal
model parameter. The same model inverse identifies both complete
frontier endpoints, retaining the physical arc at every parameter.
-/

set_option autoImplicit false
open Set Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct the whole model arc and its exact frontier contact from
the original source parameter and the same retained model inverse. -/
theorem exists_model_interval_parameters
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {f : V2 → X} {R : Set X}
    (C : Set X) (K : SimplicialComplex ℝ E) (H : C ≃ₜ K.space)
    (F : X → E) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {S : Set V2} (a : I01 ≃ₜ S) (ha : a.IsFinitePL)
    (hSC : MapsTo f S C) (hf : FinitePiecewiseAffineOn (F ∘ f) S)
    (hi : InjOn f S) (A B : SimplicialComplex ℝ E)
    (hA : A.space = (F ∘ f) '' S)
    (hB : ∀ z ∈ A.space, z ∈ B.space ↔ (g z : X) ∈ frontier R)
    (hboundary : ∀ u : I01, f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1) :
    ∃ b : I01 ≃ₜ A.space, b.IsFinitePL ∧
      (∀ u : I01, (b u : E) = F (f (a u))) ∧
      (∀ u : I01, (g (b u) : X) = f (a u)) ∧
      A.space ∩ B.space = {(b 0 : E), (b 1 : E)} := by
  have hFi : InjOn (F ∘ f) S := by
    intro x hx y hy hxy
    apply hi hx hy
    have hHxy : H ⟨f x, hSC hx⟩ = H ⟨f y, hSC hy⟩ := by
      apply Subtype.ext
      simpa only [hH, Function.comp_apply] using hxy
    exact congrArg Subtype.val (H.injective hHxy)
  obtain ⟨q, hq, hqval⟩ := hf.exists_homeomorph_image hFi
  let q' : S ≃ₜ A.space := q.trans (Homeomorph.setCongr hA.symm)
  have hq' : q'.IsFinitePL := by
    obtain ⟨t, ht, htval⟩ := hq
    exact ⟨t, ht, htval⟩
  let b : I01 ≃ₜ A.space := a.trans q'
  have hbval (u : I01) : (b u : E) = F (f (a u)) := hqval (a u)
  have hbK (u : I01) : (b u : E) ∈ K.space := by
    rw [hbval, ← hH ⟨f (a u), hSC (a u).property⟩]
    exact (H ⟨f (a u), hSC (a u).property⟩).property
  have hgb (u : I01) : (g (b u) : X) = f (a u) := by
    have hh : (⟨(b u : E), hbK u⟩ : K.space) = H ⟨f (a u), hSC (a u).property⟩ :=
      Subtype.ext ((hbval u).trans (hH ⟨f (a u), hSC (a u).property⟩).symm)
    rw [hg ⟨b u, hbK u⟩, hh, H.symm_apply_apply]
  refine ⟨b, ha.trans hq', hbval, hgb, ?_⟩
  ext z
  constructor
  · rintro ⟨hzA, hzB⟩
    let u := b.symm ⟨z, hzA⟩
    have hu : (b u : E) = z := congrArg Subtype.val (b.apply_symm_apply ⟨z, hzA⟩)
    have huF : f (a u) ∈ frontier R := by
      rw [← hgb, hu]
      exact (hB z hzA).mp hzB
    rcases (hboundary u).mp huF with h0 | h1
    · exact Or.inl (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h0))
    · exact Or.inr (hu.symm.trans (congrArg (fun v : I01 ↦ (b v : E)) h1))
  · rintro (rfl | rfl)
    · exact ⟨(b 0).property, (hB _ (b 0).property).mpr
        ((hgb 0).symm ▸ (hboundary 0).mpr (Or.inl rfl))⟩
    · exact ⟨(b 1).property, (hB _ (b 1).property).mpr
        ((hgb 1).symm ▸ (hboundary 1).mpr (Or.inr rfl))⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.ModelArc
section
set_option maxHeartbeats 1200000
/-!
# The selected arc in its constructed marked model

The original model inverse identifies the literal region, frontier and
branch marks. The entire selected source interval remains in its clip,
so its finite PL image supplies the parameter and both frontier ends.
-/

set_option autoImplicit false
open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

omit [T2Space X] in
theorem OrdinaryIntervalMarkedModel.graph_inverse (D : OrdinaryIntervalMarkedModel old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [D.inverse_value ⟨z, hz⟩, ← D.homeomorph_value, D.homeomorph.apply_symm_apply]

omit [T2Space X] in
/-- Every literal marked image has precisely its original inverse trace. -/
theorem OrdinaryIntervalMarkedModel.mem_mark_image (D : OrdinaryIntervalMarkedModel old i)
    {Z : Set X} {L : Set (D.sample → ℝ × V3)}
    (hL : L = D.graph '' (D.core ∩ Z))
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ L ↔ (D.inverse z : X) ∈ Z := by
  rw [hL]
  constructor
  · rintro ⟨x, hx, hval⟩
    have heq := D.graph_separates x hx.1 (D.inverse z)
      (hval.trans (D.graph_inverse z hz).symm)
    exact heq ▸ hx.2
  · intro hx
    exact ⟨D.inverse z, ⟨(D.inverse z).property, hx⟩, D.graph_inverse z hz⟩

omit [T2Space X] in
/-- The whole selected interval is retained in its literal source clip. -/
theorem OrdinaryIntervalMarkedModel.selected_clip (D : OrdinaryIntervalMarkedModel old i) :
    (D.clips 2).space = old.pieces i := by
  rw [(D.clips_data 2).2.1, D.selected_source]
  exact inter_eq_left.mpr (fun x hx ↦ show f x ∈ D.core from
    interior_subset (D.core_neighborhood ⟨x, hx, rfl⟩))

/-- Construct the selected model arc, with its whole original parameter
and exact frontier intersection, from the ordinary interval data. -/
theorem OrdinaryIntervalMarkedModel.exists_arc_parameters
    (D : OrdinaryIntervalMarkedModel old i) (hf : PolyhedralPLInCharts e f D2)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hball : IsFinitePLBallPair ℝ (old.pieces i) (old.pieces i ∩ Q2)) :
    ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space),
      a.IsFinitePL ∧ b.IsFinitePL ∧
      (∀ u : I01, (b u : D.sample → ℝ × V3) = D.graph (f (a u))) ∧
      (∀ u : I01, (D.inverse (b u) : X) = f (a u)) ∧
      (D.marks (.inr 2)).space ∩ (D.marks (.inl true)).space =
        {(b 0 : D.sample → ℝ × V3), (b 1 : D.sample → ℝ × V3)} := by
  obtain ⟨_, a, _, arc, ha, _, _, _, _, _, _, hvals, _, hends, _⟩ :=
    old.exists_interval_arc_parameters hf hin hfront i hball
  have hSC : MapsTo f (old.pieces i) D.core :=
    fun x hx ↦ interior_subset (D.core_neighborhood ⟨x, hx, rfl⟩)
  have hPL : FinitePiecewiseAffineOn (D.graph ∘ f) (old.pieces i) := by
    simpa only [D.selected_clip] using (D.clips_data 2).2.2.1
  have hA : (D.marks (.inr 2)).space = (D.graph ∘ f) '' old.pieces i :=
    (D.clips_data 2).2.2.2.symm.trans
      (congrArg (fun S : Set V2 ↦ (D.graph ∘ f) '' S) D.selected_clip)
  have hB (z : D.sample → ℝ × V3) (hz : z ∈ (D.marks (.inr 2)).space) :
      z ∈ (D.marks (.inl true)).space ↔ (D.inverse z : X) ∈ frontier R :=
    D.mem_mark_image D.frontier_image z
      (SimplicialComplex.space_subset_of_le (D.marks_full (.inr 2)).1 hz)
  have hboundary (u : I01) : f (a u) ∈ frontier R ↔ u = 0 ∨ u = 1 := by
    rw [← (hvals u).1]
    exact hends u
  obtain ⟨b, hb, hbval, hgb, hcontact⟩ := exists_model_interval_parameters D.core D.complex
    D.homeomorph D.graph D.inverse D.homeomorph_value D.inverse_value a ha hSC hPL
      (old.injOn_piece_of_mate_ne i D.mate_ne) (D.marks (.inr 2)) (D.marks (.inl true))
        hA hB hboundary
  exact ⟨a, b, ha, hb, hbval, hgb, hcontact⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.Mathlib.OriginalDiskStarNeighborhood
section
set_option maxHeartbeats 1200000
/-!
# Original open neighborhoods inside marked disk stars

A point in the original interior of the compact model has an actual
ambient open neighborhood contained in its transported closed star.
Its chosen original chart therefore gives a genuine open coordinate
neighborhood in the star image. See rigidity014, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E X V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] [TopologicalSpace X] [TopologicalSpace V]

/-- At an original interior point, the transported finite star
contains an actual ambient open neighborhood. The coordinate image
has interior in its genuine chart model. See rigidity014, section3. -/
theorem exists_original_open_neighborhood_inside_closedStar
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set X} (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpC : (g p : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source) :
    InjOn (fun z => B (g z)) (K.closedStar p).space ∧
      (∃ O : Set X, IsOpen O ∧ (g p : X) ∈ O ∧ O ⊆ B.source ∧
        O ⊆ (fun z => (g z : X)) '' (K.closedStar p).space) ∧
      B (g p) ∈ interior ((fun z => B (g z)) '' (K.closedStar p).space) := by
  obtain ⟨hinj, U, hU, hpU, hUB, hUC⟩ :=
    K.exists_original_open_neighborhood_of_closedStar hK H g hg hp B hsource
  let O := U ∩ interior C
  have hO : IsOpen O := hU.inter isOpen_interior
  have hpO : (g p : X) ∈ O := ⟨hpU, hpC⟩
  have hOB : O ⊆ B.source := fun _ hx => hUB hx.1
  have hOS : O ⊆ (fun z => (g z : X)) '' (K.closedStar p).space :=
    fun _ hx => hUC ⟨hx.1, interior_subset hx.2⟩
  refine ⟨hinj, ⟨O, hO, hpO, hOB, hOS⟩, ?_⟩
  have himage : B '' O ⊆ (fun z => B (g z)) '' (K.closedStar p).space := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hOS hx
    exact ⟨z, hz, congrArg B hzx⟩
  exact interior_maximal himage (B.isOpen_image_of_subset_source hO hOB)
    (mem_image_of_mem B hpO)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Regions.OriginalInteriorStarBall
section
set_option maxHeartbeats 1200000
/-!
# Original interior stars are actual three-ball pairs

The original model inverse and a chart on the complete star give
an actual open coordinate neighborhood inside its image. The
checked interior-star ball theorem applies in that three-dimensional
chart, and the same face-affine embedding transports the whole
link back to the original graph carrier. See Wall013, section 4.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- An actual original interior vertex, complete star chart and
literal finite model construct the star's three-ball pair with
its entire original link as boundary. The graph ambient has no
dimension restriction. See Wall013, section 4, Hudson pp. 58--63. -/
theorem isFinitePLBallPair_original_interior_star
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpR : (g p : X) ∈ interior R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z))) :
    IsFinitePLBallPair V3 (K.closedStar p).space ((K.closedStar p).link p).space := by
  classical
  obtain ⟨hinj, _, hint⟩ :=
    K.exists_original_open_neighborhood_inside_closedStar hK H g hg hp hpR B hsource
  let N := K.closedStar p
  let f : E → V3 := fun z => B (g z)
  have hN : N.faces.Finite := finite_closedStar_faces hK p
  have hpN : p ∈ N.vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hp)⟩
  have hself : N.closedStar p = N := by
    ext s
    change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
      insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
      s ∈ K.faces ∧ insert p s ∈ K.faces
    simp only [Finset.insert_idem]
    tauto
  let J := hface.embeddedImage hinj
  have hJ : J.faces.Finite := hface.embeddedImage_finite hinj hN
  have hpJ : f p ∈ J.vertices := by
    rw [hface.embeddedImage_vertices hinj]
    exact ⟨p, hpN, rfl⟩
  have hJint : f p ∈ interior J.space := by
    rw [hface.embeddedImage_space hinj]
    exact hint
  have hJstar : (J.closedStar (f p)).space = f '' N.space := by
    rw [hface.embeddedImage_closedStar_space hinj hpN, hself]
  have hJlink : (J.link (f p)).space = f '' (N.link p).space :=
    hface.embeddedImage_link_space hinj hpN
  have hball := J.isFinitePLBallPair_closedStar_of_interior hJ hpJ hJint
    (ContinuousLinearEquiv.refl ℝ V3)
  rw [hJstar, hJlink] at hball
  obtain ⟨A, hA, hAval⟩ := (hface.finitePiecewiseAffineOn hN).exists_homeomorph_image hinj
  have hlink : (N.link p).space ⊆ N.space :=
    space_subset_of_le (show N.link p ≤ N from fun _ hs => hs.1)
  apply hball.of_homeomorph hlink A hA
  intro x
  rw [hAval]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    have hyx : y = x := hinj (hlink hy) x.property heq
    exact hyx ▸ hy

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.DualVertexFaceContainment
section
set_option maxHeartbeats 1200000
/-!
# Whole vertex-dual faces remain in original star faces

The maximal original coface in each actual centroid chain contains
the entire fine face and the marked vertex. See Hudson1969,
pp.8--9 and rigidity021, section1.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Every whole simplex of an original vertex dual lies in one
whole original face of its containing vertex star. This retains
the original affine chart formulas. See rigidity021, section1. -/
theorem exists_original_star_face_of_vertex_dual_face
    {p : E} (hp : p ∈ K.vertices) {s : Finset E}
    (hs : s ∈ (K.barycentricDualBlock {p}).faces) :
    ∃ t ∈ (K.closedStar p).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  have hs' : s ∈ (K.barycentricSubdivision.closedStar p).faces := by
    rwa [← K.barycentricDualBlock_singleton_eq_closedStar hp]
  obtain ⟨a, ha, hchain, hsa, hpa⟩ :=
    (K.barycentricSubdivision_closedStar_faces hp s).mp hs'
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have him (i : K.faces) (hi : i ∈ a) : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  refine ⟨m.val, ⟨m.property, ?_⟩, ?_⟩
  · simpa only [Finset.insert_eq_of_mem (hpa m hm)] using m.property
  · apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hsa ▸ hx)
    exact convexHull_mono (him i hi)
      (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexExtremeFaces
section
set_option maxHeartbeats 1200000
/-!
# Extreme faces of simplices and their sections

Affine interpolation exposes any simplex face by a nonnegative
functional. Extremality survives intersection with a section set.
This supplies the edge incidence of Alexander's sections, p. 6;
see M76 derivation 150.
-/

set_option autoImplicit false

open Set

variable {E : Type*}

/-- Intersecting an extreme subset and its ambient set with
the same set preserves extremality. See M76 derivation 150. -/
theorem IsExtreme.inter_set [AddCommGroup E] [Module ℝ E]
    {s t : Set E} (h : IsExtreme ℝ s t) (r : Set E) :
    IsExtreme ℝ (s ∩ r) (t ∩ r) := by
  refine ⟨inter_subset_inter_left _ h.subset, ?_⟩
  intro x hx y hy z hz hseg
  exact ⟨h.left_mem_of_mem_openSegment hx.1 hy.1 hz.1 hseg, hx.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subface of a finite independent simplex is an extreme
subset of its convex hull. See the supporting affine functional
argument in derivation 150, used for Alexander p. 6. -/
theorem AffineIndependent.isExtreme_convexHull_finset_subset [FiniteDimensional ℝ E]
    {s t : Finset E} (hs : AffineIndependent ℝ (fun x : (s : Set E) => (x : E)))
    (hts : t ⊆ s) :
    IsExtreme ℝ (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨a, ha⟩ := hs.exists_continuousAffineMap_eqOn
    (fun v => if v ∈ t then (0 : ℝ) else 1)
  have hn : convexHull ℝ (s : Set E) ⊆ {x | 0 ≤ a x} := by
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage a.toAffineMap)
    intro v hv
    change 0 ≤ a v
    rw [ha hv]
    dsimp only
    split_ifs <;> norm_num
  have hzvertices : (s : Set E) ∩ {v | a v = 0} = (t : Set E) := by
    ext v
    constructor
    · rintro ⟨hvs, hv0⟩
      by_contra hvt
      change v ∉ t at hvt
      change a v = 0 at hv0
      simp only [ha hvs, if_neg hvt, one_ne_zero] at hv0
    · intro hvt
      change v ∈ t at hvt
      refine ⟨hts hvt, ?_⟩
      change a v = 0
      simp only [ha (hts hvt), if_pos hvt]
  have hz : convexHull ℝ (t : Set E) ⊆ {x | a x = 0} := by
    apply convexHull_min _ ((convex_singleton (0 : ℝ)).affine_preimage a.toAffineMap)
    intro v hv
    exact (hzvertices.symm ▸ hv).2
  refine ⟨convexHull_mono hts, ?_⟩
  intro x hx y hy z hzt hseg
  have hx0 : 0 ≤ a x := hn hx
  have hy0 : 0 ≤ a y := hn hy
  have hz0 := hz hzt
  rw [openSegment_eq_image_lineMap] at hseg
  obtain ⟨r, hr, rfl⟩ := hseg
  change a.toAffineMap (AffineMap.lineMap x y r) = 0 at hz0
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hz0
  change r * (a y - a x) + a x = 0 at hz0
  have hAx : a x = 0 := by
    have hmul := mul_nonneg hr.1.le hy0
    nlinarith [hr.2]
  have hxf := s.mem_convexHull_zero_vertices a.toAffineMap
    (fun v hv => hn (subset_convexHull ℝ _ hv)) hx hAx
  change x ∈ convexHull ℝ ((s : Set E) ∩ {v | a v = 0}) at hxf
  rwa [hzvertices] at hxf

namespace Geometry.SimplicialComplex

/-- The intersection of two simplex sections is extreme in
the first section, by the original common-face intersection law.
See Alexander p. 6 and M76 derivation 150. -/
theorem isExtreme_convexHull_section_inter [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (r : Set E) :
    IsExtreme ℝ (convexHull ℝ (s : Set E) ∩ r)
      ((convexHull ℝ (s : Set E) ∩ r) ∩ (convexHull ℝ (t : Set E) ∩ r)) := by
  classical
  have hext := ((K.indep hs).isExtreme_convexHull_finset_subset
    (t := s ∩ t) Finset.inter_subset_left).inter_set r
  have heq : convexHull ℝ ((s ∩ t : Finset E) : Set E) ∩ r =
      (convexHull ℝ (s : Set E) ∩ r) ∩ (convexHull ℝ (t : Set E) ∩ r) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    ext x
    simp only [mem_inter_iff]
    tauto
  exact heq ▸ hext

end Geometry.SimplicialComplex
end
