-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Order.Fin.Tuple
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL048
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL051
import MyMathProject.TopologyPilot.HKPL053

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcJointFamily
section
set_option maxHeartbeats 1200000
/-!
# One prescribed joint map for each original edge

Choose the proved joint construction once per actual two-vertex arc
face. All incident vertices use that same map; only their explicitly
retained coordinate sign correspondences differ.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_signed_tube_joint_family
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0)) :
    let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
    ∃ (G : ∀ s : Edge, signedTubeDiamond ≃ₜ (K.barycentricDualBlock s).space)
      (eta : ∀ (s : Edge) (v : (M arc).vertices), (v : E) ∈ (s : Finset E) → Fin 2 → Bool),
      (∀ s, (G s).IsFinitePL) ∧
      (∀ s, (G s ⟨(0, 0),
        signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
          (s : Finset E).centroid ℝ id) ∧
      ∀ (s : Edge) (v : (M arc).vertices) (hv : (v : E) ∈ (s : Finset E))
        eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔
          (G s x : E) ∈ signedCoordinateSector (K.barycentricDualBlock s).space
            (fun i z => B v (g z) i.castSucc) (eta s v hv) eps delta := by
  classical
  let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
  have hfamily (s : Edge) :
      ∃ G : signedTubeDiamond ≃ₜ (K.barycentricDualBlock s).space,
        G.IsFinitePL ∧
        (G ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
          (s : Finset E).centroid ℝ id ∧
        ∀ (v : (M arc).vertices), (v : E) ∈ (s : Finset E) → ∃ eta : Fin 2 → Bool,
          ∀ eps delta (x : signedTubeDiamond),
            (x : P2) ∈ signedTubeQuarter eps delta ↔
              (G x : E) ∈ signedCoordinateSector (K.barycentricDualBlock s).space
                (fun i z => B v (g z) i.castSucc) eta eps delta := by
    obtain ⟨p, T, G, hG, hps, hquarter, hradius, hsheetMap, hcenter, hcorners,
      hquarterMap, hradiusMap, hregJ, hmiss, harcJ, hlinks, hne, hgeometry, hchange⟩ :=
      exists_original_signed_tube_joint_restrictions hAC hAR hAF S K F hF H hH g hg hgPL
        M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s s.property.1 s.property.2
    refine ⟨G, hG, hcenter, ?_⟩
    intro v hv
    obtain ⟨eta, heta, htransport⟩ := hchange v hv
    refine ⟨eta, ?_⟩
    intro eps delta x
    rw [hquarter]
    exact and_congr Iff.rfl (and_congr
      (htransport 0 eps (G x) (G x).property)
      (htransport 1 delta (G x) (G x).property))
  choose G hG hcenter hincidence using hfamily
  choose eta heta using hincidence
  exact ⟨G, eta, hG, hcenter, heta⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Coverings.Mathlib.IntervalCarrierCoverage
section
set_option maxHeartbeats 1200000
/-!
# Endpoint-preserving paths cover the whole interval carrier

The inverse of the actual interval homeomorphism turns a path with
the prescribed endpoints into a real-valued continuous map attaining
zero and one. Intermediate values give the full carrier equality
used in Wall013, section 3.
-/

set_option autoImplicit false

open Set

namespace Homeomorph

/-- A continuous path in an actual interval carrier which reaches
its two specified endpoints covers the entire carrier. No monotonicity
or affine parameter formula is needed. See Wall013, section 3. -/
theorem surjective_of_interval_endpoints
    {X : Type*} [TopologicalSpace X] (b : Icc (0 : ℝ) 1 ≃ₜ X)
    {f : Icc (0 : ℝ) 1 → X} (hf : Continuous f)
    (hzero : f ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = b ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    (hone : f ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = b ⟨1, ⟨zero_le_one, le_rfl⟩⟩) :
    Function.Surjective f := by
  let g : Icc (0 : ℝ) 1 → ℝ := fun t => b.symm (f t)
  have hg : Continuous g := continuous_subtype_val.comp (b.symm.continuous.comp hf)
  have hgzero : g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := by
    simp only [g, hzero, b.symm_apply_apply]
  have hgone : g ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 1 := by
    simp only [g, hone, b.symm_apply_apply]
  have hcover : Icc (0 : ℝ) 1 ⊆ range g :=
    (isPreconnected_range hg).Icc_subset
      ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, hgzero⟩
      ⟨⟨1, ⟨zero_le_one, le_rfl⟩⟩, hgone⟩
  intro x
  obtain ⟨t, ht⟩ := hcover (b.symm x).property
  exact ⟨t, b.symm.injective (Subtype.ext ht)⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Arcs.Mathlib.OrderedIntervalComplex
section
set_option maxHeartbeats 1200000
/-!
# An ordered edge chain covers the actual interval complex

Choose a simple path in the original finite edge graph between its
two actual interval endpoints. The interval inverse and intermediate
values prove that the path covers the whole carrier. The simplicial
intersection law then shows that every original vertex is one of
the ordered path vertices. See Wall013, section 3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- A finite geometric complex with an actual interval carrier and
marked endpoint vertices has an injective ordered edge chain covering
its entire carrier and all of its vertices. All edges are faces of
that same complex; no replacement triangulation is introduced.
See Wall013, section 3, and Hudson 1969, pp. 9--19. -/
theorem exists_ordered_edge_chain_of_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (b : Icc (0 : ℝ) 1 ≃ₜ K.space)
    (hzero : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ K.vertices)
    (hone : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ K.vertices) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E),
      Function.Injective p ∧
      p 0 = b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      p (Fin.last (n + 1)) = b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ K.faces) ∧
      K.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      K.vertices = range p := by
  classical
  let a : E := b ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let c : E := b ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hac : a ≠ c := by
    intro h
    exact zero_ne_one (congrArg Subtype.val (b.injective (Subtype.ext h)))
  have hrange : range (fun t : Icc (0 : ℝ) 1 => (b t : E)) = K.space := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (b t).property
    · intro hx
      obtain ⟨t, ht⟩ := b.surjective ⟨x, hx⟩
      exact ⟨t, congrArg Subtype.val ht⟩
  have hconn : IsConnected K.space := by
    rw [← hrange]
    exact isConnected_range (continuous_subtype_val.comp b.continuous)
  obtain ⟨w, hw⟩ := (K.connected_edgeGraph_of_isConnected hK hconn).exists_isPath
    ⟨a, hzero⟩ ⟨c, hone⟩
  have hlen : 0 < w.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
    (SimpleGraph.Walk.not_nil_of_ne
      (fun h => hac (congrArg (fun z : K.vertices => (z : E)) h)))
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w.length = n + 1 := ⟨w.length - 1, by omega⟩
  let p : Fin (n + 2) → E := fun i => (w.getVert i.val : E)
  have hpinj : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    apply hw.getVert_injOn (by change i.val ≤ w.length; omega)
      (by change j.val ≤ w.length; omega)
    exact Subtype.ext hij
  have hedge (i : Fin (n + 1)) : {p i.castSucc, p i.succ} ∈ K.faces := by
    have h := (w.adj_getVert_succ (i := i.val) (by omega)).2
    change ({w.getVert i.val, w.getVert (i.val + 1)} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [p, Fin.val_castSucc, Fin.val_succ, Finset.map_insert,
      Finset.map_singleton, Function.Embedding.coe_subtype] using h
  have hinter (i j : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      K.inter_subset_convexHull (hedge i) (hedge j)
  have hp0 : p 0 = a := by
    change (w.getVert 0 : E) = a
    rw [w.getVert_zero]
  have hp1 : p (Fin.last (n + 1)) = c := by
    change (w.getVert (n + 1) : E) = c
    rw [← hn, w.getVert_length]
  let T : Set E := ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ)
  have hpair : IsFinitePLBallPair ℝ T {a, c} := by
    simpa only [hp0, hp1] using isFinitePLBallPair_linear_chain p hpinj hinter
  have hTK : T ⊆ K.space := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact K.convexHull_subset_space (hedge i)
      (by simpa only [Finset.coe_pair, convexHull_pair] using hi)
  obtain ⟨H, _, hH0, hH1⟩ := hpair.exists_unitInterval_chart_with_endpoints hac
  let f : Icc (0 : ℝ) 1 → K.space := fun t => ⟨H t, hTK (H t).property⟩
  have hf : Continuous f :=
    (continuous_subtype_val.comp H.continuous).subtype_mk _
  have hfsurj : Function.Surjective f := b.surjective_of_interval_endpoints hf
    (Subtype.ext hH0) (Subtype.ext hH1)
  have hcover : K.space = T := by
    apply Subset.antisymm _ hTK
    intro x hx
    obtain ⟨t, ht⟩ := hfsurj ⟨x, hx⟩
    have htx : (H t : E) = x := congrArg Subtype.val ht
    exact htx ▸ (H t).property
  refine ⟨n, p, hpinj, hp0, hp1, hedge, hcover, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset (K.vertices_subset_space hx))
    have hxi : x ∈ ({p i.castSucc, p i.succ} : Finset E) :=
      (K.vertex_mem_convexHull_iff hx (hedge i)).mp
        (by simpa only [Finset.coe_pair, convexHull_pair] using hi)
    rcases Finset.mem_insert.mp hxi with h | h
    · exact ⟨i.castSucc, h.symm⟩
    · exact ⟨i.succ, (Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨i, rfl⟩
    exact (w.getVert i.val).property

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Simplicial.Mathlib.EdgeChainFaces
section
set_option maxHeartbeats 1200000
/-!
# The whole original face collection of an edge-chain carrier

An intrinsic-interior point of a face belongs to one of the
covering edge hulls. The original simplicial intersection law
then puts that whole face inside the covering edge. See Wall013,
section 3, and Hudson 1969, pp. 9--10.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- When original edges cover the whole carrier, every original
face is a nonempty subface of one of those exact edges. This
recognizes the entire face collection, with no replacement complex
or ambient dimension bound. See Wall013, section 3. -/
theorem faces_of_edge_chain_cover
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) {n : ℕ} (p : Fin (n + 2) → E)
    (hedge : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ K.faces)
    (hcover : K.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    (s : Finset E) :
    s ∈ K.faces ↔ s.Nonempty ∧ ∃ i : Fin (n + 1), s ⊆ {p i.castSucc, p i.succ} := by
  constructor
  · intro hs
    have hne := K.nonempty_of_mem_faces hs
    obtain ⟨x, hx⟩ := (intrinsicInterior_nonempty (convex_convexHull ℝ (s : Set E))).mpr
      (convexHull_nonempty_iff.mpr hne.to_set)
    have hxK := K.convexHull_subset_space hs (intrinsicInterior_subset hx)
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset hxK)
    refine ⟨hne, i, K.subset_of_mem_intrinsicInterior_face hs (hedge i) hx ?_⟩
    simpa only [Finset.coe_pair, convexHull_pair] using hi
  · rintro ⟨hne, i, hsi⟩
    exact K.down_closed (hedge i) hsi hne

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Simplicial.Mathlib.FullArcEdgeFaces
section
set_option maxHeartbeats 1200000
/-!
# Exact ambient edge incidence of a full original arc

The whole carrier is covered by its ordered original edge path.
Fullness and the simplicial intersection law recognize every ambient
edge between arc vertices as exactly one consecutive pair. See
Wall013, sections 3--4, Hudson 1969, pp. 8--10.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Among distinct vertices of an ordered full arc, the ambient
two-vertex faces are exactly the consecutive pairs. This uses the
whole original carrier, not just a chosen path in its edge graph.
See Wall013, sections 3--4. -/
theorem pair_mem_faces_iff_of_full_edge_chain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (hverts : ∀ i, p i ∈ A.vertices)
    (hedge : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    {i j : Fin (n + 2)} (hne : i ≠ j) :
    {p i, p j} ∈ K.faces ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · intro hs
    have hsA : {p i, p j} ∈ A.faces := hfull _ hs (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hverts i
      · rcases Finset.mem_singleton.mp hx with rfl
        exact hverts j)
    obtain ⟨_, k, hsub⟩ := (A.faces_of_edge_chain_cover p hedge hcover _).mp hsA
    have hi : i = k.castSucc ∨ i = k.succ := by
      have h := hsub (Finset.mem_insert_self (p i) {p j})
      simpa only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] using h
    have hj : j = k.castSucc ∨ j = k.succ := by
      have h := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (p j)))
      simpa only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] using h
    rcases hi with rfl | rfl
    · rcases hj with rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
    · rcases hj with rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
  · rintro (hij | hji)
    · let k : Fin (n + 1) := ⟨i.val, by have hj := j.isLt; omega⟩
      have hi : k.castSucc = i := Fin.ext rfl
      have hj : k.succ = j := Fin.ext hij
      simpa only [hi, hj] using hAK (hedge k)
    · let k : Fin (n + 1) := ⟨j.val, by have hi := i.isLt; omega⟩
      have hj : k.castSucc = j := Fin.ext rfl
      have hi : k.succ = i := Fin.ext hji
      simpa only [hi, hj, Finset.pair_comm (p j) (p i)] using hAK (hedge k)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Arcs.Mathlib.FullArcDualContacts
section
set_option maxHeartbeats 1200000
/-!
# Whole dual-block contacts of the actual full arc chain

All blocks are formed in the same barycentric subdivision. Exact
ambient edge incidence and the dual intersection law give the whole
joint contacts, complete-link containment, nonadjacent disjointness
and pairwise disjoint joint disks. See Wall013, section 4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- The full original arc carrier and its ordered original edges
produce every dual-chain contact and disjointness equation needed
by the finite ball-chain theorem. No contact certificate is supplied.
See Wall013, section 4, Hudson 1969, pp. 8--10, 58--63. -/
theorem full_arc_dual_contacts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (hverts : ∀ i, p i ∈ A.vertices)
    (hedge : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ)) :
    (∀ i : Fin (n + 1),
      (K.barycentricDualBlock {p i.castSucc}).space ∩
          (K.barycentricDualBlock {p i.succ}).space =
        (K.barycentricDualBlock {p i.castSucc, p i.succ}).space) ∧
      (∀ i : Fin (n + 1),
        (K.barycentricDualBlock {p i.castSucc, p i.succ}).space ⊆
            ((K.barycentricDualBlock {p i.castSucc}).link (p i.castSucc)).space ∧
          (K.barycentricDualBlock {p i.castSucc, p i.succ}).space ⊆
            ((K.barycentricDualBlock {p i.succ}).link (p i.succ)).space) ∧
      (∀ i j : Fin (n + 2), i.val + 1 < j.val →
        Disjoint (K.barycentricDualBlock {p i}).space (K.barycentricDualBlock {p j}).space) ∧
      ∀ i j : Fin (n + 1), i ≠ j →
        Disjoint (K.barycentricDualBlock {p i.castSucc, p i.succ}).space
          (K.barycentricDualBlock {p j.castSucc, p j.succ}).space := by
  have hfar (i j : Fin (n + 2)) (hij : i.val + 1 < j.val) :
      Disjoint (K.barycentricDualBlock {p i}).space (K.barycentricDualBlock {p j}).space := by
    have hne : i ≠ j := by intro h; have hv := congrArg Fin.val h; omega
    have hnot : {p i, p j} ∉ K.faces := by
      intro hs
      have h := (K.pair_mem_faces_iff_of_full_edge_chain A hAK hfull p hinj
        hverts hedge hcover hne).mp hs
      omega
    rw [disjoint_iff_inter_eq_empty, K.barycentricDualBlock_space_inter,
      Finset.singleton_union]
    exact K.barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.insert_nonempty _ _) hnot
  have hstrict (a b : E) (hne : a ≠ b) : ({a} : Finset E) ⊂ {a, b} := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), ?_⟩
    intro heq
    have hb : b ∈ ({a} : Finset E) := by rw [heq]; simp
    exact hne (Finset.mem_singleton.mp hb).symm
  have hleft (i : Fin (n + 1)) :
      (K.barycentricDualBlock {p i.castSucc, p i.succ}).space ⊆
        (K.barycentricDualBlock {p i.castSucc}).space :=
    space_subset_of_le (K.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  have hright (i : Fin (n + 1)) :
      (K.barycentricDualBlock {p i.castSucc, p i.succ}).space ⊆
        (K.barycentricDualBlock {p i.succ}).space :=
    space_subset_of_le (K.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  refine ⟨?_, ?_, hfar, ?_⟩
  · intro i
    rw [K.barycentricDualBlock_space_inter, Finset.singleton_union]
  · intro i
    have hne : p i.castSucc ≠ p i.succ := by
      intro h
      have heq := congrArg Fin.val (hinj h)
      change i.val = i.val + 1 at heq
      omega
    constructor
    · simpa only [Finset.centroid_singleton, id_eq] using
        space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset
          (hAK (hverts i.castSucc)) (hstrict _ _ hne))
    · simpa only [Finset.pair_comm (p i.succ) (p i.castSucc),
        Finset.centroid_singleton, id_eq] using
        space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset
          (hAK (hverts i.succ)) (hstrict _ _ hne.symm))
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · have hsep : i.castSucc.val + 1 < j.succ.val := by
        change i.val + 1 < j.val + 1
        exact Nat.add_lt_add_right hij 1
      exact (hfar i.castSucc j.succ hsep).mono (hleft i) (hright j)
    · have hsep : j.castSucc.val + 1 < i.succ.val := by
        change j.val + 1 < i.val + 1
        exact Nat.add_lt_add_right hji 1
      exact ((hfar j.castSucc i.succ hsep).mono (hleft j) (hright i)).symm

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeOrder
section
set_option maxHeartbeats 1200000
/-!
# The original axis parameter and actual signed-tube joints

Order the whole marked arc in the single retained model. Its actual
interval inverse orders every vertex and every joint barycenter, while
the full marks give all dual contacts and old-frontier avoidance.
No slab times or block contact certificates are supplied. These are
the domains of the once-prescribed maps in signed-tube B.5, Dehn039d,
Hudson pp.15--19,58--63. The product map is a subsequent construction.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "I" => Icc (0 : ℝ) 1

open Classical in
/-- The same original marked arc determines all vertex and joint times,
with exact original parameter values, whole dual contacts and old-frontier
avoidance. In particular the last time is one, after the last joint.
See signed-tube B.5 and Dehn039d. -/
theorem exists_original_signed_tube_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (hFrK : Fr ≤ K)
    (hfullA : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (hfullFr : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ Fr.vertices) → s ∈ Fr.faces)
    (b : I ≃ₜ A.space)
    (hcontact : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E) (v : Fin (n + 2) → I)
      (t : Fin (n + 3) → I),
      Function.Injective p ∧ StrictMono v ∧ StrictMono t ∧
      v 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      v (Fin.last (n + 1)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      (∀ i, (b (v i) : E) = p i) ∧ A.vertices = range p ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces) ∧
      A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      (∀ i : Fin (n + 1),
        v i.castSucc < t i.castSucc.succ ∧ t i.castSucc.succ < v i.succ ∧
        (b (t i.castSucc.succ) : E) =
          ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id) ∧
      (∀ i : Fin (n + 1),
        (K.barycentricDualBlock {p i.castSucc}).space ∩
            (K.barycentricDualBlock {p i.succ}).space =
          (K.barycentricDualBlock {p i.castSucc, p i.succ}).space) ∧
      (∀ i j : Fin (n + 2), i.val + 1 < j.val →
        Disjoint (K.barycentricDualBlock {p i}).space
          (K.barycentricDualBlock {p j}).space) ∧
      (∀ i j : Fin (n + 1), i ≠ j →
        Disjoint (K.barycentricDualBlock {p i.castSucc, p i.succ}).space
          (K.barycentricDualBlock {p j.castSucc, p j.succ}).space) ∧
      ∀ i : Fin (n + 1),
        Disjoint (K.barycentricDualBlock {p i.castSucc, p i.succ}).space Fr.space ∧
        ∃ q ∈ ({p i.castSucc, p i.succ} : Finset E), q ∉ Fr.vertices := by
  classical
  have hA : A.faces.Finite := (Set.toFinite K.faces).subset hAK
  have hfinite : (A.space ∩ Fr.space).Finite := by
    rw [hcontact]
    exact (finite_singleton _).insert _
  have hzero : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ A.vertices := by
    apply (mem_vertices_of_finite_subcomplex_intersection hAK hFrK hfinite
      (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩).property ?_).1
    exact (hcontact.symm.subset (mem_insert _ _)).2
  have hone : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ A.vertices := by
    apply (mem_vertices_of_finite_subcomplex_intersection hAK hFrK hfinite
      (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩).property ?_).1
    exact (hcontact.symm.subset (mem_insert_of_mem _ (mem_singleton _))).2
  obtain ⟨n, p, hp, hp0, hp1, hedge, hcover, hvertices⟩ :=
    A.exists_ordered_edge_chain_of_interval hA b hzero hone
  have hvertex (i : Fin (n + 2)) : p i ∈ A.vertices :=
    hvertices.symm.subset (mem_range_self i)
  have hpoint (i : Fin (n + 2)) : p i ∈ A.space := A.vertices_subset_space (hvertex i)
  have hne (i : Fin (n + 1)) : i.castSucc ≠ i.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hsegments (i j : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
        convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩
          {p j.castSucc, p j.succ}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      A.inter_subset_convexHull (hedge i) (hedge j)
  have hlabels (i : Fin (n + 2)) :
      ∃ j : Fin (n + 1), i = j.castSucc ∨ i = j.succ := by
    by_cases hi : i.val = 0
    · exact ⟨0, Or.inl (Fin.ext hi)⟩
    · exact ⟨⟨i.val - 1, by omega⟩, Or.inr (Fin.ext (by simp; omega))⟩
  have hreal : Function.Injective (fun i : Fin (n + 2) => (i.val : ℝ)) := by
    intro i j hij
    exact Fin.ext (Nat.cast_injective hij)
  have hrealInter (i j : Fin (n + 1)) :
      segment ℝ (i.castSucc.val : ℝ) i.succ.val ∩
        segment ℝ (j.castSucc.val : ℝ) j.succ.val ⊆
          convexHull ℝ (({(i.castSucc.val : ℝ), (i.succ.val : ℝ)} : Set ℝ) ∩
            {(j.castSucc.val : ℝ), (j.succ.val : ℝ)}) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      nat_unit_segments_inter i.val j.val
  have hsource : (⋃ i : Fin (n + 1),
      segment ℝ (i.castSucc.val : ℝ) (i.succ.val : ℝ)) = Icc 0 (n + 1 : ℝ) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      iUnion_nat_unit_segments n
  obtain ⟨f, e, _he, hfv, hef⟩ := exists_finitePL_segment_correspondence
    (fun i : Fin (n + 1) => i.castSucc) (fun i => i.succ) hne hlabels
    (fun i : Fin (n + 2) => (i.val : ℝ)) p hreal hp hrealInter hsegments
  let Emap : Icc (0 : ℝ) (n + 1) ≃ₜ A.space :=
    (Homeomorph.setCongr hsource.symm).trans (e.trans (Homeomorph.setCongr hcover.symm))
  have hbound (i : Fin (n + 2)) : (i.val : ℝ) ∈ Icc 0 (n + 1 : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    exact_mod_cast (show i.val ≤ n + 1 by omega)
  have hE (i : Fin (n + 2)) : (Emap ⟨i.val, hbound i⟩ : E) = p i :=
    (hef _).trans (hfv i)
  let gamma := Emap.trans b.symm
  let v : Fin (n + 2) → I := fun i => b.symm ⟨p i, hpoint i⟩
  have hgamma (i : Fin (n + 2)) : gamma ⟨i.val, hbound i⟩ = v i := by
    apply congrArg b.symm
    exact Subtype.ext (hE i)
  have hv0 : v 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    apply b.injective
    exact Subtype.ext ((congrArg Subtype.val (b.apply_symm_apply _)).trans hp0)
  have hv1 : v (Fin.last (n + 1)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    apply b.injective
    exact Subtype.ext ((congrArg Subtype.val (b.apply_symm_apply _)).trans hp1)
  let : Fact ((0 : ℝ) ≤ n + 1) := ⟨by positivity⟩
  have hgamma0 : gamma ⊥ = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by
    convert (hgamma 0).trans hv0 using 1
    congr 1
    apply Subtype.ext
    simp
  have hgamma1 : gamma ⊤ = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    convert (hgamma (Fin.last (n + 1))).trans hv1 using 1
    congr 1
    apply Subtype.ext
    simp
  have hgammaMono : StrictMono gamma :=
    gamma.continuous.strictMono_of_inj_boundedOrder
      (by rw [hgamma0, hgamma1]; exact zero_le_one) gamma.injective
  have hv : StrictMono v := by
    intro i j hij
    rw [← hgamma i, ← hgamma j]
    apply hgammaMono
    change (i.val : ℝ) < j.val
    exact_mod_cast hij
  have hval (i : Fin (n + 2)) : (b (v i) : E) = p i :=
    congrArg Subtype.val (b.apply_symm_apply _)
  have hsegA (i : Fin (n + 1)) :
      segment ℝ (p i.castSucc) (p i.succ) ⊆ A.space := by
    simpa only [Finset.coe_pair, convexHull_pair] using A.convexHull_subset_space (hedge i)
  let line (i : Fin (n + 1)) : I → A.space := fun x =>
    ⟨AffineMap.lineMap (p i.castSucc) (p i.succ) (x : ℝ),
      hsegA i (lineMap_mem_segment ℝ _ _ x.property)⟩
  have hlinec (i : Fin (n + 1)) : Continuous (line i) :=
    ((ContinuousAffineMap.lineMap (p i.castSucc) (p i.succ)).continuous.comp
      continuous_subtype_val).subtype_mk _
  have hlinei (i : Fin (n + 1)) : Function.Injective (line i) := by
    intro x y hxy
    exact Subtype.ext ((AffineMap.lineMap_injective ℝ (hp.ne (hne i)))
      (congrArg Subtype.val hxy))
  have hl0 (i : Fin (n + 1)) : line i ⊥ = b (v i.castSucc) := by
    apply Subtype.ext
    rw [hval]
    exact AffineMap.lineMap_apply_zero _ _
  have hl1 (i : Fin (n + 1)) : line i ⊤ = b (v i.succ) := by
    apply Subtype.ext
    rw [hval]
    exact AffineMap.lineMap_apply_one _ _
  have hlineMono (i : Fin (n + 1)) : StrictMono (b.symm ∘ line i) := by
    apply (b.symm.continuous.comp (hlinec i)).strictMono_of_inj_boundedOrder
      _ (b.symm.injective.comp (hlinei i))
    simp only [Function.comp_apply, hl0, hl1, b.symm_apply_apply]
    exact (hv Fin.castSucc_lt_succ).le
  let middle : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let mu : Fin (n + 1) → I := fun i => b.symm (line i middle)
  have hmu (i : Fin (n + 1)) : v i.castSucc < mu i ∧ mu i < v i.succ := by
    have hlo := hlineMono i (a := ⊥) (b := middle)
      (show (⊥ : I) < middle by change (0 : ℝ) < 1 / 2; norm_num)
    have hhi := hlineMono i (a := middle) (b := ⊤)
      (show middle < (⊤ : I) by change (1 / 2 : ℝ) < 1; norm_num)
    simpa only [Function.comp_apply, hl0, hl1, b.symm_apply_apply, mu] using And.intro hlo hhi
  have hmuMono : StrictMono mu := by
    intro i j hij
    exact ((hmu i).2.trans_le (hv.monotone
      (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; omega))).trans (hmu j).1
  have hmu0 (i : Fin (n + 1)) : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < mu i := by
    rw [← hv0]
    exact (hv.monotone (Fin.zero_le _)).trans_lt (hmu i).1
  have hmu1 (i : Fin (n + 1)) : mu i < (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I) := by
    rw [← hv1]
    exact (hmu i).2.trans_le (hv.monotone (Fin.le_last _))
  let tail : Fin (n + 2) → I := Fin.snoc mu ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have htail : StrictMono tail := by
    change StrictMono (Fin.snoc mu (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I))
    rw [← Fin.insertNth_last', Fin.strictMono_insertNth_iff]
    exact ⟨hmuMono, fun i _ => hmu1 i, fun i hi => False.elim
      (not_le_of_gt (Fin.castSucc_lt_last i) hi)⟩
  have htail0 (i : Fin (n + 2)) : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < tail i := by
    induction i using Fin.lastCases with
    | last =>
      simpa only [tail, Fin.snoc_last] using
        (show (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) < ⟨1, ⟨zero_le_one, le_rfl⟩⟩
          from zero_lt_one)
    | cast i => simpa only [tail, Fin.snoc_castSucc] using hmu0 i
  let t : Fin (n + 3) → I := Fin.cons ⟨0, ⟨le_rfl, zero_le_one⟩⟩ tail
  have ht : StrictMono t := Fin.strictMono_cons.mpr ⟨htail0, htail⟩
  have ht0 : t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := Fin.cons_zero _ _
  have ht1 : t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by
    change Fin.cons (α := fun _ => I) _ tail _ = _
    rw [show Fin.last (n + 2) = (Fin.last (n + 1)).succ from Fin.ext (by simp)]
    rw [Fin.cons_succ]
    exact Fin.snoc_last _ _
  have htm (i : Fin (n + 1)) : t i.castSucc.succ = mu i := by
    simp only [t, tail, Fin.cons_succ, Fin.snoc_castSucc]
  have hmid (i : Fin (n + 1)) : (b (mu i) : E) =
      ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id := by
    rw [show (b (mu i) : E) = (line i middle : E) from
      congrArg Subtype.val (b.apply_symm_apply _)]
    change AffineMap.lineMap (p i.castSucc) (p i.succ) (1 / 2 : ℝ) = _
    simp only [Finset.centroid_pair, AffineMap.lineMap_apply, one_div, id_eq]
  obtain ⟨hjoint, _hlinks, hfar, hdisjoint⟩ :=
    K.full_arc_dual_contacts A hAK hfullA p hp hvertex hedge hcover
  refine ⟨n, p, v, t, hp, hv, ht, hv0, hv1, ht0, ht1, hval, hvertices,
    hedge, hcover, ?_, hjoint, hfar, hdisjoint, ?_⟩
  · intro i
    rw [htm]
    exact ⟨(hmu i).1, (hmu i).2, hmid i⟩
  · intro i
    apply K.arc_edge_dual_disjoint_boundary A Fr hAK hFrK hfullFr hfinite (hedge i)
    exact Finset.card_pair (hp.ne (hne i))

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricBoundaryFacetInterval
section
set_option maxHeartbeats 1200000
/-!
# The one-coface interval at an actual boundary facet

Retain the edge centroid as one endpoint and the sole full-coface
centroid as the other. Its link contains only the latter point.
See Hudson 1969, pp.8--9, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- A boundary facet with one full coface has its literal centroid
segment as dual block. The whole endpoint pair and the one-point
centroid link are retained. See Hudson pp.58--63 and derivation351. -/
theorem barycentricDualBlock_of_single_coface
    {n : ℕ} (hcard : ∀ v ∈ K.faces, v.card ≤ n + 1)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hscard : s.card = n) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (hcofaces : ∀ v ∈ K.faces, s ⊆ v → v.card = n + 1 → v = t) :
    (K.barycentricDualBlock s).space = segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∧
      IsFinitePLBallPair ℝ (K.barycentricDualBlock s).space
        {s.centroid ℝ id, t.centroid ℝ id} ∧
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id} := by
  classical
  let c : Finset E → E := fun v => v.centroid ℝ id
  have hcinj {v w : Finset E} (hv : v ∈ K.faces) (hw : w ∈ K.faces)
      (he : c v = c w) : v = w := by
    have h : (⟨v, hv⟩ : K.faces) = ⟨w, hw⟩ := K.faceCentroid_injective he
    exact congrArg Subtype.val h
  have hne : c s ≠ c t := by
    intro he
    have hst' := hcinj hs ht he
    rw [hst'] at hscard
    omega
  have hedge : ({c s, c t} : Finset E) ∈ (K.barycentricDualBlock s).faces := by
    refine ⟨?_, ?_⟩
    · apply (K.barycentricSubdivision_faces_of_face_chains _).mpr
      refine ⟨{s, t}, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hs
        · exact Finset.mem_singleton.mp hv ▸ ht
      · intro v hv w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · exact Or.inl Subset.rfl
        · exact Or.inl hst
        · exact Or.inr hst
        · exact Or.inl Subset.rfl
      · simp only [Finset.image_insert, Finset.image_singleton]
        rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  have hcarrier : (K.barycentricDualBlock s).space = segment ℝ (c s) (c t) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
      rw [← convexHull_pair]
      apply convexHull_mono (s := (a : Set E)) ?_ hxa
      intro y hy
      obtain ⟨v, hv, hsv, hvy⟩ := ha.2 y hy
      by_cases hvs : v = s
      · exact Or.inl (hvy.symm.trans (congrArg c hvs))
      · have hlt := Finset.card_lt_card
          (hsv.ssubset_of_ne (fun he => hvs he.symm))
        have hle := hcard v hv
        have hvt := hcofaces v hv hsv (by omega)
        exact Or.inr (hvy.symm.trans (congrArg c hvt))
    · intro x hx
      apply (K.barycentricDualBlock s).convexHull_subset_space hedge
      simpa only [Finset.coe_pair, convexHull_pair] using hx
  have hball := isFinitePLBallPair_affine_interval
    (show (0 : ℝ) < 1 from zero_lt_one) (ContinuousAffineMap.lineMap (c s) (c t))
    (AffineMap.lineMap_injective ℝ hne).injOn
  have hball' : IsFinitePLBallPair ℝ (segment ℝ (c s) (c t)) {c s, c t} := by
    simpa only [ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using hball
  refine ⟨hcarrier, hcarrier.symm ▸ hball', ?_⟩
  simpa using K.barycentricDualBlock_link_space_of_paired_facet
    hcard hs ht ht hscard htcard htcard hst hst
    (fun v hv hsv hvc => Or.inl (hcofaces v hv hsv hvc))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeAxis
section
set_option maxHeartbeats 1200000
/-!
# The prescribed original axis on every signed-tube slab

The actual ordered arc and its barycenter times determine the complete
axis in every dual block. Restrict the original finite PL parameter to
each resulting time interval. No new parameter, axis map or dual-axis
certificate is supplied. This is the first prescribed map in signed
tube B.5 and Dehn039d, Hudson pp.8--19,58--63.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "I" => Icc (0 : ℝ) 1

open Classical in
/-- The original marked arc gives the exact finite PL axis map on
every slab. Its entire image is the actual ambient dual intersected
with the original arc, and every value is the original parameter.
See signed-tube B.5 and Dehn039d. -/
theorem exists_original_signed_tube_axis_maps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (hFrK : Fr ≤ K)
    (hfullA : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    (hfullFr : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ Fr.vertices) → s ∈ Fr.faces)
    (b : I ≃ₜ A.space) (hb : b.IsFinitePL)
    (hcontact : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ (n : ℕ) (p : Fin (n + 2) → E) (t : Fin (n + 3) → I)
      (hsub : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I),
      Function.Injective p ∧ StrictMono t ∧
      t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩ ∧
      A.vertices = range p ∧
      (∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces) ∧
      A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ) ∧
      (∀ i : Fin (n + 1), (b (t i.castSucc.succ) : E) =
        ({p i.castSucc, p i.succ} : Finset E).centroid ℝ id) ∧
      ∀ i : Fin (n + 2),
        ∃ axis : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ≃ₜ
          ↥((K.barycentricDualBlock {p i}).space ∩ A.space),
          axis.IsFinitePL ∧ ∀ x, (axis x : E) = (b ⟨x, hsub i x.property⟩ : E) := by
  classical
  obtain ⟨n, p, v, t, hp, _hv, ht, hv0, hv1, ht0, ht1, hval, hverts,
    hedge, hcover, hmid, _hjoint, _hfar, _hdisjoint, _havoid⟩ :=
    exists_original_signed_tube_order K A Fr hAK hFrK hfullA hfullFr b hcontact
  have hA : A.faces.Finite := (Set.toFinite K.faces).subset hAK
  let : Fintype A.faces := hA.fintype
  have hvertex (i : Fin (n + 2)) : p i ∈ A.vertices :=
    hverts.symm.subset (mem_range_self i)
  have hne (i : Fin (n + 1)) : p i.castSucc ≠ p i.succ := by
    apply hp.ne
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at hh
    omega
  have hcard : ∀ s ∈ A.faces, s.card ≤ 2 := by
    intro s hs
    obtain ⟨_, i, hsi⟩ := (A.faces_of_edge_chain_cover p hedge hcover s).mp hs
    exact (Finset.card_le_card hsi).trans (by rw [Finset.card_pair (hne i)])
  have hcoface (i : Fin (n + 2)) (s : Finset E) (hs : s ∈ A.faces)
      (hps : {p i} ⊆ s) (hsc : s.card = 2) :
      ∃ j : Fin (n + 1), s = {p j.castSucc, p j.succ} ∧
        (i = j.castSucc ∨ i = j.succ) := by
    obtain ⟨_, j, hsj⟩ := (A.faces_of_edge_chain_cover p hedge hcover s).mp hs
    have he : s = {p j.castSucc, p j.succ} :=
      Finset.eq_of_subset_of_card_le hsj (by rw [hsc, Finset.card_pair (hne j)])
    refine ⟨j, he, ?_⟩
    have hmem := hsj (hps (Finset.mem_singleton_self (p i)))
    simpa only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff] using hmem
  have hp0 : p 0 = (b (t 0) : E) := by
    rw [ht0, ← hv0]
    exact (hval 0).symm
  have hp1 : p (Fin.last (n + 1)) = (b (t (Fin.last (n + 2))) : E) := by
    rw [ht1, ← hv1]
    exact (hval (Fin.last (n + 1))).symm
  let Z (i : Fin (n + 2)) := (K.barycentricDualBlock {p i}).space ∩ A.space
  have hZ (i : Fin (n + 2)) : IsFinitePLBallPair ℝ (Z i)
      {(b (t i.castSucc) : E), (b (t i.succ) : E)} := by
    change IsFinitePLBallPair ℝ ((K.barycentricDualBlock {p i}).space ∩ A.space) _
    rw [K.barycentricDualBlock_space_inter_subcomplex A hAK]
    by_cases hi0 : i = 0
    · subst i
      have hco : ∀ s ∈ A.faces, {p 0} ⊆ s → s.card = 2 →
          s = {p (0 : Fin (n + 1)).castSucc, p (0 : Fin (n + 1)).succ} := by
        intro s hs hps hsc
        obtain ⟨j, rfl, hj⟩ := hcoface 0 s hs hps hsc
        have hj0 : j = 0 := by
          apply Fin.ext
          change j.val = 0
          rcases hj with hj | hj
          · have hv : 0 = j.val := congrArg Fin.val hj
            omega
          · have hv : 0 = j.val + 1 := congrArg Fin.val hj
            omega
        rw [hj0]
      have hball := (A.barycentricDualBlock_of_single_coface hcard (hvertex 0)
        (hedge 0) (Finset.card_singleton _) (Finset.card_pair (hne 0))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) hco).2.1
      simp only [Finset.centroid_singleton, id_eq] at hball
      rw [← (hmid 0).2.2] at hball
      simpa only [hp0, Fin.castSucc_zero] using hball
    by_cases hilast : i = Fin.last (n + 1)
    · subst i
      let j : Fin (n + 1) := Fin.last n
      have hjright : j.succ = Fin.last (n + 1) := Fin.ext (by simp [j])
      have hjtime : j.castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext (by simp [j])
      have hco : ∀ s ∈ A.faces, {p (Fin.last (n + 1))} ⊆ s → s.card = 2 →
          s = {p j.castSucc, p j.succ} := by
        intro s hs hps hsc
        obtain ⟨k, rfl, hk⟩ := hcoface _ s hs hps hsc
        have hkj : k = j := by
          apply Fin.ext
          rcases hk with hk | hk <;> have hv := congrArg Fin.val hk <;>
            simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hv <;>
            have hbnd := k.isLt <;> change k.val = n <;> omega
        rw [hkj]
      have hsubedge : ({p (Fin.last (n + 1))} : Finset E) ⊆
          {p j.castSucc, p j.succ} := by
        rw [← hjright]
        exact Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hball := (A.barycentricDualBlock_of_single_coface hcard (hvertex _)
        (hedge j) (Finset.card_singleton _) (Finset.card_pair (hne j)) hsubedge hco).2.1
      have hlasttime : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
      simpa only [Finset.centroid_singleton, id_eq, hp1, ← (hmid j).2.2, hjtime,
        hlasttime, Set.pair_comm (b (t (Fin.last (n + 2))) : E)] using hball
    · have hiPos : 0 < i.val := by
        by_contra hn
        apply hi0
        apply Fin.ext
        change i.val = 0
        omega
      have hiLast : i.val < n + 1 := by
        by_contra hn
        apply hilast
        apply Fin.ext
        change i.val = n + 1
        have hiBound := i.isLt
        omega
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      let k : Fin (n + 1) := ⟨i.val, hiLast⟩
      have hj : j.succ = i := Fin.ext (by simp [j]; omega)
      have hk : k.castSucc = i := Fin.ext rfl
      have hjtime : j.castSucc.succ = i.castSucc := Fin.ext (by simp [j]; omega)
      have hktime : k.castSucc.succ = i.succ := Fin.ext rfl
      have hco : ∀ s ∈ A.faces, {p i} ⊆ s → s.card = 2 →
          s = {p j.castSucc, p j.succ} ∨ s = {p k.castSucc, p k.succ} := by
        intro s hs hps hsc
        obtain ⟨l, rfl, hl⟩ := hcoface i s hs hps hsc
        rcases hl with hl | hl
        · right
          have hlk : l = k := Fin.ext (congrArg Fin.val hl).symm
          rw [hlk]
        · left
          have hlj : l = j := by
            apply Fin.ext
            have hv := congrArg Fin.val hl
            change i.val = l.val + 1 at hv
            change l.val = i.val - 1
            omega
          rw [hlj]
      have hjk : ({p j.castSucc, p j.succ} : Finset E) ≠ {p k.castSucc, p k.succ} := by
        intro he
        have hmem : p j.castSucc ∈ ({p k.castSucc, p k.succ} : Finset E) :=
          he ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff] at hmem
        rcases hmem with h | h <;> have hv := congrArg Fin.val h <;>
          simp only [Fin.val_castSucc, Fin.val_succ] at hv <;>
          change i.val - 1 = _ at hv <;> dsimp only [k] at hv <;> omega
      have hball := (A.isFinitePLBallPair_barycentricDualBlock_of_paired_facet
        hcard (hvertex i) (hedge j) (hedge k) (Finset.card_singleton _)
        (Finset.card_pair (hne j)) (Finset.card_pair (hne k))
        (Finset.singleton_subset_iff.mpr (by rw [← hj]; simp))
        (Finset.singleton_subset_iff.mpr (by rw [← hk]; simp)) hjk hco).1
      simpa only [← (hmid j).2.2, ← (hmid k).2.2, hjtime, hktime] using hball
  have hsub (i : Fin (n + 2)) : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I :=
    Icc_subset_Icc (t i.castSucc).property.1 (t i.succ).property.2
  refine ⟨n, p, t, hsub, hp, ht, ht0, ht1, hverts, hedge, hcover,
    fun i => (hmid i).2.2, ?_⟩
  intro i
  have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have hends : (b (t i.castSucc) : E) ≠ (b (t i.succ) : E) :=
    fun he => hlt.ne (b.injective (Subtype.ext he))
  obtain ⟨q, _hq, hq0, hq1⟩ := (hZ i).exists_unitInterval_chart_with_endpoints hends
  let inc : Z i → A.space := fun z => ⟨z, z.property.2⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk (fun z => z.property.2)
  let phi : I → ℝ := fun x => (b.symm (inc (q x)) : ℝ)
  have hphi : Continuous phi := continuous_subtype_val.comp
    (b.symm.continuous.comp (hinc.comp q.continuous))
  have hphi0 : phi ⊥ = (t i.castSucc : ℝ) := by
    change (b.symm (inc (q ⊥)) : ℝ) = _
    have he : inc (q ⊥) = b (t i.castSucc) := Subtype.ext hq0
    rw [he, b.symm_apply_apply]
  have hphi1 : phi ⊤ = (t i.succ : ℝ) := by
    change (b.symm (inc (q ⊤)) : ℝ) = _
    have he : inc (q ⊤) = b (t i.succ) := Subtype.ext hq1
    rw [he, b.symm_apply_apply]
  have hphii : Function.Injective phi := by
    intro x y he
    apply q.injective
    have he' := b.symm.injective (Subtype.ext he)
    exact Subtype.ext (show (q x : E) = (q y : E) from
      congrArg (fun z : A.space => (z : E)) he')
  have hmono : StrictMono phi := hphi.strictMono_of_inj_boundedOrder
    (by rw [hphi0, hphi1]; exact hlt.le) hphii
  have himage : range phi = Icc (t i.castSucc : ℝ) (t i.succ : ℝ) := by
    have h := hphi.continuousOn.image_Icc_of_monotoneOn (show (⊥ : I) ≤ ⊤ from bot_le)
      (hmono.monotone.monotoneOn _)
    simpa only [Icc_bot_top, image_univ, hphi0, hphi1] using h
  have hmem (x : I) : (x : ℝ) ∈ Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ↔
      (b x : E) ∈ Z i := by
    rw [← himage]
    constructor
    · rintro ⟨y, hy⟩
      have he : b.symm (inc (q y)) = x := Subtype.ext hy
      have hbval : (q y : E) = (b x : E) := by
        have hv := congrArg b he
        rw [b.apply_symm_apply] at hv
        exact congrArg Subtype.val hv
      exact hbval ▸ (q y).property
    · intro hx
      obtain ⟨y, hy⟩ := q.surjective ⟨b x, hx⟩
      refine ⟨y, ?_⟩
      change (b.symm (inc (q y)) : ℝ) = x
      rw [hy]
      exact congrArg Subtype.val (b.symm_apply_apply x)
  let axis := b.restrictSubsets (hsub i) (show Z i ⊆ A.space from inter_subset_right) hmem
  have hI := isFinitePLBallPair_Icc (show (t i.castSucc : ℝ) < (t i.succ : ℝ) from hlt)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLs, _⟩, _⟩, _⟩ := hI
  exact ⟨axis, hb.restrictSubsets (hsub i) inter_subset_right hmem L hL hLs, fun _ => rfl⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcAxisContacts
section
set_option maxHeartbeats 1200000
/-!
# Recover contacts from the prescribed ordered axis

The axis producer retains its chosen vertices and times. Original vertices in
an ambient dual block identify its vertex label, so the two endpoint labels
can be recovered without choosing a second ordered arc.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

theorem original_vertex_mem_dual_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) (s : Finset E) :
    p ∈ (K.barycentricDualBlock s).space ↔ s ⊆ {p} := by
  classical
  have hpB := K.vertices_subset_barycentricSubdivision_vertices hp
  constructor
  · intro hx
    obtain ⟨f, hf, hpf⟩ := mem_space_iff.mp hx
    have hmem := (K.barycentricSubdivision.vertex_mem_convexHull_iff hpB hf.1).mp hpf
    obtain ⟨t, ht, hst, htp⟩ := hf.2 p hmem
    have hcent : t.centroid ℝ id = ({p} : Finset E).centroid ℝ id := by
      simpa only [Finset.centroid_singleton, id_eq] using htp
    have htEq : t = {p} := congrArg Subtype.val
      (K.faceCentroid_injective (a₁ := ⟨t, ht⟩) (a₂ := ⟨{p}, hp⟩) hcent)
    exact htEq ▸ hst
  · intro hs
    apply (K.barycentricDualBlock s).vertices_subset_space
    exact ⟨hpB, fun x hx => by
      have hxp : x = p := Finset.mem_singleton.mp hx
      subst x
      exact ⟨{p}, hp, hs, Finset.centroid_singleton ℝ id p⟩⟩

local notation "I" => Icc (0 : ℝ) 1

theorem original_axis_endpoint_labels
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K A Fr : SimplicialComplex ℝ E) [Fintype K.faces]
    (hAK : A ≤ K) (hFrK : Fr ≤ K)
    (b : I ≃ₜ A.space)
    (hcontact : A.space ∩ Fr.space =
      {(b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)})
    {n : ℕ} (p : Fin (n + 2) → E) (t : Fin (n + 3) → I)
    (hp : Function.Injective p) (ht : StrictMono t)
    (ht0 : t 0 = ⟨0, ⟨le_rfl, zero_le_one⟩⟩)
    (ht1 : t (Fin.last (n + 2)) = ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
    (hverts : A.vertices = range p)
    (hsub : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ⊆ I)
    (axis : ∀ i : Fin (n + 2), Icc (t i.castSucc : ℝ) (t i.succ : ℝ) ≃ₜ
      ↥((K.barycentricDualBlock {p i}).space ∩ A.space))
    (hkeep : ∀ i x, (axis i x : E) = (b ⟨x, hsub i x.property⟩ : E)) :
    p 0 = (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∧
    p (Fin.last (n + 1)) = (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∧
    ∀ i, p i ∈ Fr.vertices ↔ i = 0 ∨ i = Fin.last (n + 1) := by
  classical
  have hfinite : (A.space ∩ Fr.space).Finite := by
    rw [hcontact]
    exact (finite_singleton _).insert _
  have hzeroFr : (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) ∈ Fr.space :=
    (hcontact.symm.subset (mem_insert _ _)).2
  have honeFr : (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) ∈ Fr.space :=
    (hcontact.symm.subset (mem_insert_of_mem _ (mem_singleton _))).2
  have hzero := mem_vertices_of_finite_subcomplex_intersection hAK hFrK hfinite
    (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩).property hzeroFr
  have hone := mem_vertices_of_finite_subcomplex_intersection hAK hFrK hfinite
    (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩).property honeFr
  have hlower (i : Fin (n + 2)) : (b (t i.castSucc) : E) ∈
      (K.barycentricDualBlock {p i}).space := by
    let x : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) :=
      ⟨t i.castSucc, le_rfl, (ht Fin.castSucc_lt_succ).le⟩
    have hx := (axis i x).property.1
    rwa [hkeep i x] at hx
  have hupper (i : Fin (n + 2)) : (b (t i.succ) : E) ∈
      (K.barycentricDualBlock {p i}).space := by
    let x : Icc (t i.castSucc : ℝ) (t i.succ : ℝ) :=
      ⟨t i.succ, (ht Fin.castSucc_lt_succ).le, le_rfl⟩
    have hx := (axis i x).property.1
    rwa [hkeep i x] at hx
  have hp0 : p 0 = (b ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) := by
    have hx := hlower 0
    rw [Fin.castSucc_zero, ht0] at hx
    have hs := (original_vertex_mem_dual_iff K (hAK hzero.1) {p 0}).mp hx
    exact Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _))
  have hp1 : p (Fin.last (n + 1)) = (b ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) := by
    have hx := hupper (Fin.last (n + 1))
    rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) from Fin.ext rfl, ht1] at hx
    have hs := (original_vertex_mem_dual_iff K (hAK hone.1) {p (Fin.last (n + 1))}).mp hx
    exact Finset.mem_singleton.mp (hs (Finset.mem_singleton_self _))
  refine ⟨hp0, hp1, ?_⟩
  intro i
  constructor
  · intro hi
    have hiA : p i ∈ A.space := A.vertices_subset_space
      (hverts.symm.subset (mem_range_self i))
    have hh := hcontact.subset ⟨hiA, Fr.vertices_subset_space hi⟩
    rw [← hp0, ← hp1] at hh
    rcases hh with hh | hh
    · exact Or.inl (hp hh)
    · exact Or.inr (hp (mem_singleton_iff.mp hh))
  · rintro (rfl | rfl)
    · exact hp0 ▸ hzero.2
    · exact hp1 ▸ hone.2

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedPathFrames
section
set_option maxHeartbeats 1200000
/-!
# Coherent signed frames along an ordered tube

Propagate the two coordinate reflections along a finite edge chain.
At each edge the two incident frames give exactly the same prescribed
joint map after reflection. No cycle compatibility is required.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

theorem signedTubeReindex_assoc (a b c : Bool) :
    signedTubeReindex a (signedTubeReindex b c) =
      signedTubeReindex (signedTubeReindex a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem signedTubeReindex_comm (a b : Bool) :
    signedTubeReindex a b = signedTubeReindex b a := by
  cases a <;> cases b <;> rfl

theorem signedTubeReflection_comp (a b : Fin 2 → Bool) (x : ℝ × ℝ) :
    signedTubeReflection a (signedTubeReflection b x) =
      signedTubeReflection (fun i => signedTubeReindex (a i) (b i)) x := by
  ext
  · cases ha : a 0 <;> cases hb : b 0 <;>
      simp [signedTubeReflection_apply, signedTubeReindex, ha, hb]
  · cases ha : a 1 <;> cases hb : b 1 <;>
      simp [signedTubeReflection_apply, signedTubeReindex, ha, hb]

theorem signedTubeDiamondReflection_comp (a b : Fin 2 → Bool) (x : signedTubeDiamond) :
    signedTubeDiamondReflection a (signedTubeDiamondReflection b x) =
      signedTubeDiamondReflection (fun i => signedTubeReindex (a i) (b i)) x :=
  Subtype.ext (signedTubeReflection_comp a b x)

/-- The same joint parametrization is obtained from the two incident
vertex frames whenever their composed sign labels coincide. -/
theorem signedTubeDiamondReflection_incident_agreement
    {E : Type*} [TopologicalSpace E] {J : Set E}
    (G : signedTubeDiamond ≃ₜ J) (left right frameLeft frameRight : Fin 2 → Bool)
    (h : ∀ i, signedTubeReindex (left i) (frameLeft i) =
      signedTubeReindex (right i) (frameRight i)) (x : signedTubeDiamond) :
    G (signedTubeDiamondReflection left (signedTubeDiamondReflection frameLeft x)) =
      G (signedTubeDiamondReflection right (signedTubeDiamondReflection frameRight x)) := by
  rw [signedTubeDiamondReflection_comp, signedTubeDiamondReflection_comp]
  rw [funext h]

/-- Explicit propagation from a prescribed first frame gives one frame
per vertex and equal composed labels at both ends of every edge. -/
theorem exists_signed_path_frames (n : ℕ)
    (left right : Fin (n + 1) → Fin 2 → Bool) (initial : Fin 2 → Bool) :
    ∃ frame : Fin (n + 2) → Fin 2 → Bool,
      frame 0 = initial ∧ ∀ (e : Fin (n + 1)) (i : Fin 2),
        signedTubeReindex (left e i) (frame e.castSucc i) =
          signedTubeReindex (right e i) (frame e.succ i) := by
  let f : ℕ → Fin 2 → Bool := Nat.rec initial (fun k prev =>
    if hk : k < n + 1 then fun i =>
      signedTubeReindex (right ⟨k, hk⟩ i) (signedTubeReindex (left ⟨k, hk⟩ i) (prev i))
    else prev)
  let frame : Fin (n + 2) → Fin 2 → Bool := fun v => f v.val
  refine ⟨frame, rfl, ?_⟩
  intro e i
  have he : e.val < n + 1 := e.isLt
  change signedTubeReindex (left e i) (f e.val i) =
    signedTubeReindex (right e i) (f (e.val + 1) i)
  simp only [f, Nat.rec_add_one, dif_pos he]
  exact (signedTubeReindex_involutive (right e i) _).symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedPrismChainMap
section
set_option maxHeartbeats 1200000
/-!
# Glue consecutive signed prisms along their entire prescribed ends

Exact joint maps determine all overlap fibers. Nonadjacent target blocks are
disjoint, and adjacent blocks meet in the same joint used by both end maps.
The finite PL union map retains every complete slab.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_prism_chain_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (hcontact : ∀ e : Fin (n + 1), B e.castSucc ∩ B e.succ = J e)
    (hfar : ∀ i j, i.val + 1 < j.val → Disjoint (B i) (B j))
    (hupper : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = G e x)
    (hlower : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = G e x) :
    ∃ H : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ≃ₜ (⋃ i, B i),
      H.IsFinitePL ∧ ∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))),
        (H ⟨x, x.property.1,
          (ht.monotone (Fin.zero_le _)).trans x.property.2.1,
          x.property.2.2.trans (ht.monotone (Fin.le_last _))⟩ : E) = map i x := by
  classical
  let S := fun i : Fin (n + 2) => signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)
  have hordered (i j : Fin (n + 2)) (hij : i < j) :
      (∀ x : S i, (x : P2 × ℝ) ∈ S j ↔ (map i x : E) ∈ B j) ∧
      (∀ x : S j, (x : P2 × ℝ) ∈ S i ↔ (map j x : E) ∈ B i) ∧
      ∀ (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j),
        (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    by_cases hnext : i.val + 1 = j.val
    · obtain ⟨e, hei, hej⟩ : ∃ e : Fin (n + 1), e.castSucc = i ∧ e.succ = j := by
        exact ⟨⟨i.val, by have hj := j.isLt; omega⟩, Fin.ext rfl, Fin.ext hnext⟩
      subst i
      subst j
      have htime : e.castSucc.succ = e.succ.castSucc := Fin.ext rfl
      have hu (x : S e.castSucc) : (map e.castSucc x : E) ∈ J e ↔
          (x : P2 × ℝ).2 = t e.castSucc.succ :=
        signed_prism_end_preimage ⟨(ht Fin.castSucc_lt_succ).le, le_rfl⟩
          (map e.castSucc) (G e) (hupper e) x
      have hl (x : S e.succ) : (map e.succ x : E) ∈ J e ↔
          (x : P2 × ℝ).2 = t e.succ.castSucc :=
        signed_prism_end_preimage ⟨le_rfl, (ht Fin.castSucc_lt_succ).le⟩
          (map e.succ) (G e) (hlower e) x
      refine ⟨?_, ?_, ?_⟩
      · intro x
        have hs : (x : P2 × ℝ) ∈ S e.succ ↔
            (x : P2 × ℝ).2 = t e.castSucc.succ := by
          constructor
          · intro hx
            exact le_antisymm x.property.2.2 (htime ▸ hx.2.1)
          · intro hx
            refine ⟨x.property.1, ?_, ?_⟩
            · rw [hx, htime]
            · rw [hx, htime]
              exact (ht Fin.castSucc_lt_succ).le
        have hb : (map e.castSucc x : E) ∈ B e.succ ↔ (map e.castSucc x : E) ∈ J e := by
          rw [← hcontact]
          exact ⟨fun hx => ⟨(map e.castSucc x).property, hx⟩, fun hx => hx.2⟩
        exact hs.trans ((hu x).symm.trans hb.symm)
      · intro x
        have hs : (x : P2 × ℝ) ∈ S e.castSucc ↔
            (x : P2 × ℝ).2 = t e.succ.castSucc := by
          constructor
          · intro hx
            exact le_antisymm (htime ▸ hx.2.2) x.property.2.1
          · intro hx
            refine ⟨x.property.1, ?_, ?_⟩
            · rw [hx, ← htime]
              exact (ht Fin.castSucc_lt_succ).le
            · rw [hx, htime]
        have hb : (map e.succ x : E) ∈ B e.castSucc ↔ (map e.succ x : E) ∈ J e := by
          rw [← hcontact]
          exact ⟨fun hx => ⟨hx, (map e.succ x).property⟩, fun hx => hx.1⟩
        exact hs.trans ((hl x).symm.trans hb.symm)
      · intro x hi hj
        have hx : x.2 = t e.castSucc.succ := le_antisymm hi.2.2 (htime ▸ hj.2.1)
        let y : signedTubeDiamond := ⟨x.1, hi.1⟩
        have hleft : (⟨x, hi⟩ : S e.castSucc) =
            ⟨(y, t e.castSucc.succ), y.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ :=
          Subtype.ext (Prod.ext rfl hx)
        have hright : (⟨x, hj⟩ : S e.succ) =
            ⟨(y, t e.succ.castSucc), y.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ :=
          Subtype.ext (Prod.ext rfl (hx.trans (congrArg t htime)))
        rw [hleft, hright, hupper, hlower]
    · have hgap : i.val + 1 < j.val := by omega
      have htime : t i.succ < t j.castSucc := ht (by change i.val + 1 < j.val; exact hgap)
      have hmiss (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) : False :=
        (not_lt_of_ge (hi.2.2.trans' hj.2.1)) htime
      have hBmiss := Set.disjoint_left.mp (hfar i j hgap)
      exact ⟨fun x => iff_of_false (hmiss x x.property) (hBmiss (map i x).property),
        fun x => iff_of_false (fun hx => hmiss x hx x.property)
          (fun hx => hBmiss hx (map j x).property),
        fun x hi hj => (hmiss x hi hj).elim⟩
  have hoverlap (i j) (x : S i) : (x : P2 × ℝ) ∈ S j ↔ (map i x : E) ∈ B j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hordered i j hij).1 x
    · exact iff_of_true x.property (map i x).property
    · exact (hordered j i hji).2.1 x
  have hagree (i j) (x : P2 × ℝ) (hi : x ∈ S i) (hj : x ∈ S j) :
      (map i ⟨x, hi⟩ : E) = map j ⟨x, hj⟩ := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (hordered i j hij).2.2 x hi hj
    · rfl
    · exact ((hordered j i hji).2.2 x hj hi).symm
  obtain ⟨H, hH, hkeep⟩ := Homeomorph.exists_iUnion_finitePL S B map hmap hoverlap hagree
  have hSource : (⋃ i, S i) = signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hi.1, (ht.monotone (Fin.zero_le _)).trans hi.2.1,
        hi.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hx
      obtain ⟨i, hi⟩ := ht.monotone.exists_mem_consecutive_Icc hx.2
      exact mem_iUnion.mpr ⟨i, hx.1, hi⟩
  refine ⟨(Homeomorph.setCongr hSource.symm).trans H, hH.setCongr hSource rfl, ?_⟩
  exact hkeep

theorem exists_signed_prism_chain_map_of_incident_frames
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 2) → Set E) (J : Fin (n + 1) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e)
    (hG : ∀ e, (G e).IsFinitePL)
    (left right : Fin (n + 1) → Fin 2 → Bool)
    (initial : Fin 2 → Bool)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (hcontact : ∀ e : Fin (n + 1), B e.castSucc ∩ B e.succ = J e)
    (hfar : ∀ i j, i.val + 1 < j.val → Disjoint (B i) (B j))
    (hupper : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e (signedTubeDiamondReflection (left e) x))
    (hlower : ∀ (e : Fin (n + 1)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e (signedTubeDiamondReflection (right e) x)) :
    ∃ (frame : Fin (n + 2) → Fin 2 → Bool)
      (H : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ≃ₜ (⋃ i, B i)),
      frame 0 = initial ∧ H.IsFinitePL ∧
      ∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))),
        (H ⟨x, x.property.1,
          (ht.monotone (Fin.zero_le _)).trans x.property.2.1,
          x.property.2.2.trans (ht.monotone (Fin.le_last _))⟩ : E) =
          map i (signedTubePrismReparametrization
            (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ) x) := by
  classical
  obtain ⟨frame, hframe0, hframe⟩ := exists_signed_path_frames n left right initial
  let maps := fun i => (signedTubePrismReparametrization
    (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).IsFinitePL :=
    (signedTubePrismReparametrization_isFinitePL
      (signedTubeDiamondReflection_isFinitePL (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e => ((signedTubeDiamondReflection (frame e.castSucc)).trans
    (signedTubeDiamondReflection (left e))).trans (G e)
  have hu (e) (x : signedTubeDiamond) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x := by
    exact hupper e (signedTubeDiamondReflection (frame e.castSucc) x)
  have hl (e) (x : signedTubeDiamond) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (hlower e (signedTubeDiamondReflection (frame e.succ) x)).trans
      (congrArg Subtype.val (signedTubeDiamondReflection_incident_agreement
        (G e) (left e) (right e) (frame e.castSucc) (frame e.succ) (hframe e) x)).symm
  obtain ⟨H, hH, hkeep⟩ := exists_signed_prism_chain_map t ht B J joint maps hmaps
    hcontact hfar hu hl
  exact ⟨frame, H, hframe0, hH, hkeep⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeMap
section
set_option maxHeartbeats 1200000
/-!
# One signed tube on the original ordered arc

Choose the original axis order once and the joint map of every original
edge once. Construct both endpoint blocks and all interior blocks at those
same times, propagate the incident sign frames, and glue the entire prisms.
The resulting tube retains the literal arc parameter and both whole sheets.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1

open Classical in
theorem exists_original_signed_tube_map
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (hregion : ∀ v, (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bArc : I ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL)
    (hcontact : (M arc).space ∩ (M fr).space =
      {(bArc ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E),
        (bArc ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E)}) :
    ∃ tube : ↥(signedTubeDiamond ×ˢ I) ≃ₜ ((M reg).barycentricNeighborhood (M arc)).space,
      tube.IsFinitePL ∧
      (∀ t : I, (tube ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : E) = bArc t) ∧
      (∀ i (x : ↥(signedTubeDiamond ×ˢ I)),
        (x : P2 × ℝ).1 ∈ signedTubeSheet i ↔ (tube x : E) ∈ (M (sheet i)).space) ∧
      ∀ x : ↥(signedTubeDiamond ×ˢ I),
        (tube x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1 := by
  classical
  obtain ⟨n, p, t, hsub, hp, ht, ht0, ht1, hverts, hedge, hcover, hmid, hAxes⟩ :=
    exists_original_signed_tube_axis_maps K (M arc) (M fr) (hMK arc) (hMK fr)
      (hfull arc) (hfull fr) bArc hbArc hcontact
  choose axis hAxisPL hAxis using hAxes
  obtain ⟨hp0, hp1, hlabels⟩ := original_axis_endpoint_labels K (M arc) (M fr)
    (hMK arc) (hMK fr) bArc hcontact p t hp ht ht0 ht1 hverts hsub axis hAxis
  have hvertex (i : Fin (n + 2)) : p i ∈ (M arc).vertices :=
    hverts.symm.subset (mem_range_self i)
  let v : Fin (n + 2) → (M arc).vertices := fun i => ⟨p i, hvertex i⟩
  have hfinite : ((M arc).space ∩ (M fr).space).Finite := by
    rw [hcontact]
    exact (finite_singleton _).insert _
  have hFr (i : Fin (n + 2)) : (g (p i) : X) ∈ frontier R ↔
      i = 0 ∨ i = Fin.last (n + 1) := by
    have hiK := K.vertices_subset_space (hMK arc (hvertex i))
    constructor
    · intro hi
      exact (hlabels i).mp ((mem_vertices_of_finite_subcomplex_intersection
        (hMK arc) (hMK fr) hfinite ((M arc).vertices_subset_space (hvertex i))
          ((hfr _ hiK).mpr hi)).2)
    · intro hi
      exact (hfr _ hiK).mp ((M fr).vertices_subset_space ((hlabels i).mpr hi))
  have hcard (j : Fin (n + 1)) : ({p j.castSucc, p j.succ} : Finset E).card = 2 := by
    apply Finset.card_pair
    intro he
    have hh := congrArg Fin.val (hp he)
    change j.val = j.val + 1 at hh
    omega
  let Edge := {s : Finset E // s ∈ (M arc).faces ∧ s.card = 2}
  let edge : Fin (n + 1) → Edge := fun j => ⟨{p j.castSucc, p j.succ}, hedge j, hcard j⟩
  obtain ⟨G, eta, hG, hcenter, hQ⟩ := exists_original_signed_tube_joint_family
    hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB
  let D := fun i : Fin (n + 2) => ((M reg).barycentricDualBlock {p i}).space
  let J := fun j : Fin (n + 1) => (K.barycentricDualBlock (edge j)).space
  let joint : ∀ j : Fin (n + 1), signedTubeDiamond ≃ₜ J j := fun j => G (edge j)
  let left := fun j : Fin (n + 1) => eta (edge j) (v j.castSucc) (Finset.mem_insert_self _ _)
  let right := fun j : Fin (n + 1) => eta (edge j) (v j.succ)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨hcontacts, hlinks, hfar, hjoints⟩ := K.full_arc_dual_contacts
    (M arc) (hMK arc) (hfull arc) p hp hvertex hedge hcover
  have hDV (i : Fin (n + 2)) : D i ⊆ (K.barycentricDualBlock {p i}).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {p i}).symm.subset.trans
      inter_subset_left
  have hMaps (i : Fin (n + 2)) :
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i,
        map.IsFinitePL ∧
        (∀ (j : Fin (n + 1)), j.castSucc = i → ∀ x : signedTubeDiamond,
          (map ⟨(x, (t i.succ : ℝ)), x.property, (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
            joint j (signedTubeDiamondReflection (left j) x)) ∧
        (∀ (j : Fin (n + 1)), j.succ = i → ∀ x : signedTubeDiamond,
          (map ⟨(x, (t i.castSucc : ℝ)), x.property, le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
            joint j (signedTubeDiamondReflection (right j) x)) ∧
        (∀ u : Icc (t i.castSucc : ℝ) (t i.succ : ℝ),
          (map ⟨((0, 0), u), signedTubeRadius_subset_diamond 0 false
            (left_mem_segment ℝ _ _), u.property⟩ : E) = bArc ⟨u, hsub i u.property⟩) ∧
        (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeSheet k ↔ (map x : E) ∈ (M (sheet k)).space) ∧
        ∀ x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)),
          (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = 0 ∨ (x : P2 × ℝ).2 = 1 := by
    have hmarks := (original_vertex_block_coordinate_marks S K (fun z => (g z : X))
      M hMK reg arc sheet hreg harc hsheet (v i) (B (v i))
      (hB (v i)).1 (hB (v i)).2.2.1 (hB (v i)).2.2.2).1
    have hSheet (map : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i)
        (hmem : ∀ eps delta (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
            (map x : E) ∈ D i ∩ {z | ∀ k : Fin 2,
              if (![eps, delta] k) then 0 ≤ B (v i) (g z) k.castSucc
                else B (v i) (g z) k.castSucc ≤ 0}) :
        ∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))),
          (x : P2 × ℝ).1 ∈ signedTubeSheet k ↔ (map x : E) ∈ (M (sheet k)).space := by
      intro k x
      exact (signed_prism_coordinate_sheet_preimage map
        (fun k z => B (v i) (g z) k.castSucc) hmem k x).trans
          (hmarks k (map x) (map x).property).symm
    have hFoot (map : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) ≃ₜ D i)
        (foot : signedTubeDiamond ≃ₜ ↥((K.barycentricDualBlock {p i}).space ∩ (M fr).space))
        (u : Icc (t i.castSucc : ℝ) (t i.succ : ℝ))
        (hkeep : ∀ x : signedTubeDiamond, (map ⟨(x, u), x.property, u.property⟩ : E) = foot x)
        (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))) :
        (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = u := by
      have hmem : (map x : E) ∈ (M fr).space ↔
          (map x : E) ∈ (K.barycentricDualBlock {p i}).space ∩ (M fr).space :=
        ⟨fun hx => ⟨hDV i (map x).property, hx⟩, fun hx => hx.2⟩
      exact hmem.trans (signed_prism_end_preimage u.property map foot hkeep x)
    by_cases hi0 : i = 0
    · subst i
      obtain ⟨foot, map, hfoot, hmap, hEnd, hAx, hMem⟩ :=
        exists_original_canonical_endpoint_block_map hAC hAR hAF S K F hF H hH g hg hgPL
          M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB
          (edge 0) (hedge 0) (hcard 0) (v 0) (Finset.mem_insert_self _ _)
          (hregion (v 0)) ((hFr 0).mpr (Or.inl rfl)) (joint 0) (hG (edge 0)) (left 0)
          (hQ (edge 0) (v 0) (Finset.mem_insert_self _ _)) (hcenter (edge 0)) bArc hbArc
          (t (0 : Fin (n + 2)).castSucc) (t (0 : Fin (n + 2)).succ)
          (ht Fin.castSucc_lt_succ) (hsub 0) (axis 0) (hAxis 0) true (hmid 0).symm
      refine ⟨map, hmap, ?_, ?_, hAx, hSheet map hMem, ?_⟩
      · intro j hj x
        have hj0 : j = 0 := Fin.ext (congrArg (fun z : Fin (n + 2) => z.val) hj)
        subst j
        exact hEnd true x
      · intro j hj x
        have hh := congrArg Fin.val hj
        change j.val + 1 = 0 at hh
        omega
      · intro x
        have hh := hFoot map foot ⟨t (0 : Fin (n + 2)).castSucc, le_rfl,
          (ht Fin.castSucc_lt_succ).le⟩ (hEnd false) x
        have hmax : (t (0 : Fin (n + 2)).succ : ℝ) < 1 := by
          have hh : (t (0 : Fin (n + 2)).succ : ℝ) < t (Fin.last (n + 2)) :=
            ht (show (0 : Fin (n + 2)).succ < Fin.last (n + 2) from by
            change 1 < n + 2
            omega)
          simpa only [ht1] using hh
        have hne : (x : P2 × ℝ).2 ≠ 1 := (x.property.2.2.trans_lt hmax).ne
        change (map x : E) ∈ (M fr).space ↔ (x : P2 × ℝ).2 = (t 0 : ℝ) at hh
        rw [ht0] at hh
        exact hh.trans ⟨Or.inl, fun hx => hx.resolve_right hne⟩
    by_cases hiLast : i = Fin.last (n + 1)
    · subst i
      let j : Fin (n + 1) := Fin.last n
      have hj : j.succ = Fin.last (n + 1) := Fin.ext rfl
      have hjtime : j.castSucc.succ = (Fin.last (n + 1)).castSucc := Fin.ext rfl
      obtain ⟨foot, map, hfoot, hmap, hEnd, hAx, hMem⟩ :=
        exists_original_canonical_endpoint_block_map hAC hAR hAF S K F hF H hH g hg hgPL
          M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB
          (edge j) (hedge j) (hcard j) (v (Fin.last (n + 1)))
          (by change p (Fin.last (n + 1)) ∈ ({p j.castSucc, p j.succ} : Finset E); rw [← hj]; simp)
          (hregion (v _)) ((hFr _).mpr (Or.inr rfl)) (joint j) (hG (edge j)) (right j)
          (by simpa only [hj] using (hQ (edge j) (v j.succ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          (hcenter (edge j)) bArc hbArc
          (t (Fin.last (n + 1)).castSucc) (t (Fin.last (n + 1)).succ)
          (ht Fin.castSucc_lt_succ) (hsub _) (axis _) (hAxis _) false
          (by simpa only [edge, Bool.false_eq_true, ↓reduceIte, hjtime] using (hmid j).symm)
      refine ⟨map, hmap, ?_, ?_, hAx, hSheet map hMem, ?_⟩
      · intro k hk x
        have hh := congrArg Fin.val hk
        change k.val = n + 1 at hh
        have hklt := k.isLt
        omega
      · intro k hk x
        have hkj : k = j := by
          apply Fin.ext
          have hh := congrArg Fin.val hk
          change k.val + 1 = n + 1 at hh
          change k.val = n
          omega
        subst k
        exact hEnd false x
      · intro x
        have hh := hFoot map foot ⟨t (Fin.last (n + 1)).succ,
          (ht Fin.castSucc_lt_succ).le, le_rfl⟩ (hEnd true) x
        have hmin : 0 < (t (Fin.last (n + 1)).castSucc : ℝ) := by
          have hh : (t 0 : ℝ) < t (Fin.last (n + 1)).castSucc :=
            ht (show (0 : Fin (n + 3)) < (Fin.last (n + 1)).castSucc from by
            change 0 < n + 1
            omega)
          simpa only [ht0] using hh
        have hne : (x : P2 × ℝ).2 ≠ 0 := (hmin.trans_le x.property.2.1).ne'
        change (map x : E) ∈ (M fr).space ↔
          (x : P2 × ℝ).2 = (t (Fin.last (n + 2)) : ℝ) at hh
        rw [ht1] at hh
        exact hh.trans ⟨Or.inr, fun hx => hx.resolve_left hne⟩
    · have hiPos : 0 < i.val := by
        by_contra hn
        apply hi0
        apply Fin.ext
        change i.val = 0
        omega
      have hiBound : i.val < n + 1 := by
        by_contra hn
        apply hiLast
        apply Fin.ext
        change i.val = n + 1
        have hh := i.isLt
        omega
      let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
      let k : Fin (n + 1) := ⟨i.val, hiBound⟩
      have hj : j.succ = i := Fin.ext (by simp [j]; omega)
      have hk : k.castSucc = i := Fin.ext rfl
      have hjtime : j.castSucc.succ = i.castSucc := Fin.ext (by simp [j]; omega)
      have hktime : k.castSucc.succ = i.succ := Fin.ext rfl
      let ends : Bool → Fin (n + 1) := fun side => if side then k else j
      let signs : Bool → Fin 2 → Bool := fun side => if side then left k else right j
      have hvs (side : Bool) : (v i : E) ∈ (edge (ends side) : Finset E) := by
        cases side
        · change p i ∈ ({p j.castSucc, p j.succ} : Finset E)
          rw [← hj]
          simp
        · change p i ∈ ({p k.castSucc, p k.succ} : Finset E)
          rw [← hk]
          simp
      have hQs (side : Bool) : ∀ eps delta (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeQuarter eps delta ↔
            (joint (ends side) x : E) ∈ signedCoordinateSector (J (ends side))
              (fun l z => B (v i) (g z) l.castSucc) (signs side) eps delta := by
        cases side
        · change ∀ eps delta (x : signedTubeDiamond), (x : P2) ∈ signedTubeQuarter eps delta ↔
            (joint j x : E) ∈ signedCoordinateSector (J j)
              (fun l z => B (v i) (g z) l.castSucc) (right j) eps delta
          simpa only [hj] using (hQ (edge j) (v j.succ)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · change ∀ eps delta (x : signedTubeDiamond), (x : P2) ∈ signedTubeQuarter eps delta ↔
            (joint k x : E) ∈ signedCoordinateSector (J k)
              (fun l z => B (v i) (g z) l.castSucc) (left k) eps delta
          simpa only [hk] using
            (hQ (edge k) (v k.castSucc) (Finset.mem_insert_self _ _))
      have hdisj : Disjoint (J j) (J k) := hjoints j k (by
        intro he
        have hh := congrArg Fin.val he
        change i.val - 1 = i.val at hh
        omega)
      obtain ⟨map, hmap, hEnd, hAx, hMem⟩ :=
        exists_original_canonical_interior_block_map hAC hAR hAF S K F hF H hH g hg hgPL
          M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB
          (v i) (fun hx => (hFr i).mp hx |>.elim hi0 hiLast) (hregion (v i))
          (fun side => edge (ends side)) (fun side => hedge (ends side))
          (fun side => hcard (ends side)) hvs hdisj
          (fun side => joint (ends side)) (fun side => hG (edge (ends side))) signs hQs
          (fun side => hcenter (edge (ends side))) bArc hbArc
          (t i.castSucc) (t i.succ) (ht Fin.castSucc_lt_succ) (hsub i) (axis i) (hAxis i)
          (by intro side; cases side
              · simpa only [ends, edge, Bool.false_eq_true, ↓reduceIte, hjtime] using (hmid j).symm
              · simpa only [ends, edge, ↓reduceIte, hktime] using (hmid k).symm)
      refine ⟨map, hmap, ?_, ?_, hAx, hSheet map hMem, ?_⟩
      · intro l hl x
        have hlk : l = k := Fin.ext (congrArg (fun z : Fin (n + 2) => z.val) hl)
        subst l
        exact hEnd true x
      · intro l hl x
        have hlj : l = j := by
          apply Fin.ext
          have hh := congrArg Fin.val hl
          change l.val + 1 = i.val at hh
          change l.val = i.val - 1
          omega
        subst l
        exact hEnd false x
      · intro x
        have hnot : p i ∉ (M fr).vertices := fun hx => ((hlabels i).mp hx).elim hi0 hiLast
        have havoid : (K.barycentricDualBlock {p i}).space ∩ (M fr).space = ∅ := by
          rw [K.barycentricDualBlock_space_inter_subcomplex (M fr) (hMK fr) {p i}]
          exact (M fr).barycentricDualBlock_space_eq_empty_of_not_face
            (Finset.singleton_nonempty _) hnot
        have hmin : 0 < (t i.castSucc : ℝ) := by
          have hh : (t 0 : ℝ) < t i.castSucc := ht (show (0 : Fin (n + 3)) < i.castSucc from hiPos)
          simpa only [ht0] using hh
        have hmax : (t i.succ : ℝ) < 1 := by
          have hh : (t i.succ : ℝ) < t (Fin.last (n + 2)) := ht (show i.succ < Fin.last (n + 2) from by
            change i.val + 1 < n + 2
            omega)
          simpa only [ht1] using hh
        exact iff_of_false
          (fun hx => (havoid.subset ⟨hDV i (map x).property, hx⟩).elim)
          (fun hx => hx.elim (hmin.trans_le x.property.2.1).ne'
            (x.property.2.2.trans_lt hmax).ne)
  choose maps hMapsPL hUpper hLower hMapAxis hMapSheet hMapFrontier using hMaps
  have hJointContact (j : Fin (n + 1)) : D j.castSucc ∩ D j.succ = J j := by
    apply Subset.antisymm
    · intro z hz
      exact (hcontacts j).subset ⟨hDV j.castSucc hz.1, hDV j.succ hz.2⟩
    · intro z hz
      constructor
      · obtain ⟨x, hx⟩ := ((signedTubeDiamondReflection (left j)).trans (joint j)).surjective ⟨z, hz⟩
        have hval := (hUpper j.castSucc j rfl x).trans (congrArg Subtype.val hx)
        have hzD := (maps j.castSucc ⟨(x, (t j.castSucc.succ : ℝ)), x.property,
          (ht Fin.castSucc_lt_succ).le, le_rfl⟩).property
        rwa [hval] at hzD
      · obtain ⟨x, hx⟩ := ((signedTubeDiamondReflection (right j)).trans (joint j)).surjective ⟨z, hz⟩
        have hval := (hLower j.succ j rfl x).trans (congrArg Subtype.val hx)
        have hzD := (maps j.succ ⟨(x, (t j.succ.castSucc : ℝ)), x.property,
          le_rfl, (ht Fin.castSucc_lt_succ).le⟩).property
        rwa [hval] at hzD
  have hDfar (i j : Fin (n + 2)) (hij : i.val + 1 < j.val) : Disjoint (D i) (D j) :=
    (hfar i j hij).mono (hDV i) (hDV j)
  have htr : StrictMono (fun i => (t i : ℝ)) := fun _ _ hij => ht hij
  obtain ⟨frame, tube, hframe0, htube, hKeep⟩ := exists_signed_prism_chain_map_of_incident_frames
    (fun i => (t i : ℝ)) htr D J joint (fun j => hG (edge j)) left right (fun _ => true)
    maps hMapsPL hJointContact hDfar (fun j => hUpper j.castSucc j rfl)
      (fun j => hLower j.succ j rfl)
  have hSource : signedTubeDiamond ×ˢ Icc (t 0 : ℝ) (t (Fin.last (n + 2)) : ℝ) =
      signedTubeDiamond ×ˢ I := by rw [ht0, ht1]
  have hTarget : (⋃ i, D i) = ((M reg).barycentricNeighborhood (M arc)).space := by
    rw [(M reg).barycentricNeighborhood_space_eq_iUnion_dualBlocks, hverts]
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hi⟩
    · intro hz
      obtain ⟨q, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨i, hi⟩
  let result := (Homeomorph.setCongr hSource.symm).trans (tube.trans (Homeomorph.setCongr hTarget))
  have hResult : result.IsFinitePL := htube.setCongr hSource hTarget
  have hKeepResult (i : Fin (n + 2))
      (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ))) :
      (result ⟨x, x.property.1, hsub i x.property.2⟩ : E) =
        maps i (signedTubePrismReparametrization (signedTubeDiamondReflection (frame i))
          (t i.castSucc) (t i.succ) x) := hKeep i x
  have hPiece (u : I) : ∃ i : Fin (n + 2), (u : ℝ) ∈ Icc (t i.castSucc : ℝ) (t i.succ : ℝ) := by
    apply htr.monotone.exists_mem_consecutive_Icc
    simpa only [ht0, ht1] using u.property
  refine ⟨result, hResult, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨i, hi⟩ := hPiece u
    let x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨((0, 0), u), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _), hi⟩
    have hz : signedTubeDiamondReflection (frame i) ⟨(0, 0),
        signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ :=
        Subtype.ext (signedTubeReflection_zero _)
    have hReparam := signedTubePrismReparametrization_center
      (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ) hz ⟨u, hi⟩
    exact (hKeepResult i x).trans ((congrArg (fun z => (maps i z : E)) hReparam).trans
      (hMapAxis i ⟨u, hi⟩))
  · intro k x
    obtain ⟨i, hi⟩ := hPiece ⟨(x : P2 × ℝ).2, x.property.2⟩
    let y : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨x, x.property.1, hi⟩
    let r := signedTubePrismReparametrization (signedTubeDiamondReflection (frame i))
      (t i.castSucc) (t i.succ) y
    have hmem : (x : P2 × ℝ).1 ∈ signedTubeSheet k ↔ (r : P2 × ℝ).1 ∈ signedTubeSheet k :=
      (signedTubeReflection_mem_sheet (frame i) k (x : P2 × ℝ).1).symm
    exact hmem.trans ((hMapSheet i k r).trans (by rw [← hKeepResult i y]))
  · intro x
    obtain ⟨i, hi⟩ := hPiece ⟨(x : P2 × ℝ).2, x.property.2⟩
    let y : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc : ℝ) (t i.succ : ℝ)) :=
      ⟨x, x.property.1, hi⟩
    rw [hKeepResult i y]
    exact hMapFrontier i (signedTubePrismReparametrization
      (signedTubeDiamondReflection (frame i)) (t i.castSucc) (t i.succ) y)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.TubeModel
section
set_option maxHeartbeats 1200000
/-!
# The full original tube of a raw ordinary interval

The selected interval supplies its finite branches, common marked model,
ordered crossing stars and exact arc parameter. Applying the original
finite block assembly therefore constructs a tube from raw ordinary
disk data, including data preserved by actual arc surgery.
-/

set_option autoImplicit false
open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct the actual original marked tube from one interval of the
raw ordinary disk, with no common-model, chart or tube supplier. -/
theorem OrdinaryDoubleCurveModel.exists_interval_tube_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    (hball : IsFinitePLBallPair ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ D : OrdinaryIntervalMarkedModel old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.marks_full j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i)
      (b : I01 ≃ₜ (D.marks (.inr 2)).space)
      (tube : ↥(signedTubeDiamond ×ˢ I01) ≃ₜ
        ((D.marks (.inl false)).barycentricNeighborhood (D.marks (.inr 2))).space),
      a.IsFinitePL ∧ b.IsFinitePL ∧ tube.IsFinitePL ∧
      (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
      (∀ t : I01, (D.inverse (b t) : X) = f (a t)) ∧
      (∀ t : I01, (tube ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = b t) ∧
      (∀ j (x : ↥(signedTubeDiamond ×ˢ I01)),
        (x : (ℝ × ℝ) × ℝ).1 ∈ signedTubeSheet j ↔
          (tube x : D.sample → ℝ × V3) ∈ (D.marks (.inr j.castSucc)).space) ∧
      ∀ x : ↥(signedTubeDiamond ×ˢ I01),
        (tube x : D.sample → ℝ × V3) ∈ (D.marks (.inl true)).space ↔
          (x : (ℝ × ℝ) × ℝ).2 = 0 ∨ (x : (ℝ × ℝ) × ℝ).2 = 1 := by
  classical
  obtain ⟨D⟩ := old.nonempty_interval_marked_model hf he i hball hin hfront
  obtain ⟨a, b, ha, hb, hbval, hgb, hcontact⟩ := D.exists_arc_parameters hf hin hfront hball
  let _ : Fintype D.complex.faces := D.complex_finite.fintype
  let _ (j) : Fintype (D.marks j).faces := (D.marks_full j).2.1.fintype
  have hAR : f '' old.pieces i ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hin (old.piece_subset_double i hx).1
  have hAF : ((f '' old.pieces i) ∩ frontier R).Finite := by
    obtain ⟨p, q, _, hpq⟩ := hball.exists_boundary_eq_pair
    have hfin : (old.pieces i ∩ Q2).Finite := hpq.symm ▸ (Set.toFinite {p, q})
    apply (hfin.image f).subset
    rintro y ⟨⟨x, hx, rfl⟩, hxf⟩
    exact ⟨x, ⟨hx, (hfront x (old.piece_subset_double i hx).1).mp hxf⟩, rfl⟩
  have harc (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
      z ∈ (D.marks (.inr 2)).space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    have h := D.mem_mark_image (D.marks_image 2) z hz
    simpa only [D.selected_source] using h
  choose point hmap hface using fun p : (D.marks (.inr 2)).vertices ↦
    D.selected_stars p p.property
  let B (p : (D.marks (.inr 2)).vertices) := D.charts (point p)
  have hB (p : (D.marks (.inr 2)).vertices) :
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space (B p).source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ B p (D.inverse z)) ∧
      (∀ y ∈ (B p).source, y ∈ f '' old.pieces i ↔
        y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ j : Fin 2, ∀ y ∈ (B p).source,
        y ∈ f '' (D.source j.castSucc).space ↔ y ∈ R ∧ B p y j.castSucc = 0 := by
    refine ⟨hmap p, hface p, D.chart_axis (point p), ?_⟩
    intro j y hy
    fin_cases j
    · exact (D.chart_left (point p) y hy).trans and_comm
    · exact (D.chart_right (point p) y hy).trans and_comm
  obtain ⟨tube, htube, haxis, hsheet, hends⟩ := exists_original_signed_tube_map
    D.core_neighborhood hAR hAF (fun j : Fin 2 ↦ f '' (D.source j.castSucc).space)
    D.complex D.graph D.graph_continuous D.homeomorph D.homeomorph_value
    D.inverse D.inverse_value D.inverse_PL D.marks
    (fun j ↦ (D.marks_full j).1) (fun j ↦ (D.marks_full j).2.2)
    (.inl false) (.inl true) (.inr 2) (fun j : Fin 2 ↦ .inr j.castSucc)
    (D.mem_mark_image D.region_image) (D.mem_mark_image D.frontier_image) harc
    (fun j ↦ D.mem_mark_image (D.marks_image j.castSucc)) B (by
      convert hB using 1
      have hdec : (fun a b : D.sample → ℝ × V3 ↦ Fintype.decidablePiFintype a b) =
          Classical.decEq _ := Subsingleton.elim _ _
      rw [hdec])
    (fun p ↦ D.chart_region (point p)) b hb hcontact
  exact ⟨D, a, b, tube, ha, hb, htube, hbval, hgb, haxis, hsheet, hends⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondSquareCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Square coordinates for the constructed signed diamond

The fixed linear change sends the two square diagonals to the two signed
diameter sheets and leaves the longitudinal tube coordinate unchanged.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem signedTubeQuarter_coordinate_iff (eps delta : Bool) (x : P2) :
    x ∈ signedTubeQuarter eps delta ↔
      0 ≤ (if eps then x.1 else -x.1) ∧ 0 ≤ (if delta then x.2 else -x.2) ∧
        (if eps then x.1 else -x.1) + (if delta then x.2 else -x.2) ≤ 1 := by
  have hpositive (y : P2) : y ∈ signedTubeQuarter true true ↔
      0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 1 := by
    simpa [signedTubeQuarter, signedTubeCorner, TriangleDiskModel.rightTriangle] using
      TriangleDiskModel.mem_right_region_iff y
  have h := signedTubeReflection_mem_quarter ![eps, delta] eps delta x
  cases eps <;> cases delta <;>
    simp only [signedTubeReindex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    rw [← h, hpositive] <;> simp [signedTubeReflection_apply]

theorem signedTubeDiamond_coordinate_iff (x : P2) :
    x ∈ signedTubeDiamond ↔ |x.1| + |x.2| ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨eps, heps⟩ := mem_iUnion.mp hx
    obtain ⟨delta, hx⟩ := mem_iUnion.mp heps
    have h := (signedTubeQuarter_coordinate_iff eps delta x).mp hx
    cases eps <;> cases delta <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (by linarith [h.2.1])]
      exact h.2.2
    · rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonneg h.2.1]
      exact h.2.2
    · rw [abs_of_nonneg h.1, abs_of_nonpos (by linarith [h.2.1])]
      exact h.2.2
    · rw [abs_of_nonneg h.1, abs_of_nonneg h.2.1]
      exact h.2.2
  · intro hx
    by_cases hx0 : 0 ≤ x.1
    · by_cases hx1 : 0 ≤ x.2
      · refine mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨true,
          (signedTubeQuarter_coordinate_iff true true x).mpr ?_⟩⟩
        simp only [↓reduceIte]
        exact ⟨hx0, hx1, by simpa only [abs_of_nonneg hx0, abs_of_nonneg hx1] using hx⟩
      · have hn := (lt_of_not_ge hx1).le
        refine mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨false,
          (signedTubeQuarter_coordinate_iff true false x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx0, by linarith, by simpa only [abs_of_nonneg hx0, abs_of_nonpos hn] using hx⟩
    · have hn0 := (lt_of_not_ge hx0).le
      by_cases hx1 : 0 ≤ x.2
      · refine mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨true,
          (signedTubeQuarter_coordinate_iff false true x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith, hx1, by simpa only [abs_of_nonpos hn0, abs_of_nonneg hx1] using hx⟩
      · have hn1 := (lt_of_not_ge hx1).le
        refine mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false,
          (signedTubeQuarter_coordinate_iff false false x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith, by linarith, by simpa only [abs_of_nonpos hn0, abs_of_nonpos hn1] using hx⟩

noncomputable def signedSquareToDiamond : P2 ≃L[ℝ] P2 :=
  ({ toFun := fun x => ((x.1 - x.2) / 2, (x.1 + x.2) / 2)
     invFun := fun y => (y.2 + y.1, y.2 - y.1)
     left_inv := by intro x; ext <;> dsimp <;> ring
     right_inv := by intro x; ext <;> dsimp <;> ring
     map_add' := by intro x y; ext <;> dsimp <;> ring
     map_smul' := by intro r x; ext <;> dsimp <;> ring } : P2 ≃ₗ[ℝ] P2).toContinuousLinearEquiv

theorem signedSquareToDiamond_apply (x : P2) :
    signedSquareToDiamond x = ((x.1 - x.2) / 2, (x.1 + x.2) / 2) := rfl

theorem signedSquareToDiamond_mem (x : P2) :
    signedSquareToDiamond x ∈ signedTubeDiamond ↔ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rw [signedTubeDiamond_coordinate_iff, signedSquareToDiamond_apply]
  change |(x.1 - x.2) / 2| + |(x.1 + x.2) / 2| ≤ 1 ↔
    (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1)
  rw [abs_div, abs_div]
  norm_num
  constructor
  · intro hx
    have h0 := neg_abs_le (x.1 - x.2)
    have h1 := le_abs_self (x.1 - x.2)
    have h2 := neg_abs_le (x.1 + x.2)
    have h3 := le_abs_self (x.1 + x.2)
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    by_cases ha : 0 ≤ x.1 - x.2 <;> by_cases hb : 0 ≤ x.1 + x.2
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      linarith
    · rw [abs_of_nonneg ha, abs_of_nonpos (lt_of_not_ge hb).le]
      linarith
    · rw [abs_of_nonpos (lt_of_not_ge ha).le, abs_of_nonneg hb]
      linarith
    · rw [abs_of_nonpos (lt_of_not_ge ha).le, abs_of_nonpos (lt_of_not_ge hb).le]
      linarith

theorem signedTubeSheet_coordinate_iff (x : P2) (hx : x ∈ signedTubeDiamond) (i : Fin 2) :
    x ∈ signedTubeSheet i ↔ (if i = 0 then x.1 else x.2) = 0 := by
  have hbound := (signedTubeDiamond_coordinate_iff x).mp hx
  fin_cases i
  · change (x ∈ signedTubeRadius 0 false ∨ x ∈ signedTubeRadius 0 true) ↔ x.1 = 0
    constructor
    · rintro (hx | hx)
      all_goals
        obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
        have hh := congrArg Prod.fst hval
        simpa [signedTubeCorner] using hh.symm
    · intro hz
      have hr : |x.2| ≤ 1 := by simpa only [hz, abs_zero, zero_add] using hbound
      by_cases hn : 0 ≤ x.2
      · refine Or.inr ⟨1 - x.2, x.2, by linarith [(abs_le.mp hr).2], hn, by ring, ?_⟩
        ext <;> simp [signedTubeCorner, hz]
      · refine Or.inl ⟨1 + x.2, -x.2, by linarith [(abs_le.mp hr).1], by linarith, by ring, ?_⟩
        ext <;> simp [signedTubeCorner, hz]
  · change (x ∈ signedTubeRadius 1 false ∨ x ∈ signedTubeRadius 1 true) ↔ x.2 = 0
    constructor
    · rintro (hx | hx)
      all_goals
        obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
        have hh := congrArg Prod.snd hval
        simpa [signedTubeCorner] using hh.symm
    · intro hz
      have hr : |x.1| ≤ 1 := by simpa only [hz, abs_zero, add_zero] using hbound
      by_cases hn : 0 ≤ x.1
      · refine Or.inr ⟨1 - x.1, x.1, by linarith [(abs_le.mp hr).2], hn, by ring, ?_⟩
        ext <;> simp [signedTubeCorner, hz]
      · refine Or.inl ⟨1 + x.1, -x.1, by linarith [(abs_le.mp hr).1], by linarith, by ring, ?_⟩
        ext <;> simp [signedTubeCorner, hz]

theorem signedSquareToDiamond_sheet (x : P2)
    (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (i : Fin 2) :
    signedSquareToDiamond x ∈ signedTubeSheet i ↔
      x.2 = if i = 0 then x.1 else -x.1 := by
  rw [signedTubeSheet_coordinate_iff _ ((signedSquareToDiamond_mem x).mpr hx)]
  fin_cases i <;> norm_num [signedSquareToDiamond_apply] <;>
    constructor <;> intro h <;> linarith

local notation "C3" => (P2 × ℝ)

noncomputable def signedSquarePrismCoordinates : C3 ≃L[ℝ] C3 :=
  signedSquareToDiamond.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem signedSquarePrismCoordinates_mem (x : C3) :
    x ∈ PolygonalCrossingResolution.tube ↔
      signedSquarePrismCoordinates x ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) 1 := by
  exact ((signedSquareToDiamond_mem x.1).symm).and Iff.rfl

noncomputable def signedSquareTubeCoordinates :
    PolygonalCrossingResolution.tube ≃ₜ ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) :=
  signedSquarePrismCoordinates.toHomeomorph.subtype signedSquarePrismCoordinates_mem

theorem signedSquareTubeCoordinates_isFinitePL : signedSquareTubeCoordinates.IsFinitePL := by
  have hunit := isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num)
  have htime := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)
  have hball := (hunit.prod hunit).prod htime
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  exact ⟨signedSquarePrismCoordinates, ⟨K, hK, hKs,
    K.affineOnFaces_affine signedSquarePrismCoordinates.toContinuousLinearMap.toContinuousAffineMap⟩,
    fun _ => rfl⟩

theorem signedSquareTubeCoordinates_axis (t : Icc (0 : ℝ) 1) :
    (signedSquareTubeCoordinates ⟨((0, 0), t), by
      exact ⟨⟨by norm_num, by norm_num⟩, t.property⟩⟩ : C3) = ((0, 0), (t : ℝ)) := by
  change (((0 - 0) / 2, (0 + 0) / 2), (t : ℝ)) = _
  norm_num

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.NormalizedSignedTubeMap
section
set_option maxHeartbeats 1200000
/-!
# The normalized tube function with the two literal diagonal equations

Compose the constructed diamond tube with the fixed square coordinates,
then take its finite piecewise affine extension. The whole image, injectivity,
original axis, both sheet preimages, and proper ends remain explicit.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I" => Icc (0 : ℝ) 1

theorem exists_normalized_signed_tube_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N F : Set E} (S : Fin 2 → Set E)
    (H : ↥(signedTubeDiamond ×ˢ I) ≃ₜ N) (hH : H.IsFinitePL)
    (b : I → E)
    (haxis : ∀ t : I, (H ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
      (left_mem_segment ℝ _ _), t.property⟩ : E) = b t)
    (hsheet : ∀ i (x : ↥(signedTubeDiamond ×ˢ I)),
      (x : C3).1 ∈ signedTubeSheet i ↔ (H x : E) ∈ S i)
    (hfrontier : ∀ x : ↥(signedTubeDiamond ×ˢ I),
      (H x : E) ∈ F ↔ (x : C3).2 = 0 ∨ (x : C3).2 = 1) :
    ∃ τ : C3 → E,
      FinitePiecewiseAffineOn τ PolygonalCrossingResolution.tube ∧
      InjOn τ PolygonalCrossingResolution.tube ∧
      τ '' PolygonalCrossingResolution.tube = N ∧
      (∀ t : I, τ ((0, 0), t) = b t) ∧
      (∀ i z, z ∈ PolygonalCrossingResolution.tube →
        (τ z ∈ S i ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1)) ∧
      ∀ z, z ∈ PolygonalCrossingResolution.tube →
        (τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1) := by
  let map := signedSquareTubeCoordinates.trans H
  obtain ⟨τ, hτ, hval⟩ := signedSquareTubeCoordinates_isFinitePL.trans hH
  have hvalue (x : PolygonalCrossingResolution.tube) : (map x : E) = τ x := hval x
  have hinj : InjOn τ PolygonalCrossingResolution.tube := by
    intro x hx y hy he
    exact congrArg Subtype.val (map.injective (Subtype.ext
      ((hvalue ⟨x, hx⟩).trans (he.trans (hvalue ⟨y, hy⟩).symm))))
  have himage : τ '' PolygonalCrossingResolution.tube = N := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hvalue ⟨x, hx⟩]
      exact (map ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := map.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (hvalue x).symm.trans (congrArg Subtype.val hx)⟩
  refine ⟨τ, hτ, hinj, himage, ?_, ?_, ?_⟩
  · intro t
    let x : PolygonalCrossingResolution.tube := ⟨((0, 0), t),
      ⟨⟨by norm_num, by norm_num⟩, t.property⟩⟩
    have hx : signedSquareTubeCoordinates x =
        ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ := Subtype.ext (signedSquareTubeCoordinates_axis t)
    exact (hvalue x).symm.trans ((congrArg (fun z => (H z : E)) hx).trans (haxis t))
  · intro i z hz
    rw [← hvalue ⟨z, hz⟩]
    change (H (signedSquareTubeCoordinates ⟨z, hz⟩) : E) ∈ S i ↔ _
    rw [← hsheet]
    exact signedSquareToDiamond_sheet z.1 hz.1 i
  · intro z hz
    rw [← hvalue ⟨z, hz⟩]
    exact hfrontier (signedSquareTubeCoordinates ⟨z, hz⟩)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.NormalizedTube
section
set_option maxHeartbeats 1200000
/-!
# Normalized physical tubes of raw ordinary intervals

The constructed marked tube has a finite PL extension on the fixed square
tube. Its model inverse gives the actual physical tube, with literal axis,
diagonal sheet preimages, whole frontier ends, and complete source-clip control.
-/

set_option autoImplicit false
open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "tubeSet" => PolygonalCrossingResolution.tube

/-- Construct the normalized model and physical tube from an actual interval
of the raw ordinary disk, retaining its complete original parameter and clips. -/
theorem OrdinaryDoubleCurveModel.exists_normalized_interval_tube
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    (hball : IsFinitePLBallPair ℝ (old.pieces i) (old.pieces i ∩ Q2))
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ D : OrdinaryIntervalMarkedModel old i,
      letI : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.marks_full j).2.1.fintype
      ∃ (a : I01 ≃ₜ old.pieces i) (b : I01 ≃ₜ (D.marks (.inr 2)).space)
        (sigma : C3 → (D.sample → ℝ × V3)) (τ : C3 → X),
        a.IsFinitePL ∧ b.IsFinitePL ∧
        (∀ t : I01, (b t : D.sample → ℝ × V3) = D.graph (f (a t))) ∧
        τ = (fun z ↦ (D.inverse z : X)) ∘ sigma ∧
        FinitePiecewiseAffineOn sigma tubeSet ∧ InjOn sigma tubeSet ∧
        sigma '' tubeSet = ((D.marks (.inl false)).barycentricNeighborhood
          (D.marks (.inr 2))).space ∧
        MapsTo sigma tubeSet D.complex.space ∧
        (∀ t : I01, sigma ((0, 0), t) = b t) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          sigma z ∈ (D.marks (.inr j.castSucc)).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, sigma z ∈ (D.marks (.inl true)).space ↔ z.2 = 0 ∨ z.2 = 1) ∧
        PolyhedralPLInCharts e τ tubeSet ∧ InjOn τ tubeSet ∧ MapsTo τ tubeSet R ∧
        τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
          ((D.marks (.inl false)).barycentricNeighborhood (D.marks (.inr 2))).space ∧
        (∀ t : I01, τ ((0, 0), t) = f (a t)) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.source j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ j : Fin 2, ∀ z ∈ tubeSet,
          τ z ∈ f '' (D.clips j.castSucc).space ↔
            z.1.2 = if j = 0 then z.1.1 else -z.1.1) ∧
        (∀ z ∈ tubeSet, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1) ∧
        τ '' tubeSet ⊆ D.core ∧
        (∀ x ∈ D2, f x ∈ τ '' tubeSet →
          x ∈ (D.source 0).space ∪ (D.source 1).space) ∧
        ∀ x ∈ D2, f x ∈ τ '' tubeSet →
          x ∈ (D.clips 0).space ∪ (D.clips 1).space := by
  classical
  obtain ⟨D, hD⟩ := old.exists_interval_tube_model hf he i hball hin hfront
  let _ : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.marks_full j).2.1.fintype
  obtain ⟨a, b, tube, ha, hb, htube, hbval, hgb, haxis, hsheet, hends⟩ := hD
  obtain ⟨sigma, hsigma, hsigmai, hsigmaimage, hsigmaaxis, hsigmasheet, hsigmaends⟩ :=
    exists_normalized_signed_tube_map
      (fun j : Fin 2 ↦ (D.marks (.inr j.castSucc)).space)
      tube htube (fun t ↦ (b t : D.sample → ℝ × V3)) haxis hsheet hends
  let τ : C3 → X := (fun z ↦ (D.inverse z : X)) ∘ sigma
  have hNR : ((D.marks (.inl false)).barycentricNeighborhood
      (D.marks (.inr 2))).space ⊆ (D.marks (.inl false)).space := by
    intro z hz
    have h := SimplicialComplex.space_subset_of_le
      ((D.marks (.inl false)).barycentricNeighborhood_le (D.marks (.inr 2))) hz
    rwa [(D.marks (.inl false)).barycentricSubdivision_isSubdivision.space_eq] at h
  have hsigmaR : MapsTo sigma tubeSet (D.marks (.inl false)).space :=
    fun z hz ↦ hNR (hsigmaimage.subset (mem_image_of_mem sigma hz))
  have hsigmaK : MapsTo sigma tubeSet D.complex.space := fun z hz ↦
    SimplicialComplex.space_subset_of_le (D.marks_full (.inl false)).1 (hsigmaR hz)
  have hτPL : PolyhedralPLInCharts e τ tubeSet := by
    obtain ⟨L, hL, hLs, hsigmaaff⟩ := hsigma
    have h := D.inverse_PL.comp_finitePiecewiseAffineOn L hL
      (show FinitePiecewiseAffineOn sigma L.space from ⟨L, hL, rfl, hsigmaaff⟩)
      (show MapsTo sigma L.space D.complex.space from hLs.symm ▸ hsigmaK)
    exact hLs ▸ h
  have hτi : InjOn τ tubeSet := by
    intro x hx y hy hxy
    apply hsigmai hx hy
    have h := congrArg D.graph hxy
    change D.graph (D.inverse (sigma x)) = D.graph (D.inverse (sigma y)) at h
    rwa [D.graph_inverse _ (hsigmaK hx), D.graph_inverse _ (hsigmaK hy)] at h
  have hτR : MapsTo τ tubeSet R := fun z hz ↦
    (D.mem_mark_image D.region_image (sigma z) (hsigmaK hz)).mp (hsigmaR hz)
  have hτimage : τ '' tubeSet = (fun z ↦ (D.inverse z : X)) ''
      ((D.marks (.inl false)).barycentricNeighborhood (D.marks (.inr 2))).space := by
    rw [← hsigmaimage, ← image_comp]
  have hτC : τ '' tubeSet ⊆ D.core := by
    rintro _ ⟨z, _, rfl⟩
    exact (D.inverse (sigma z)).property
  have hτsheet (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.source j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (D.mem_mark_image (D.marks_image j.castSucc) (sigma z) (hsigmaK hz)).symm.trans
      (hsigmasheet j z hz)
  have hτclip (j : Fin 2) (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ f '' (D.clips j.castSucc).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
    rw [← hτsheet j z hz, (D.clips_data j.castSucc).2.1]
    constructor
    · exact fun h ↦ image_mono inter_subset_left h
    · rintro ⟨x, hx, hfx⟩
      have hxC : f x ∈ D.core := hfx.symm ▸
        (show τ z ∈ D.core from (D.inverse (sigma z)).property)
      exact ⟨x, ⟨hx, hxC⟩, hfx⟩
  have hτends (z : C3) (hz : z ∈ tubeSet) :
      τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 :=
    (D.mem_mark_image D.frontier_image (sigma z) (hsigmaK hz)).symm.trans (hsigmaends z hz)
  have hpre (x : V2) (hx : x ∈ D2) (hfx : f x ∈ τ '' tubeSet) :
      x ∈ (D.source 0).space ∪ (D.source 1).space :=
    D.full_preimage x hx (D.core_subset (hτC hfx))
  refine ⟨D, a, b, sigma, τ, ha, hb, hbval, rfl, hsigma, hsigmai, hsigmaimage, hsigmaK,
    hsigmaaxis, hsigmasheet, hsigmaends, hτPL, hτi, hτR, hτimage, ?_, hτsheet, hτclip,
    hτends, hτC, hpre, ?_⟩
  · intro t
    change (D.inverse (sigma ((0, 0), t)) : X) = f (a t)
    rw [hsigmaaxis]
    exact hgb t
  · intro x hx hfx
    rw [(D.clips_data 0).2.1, (D.clips_data 1).2.1]
    exact (hpre x hx hfx).elim (fun h ↦ Or.inl ⟨h, hτC hfx⟩)
      (fun h ↦ Or.inr ⟨h, hτC hfx⟩)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.TubeRestriction
section
set_option maxHeartbeats 1200000
/-!
# Uniform transverse restriction of a closed tube

Compactness gives one positive transverse scale whose entire tube lies
in any prescribed open neighborhood of the complete axis. The affine
restriction fixes the longitudinal parameter and preserves the literal
diagonal equations, PL regularity, injectivity, and frontier ends.
-/

set_option autoImplicit false
open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- Scale both transverse coordinates by the same factor, fixing the axis parameter. -/
noncomputable def tubeTransverseContraction (ε : ℝ) : C3 →ᴬ[ℝ] C3 :=
  let xy := ContinuousLinearMap.fst ℝ P2 ℝ
  let t := ContinuousLinearMap.snd ℝ P2 ℝ
  ((ε • xy).prod t).toContinuousAffineMap

theorem tubeTransverseContraction_apply (ε : ℝ) (z : C3) :
    tubeTransverseContraction ε z = ((ε * z.1.1, ε * z.1.2), z.2) := rfl

/-- Every scale in the unit interval maps the entire closed tube into itself. -/
theorem tubeTransverseContraction_mapsTo {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    MapsTo (tubeTransverseContraction ε) tube tube := by
  rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩
  change ((ε * x ∈ Icc (-1 : ℝ) 1) ∧ ε * y ∈ Icc (-1 : ℝ) 1) ∧ t ∈ Icc 0 1
  exact ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩⟩, ht⟩

theorem tubeTransverseContraction_axis (ε t : ℝ) :
    tubeTransverseContraction ε ((0, 0), t) = ((0, 0), t) := by
  simp [tubeTransverseContraction_apply]

/-- A nonzero transverse scale is globally injective. -/
theorem tubeTransverseContraction_injective {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (tubeTransverseContraction ε) := by
  intro x y h
  have h1 := congrArg (fun z : C3 ↦ z.1.1) h
  have h2 := congrArg (fun z : C3 ↦ z.1.2) h
  have ht := congrArg (fun z : C3 ↦ z.2) h
  apply Prod.ext
  · exact Prod.ext (mul_left_cancel₀ hε h1) (mul_left_cancel₀ hε h2)
  · exact ht

/-- The two literal diagonal equations survive the transverse restriction. -/
theorem tubeTransverseContraction_diagonal_iff {ε : ℝ} (hε : ε ≠ 0)
    (j : Fin 2) (z : C3) :
    (tubeTransverseContraction ε z).1.2 =
      (if j = 0 then (tubeTransverseContraction ε z).1.1
        else -(tubeTransverseContraction ε z).1.1) ↔
      z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  rw [tubeTransverseContraction_apply]
  split_ifs <;> simp only [← mul_neg]
  all_goals exact ⟨mul_left_cancel₀ hε, fun h ↦ congrArg (fun x ↦ ε * x) h⟩

/-- The affine restriction has a finite PL certificate on the fixed tube. -/
theorem tubeTransverseContraction_finitePL (ε : ℝ) :
    FinitePiecewiseAffineOn (tubeTransverseContraction ε) tube := by
  have hbox := ((isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num)).prod
    (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))).prod
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hbox
  exact ⟨K, hK, hKs, K.affineOnFaces_affine (tubeTransverseContraction ε)⟩

/-- One positive scale works uniformly along the entire closed axis. -/
theorem exists_tube_transverse_contraction_into_open
    {X : Type*} [TopologicalSpace X] {τ : C3 → X}
    (hτ : ContinuousOn τ tube) {O : Set X} (hO : IsOpen O)
    (haxis : ∀ t : I01, τ ((0, 0), t) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ MapsTo (τ ∘ tubeTransverseContraction ε) tube O := by
  have htube : IsCompact tube := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have : CompactSpace tube := isCompact_iff_compactSpace.mp htube
  let c : I01 × tube → tube := fun p ↦ ⟨tubeTransverseContraction p.1 p.2,
    tubeTransverseContraction_mapsTo p.1.property.1 p.1.property.2 p.2.property⟩
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I01 × tube ↦
      (((p.1 : ℝ) * (p.2 : C3).1.1, (p.1 : ℝ) * (p.2 : C3).1.2), (p.2 : C3).2))
    fun_prop
  have htc : Continuous (fun p : I01 × tube ↦ τ (c p)) := hτ.domRestrict.comp hc
  have hzero : ({0} : Set I01) ×ˢ (univ : Set tube) ⊆
      (fun p : I01 × tube ↦ τ (c p)) ⁻¹' O := by
    rintro ⟨s, z⟩ ⟨hs, _⟩
    have hs0 : s = 0 := hs
    subst s
    change τ (tubeTransverseContraction 0 z) ∈ O
    simpa only [tubeTransverseContraction_apply, zero_mul] using
      haxis ⟨(z : C3).2, z.property.2⟩
  obtain ⟨U, V, hU, _, h0U, hUV, hprod⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (hO.preimage htc) hzero
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  let ε : ℝ := min (δ / 2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεU : (⟨ε, hε.le, hε1⟩ : I01) ∈ U := by
    apply hδU
    change dist ε 0 < δ
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using hεδ
  refine ⟨ε, hε, hε1, ?_⟩
  intro z hz
  exact hprod (show (⟨ε, hε.le, hε1⟩, ⟨z, hz⟩) ∈ U ×ˢ V from
    ⟨hεU, hUV (mem_univ (⟨z, hz⟩ : tube))⟩)

/-- Transverse restriction preserves chartwise PL regularity. -/
theorem contracted_tube_polyhedralPL
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X F} {τ : C3 → X}
    (hτ : PolyhedralPLInCharts e τ tube) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PolyhedralPLInCharts e (τ ∘ tubeTransverseContraction ε) tube := by
  obtain ⟨K, hK, hKs, hAff⟩ := tubeTransverseContraction_finitePL ε
  have h := hτ.comp_finitePiecewiseAffineOn K hK
    (show FinitePiecewiseAffineOn (tubeTransverseContraction ε) K.space from
      ⟨K, hK, rfl, hAff⟩)
    (fun z hz ↦ tubeTransverseContraction_mapsTo hε hε1 (hKs.subset hz))
  exact hKs ▸ h

/-- The same affine restriction applies to the actual finite PL model tube. -/
theorem contracted_tube_finitePL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {sigma : C3 → E} (hσ : FinitePiecewiseAffineOn sigma tube)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    FinitePiecewiseAffineOn (sigma ∘ tubeTransverseContraction ε) tube :=
  hσ.comp (tubeTransverseContraction_finitePL ε) (tubeTransverseContraction_mapsTo hε hε1)

/-- Restrict an actual PL tube into an axis neighborhood, preserving injectivity,
the full axis parameter, and the complete frontier/end equivalence. -/
theorem exists_restricted_PL_tube
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X F} {τ : C3 → X}
    (hτ : PolyhedralPLInCharts e τ tube) (hi : InjOn τ tube)
    {O Z : Set X} (hO : IsOpen O) (haxis : ∀ t : I01, τ ((0, 0), t) ∈ O)
    (hends : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      MapsTo (τ ∘ tubeTransverseContraction ε) tube O ∧
      PolyhedralPLInCharts e (τ ∘ tubeTransverseContraction ε) tube ∧
      InjOn (τ ∘ tubeTransverseContraction ε) tube ∧
      (∀ t : ℝ, (τ ∘ tubeTransverseContraction ε) ((0, 0), t) = τ ((0, 0), t)) ∧
      ∀ z ∈ tube, (τ ∘ tubeTransverseContraction ε) z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1 := by
  obtain ⟨ε, hε, hε1, hmap⟩ := exists_tube_transverse_contraction_into_open
    hτ.continuousOn hO haxis
  have hc := tubeTransverseContraction_mapsTo hε.le hε1
  refine ⟨ε, hε, hε1, hmap, contracted_tube_polyhedralPL hτ hε.le hε1, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact tubeTransverseContraction_injective hε.ne' (hi (hc hx) (hc hy) hxy)
  · intro t
    simp only [Function.comp_apply, tubeTransverseContraction_axis]
  · intro z hz
    exact hends _ (hc hz)

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Components.OrdinaryCounts
section
set_option maxHeartbeats 1200000
/-!
# Intrinsic counts and termination for ordinary double curves

The finite geometric partition computes the actual connected-component
counts. Positive counts produce interval or polygon components. When
both counts vanish, the literal double locus is empty and a continuous
raw disk is embedded by compactness.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- The recorded pieces compute both intrinsic component counts. -/
theorem OrdinaryDoubleCurveModel.component_counts (M : OrdinaryDoubleCurveModel e f R) :
    doubleBoundaryComponentCount f D2 Q2 = {i | (M.pieces i ∩ Q2).Nonempty}.ncard ∧
    doubleInteriorComponentCount f D2 Q2 = {i | Disjoint (M.pieces i) Q2}.ncard := by
  have : Finite M.Index := M.finiteIndex
  exact connected_components_mark_counts_of_ambient_partition M.pieces
    (fun i ↦ (M.compact i).isClosed) M.disjoint M.cover M.connected Q2

/-- An ordinary component is an interval exactly when it meets the full source rim. -/
theorem OrdinaryDoubleCurveModel.interval_iff_meets_rim
    (M : OrdinaryDoubleCurveModel e f R) (i : M.Index) :
    IsFinitePLBallPair ℝ (M.pieces i) (M.pieces i ∩ Q2) ↔
      (M.pieces i ∩ Q2).Nonempty := by
  constructor
  · intro h
    obtain ⟨a, b, _, hab⟩ := h.exists_boundary_eq_pair
    rw [hab]
    exact ⟨a, Or.inl rfl⟩
  · intro h
    rcases M.models i with hi | ⟨_, _, _, _, _, hd⟩
    · exact hi
    · exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) h).elim

/-- A positive intrinsic boundary count produces an actual interval component. -/
theorem OrdinaryDoubleCurveModel.exists_interval_of_boundary_count_pos
    (M : OrdinaryDoubleCurveModel e f R)
    (h : 0 < doubleBoundaryComponentCount f D2 Q2) :
    ∃ i : M.Index, IsFinitePLBallPair ℝ (M.pieces i) (M.pieces i ∩ Q2) := by
  have : Finite M.Index := M.finiteIndex
  rw [M.component_counts.1] at h
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  exact ⟨i, (M.interval_iff_meets_rim i).mpr hi⟩

/-- A positive intrinsic interior count produces an actual embedded simplicial polygon. -/
theorem OrdinaryDoubleCurveModel.exists_polygon_of_interior_count_pos
    (M : OrdinaryDoubleCurveModel e f R)
    (h : 0 < doubleInteriorComponentCount f D2 Q2) :
    ∃ (i : M.Index) (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
      P.HasSimplicialEdges ∧ P.boundary ℝ = M.pieces i ∧ Disjoint (M.pieces i) Q2 := by
  have : Finite M.Index := M.finiteIndex
  rw [M.component_counts.2] at h
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  rcases M.models i with hball | hpoly
  · have hmeet := (M.interval_iff_meets_rim i).mp hball
    exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hi) hmeet).elim
  · exact ⟨i, hpoly⟩

/-- Vanishing intrinsic counts are equivalent to an empty literal double locus. -/
theorem OrdinaryDoubleCurveModel.counts_zero_iff_double_locus_empty
    (M : OrdinaryDoubleCurveModel e f R) :
    (doubleBoundaryComponentCount f D2 Q2 = 0 ∧
      doubleInteriorComponentCount f D2 Q2 = 0) ↔ doubleLocusOn f D2 = ∅ := by
  have : Finite M.Index := M.finiteIndex
  rw [M.component_counts.1, M.component_counts.2]
  constructor
  · rintro ⟨hb, hi⟩
    have hb' := (Set.ncard_eq_zero (Set.toFinite _)).mp hb
    have hi' := (Set.ncard_eq_zero (Set.toFinite _)).mp hi
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp (M.cover.symm ▸ hx)
    by_cases hmeet : (M.pieces i ∩ Q2).Nonempty
    · exact Set.notMem_empty i (hb' ▸ hmeet)
    · have hd : Disjoint (M.pieces i) Q2 :=
        disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)
      exact Set.notMem_empty i (hi' ▸ hd)
  · intro h
    have hn : ∀ i : M.Index, False := by
      intro i
      obtain ⟨x, hx⟩ := (M.connected i).nonempty
      have hxG : x ∈ doubleLocusOn f D2 := M.cover ▸ mem_iUnion.mpr ⟨i, hx⟩
      exact Set.notMem_empty x (h ▸ hxG)
    constructor <;> apply (Set.ncard_eq_zero (Set.toFinite _)).mpr <;>
      exact Set.eq_empty_iff_forall_notMem.mpr (fun i _ ↦ hn i)

/-- An empty distinct-point double locus is exactly source injectivity. -/
theorem doubleLocusOn_eq_empty_iff_injOn {E Y : Type*} (g : E → Y) (S : Set E) :
    doubleLocusOn g S = ∅ ↔ InjOn g S := by
  constructor
  · intro h x hx y hy hxy
    by_contra hne
    exact Set.notMem_empty x (h ▸ (show x ∈ doubleLocusOn g S from ⟨hx, y, hy, hxy, hne⟩))
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, y, hy, hxy, hne⟩
    exact hne (h hx hy hxy)

/-- Once both intrinsic counts vanish, a continuous raw disk is embedded. -/
theorem OrdinaryDoubleCurveModel.isEmbedding_of_counts_zero [T2Space X]
    (M : OrdinaryDoubleCurveModel e f R) (hf : ContinuousOn f D2)
    (hb : doubleBoundaryComponentCount f D2 Q2 = 0)
    (hi : doubleInteriorComponentCount f D2 Q2 = 0) :
    IsEmbedding (fun x : D2 ↦ f x) := by
  have hinj := (doubleLocusOn_eq_empty_iff_injOn f D2).mp
    (M.counts_zero_iff_double_locus_empty.mp ⟨hb, hi⟩)
  exact (hf.domRestrict.isClosedEmbedding
    (fun x y h ↦ Subtype.ext (hinj x.property y.property h))).isEmbedding

/-- The terminal raw PL disk needs no separate embedding hypothesis. -/
theorem OrdinaryDoubleCurveModel.isEmbedding_of_PL_counts_zero [T2Space X]
    (M : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (hb : doubleBoundaryComponentCount f D2 Q2 = 0)
    (hi : doubleInteriorComponentCount f D2 Q2 = 0) :
    IsEmbedding (fun x : D2 ↦ f x) :=
  M.isEmbedding_of_counts_zero hf.continuousOn hb hi

end PoincareMT.M76.Dehn
end
