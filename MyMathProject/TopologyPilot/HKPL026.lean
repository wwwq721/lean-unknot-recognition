-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL025

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Simplicial.Mathlib.MaximalFaceDual
section
/-!
# The whole dual of an actual maximal face

Every vertex of every retained centroid chain is the same original
centroid. This applies in the unrestricted graph ambient space.
See Hudson1969, pp.8--9 and rigidity025, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Actual maximality makes the entire dual carrier the original
face centroid. No ambient dimension is assumed. See rigidity025. -/
theorem barycentricDualBlock_space_eq_singleton_of_maximal
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.barycentricDualBlock s).space = {s.centroid ℝ id} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    have hverts : (a : Set E) ⊆ {s.centroid ℝ id} := by
      intro y hy
      obtain ⟨t, ht, hst, hty⟩ := ha.2 y hy
      exact hty.symm.trans (congrArg (fun v : Finset E => v.centroid ℝ id)
        (hmax t ht hst))
    simpa only [convexHull_singleton] using convexHull_mono hverts hxa
  · rintro x rfl
    exact (K.barycentricDualBlock s).vertices_subset_space
      (K.faceCentroid_mem_barycentricDualBlock_vertices hs)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryEdgeDualMarks
section
/-!
# The three complete original pieces on a boundary-edge disk

The full old-boundary arc and both previously fixed triangle duals
retain their actual carriers, intersections and endpoint centroids.
See Hudson1969, pp.8--9,58--63 and PrimeReduction010, sections4--5.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]

omit [Fintype L.faces] in
/-- A whole strict coface dual lies in the actual smaller dual's
link, including every point of its closed faces. See Prime010, section5. -/
theorem m76_prime_barycentricDualBlock_le_link_of_ssubset
    {s t : Finset E} (hs : s ∈ K.faces) (hst : s ⊂ t) :
    K.barycentricDualBlock t ≤ (K.barycentricDualBlock s).link (s.centroid ℝ id) := by
  exact K.barycentricDualBlock_le_link_of_ssubset hs hst

omit [DecidableEq E] [Fintype L.faces] in
/-- The entire old-boundary contact of a triangle dual is exactly
its original centroid. See Prime010, section5. -/
theorem boundary_triangle_dual_contact [Finite L.faces]
    (hLK : L ≤ K) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 3) :
    (K.barycentricDualBlock s).space ∩ L.space = {s.centroid ℝ id} := by
  classical
  let : Fintype L.faces := Fintype.ofFinite _
  rw [K.barycentricDualBlock_space_inter_subcomplex L hLK]
  apply L.barycentricDualBlock_space_eq_singleton_of_maximal hs
  intro t ht hst
  exact (Finset.eq_of_subset_of_card_le hst (by
    rw [hscard]
    exact hLcard t ht)).symm

omit [DecidableEq E] [Fintype L.faces] in
/-- Distinct original boundary triangle duals are wholly disjoint.
Fullness of the same boundary mark excludes their union as an ambient
face; no separate disjointness premise is used. See Prime010, section5. -/
theorem disjoint_boundary_triangle_duals
    (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {t u : Finset E} (ht : t ∈ L.faces) (hu : u ∈ L.faces)
    (htcard : t.card = 3) (hucard : u.card = 3) (htu : t ≠ u) :
    Disjoint (K.barycentricDualBlock t).space (K.barycentricDualBlock u).space := by
  classical
  have hnot : t ∪ u ∉ K.faces := by
    intro h
    have hL := hfull _ h (fun p hp => (Finset.mem_union.mp hp).elim
      (fun hp => L.face_subset_vertices ht hp) (fun hp => L.face_subset_vertices hu hp))
    have hle := hLcard _ hL
    have he : t ∪ u = t := (Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)).symm
    have hut : u ⊆ t := he ▸ Finset.subset_union_right
    exact htu (Finset.eq_of_subset_of_card_le hut (by omega)).symm
  apply disjoint_iff_inter_eq_empty.mpr
  rw [K.barycentricDualBlock_space_inter]
  exact K.barycentricDualBlock_space_eq_empty_of_not_face
    ((L.nonempty_of_mem_faces ht).mono Finset.subset_union_left) hnot

/-- The full boundary-edge disk carries its entire old-boundary arc
and the two unchanged, disjoint original triangle intervals. All
marks are constructed from the same model009 data. See Prime010. -/
theorem exists_boundary_edge_dual_marks [FiniteDimensional ℝ E]
    (hLK : L ≤ K) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hI : IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock s).space
        (((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∪
          (L.barycentricDualBlock s).space) ∧
      (K.barycentricDualBlock s).space ∩ L.space = (L.barycentricDualBlock s).space ∧
      ∃ t u : Finset E, t ∈ L.faces ∧ u ∈ L.faces ∧
        t.card = 3 ∧ u.card = 3 ∧ s ⊆ t ∧ s ⊆ u ∧ t ≠ u ∧
        (∀ v ∈ L.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
        IsFinitePLBallPair ℝ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space
          {t.centroid ℝ id, u.centroid ℝ id} ∧
        IsFinitePLBallPair ℝ (L.barycentricDualBlock s).space
          {t.centroid ℝ id, u.centroid ℝ id} ∧
        (L.barycentricDualBlock s).space =
          segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∪
            segment ℝ (s.centroid ℝ id) (u.centroid ℝ id) ∧
        ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∩
            (L.barycentricDualBlock s).space = {t.centroid ℝ id, u.centroid ℝ id} ∧
        (K.barycentricDualBlock t).space ⊆
          ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
        (K.barycentricDualBlock u).space ⊆
          ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∧
        (K.barycentricDualBlock t).space ∩ (L.barycentricDualBlock s).space =
          {t.centroid ℝ id} ∧
        (K.barycentricDualBlock u).space ∩ (L.barycentricDualBlock s).space =
          {u.centroid ℝ id} ∧
        Disjoint (K.barycentricDualBlock t).space (K.barycentricDualBlock u).space := by
  classical
  obtain ⟨t, u, ht, hu, htc, huc, hst, hsu, htu, hcofaces, hMlink, hNlink⟩ :=
    K.exists_boundary_edge_dual_link_data L hLK hLcard hs hscard hends hI
  have hW := L.isFinitePLBallPair_barycentricDualBlock_of_paired_facet hLcard
    hs ht hu hscard htc huc hst hsu htu hcofaces
  have hMne : ((L.barycentricDualBlock s).link (s.centroid ℝ id)).space.Nonempty := by
    rw [hMlink]
    simp
  have hcone := (L.barycentricDualBlock s).closedStar_space_eq_convexJoin_link
    (L.faceCentroid_mem_barycentricDualBlock_vertices hs) hMne
  rw [L.barycentricDualBlock_closedStar_faceCentroid hs, hMlink] at hcone
  have hpair : ({t.centroid ℝ id, u.centroid ℝ id} : Set E) =
      {t.centroid ℝ id} ∪ {u.centroid ℝ id} := by ext x; simp [or_comm]
  rw [hpair, convexJoin_union_right, convexJoin_singletons, convexJoin_singletons] at hcone
  have hmeet := link_space_eq_inter_of_closedStar_eq
    (K.barycentricDualBlock s) (L.barycentricDualBlock s)
    (K.barycentricDualBlock_mono_of_subcomplex L hLK s) (s.centroid ℝ id)
    (L.barycentricDualBlock_closedStar_faceCentroid hs)
  have hstrict (v : Finset E) (hsv : s ⊆ v) (hvc : v.card = 3) : s ⊂ v := by
    apply hsv.ssubset_of_ne
    intro he
    have hc := congrArg Finset.card he
    omega
  have hcontact (v : Finset E) (hv : v ∈ L.faces) (hvc : v.card = 3) (hsv : s ⊆ v) :
      (K.barycentricDualBlock v).space ∩ (L.barycentricDualBlock s).space =
        {v.centroid ℝ id} := by
    rw [← K.barycentricDualBlock_space_inter_subcomplex L hLK s, ← inter_assoc,
      K.barycentricDualBlock_space_inter, Finset.union_eq_left.mpr hsv]
    exact K.boundary_triangle_dual_contact L hLK hLcard hv hvc
  refine ⟨K.isFinitePLBallPair_boundary_edge_dual L hLK hLcard hs hscard hends hI,
    K.barycentricDualBlock_space_inter_subcomplex L hLK s,
    t, u, ht, hu, htc, huc, hst, hsu, htu, hcofaces, hNlink, hW.1, hcone, ?_,
    space_subset_of_le (K.m76_prime_barycentricDualBlock_le_link_of_ssubset (hLK hs) (hstrict t hst htc)),
    space_subset_of_le (K.m76_prime_barycentricDualBlock_le_link_of_ssubset (hLK hs) (hstrict u hsu huc)),
    hcontact t ht htc hst, hcontact u hu huc hsu,
    K.disjoint_boundary_triangle_duals L hLcard hfull ht hu htc huc htu⟩
  rw [inter_comm, ← hmeet, hMlink]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Disks.ProtectedBoundaryDualDiskModel
section
/-!
# Complete marked boundary-edge disks in the same protected model

Every disk, both full rim arcs and the two prescribed triangle
intervals use the original K, boundary mark, inverse and chart stars.
No disk, collar or incidence supplier is introduced. See Prime010.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- Construct every complete original boundary-edge disk and its
marked rim from the protected input, retaining all previous original
triangle products and full carriers. See Prime010, sections1--5. -/
theorem exists_protected_boundary_dual_disk_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).faceLink t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).faceLink {p}).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 3 →
        ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 ∧
          ∃ J : Icc (0 : ℝ) 1 ≃ₜ (K.barycentricDualBlock t).space,
            J.IsFinitePL ∧
            (∀ x, (J x : s → ℝ × V3) =
              AffineMap.lineMap (t.centroid ℝ id) (u.centroid ℝ id) (x : ℝ)) ∧
            ∀ x, (J x : s → ℝ × V3) ∈ (A 0).space ↔ (x : ℝ) = 0) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 →
        IsFinitePLBallPair ℝ (K.faceLink t).space ((A 0).faceLink t).space) ∧
      ∀ t ∈ (A 0).faces, t.card = 2 →
        IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock t).space
          (((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∪
            ((A 0).barycentricDualBlock t).space) ∧
        (K.barycentricDualBlock t).space ∩ (A 0).space =
          ((A 0).barycentricDualBlock t).space ∧
        ∃ v w : Finset (s → ℝ × V3), v ∈ (A 0).faces ∧ w ∈ (A 0).faces ∧
          v.card = 3 ∧ w.card = 3 ∧ t ⊆ v ∧ t ⊆ w ∧ v ≠ w ∧
          (∀ z ∈ (A 0).faces, t ⊆ z → z.card = 3 → z = v ∨ z = w) ∧
          IsFinitePLBallPair ℝ ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space
            {v.centroid ℝ id, w.centroid ℝ id} ∧
          IsFinitePLBallPair ℝ ((A 0).barycentricDualBlock t).space
            {v.centroid ℝ id, w.centroid ℝ id} ∧
          ((A 0).barycentricDualBlock t).space =
            segment ℝ (t.centroid ℝ id) (v.centroid ℝ id) ∪
              segment ℝ (t.centroid ℝ id) (w.centroid ℝ id) ∧
          ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∩
              ((A 0).barycentricDualBlock t).space =
            {v.centroid ℝ id, w.centroid ℝ id} ∧
          (K.barycentricDualBlock v).space ⊆
            ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∧
          (K.barycentricDualBlock w).space ⊆
            ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∧
          (K.barycentricDualBlock v).space ∩ ((A 0).barycentricDualBlock t).space =
            {v.centroid ℝ id} ∧
          (K.barycentricDualBlock w).space ∩ ((A 0).barycentricDualBlock t).space =
            {w.centroid ℝ id} ∧
          Disjoint (K.barycentricDualBlock v).space (K.barycentricDualBlock w).space := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    htriangle, hedge⟩ := exists_protected_boundary_edge_model hR he hDR b
  let : Fintype K.faces := hK.fintype
  let hL := (hA 0).2.1
  let : Fintype (A 0).faces := hL.fintype
  have hBcard : ∀ t ∈ (A 0).faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := hBpure t ht
    exact (Finset.card_le_card htu).trans (le_of_eq huc)
  refine ⟨s, F, K, A, H, g, HB, hK, hL, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    htriangle, hedge, ?_⟩
  intro t ht htc
  exact K.exists_boundary_edge_dual_marks (A 0) (hA 0).1 hBcard (hA 0).2.2
    ht htc (hBedge t ht htc) (hedge t ht htc)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Polygons.BoundaryTriangleFibers
section
/-!
# One fixed family of original boundary-triangle fibers

Choose the actual one-sided triangle maps before extending any edge.
Every map retains its entire original dual, zero section and physical
boundary preimage. See Hudson1969, pp.8--19 and PrimeReduction011.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces]

local notation "I" => Icc (0 : ℝ) 1

/-- The same original triangle fibers used by all incident edges.
The producer below derives every field from original face incidence.
See Prime011, sections1--5. -/
structure BoundaryTriangleFibers where
  map : Finset E → ℝ → E
  piecewiseAffine : ∀ s ∈ L.faces, s.card = 3 → FinitePiecewiseAffineOn (map s) I
  injective : ∀ s ∈ L.faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ L.faces, s.card = 3 → map s '' I = (K.barycentricDualBlock s).space
  central : ∀ s ∈ L.faces, s.card = 3 → map s 0 = s.centroid ℝ id
  boundary : ∀ s ∈ L.faces, s.card = 3 → ∀ r ∈ I, map s r ∈ L.space ↔ r = 0
  formula : ∀ s ∈ L.faces, s.card = 3 → ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 ∧
    ∀ r ∈ I, map s r = AffineMap.lineMap (s.centroid ℝ id) (t.centroid ℝ id) r

/-- Choose all original affine fibers once, before any edge map.
There is no triangle-map supplier. See Prime011, sections1--5. -/
theorem exists_boundary_triangle_fibers [Finite L.faces] (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hboundary : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3)
    (hfacets : ∀ s ∈ L.faces, s.card = 3 →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ s ⊆ t}.ncard = 1) :
    Nonempty (BoundaryTriangleFibers K L) := by
  classical
  let S := {s : Finset E // s ∈ L.faces ∧ s.card = 3}
  have hex (s : S) : ∃ f : ℝ → E, FinitePiecewiseAffineOn f I ∧ InjOn f I ∧
      f '' I = (K.barycentricDualBlock s).space ∧ f 0 = s.val.centroid ℝ id ∧
      (∀ r ∈ I, f r ∈ L.space ↔ r = 0) ∧
      ∃ t ∈ K.faces, s.val ⊆ t ∧ t.card = 4 ∧ ∀ r ∈ I,
        f r = AffineMap.lineMap (s.val.centroid ℝ id) (t.centroid ℝ id) r := by
    obtain ⟨t, ht, hst, htc, J, hJ, hval, hproper⟩ :=
      K.exists_boundary_triangle_products L hLK hpure hboundary hfacets
        s.property.1 s.property.2
    obtain ⟨f, hf, hJf⟩ := hJ
    have hformula (r : ℝ) (hr : r ∈ I) :
        f r = AffineMap.lineMap (s.val.centroid ℝ id) (t.centroid ℝ id) r :=
      (hJf ⟨r, hr⟩).symm.trans (hval ⟨r, hr⟩)
    refine ⟨f, hf, ?_, ?_, ?_, ?_, t, ht, hst, htc, hformula⟩
    · intro r hr q hq he
      have he' : J ⟨r, hr⟩ = J ⟨q, hq⟩ := by
        apply Subtype.ext
        exact (hJf ⟨r, hr⟩).trans (he.trans (hJf ⟨q, hq⟩).symm)
      exact congrArg Subtype.val (J.injective he')
    · ext y
      constructor
      · rintro ⟨r, hr, rfl⟩
        rw [← hJf ⟨r, hr⟩]
        exact (J ⟨r, hr⟩).property
      · intro hy
        refine ⟨J.symm ⟨y, hy⟩, (J.symm ⟨y, hy⟩).property, ?_⟩
        rw [← hJf, J.apply_symm_apply]
    · simpa only [AffineMap.lineMap_apply_zero] using hformula 0 ⟨le_rfl, zero_le_one⟩
    · intro r hr
      rw [← hJf ⟨r, hr⟩]
      exact hproper ⟨r, hr⟩
  choose F hF hi him h0 hb hformula using hex
  let f : Finset E → ℝ → E := fun s =>
    if h : s ∈ L.faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hb ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hformula ⟨s, hs, hc⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLIntervalMiddle
section
/-!
# The actual middle between two prescribed interval ends

The original interval coordinate identifies every prescribed
subinterval by its endpoints. Two disjoint closed end intervals
therefore leave an actual finite PL middle with exact singleton
contacts. See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19
and M76 derivation 291.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A prescribed interval contained in an embedded finite PL
interval is exactly the image of the parameter interval between
its two named endpoints. See Hudson pp. 15--19 and derivation 291. -/
theorem IsFinitePLBallPair.eq_image_Icc_of_subset
    {f : ℝ → E} {a b α β : ℝ} {d : Set E}
    (hd : IsFinitePLBallPair ℝ d {f α, f β})
    (hf : FinitePiecewiseAffineOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hαβ : α < β) (hsub : Icc α β ⊆ Icc a b)
    (hds : d ⊆ f '' Icc a b) : d = f '' Icc α β := by
  obtain ⟨e, _, heval⟩ := hf.exists_homeomorph_image hi
  let g : d → ℝ := fun x => (e.symm ⟨x, hds x.property⟩ : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp
    (e.symm.continuous.comp (continuous_subtype_val.subtype_mk fun x => hds x.property))
  let : ConnectedSpace d := isConnected_iff_connectedSpace.mp hd.isConnected
  have hcoord (t : ℝ) (ht : t ∈ Icc a b) (hft : f t ∈ d) : t ∈ range g := by
    refine ⟨⟨f t, hft⟩, ?_⟩
    have heq : (⟨f t, hds hft⟩ : f '' Icc a b) = e ⟨t, ht⟩ :=
      Subtype.ext (heval ⟨t, ht⟩).symm
    change (e.symm ⟨f t, hds hft⟩ : ℝ) = t
    rw [heq, e.symm_apply_apply]
  have hα : α ∈ Icc a b := hsub ⟨le_rfl, hαβ.le⟩
  have hβ : β ∈ Icc a b := hsub ⟨hαβ.le, le_rfl⟩
  have hbetween : Icc α β ⊆ range g :=
    (isPreconnected_range hg).Icc_subset
      (hcoord α hα (hd.1 (by simp))) (hcoord β hβ (hd.1 (by simp)))
  have himage : f '' Icc α β ⊆ d := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨x, hx⟩ := hbetween ht
    have heq : e.symm ⟨x, hds x.property⟩ = ⟨t, hsub ht⟩ := Subtype.ext hx
    have hxt := congrArg (fun u : Icc a b => (e u : E)) heq
    rw [e.apply_symm_apply, heval] at hxt
    exact hxt ▸ x.property
  have hball : IsFinitePLBallPair ℝ (f '' Icc α β) {f α, f β} := by
    simpa only [image_pair] using
      (isFinitePLBallPair_Icc hαβ).image_of_subset hf hsub hi
  have hend : f α ≠ f β := fun h => hαβ.ne (hi hα hβ h)
  exact (hball.eq_of_subset_with_same_endpoints hd himage hend).symm

/-- Two disjoint actual end intervals leave a finite PL middle
with their inner endpoints as its complete boundary and exact
singleton contacts with both original ends. The source interval
may be bent in its ambient space. See Alexander pp. 6--8 and
M76 derivation 291. -/
theorem IsFinitePLBallPair.exists_middle_between_disjoint_ends
    {s d₀ d₁ : Set E} {a b c₀ c₁ : E}
    (hs : IsFinitePLBallPair ℝ s {a, b})
    (hd₀ : IsFinitePLBallPair ℝ d₀ {a, c₀})
    (hd₁ : IsFinitePLBallPair ℝ d₁ {c₁, b})
    (h₀s : d₀ ⊆ s) (h₁s : d₁ ⊆ s)
    (hab : a ≠ b) (hac : a ≠ c₀) (hcb : c₁ ≠ b)
    (hdis : Disjoint d₀ d₁) :
    ∃ m : Set E, IsFinitePLBallPair ℝ m {c₀, c₁} ∧ c₀ ≠ c₁ ∧
      m ∪ (d₀ ∪ d₁) = s ∧ m ∩ d₀ = {c₀} ∧ m ∩ d₁ = {c₁} := by
  obtain ⟨e, he, hea, heb⟩ := hs.exists_unitInterval_chart_with_endpoints hab
  obtain ⟨f, hf, heval⟩ := he
  have hi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((heval ⟨x, hx⟩).trans (hxy.trans (heval ⟨y, hy⟩).symm))))
  have hfs : f '' Icc (0 : ℝ) 1 = s := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact heval ⟨t, ht⟩ ▸ (e ⟨t, ht⟩).property
    · intro x hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
      exact (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hf0 : f 0 = a := (heval ⟨0, ⟨le_rfl, zero_le_one⟩⟩).symm.trans hea
  have hf1 : f 1 = b := (heval ⟨1, ⟨zero_le_one, le_rfl⟩⟩).symm.trans heb
  have hc₀ : c₀ ∈ s := h₀s (hd₀.1 (by simp))
  have hc₁ : c₁ ∈ s := h₁s (hd₁.1 (by simp))
  let α : ℝ := e.symm ⟨c₀, hc₀⟩
  let β : ℝ := e.symm ⟨c₁, hc₁⟩
  have hα : α ∈ Icc (0 : ℝ) 1 := (e.symm ⟨c₀, hc₀⟩).property
  have hβ : β ∈ Icc (0 : ℝ) 1 := (e.symm ⟨c₁, hc₁⟩).property
  have hfα : f α = c₀ :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨c₀, hc₀⟩))
  have hfβ : f β = c₁ :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨c₁, hc₁⟩))
  have h0α : 0 < α := by
    by_contra h
    have hα0 : α = 0 := le_antisymm (le_of_not_gt h) hα.1
    exact hac (hf0.symm.trans (hα0 ▸ hfα))
  have hβ1 : β < 1 := by
    by_contra h
    have hβeq : β = 1 := le_antisymm hβ.2 (le_of_not_gt h)
    exact hcb (hfβ.symm.trans (hβeq.symm ▸ hf1))
  have hleft : d₀ = f '' Icc 0 α := by
    have hp : IsFinitePLBallPair ℝ d₀ {f 0, f α} := by rwa [hf0, hfα]
    exact hp.eq_image_Icc_of_subset hf hi h0α
      (fun _ hx => ⟨hx.1, hx.2.trans hα.2⟩) (h₀s.trans hfs.symm.subset)
  have hright : d₁ = f '' Icc β 1 := by
    have hp : IsFinitePLBallPair ℝ d₁ {f β, f 1} := by rwa [hfβ, hf1]
    exact hp.eq_image_Icc_of_subset hf hi hβ1
      (fun _ hx => ⟨hβ.1.trans hx.1, hx.2⟩) (h₁s.trans hfs.symm.subset)
  have hαβ : α < β := by
    by_contra h
    have hβd₀ : f β ∈ d₀ := hleft.symm ▸
      (show f β ∈ f '' Icc 0 α from ⟨β, ⟨hβ.1, le_of_not_gt h⟩, rfl⟩)
    exact disjoint_left.mp hdis hβd₀
      (hfβ.symm ▸ hd₁.1 (show c₁ ∈ ({c₁, b} : Set E) from Or.inl rfl))
  have hm : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ hx => ⟨hα.1.trans hx.1, hx.2.trans hβ.2⟩
  have hball : IsFinitePLBallPair ℝ (f '' Icc α β) {c₀, c₁} := by
    simpa only [image_pair, hfα, hfβ] using
      (isFinitePLBallPair_Icc hαβ).image_of_subset hf hm hi
  have hcc : c₀ ≠ c₁ := by
    intro h
    exact hαβ.ne (hi hα hβ (hfα.trans (h.trans hfβ.symm)))
  refine ⟨f '' Icc α β, hball, hcc, ?_, ?_, ?_⟩
  · have hcover : Icc α β ∪ (Icc 0 α ∪ Icc β 1) = Icc (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro (ht | ht | ht)
        · exact hm ht
        · exact ⟨ht.1, ht.2.trans hα.2⟩
        · exact ⟨hβ.1.trans ht.1, ht.2⟩
      · intro ht
        by_cases hta : t ≤ α
        · exact Or.inr (Or.inl ⟨ht.1, hta⟩)
        by_cases hbt : β ≤ t
        · exact Or.inr (Or.inr ⟨hbt, ht.2⟩)
        exact Or.inl ⟨(le_of_not_ge hta), le_of_not_ge hbt⟩
    rw [hleft, hright, ← image_union, ← image_union, hcover, hfs]
  · have hinterval : Icc α β ∩ Icc 0 α = ({α} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.2.2 ht.1.1
      · rintro rfl
        exact ⟨⟨le_rfl, hαβ.le⟩, ⟨hα.1, le_rfl⟩⟩
    have hinter : f '' (Icc α β ∩ Icc 0 α) = f '' Icc α β ∩ f '' Icc 0 α :=
      image_inter_on fun x hx y hy hxy => hi ⟨hx.1, hx.2.trans hα.2⟩ (hm hy) hxy
    rw [hleft, ← hinter, hinterval, image_singleton, hfα]
  · have hinterval : Icc α β ∩ Icc β 1 = ({β} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hαβ.le, le_rfl⟩, ⟨le_rfl, hβ.2⟩⟩
    have hinter : f '' (Icc α β ∩ Icc β 1) = f '' Icc α β ∩ f '' Icc β 1 :=
      image_inter_on fun x hx y hy hxy => hi ⟨hβ.1.trans hx.1, hx.2⟩ (hm hy) hxy
    rw [hright, ← hinter, hinterval, image_singleton, hfβ]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLIntervalEndpointExtension
section
/-!
# Interval maps retaining two prescribed endpoint germs

Paste the two disjoint original end maps, and extend their
inner-endpoint map over the literal remaining middle. Both
prescribed closed endpoint intervals are retained in full.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19 and
M76 derivation 291.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Prescribed endpoint-preserving finite PL maps on two
disjoint end intervals extend over the whole actual interval.
The maps are retained on both full carriers, with exact
marked-piece incidence. See Hudson pp. 15--19 and
M76 derivation 291. -/
theorem IsFinitePLBallPair.exists_extension_of_disjoint_end_intervals
    {s : Set X} {t : Set Y} (d : Bool → Set X) (D : Bool → Set Y)
    (a c : Bool → X) (A C : Bool → Y)
    (hs : IsFinitePLBallPair ℝ s {a false, a true})
    (ht : IsFinitePLBallPair ℝ t {A false, A true})
    (hd : ∀ i, IsFinitePLBallPair ℝ (d i) {a i, c i})
    (hD : ∀ i, IsFinitePLBallPair ℝ (D i) {A i, C i})
    (hds : ∀ i, d i ⊆ s) (hDt : ∀ i, D i ⊆ t)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i, a i ≠ c i) (hAC : ∀ i, A i ≠ C i)
    (hdis : Disjoint (d false) (d true)) (hDis : Disjoint (D false) (D true))
    (e : ∀ i, d i ≃ₜ D i) (he : ∀ i, (e i).IsFinitePL)
    (hea : ∀ i, (e i ⟨a i, (hd i).1 (Or.inl rfl)⟩ : Y) = A i)
    (hec : ∀ i, (e i ⟨c i, (hd i).1 (Or.inr rfl)⟩ : Y) = C i) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ i (x : d i), H ⟨x, hds i x.property⟩ = ⟨e i x, hDt i (e i x).property⟩) ∧
      (∀ i (x : s), (x : X) ∈ d i ↔ (H x : Y) ∈ D i) ∧
      ∀ i, (H ⟨a i, hds i ((hd i).1 (Or.inl rfl))⟩ : Y) = A i := by
  have hdtrue : IsFinitePLBallPair ℝ (d true) {c true, a true} := by
    simpa only [pair_comm] using hd true
  have hDtrue : IsFinitePLBallPair ℝ (D true) {C true, A true} := by
    simpa only [pair_comm] using hD true
  obtain ⟨m, hm, _, hunion, hm₀, hm₁⟩ :=
    hs.exists_middle_between_disjoint_ends (hd false) hdtrue (hds false) (hds true)
      ha (hac false) (hac true).symm hdis
  obtain ⟨M, hM, _, hUnion, hM₀, hM₁⟩ :=
    ht.exists_middle_between_disjoint_ends (hD false) hDtrue (hDt false) (hDt true)
      hA (hAC false) (hAC true).symm hDis
  have hoverlap (x : d false) : (x : X) ∈ d true ↔ (e false x : Y) ∈ D true :=
    iff_of_false (fun hx => disjoint_left.mp hdis x.property hx)
      (fun hx => disjoint_left.mp hDis (e false x).property hx)
  have hagree (x : X) (hx₀ : x ∈ d false) (hx₁ : x ∈ d true) :
      (e false ⟨x, hx₀⟩ : Y) = e true ⟨x, hx₁⟩ :=
    (disjoint_left.mp hdis hx₀ hx₁).elim
  obtain ⟨E, hE, hE₀, hE₁⟩ :=
    Homeomorph.exists_union_finitePL (e false) (e true) (he false) (he true) hoverlap hagree
  have hcends (i : Bool) : c i ∈ d false ∪ d true := by
    cases i with
    | false => exact Or.inl ((hd false).1 (Or.inr rfl))
    | true => exact Or.inr ((hd true).1 (Or.inr rfl))
  have hEc (i : Bool) : (E ⟨c i, hcends i⟩ : Y) = C i := by
    cases i with
    | false => exact (hE₀ ⟨c false, (hd false).1 (Or.inr rfl)⟩).trans (hec false)
    | true => exact (hE₁ ⟨c true, (hd true).1 (Or.inr rfl)⟩).trans (hec true)
  have hEciff (i : Bool) (x : (d false ∪ d true : Set X)) :
      (E x : Y) = C i ↔ (x : X) = c i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (E.injective (Subtype.ext (hx.trans (hEc i).symm)))
    · intro hx
      have hxeq : x = ⟨c i, hcends i⟩ := Subtype.ext hx
      simpa only [hxeq] using hEc i
  have hinter : m ∩ (d false ∪ d true) = {c false, c true} := by
    rw [inter_union_distrib_left, hm₀, hm₁, singleton_union]
  have hInter : M ∩ (D false ∪ D true) = {C false, C true} := by
    rw [inter_union_distrib_left, hM₀, hM₁, singleton_union]
  have hmem (x : (d false ∪ d true : Set X)) :
      (x : X) ∈ ({c false, c true} : Set X) ↔ (E x : Y) ∈ ({C false, C true} : Set Y) := by
    simp only [mem_insert_iff, mem_singleton_iff, hEciff]
  obtain ⟨H₀, hH₀, hkeepE, _, _⟩ :=
    hm.exists_union_homeomorph_of_boundary_piece hM hinter hInter E hE hmem
  let H : s ≃ₜ t := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hUnion))
  have hH : H.IsFinitePL := hH₀.setCongr hunion hUnion
  have hkeep (i : Bool) (x : d i) : H ⟨x, hds i x.property⟩ =
      ⟨e i x, hDt i (e i x).property⟩ := by
    apply Subtype.ext
    cases i with
    | false =>
        exact (congrArg (fun y : (M ∪ (D false ∪ D true) : Set Y) => (y : Y))
          (hkeepE ⟨x, Or.inl x.property⟩)).trans (hE₀ x)
    | true =>
        exact (congrArg (fun y : (M ∪ (D false ∪ D true) : Set Y) => (y : Y))
          (hkeepE ⟨x, Or.inr x.property⟩)).trans (hE₁ x)
  exact ⟨H, hH, hkeep,
    fun i => H.mem_subset_iff_of_extension (e i) (hds i) (hDt i) (hkeep i),
    fun i => (congrArg (fun y : t => (y : Y))
      (hkeep i ⟨a i, (hd i).1 (Or.inl rfl)⟩)).trans (hea i)⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.FinitePLIntervalPrismRim
section
/-!
# One horizontal side and the other three sides of an interval prism

The whole prescribed interval gives a rectangle. Each horizontal
side is an interval with its original endpoints; the complete
complementary three-side arc is obtained from its exact rim. This is
the marked rectangle used to remove an actual assigned vertex band.
See Hudson 1969, pp.15--19, 58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite PL interval times a nondegenerate interval has either
whole horizontal side and its literal other three sides as two PL
rim arcs. Every original endpoint is retained. See derivation351. -/
theorem IsFinitePLBallPair.interval_prism_rim_arcs
    {s : Set E} {a b : E} (hs : IsFinitePLBallPair ℝ s {a, b}) (hab : a ≠ b)
    {α β : ℝ} (hαβ : α < β) (j : Bool) :
    let t := if j then β else α
    let u := if j then α else β
    IsFinitePLBallPair ℝ (s ×ˢ {t}) {(a, t), (b, t)} ∧
      IsFinitePLBallPair ℝ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) {(a, t), (b, t)} ∧
      (s ×ˢ {t}) ∪ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) =
        ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {α, β}) ∧
      (s ×ˢ {t}) ∩ (({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})) =
        {(a, t), (b, t)} := by
  let t := if j then β else α
  let u := if j then α else β
  let A := s ×ˢ {t}
  let W := ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {u})
  let Q := ({a, b} ×ˢ Icc α β) ∪ (s ×ˢ {α, β})
  let Z := ({(a, t), (b, t)} : Set (E × ℝ))
  have htm : t ∈ Icc α β := by cases j <;> simp [t, hαβ.le]
  have htu : t ≠ u := by cases j <;> simp [t, u, hαβ.ne, hαβ.ne']
  have hside : IsFinitePLBallPair ℝ A Z := by
    have h := hs.prod_singleton t
    have he : ({a, b} : Set E) ×ˢ {t} = Z := by
      ext x
      simp only [Z, mem_prod, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
      tauto
    rw [he] at h
    exact h
  have hrect : IsFinitePLBallPair (ℝ × ℝ) (s ×ˢ Icc α β) Q :=
    hs.prod (isFinitePLBallPair_Icc hαβ)
  have hcover : A ∪ W = Q := by
    ext x
    cases j <;> simp only [A, W, Q, t, u, Bool.false_eq_true, ite_false, ite_true,
      mem_union, mem_prod, mem_insert_iff, mem_singleton_iff] <;> tauto
  have hinter : A ∩ W = Z := by
    ext x
    constructor
    · rintro ⟨hxA, hxW | hxW⟩
      · rcases hxW.1 with ha | hb
        · exact Or.inl (Prod.ext ha hxA.2)
        · exact Or.inr (Prod.ext hb hxA.2)
      · exact False.elim (htu (hxA.2.symm.trans hxW.2))
    · rintro (rfl | rfl)
      · exact ⟨⟨hs.1 (Or.inl rfl), rfl⟩, Or.inl ⟨Or.inl rfl, htm⟩⟩
      · exact ⟨⟨hs.1 (Or.inr rfl), rfl⟩, Or.inl ⟨Or.inr rfl, htm⟩⟩
  have hne : (a, t) ≠ (b, t) := fun he => hab (congrArg Prod.fst he)
  obtain ⟨V, hV, hAV, hIV⟩ := hrect.exists_boundary_arc_complement hside
    (subset_union_left.trans hcover.subset) hne
  have hVW : V = W := by
    ext x
    have hc := Set.ext_iff.mp hcover x
    have hi := Set.ext_iff.mp hinter x
    have hcV := Set.ext_iff.mp hAV x
    have hiV := Set.ext_iff.mp hIV x
    change (x ∈ A ∨ x ∈ W) ↔ x ∈ Q at hc
    change (x ∈ A ∧ x ∈ W) ↔ x ∈ Z at hi
    change (x ∈ A ∨ x ∈ V) ↔ x ∈ Q at hcV
    change (x ∈ A ∧ x ∈ V) ↔ x ∈ Z at hiV
    by_cases hxA : x ∈ A
    · constructor
      · exact fun hx => (hi.mpr (hiV.mp ⟨hxA, hx⟩)).2
      · exact fun hx => (hiV.mpr (hi.mp ⟨hxA, hx⟩)).2
    · constructor
      · exact fun hx => (hc.mpr (hcV.mp (Or.inr hx))).resolve_left hxA
      · exact fun hx => (hcV.mpr (hc.mp (Or.inr hx))).resolve_left hxA
  have hW : IsFinitePLBallPair ℝ W Z := by
    rw [← hVW]
    exact hV
  exact ⟨hside, hW, hcover, hinter⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.HamiltonProperDiskIntervalHalfProduct
section
/-!
# An interval half-product retaining its two whole end fibers

The other three sides of the rectangle form one interval. Extend its
two complete prescribed end intervals, paste with the central identity,
then extend the entire disk boundary. See Hudson pp.15--19, 58--63 and
M76 derivation351d. This is shared by the actual edge and frontier-vertex
products; its hypotheses are the explicit pieces of those constructions.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_vertical_image_chart {α β : ℝ} (hαβ : α < β)
    (a : E) (f : ℝ → E) (hf : FinitePiecewiseAffineOn f (Icc α β))
    (hi : InjOn f (Icc α β)) :
    IsFinitePLBallPair ℝ ({a} ×ˢ Icc α β : Set (E × ℝ)) {(a, α), (a, β)} ∧
      ∃ e : ({a} ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ (f '' Icc α β),
        e.IsFinitePL ∧ ∀ x, (e x : E) = f (x : E × ℝ).2 := by
  have hI := isFinitePLBallPair_Icc hαβ
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  let j : ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ a).prod (ContinuousAffineMap.id ℝ ℝ)
  have hj : FinitePiecewiseAffineOn j (Icc α β) :=
    ⟨K, hK, hKI, K.affineOnFaces_affine j⟩
  have hji : InjOn j (Icc α β) := fun _ _ _ _ h => congrArg Prod.snd h
  have hjimage : j '' Icc α β = ({a} ×ˢ Icc α β : Set (E × ℝ)) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨x.2, ht, Prod.ext hx.symm rfl⟩
  have hpair := hI.affine_image j hji
  have hpair' : IsFinitePLBallPair ℝ ({a} ×ˢ Icc α β : Set (E × ℝ))
      {(a, α), (a, β)} := by
    rw [hjimage, image_pair] at hpair
    simpa only [j, ContinuousAffineMap.prod_apply, ContinuousAffineMap.coe_const,
      ContinuousAffineMap.coe_id, Function.const_apply, id_eq] using hpair
  have hex := hj.exists_homeomorph_image hji
  rw [hjimage] at hex
  obtain ⟨J, hJ, hJval⟩ := hex
  obtain ⟨F, hF, hFval⟩ := hf.exists_homeomorph_image hi
  refine ⟨hpair', J.symm.trans F, hJ.symm.trans hF, ?_⟩
  intro x
  have hx : J ⟨(x : E × ℝ).2, x.property.2⟩ = x := by
    apply Subtype.ext
    rw [hJval]
    exact Prod.ext x.property.1.symm rfl
  change (F (J.symm x) : E) = f (x : E × ℝ).2
  have hinv : J.symm x = ⟨(x : E × ℝ).2, x.property.2⟩ := by
    exact (congrArg J.symm hx.symm).trans (J.symm_apply_apply _)
  rw [hinv, hFval]

private theorem exists_horizontal_identity {B : Set E} {a z : E}
    (hB : IsFinitePLBallPair ℝ B {a, z}) (α : ℝ) :
    ∃ e : (B ×ˢ {α} : Set (E × ℝ)) ≃ₜ B,
      e.IsFinitePL ∧ ∀ x, (e x : E) = (x : E × ℝ).1 := by
  have hcopy := hB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ := hcopy
  let j : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E α)
  have hj : FinitePiecewiseAffineOn j B := ⟨K, hK, hKB, K.affineOnFaces_affine j⟩
  have hji : InjOn j B := fun _ _ _ _ h => congrArg Prod.fst h
  have hjimage : j '' B = (B ×ˢ {α} : Set (E × ℝ)) := by
    change (fun x : E => (x, α)) '' B = B ×ˢ {α}
    exact (prod_singleton (s := B) (b := α)).symm
  have hex := hj.exists_homeomorph_image hji
  rw [hjimage] at hex
  obtain ⟨J, hJ, hJval⟩ := hex
  refine ⟨J.symm, hJ.symm, ?_⟩
  intro x
  have hx : J ⟨(x : E × ℝ).1, x.property.1⟩ = x := by
    apply Subtype.ext
    rw [hJval]
    exact Prod.ext rfl x.property.2.symm
  have hinv : J.symm x = ⟨(x : E × ℝ).1, x.property.1⟩ := by
    exact (congrArg J.symm hx.symm).trans (J.symm_apply_apply _)
  exact congrArg Subtype.val hinv

/-- A full interval rectangle extends over an actual half-disk while
retaining the central identity and both complete endpoint fibers.
The entire remaining three-side arc is exactly the stated outer rim.
See Hudson pp.15--19 and derivation351d. -/
theorem exists_interval_half_product {B N Q : Set E} (a : Bool → E)
    (hB : IsFinitePLBallPair ℝ B {a false, a true}) (ha : a false ≠ a true)
    (hN : IsFinitePLBallPair (ℝ × ℝ) N (B ∪ Q))
    (hQ : IsFinitePLBallPair ℝ Q {a false, a true})
    (hBQ : B ∩ Q = {a false, a true}) {α β : ℝ} (hαβ : α < β)
    (F : Bool → ℝ → E)
    (hF : ∀ i, FinitePiecewiseAffineOn (F i) (Icc α β))
    (hi : ∀ i, InjOn (F i) (Icc α β))
    (hFa : ∀ i, F i α = a i)
    (hFQ : ∀ i, F i '' Icc α β ⊆ Q)
    (hdis : Disjoint (F false '' Icc α β) (F true '' Icc α β)) :
    ∃ H : (B ×ˢ Icc α β : Set (E × ℝ)) ≃ₜ N, H.IsFinitePL ∧
      (∀ x : B, (H ⟨((x : E), α), x.property, le_rfl, hαβ.le⟩ : E) = x) ∧
      (∀ i (t : Icc α β),
        (H ⟨(a i, (t : ℝ)), by
          refine ⟨hB.1 ?_, t.property⟩
          cases i <;> simp⟩ : E) = F i t) ∧
      (∀ x : (B ×ˢ Icc α β : Set (E × ℝ)),
        (H x : E) ∈ Q ↔ (x : E × ℝ).1 ∈ ({a false, a true} : Set E) ∨
          (x : E × ℝ).2 = β) ∧
      ∀ x : (B ×ˢ Icc α β : Set (E × ℝ)),
        (H x : E) ∈ B ↔ (x : E × ℝ).2 = α := by
  have hI := isFinitePLBallPair_Icc hαβ
  let A : Set (E × ℝ) := B ×ˢ {α}
  let U : Set (E × ℝ) := ({a false, a true} ×ˢ Icc α β) ∪ (B ×ˢ {β})
  let d : Bool → Set (E × ℝ) := fun i => {a i} ×ˢ Icc α β
  let D : Bool → Set E := fun i => F i '' Icc α β
  let aS : Bool → E × ℝ := fun i => (a i, α)
  let cS : Bool → E × ℝ := fun i => (a i, β)
  let C : Bool → E := fun i => F i β
  have harcs := hB.interval_prism_rim_arcs ha hαβ false
  change IsFinitePLBallPair ℝ A {aS false, aS true} ∧
    IsFinitePLBallPair ℝ U {aS false, aS true} ∧
    A ∪ U = ({a false, a true} ×ˢ Icc α β) ∪ (B ×ˢ {α, β}) ∧
    A ∩ U = {aS false, aS true} at harcs
  have hdi (i : Bool) :
      IsFinitePLBallPair ℝ (d i) {aS i, cS i} ∧
        ∃ e : d i ≃ₜ D i, e.IsFinitePL ∧
          ∀ x, (e x : E) = F i (x : E × ℝ).2 :=
    exists_vertical_image_chart hαβ (a i) (F i) (hF i) (hi i)
  choose e he heval using fun i => (hdi i).2
  have hDi (i : Bool) : IsFinitePLBallPair ℝ (D i) {a i, C i} := by
    simpa only [D, C, image_pair, hFa i] using hI.image (hF i) (hi i)
  have hds (i : Bool) : d i ⊆ U := by
    intro x hx
    refine Or.inl ⟨?_, hx.2⟩
    cases i
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have hsourceDis : Disjoint (d false) (d true) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact ha (hx.1.symm.trans hy.1)
  have hAC (i : Bool) : a i ≠ C i := by
    intro h
    exact hαβ.ne (hi i ⟨le_rfl, hαβ.le⟩ ⟨hαβ.le, le_rfl⟩ ((hFa i).trans h))
  obtain ⟨u, hu, hukeep, _, hua⟩ :=
    IsFinitePLBallPair.exists_extension_of_disjoint_end_intervals
      d D aS cS a C harcs.2.1 hQ (fun i => (hdi i).1) hDi hds hFQ
      (fun h => ha (congrArg Prod.fst h)) ha
      (fun _ h => hαβ.ne (congrArg Prod.snd h)) hAC hsourceDis hdis e he
      (fun i => (heval i _).trans (hFa i)) (fun i => heval i _)
  obtain ⟨z, hz, hzval⟩ := exists_horizontal_identity hB α
  have hAz (x : A) : (x : E × ℝ) ∈ U ↔ (z x : E) ∈ Q := by
    have hsource : (x : E × ℝ) ∈ U ↔
        (x : E × ℝ) ∈ ({aS false, aS true} : Set (E × ℝ)) := by
      rw [← harcs.2.2.2]
      simp only [mem_inter_iff, x.property, true_and]
    have htarget : (z x : E) ∈ Q ↔ (z x : E) ∈ ({a false, a true} : Set E) := by
      rw [← hBQ]
      simp only [mem_inter_iff, (z x).property, true_and]
    rw [hsource, htarget, hzval]
    have htime : (x : E × ℝ).2 = α := x.property.2
    simp only [aS, mem_insert_iff, mem_singleton_iff, Prod.ext_iff, htime, and_true]
  have hagree (x : E × ℝ) (hxA : x ∈ A) (hxU : x ∈ U) :
      (z ⟨x, hxA⟩ : E) = u ⟨x, hxU⟩ := by
    have hxends : x ∈ ({aS false, aS true} : Set (E × ℝ)) :=
      harcs.2.2.2.subset ⟨hxA, hxU⟩
    rw [hzval]
    rcases hxends with hx | hx
    · have h := hua false
      have heq : (⟨x, hxU⟩ : U) = ⟨aS false, hds false ((hdi false).1.1 (Or.inl rfl))⟩ :=
        Subtype.ext hx
      rw [heq, h]
      exact congrArg Prod.fst hx
    · have h := hua true
      have heq : (⟨x, hxU⟩ : U) = ⟨aS true, hds true ((hdi true).1.1 (Or.inl rfl))⟩ :=
        Subtype.ext hx
      rw [heq, h]
      exact congrArg Prod.fst hx
  obtain ⟨v, hv, hvA, hvU⟩ := Homeomorph.exists_union_finitePL z u hz hu hAz hagree
  have hrect : IsFinitePLBallPair (ℝ × ℝ) (B ×ˢ Icc α β) (A ∪ U) := by
    rw [harcs.2.2.1]
    exact hB.prod hI
  obtain ⟨H, hH, hHv, _⟩ := hrect.exists_extension hN v hv
  have hHA (x : A) : (H ⟨x, hrect.1 (Or.inl x.property)⟩ : E) = z x :=
    (congrArg Subtype.val (hHv ⟨x, Or.inl x.property⟩)).trans (hvA x)
  have hHU (x : U) : (H ⟨x, hrect.1 (Or.inr x.property)⟩ : E) = u x :=
    (congrArg Subtype.val (hHv ⟨x, Or.inr x.property⟩)).trans (hvU x)
  have hAmem := H.mem_subset_iff_of_extension z
    (fun _ hx => hrect.1 (Or.inl hx)) (fun _ hx => hN.1 (Or.inl hx))
    (fun x => Subtype.ext (hHA x))
  have hUmem := H.mem_subset_iff_of_extension u
    (fun _ hx => hrect.1 (Or.inr hx)) (fun _ hx => hN.1 (Or.inr hx))
    (fun x => Subtype.ext (hHU x))
  refine ⟨H, hH, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hHA ⟨((x : E), α), x.property, rfl⟩).trans (hzval _)
  · intro i t
    have h := congrArg Subtype.val (hukeep i ⟨(a i, (t : ℝ)), rfl, t.property⟩)
    exact (hHU ⟨(a i, (t : ℝ)), hds i ⟨rfl, t.property⟩⟩).trans
      (h.trans (heval i _))
  · intro x
    rw [← hUmem x]
    change (((x : E × ℝ).1 ∈ {a false, a true} ∧ (x : E × ℝ).2 ∈ Icc α β) ∨
      ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 = β)) ↔ _
    simp only [x.property.1, x.property.2, and_true, true_and]
  · intro x
    rw [← hAmem x]
    change ((x : E × ℝ).1 ∈ B ∧ (x : E × ℝ).2 = α) ↔ _
    simp only [x.property.1, true_and]

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Products.BoundaryEdgeProducts
section
/-!
# Whole boundary-edge products retaining the chosen triangle fibers

The actual dual disk and both complete marked arcs supply the
rectangle extension. Every original triangle coface keeps its full
previous map. See Hudson1969, pp.15--19,58--63 and PrimeReduction011.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]

local notation "I" => Icc (0 : ℝ) 1

/-- The original edge geometry extends the already chosen complete
triangle fibers. The entire physical boundary and opposite rim have
the stated exact preimages. See Prime011, sections1--5. -/
theorem BoundaryTriangleFibers.exists_edge_product (F : BoundaryTriangleFibers K L)
    (hLK : L ≤ K) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hI : IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space) :
    ∃ g : E × ℝ → E,
      FinitePiecewiseAffineOn g ((L.barycentricDualBlock s).space ×ˢ I) ∧
      InjOn g ((L.barycentricDualBlock s).space ×ˢ I) ∧
      g '' ((L.barycentricDualBlock s).space ×ˢ I) = (K.barycentricDualBlock s).space ∧
      (∀ x ∈ (L.barycentricDualBlock s).space, g (x, 0) = x) ∧
      (∀ t ∈ L.faces, s ⊆ t → t.card = 3 → ∀ r ∈ I,
        g (t.centroid ℝ id, r) = F.map t r) ∧
      (∀ x ∈ (L.barycentricDualBlock s).space ×ˢ I, g x ∈ L.space ↔ x.2 = 0) ∧
      ∀ x ∈ (L.barycentricDualBlock s).space ×ˢ I,
        g x ∈ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ↔
          x.1 ∈ (L.barycentricDualBlock s).space ∩
            ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∨ x.2 = 1 := by
  classical
  obtain ⟨hN, hcontact, t, u, ht, hu, htc, huc, hst, hsu, htu, hcofaces,
    hB, hW, _, hBW, htB, huB, _, _, hdis⟩ :=
    K.exists_boundary_edge_dual_marks L hLK hLcard hfull hs hscard hends hI
  let W := (L.barycentricDualBlock s).space
  let N := (K.barycentricDualBlock s).space
  let B := ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space
  let a : Bool → E := Bool.rec (t.centroid ℝ id) (u.centroid ℝ id)
  let f : Bool → ℝ → E := Bool.rec (F.map t) (F.map u)
  have ha : a false ≠ a true := by
    intro he
    have he' : (⟨t, ht⟩ : L.faces) = ⟨u, hu⟩ := L.faceCentroid_injective he
    exact htu (congrArg Subtype.val he')
  have hN' : IsFinitePLBallPair (ℝ × ℝ) N (W ∪ B) := by
    simpa only [union_comm] using hN
  have hWB : W ∩ B = {a false, a true} := by
    simpa only [inter_comm] using hBW
  have hf (i : Bool) : FinitePiecewiseAffineOn (f i) I := by
    cases i
    · exact F.piecewiseAffine t ht htc
    · exact F.piecewiseAffine u hu huc
  have hi (i : Bool) : InjOn (f i) I := by
    cases i
    · exact F.injective t ht htc
    · exact F.injective u hu huc
  have h0 (i : Bool) : f i 0 = a i := by
    cases i
    · exact F.central t ht htc
    · exact F.central u hu huc
  have hmaps (i : Bool) : f i '' I ⊆ B := by
    cases i
    · change F.map t '' I ⊆ B
      rw [F.image_eq t ht htc]
      exact htB
    · change F.map u '' I ⊆ B
      rw [F.image_eq u hu huc]
      exact huB
  have hdis' : Disjoint (f false '' I) (f true '' I) := by
    change Disjoint (F.map t '' I) (F.map u '' I)
    rw [F.image_eq t ht htc, F.image_eq u hu huc]
    exact hdis
  obtain ⟨H, hH, hH0, hHf, hHB, hHW⟩ :=
    PoincareMT.M76.HamiltonIndexOne.exists_interval_half_product a hW ha hN' hB hWB
      zero_lt_one f hf hi h0 hmaps hdis'
  obtain ⟨g, hg, hval⟩ := hH
  have hgi : InjOn g (W ×ˢ I) := by
    intro x hx y hy he
    have he' : H ⟨x, hx⟩ = H ⟨y, hy⟩ := by
      apply Subtype.ext
      exact (hval ⟨x, hx⟩).trans (he.trans (hval ⟨y, hy⟩).symm)
    exact congrArg Subtype.val (H.injective he')
  have him : g '' (W ×ˢ I) = N := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hval ⟨x, hx⟩) ▸ (H ⟨x, hx⟩).property
    · intro y hy
      let x := H.symm ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      exact (hval x).symm.trans (congrArg Subtype.val (H.apply_symm_apply ⟨y, hy⟩))
  have haW (i : Bool) : a i ∈ W := by
    apply hW.1
    cases i <;> simp [a]
  have hkeep (i : Bool) (r : ℝ) (hr : r ∈ I) : g (a i, r) = f i r :=
    (hval ⟨(a i, r), haW i, hr⟩).symm.trans (hHf i ⟨r, hr⟩)
  have hphysical (y : E) (hy : y ∈ N) : y ∈ L.space ↔ y ∈ W :=
    ⟨fun h => hcontact.subset ⟨hy, h⟩, fun h => (hcontact.symm.subset h).2⟩
  refine ⟨g, hg, hgi, him, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact (hval ⟨(x, 0), hx, le_rfl, zero_le_one⟩).symm.trans (hH0 ⟨x, hx⟩)
  · intro v hv hsv hvc r hr
    rcases hcofaces v hv hsv hvc with rfl | rfl
    · exact hkeep false r hr
    · exact hkeep true r hr
  · intro x hx
    rw [← hval ⟨x, hx⟩]
    exact (hphysical _ (H ⟨x, hx⟩).property).trans (hHW ⟨x, hx⟩)
  · intro x hx
    change g x ∈ B ↔ x.1 ∈ W ∩ B ∨ x.2 = 1
    rw [← hval ⟨x, hx⟩, hWB]
    exact hHB ⟨x, hx⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Products.ProtectedBoundaryEdgeProducts
section
/-!
# Original edge products on the same protected finite model

Construct one triangle family and every incident edge extension from
the actual protected domain. The original inverse, three full marked
carriers and every chart star remain fixed. See PrimeReduction011.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- The protected input constructs one complete family of original
edge products, all using the same triangle maps. No triangle, disk or
product supplier occurs. This does not assert a global collar.
See Prime011, section5. -/
theorem exists_protected_boundary_edge_products
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ T : SimplicialComplex.BoundaryTriangleFibers K (A 0),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).faceLink t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).faceLink {p}).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 →
        IsFinitePLBallPair ℝ (K.faceLink t).space ((A 0).faceLink t).space) ∧
      ∀ t ∈ (A 0).faces, t.card = 2 → ∃ P : (s → ℝ × V3) × ℝ → (s → ℝ × V3),
        FinitePiecewiseAffineOn P (((A 0).barycentricDualBlock t).space ×ˢ I) ∧
        InjOn P (((A 0).barycentricDualBlock t).space ×ˢ I) ∧
        P '' (((A 0).barycentricDualBlock t).space ×ˢ I) = (K.barycentricDualBlock t).space ∧
        (∀ x ∈ ((A 0).barycentricDualBlock t).space, P (x, 0) = x) ∧
        (∀ u ∈ (A 0).faces, t ⊆ u → u.card = 3 → ∀ r ∈ I,
          P (u.centroid ℝ id, r) = T.map u r) ∧
        (∀ x ∈ ((A 0).barycentricDualBlock t).space ×ˢ I,
          P x ∈ (A 0).space ↔ x.2 = 0) ∧
        ∀ x ∈ ((A 0).barycentricDualBlock t).space ×ˢ I,
          P x ∈ ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ↔
            x.1 ∈ ((A 0).barycentricDualBlock t).space ∩
              ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∨ x.2 = 1 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    _, hedge⟩ := exists_protected_boundary_edge_model hR he hDR b
  let : Fintype K.faces := hK.fintype
  let hL := (hA 0).2.1
  let : Fintype (A 0).faces := hL.fintype
  obtain ⟨T⟩ := K.exists_boundary_triangle_fibers (A 0) (hA 0).1 hpure hBpure
    (fun t ht htc => (hfacets t ((hA 0).1 ht) htc).1 ht)
  have hBcard : ∀ t ∈ (A 0).faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, huc⟩ := hBpure t ht
    exact (Finset.card_le_card htu).trans (le_of_eq huc)
  refine ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    hedge, ?_⟩
  intro t ht htc
  exact T.exists_edge_product (hA 0).1 hBcard (hA 0).2.2 ht htc
    (hBedge t ht htc) (hedge t ht htc)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Maps.RadialSectionConeExtension
section
/-!
# Coning a prescribed map onto the complete radial frontier section

The target is the actual star intersected with a convex neighborhood.
It need not be the entire convex body. The same affine cone construction
retains every link value and its radial formula. See Hudson pp.15--19,
58--63 and PrimeReduction derivation012, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- Extend the entire prescribed link map to the original star and its
literal convex section, with the same affine radial formulas. -/
theorem IsFinitePL.exists_closedStar_section_extension_radial
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {C : Set E}
    {e : (K.link 0).space ≃ₜ ((K.closedStar 0).space ∩ frontier C : Set E)}
    (he : e.IsFinitePL) (hC : IsCompact C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space) :
    ∃ (g : E → E)
      (H : (K.closedStar 0).space ≃ₜ ((K.closedStar 0).space ∩ C : Set E)),
      H.IsFinitePL ∧ (∀ x, (H x : E) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      ∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : E)) = r • (e x : E) := by
  classical
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.exists_finite_refinement_of_space_subset
    (K.link 0) hJ (SimplicialComplex.finite_link_faces hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.space_eq.trans hJs
  have hfR := hRJ.affineOnFaces hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.embeddedImage hinj
  have hLs : L.space = (K.closedStar 0).space ∩ frontier C := by
    rw [hfR.embeddedImage_space, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have hLfrontier : L.space ⊆ frontier C := hLs.subset.trans inter_subset_right
  have hsection : ((K.closedStar 0).space ∩ frontier C).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property⟩
  have hlinR := R.linearIndependent_faces_of_face_containment (K.link 0)
    (fun _ hs => SimplicialComplex.linearIndependent_of_mem_link_zero hs) hRK
  have hradR : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.injOn_normalize_link
  have hlinL := L.linearIndependent_faces_of_space_subset_frontier hcv hC0 hLfrontier
  have hradL : InjOn (NormedSpace.normalize : E → E) L.space :=
    (hcv.injOn_normalize_frontier hC0).mono hLfrontier
  have hconeR : (R.coneAtZero hlinR hradR).space = (K.closedStar 0).space := by
    rw [R.coneAtZero_space_eq_convexJoin hlinR hradR (hRs.symm ▸ hne), hRs,
      ← SimplicialComplex.coneAtZero_link_eq_closedStar K hzero]
    exact ((K.link 0).coneAtZero_space_eq_convexJoin
      (fun _ hs => SimplicialComplex.linearIndependent_of_mem_link_zero hs)
      K.injOn_normalize_link hne).symm
  have hconeL : (L.coneAtZero hlinL hradL).space = (K.closedStar 0).space ∩ C := by
    rw [L.coneAtZero_space_eq_convexJoin hlinL hradL (hLs.symm ▸ hsection), hLs]
    exact K.convexJoin_closedStar_frontier_eq_inter hC hcv hC0 hdisj hsection
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.exists_cone_extension_affine hinj hR hlinR hradR hlinL hradL
  have hHPL : H.IsFinitePL :=
    ⟨g, hg.finitePiecewiseAffineOn
      (SimplicialComplex.finite_coneAtZero_faces hR hlinR hradR), hH⟩
  let G := (Homeomorph.setCongr hconeR.symm).trans
    (H.trans (Homeomorph.setCongr hconeL))
  refine ⟨g, G, hHPL.setCongr hconeR hconeL, ?_, hg0, ?_, ?_⟩
  · intro x
    exact hH ⟨x, hconeR.symm.subset x.property⟩
  · intro x
    exact (hbase (hRs.symm.subset x.property)).trans (hef x).symm
  · intro x r hr
    rw [hg.cone_extension_smul hg0 hbase (hRs.symm.subset x.property) hr, ← hef x]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialRescalingPlane
section
/-!
# Aligned planes survive positive radial vertex interpolation

On an aligned simplex, the original plane functional and its
composite with the radial map have the same zero vertices and
one weak sign. Their whole zero-face hulls therefore agree.
See Cairns 1940, pp. 801--802, Hudson 1969, pp. 12--19 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two nonnegative affine functions on a finite simplex hull
have the same full zero locus if their zero vertices agree.
Independence of the vertices is unnecessary.
See Hudson pp. 12--14 and M76 derivation 248. -/
theorem affine_eq_zero_iff_of_vertex_zeros (s : Finset E)
    (A B : E →ᵃ[ℝ] ℝ) (hA : ∀ v ∈ s, 0 ≤ A v) (hB : ∀ v ∈ s, 0 ≤ B v)
    (hzero : ∀ v ∈ s, A v = 0 ↔ B v = 0) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) : A x = 0 ↔ B x = 0 := by
  constructor
  · intro hAx
    have hz := s.mem_convexHull_zero_vertices A hA hx hAx
    exact convexHull_min (fun v hv => (hzero v hv.1).mp hv.2)
      ((convex_singleton (0 : ℝ)).affine_preimage B) hz
  · intro hBx
    have hz := s.mem_convexHull_zero_vertices B hB hx hBx
    exact convexHull_min (fun v hv => (hzero v hv.1).mpr hv.2)
      ((convex_singleton (0 : ℝ)).affine_preimage A) hz

end Finset

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → E}

/-- A face-affine positive radial vertex map retains the
complete zero set of every aligned linear functional. The
argument concerns the actual interpolated map, not a radial
formula at nonvertices. See Cairns pp. 801--802 and
M76 derivation 248. -/
theorem AffineOnFaces.linear_zero_iff_of_positive_vertex_rescaling
    (hf : K.AffineOnFaces f) (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (hvertex : EqOn f (fun x => r x • x) K.vertices)
    (C : E →ₗ[ℝ] ℝ) (hC : K.RespectsAffineHyperplane C.toAffineMap) :
    ∀ x ∈ K.space, C (f x) = 0 ↔ C x = 0 := by
  intro x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have hpositive (L : E →ₗ[ℝ] ℝ) (hL : ∀ v ∈ s, 0 ≤ L v) :
      L (f x) = 0 ↔ L x = 0 := by
    have hval (v : E) (hv : v ∈ s) : L (a v) = r v * L v := by
      rw [← ha (subset_convexHull ℝ _ hv), hvertex (K.face_subset_vertices hs hv),
        map_smul, smul_eq_mul]
    have hLa (v : E) (hv : v ∈ s) : 0 ≤ L (a v) := by
      rw [hval v hv]
      exact mul_nonneg (hr v (K.face_subset_vertices hs hv)).le (hL v hv)
    have hzeros (v : E) (hv : v ∈ s) : L (a v) = 0 ↔ L v = 0 := by
      rw [hval v hv]
      simp only [mul_eq_zero, (hr v (K.face_subset_vertices hs hv)).ne', false_or]
    have h := s.affine_eq_zero_iff_of_vertex_zeros
      (L.toAffineMap.comp a.toAffineMap) L.toAffineMap hLa hL hzeros hxs
    change L (a x) = 0 ↔ L x = 0 at h
    rwa [← ha hxs] at h
  rcases hC s hs with hneg | hpos
  · have h := hpositive (-C) (fun v hv =>
      neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv)))
    simpa only [LinearMap.neg_apply, neg_eq_zero] using h
  · exact hpositive C (fun v hv => hpos v (subset_convexHull ℝ _ hv))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.MarkedRadialFrontierChart
section
/-!
# Radial frontier charts retaining the actual equator

Keep the aligned zero plane through the finite vertex-rescaling
construction. Its complete zero-face locus survives affine interpolation,
so the actual link chart retains its boundary marks. See Cairns 1940,
pp.801--802, Hudson 1969, pp.12--19 and M76 derivation353.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The complete radial frontier section has a finite PL parametrization
that preserves the zero set of an aligned linear functional. The map
interpolates vertex scales, with no pointwise radial formula assumed.
See Cairns pp.801--802 and M76 derivation353. -/
theorem exists_finitePL_radial_frontier_section_preserving_zero
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hradK : InjOn (NormedSpace.normalize : E → E) K.space)
    (A : E →ₗ[ℝ] ℝ) (hA : K.RespectsAffineHyperplane A.toAffineMap)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E),
      e.IsFinitePL ∧ ∀ x : K.space, A (e x : E) = 0 ↔ A (x : E) = 0 := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.exists_finite_subdivision_min_affine hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.linearIndependent_faces hlinK
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    hradK.mono hDK.space_eq.subset
  have hDzero : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).zero_notMem_convexHull hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have hfront (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.gauge_inv_smul_mem_frontier hcv hzero (fun he => hDzero (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hfront x (D.vertices_subset_space hx)).1
  let R := D.radialRescale hlin hrad r hr
  have hRsub : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have hvertices (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply linear_maximum_eq_one_of_radial_frontier L hL
        (hr v (D.face_subset_vertices hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hfront v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (hfront v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).eqOn_const_convexHull (by
      rintro _ ⟨v, hv, rfl⟩
      exact hvertices v hv) y hys
    rw [hrep, frontier_finite_linear_unit_halfspaces L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have hdirections : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.normalize_image_radialRescale_space hlin hrad r hr, hDK.space_eq]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨hRsub hy, hdirections ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, hydir⟩
      obtain ⟨z, hz, hzy⟩ := hdirections.symm ▸ hydir
      exact (hcv.injOn_normalize_frontier hzero (hRsub hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.exists_radialRescale_homeomorph hD hlin hrad r hr
  have he : e.IsFinitePL := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDK.space_eq.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.space_eq hRs, ?_⟩
  intro x
  change A (e ⟨x, hDK.space_eq.symm.subset x.property⟩ : E) = 0 ↔ A (x : E) = 0
  rw [hef]
  exact hf.linear_zero_iff_of_positive_vertex_rescaling r hr hfv A
    (hDK.respectsAffineHyperplane hA) x (hDK.space_eq.symm.subset x.property)

/-- The actual link chart onto a disjoint convex frontier retains its
whole equator intersection. See Cairns pp.801--802 and derivation353. -/
theorem exists_finitePL_link_convex_frontier_chart_preserving_zero
    [DecidableEq E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (A : E →ₗ[ℝ] ℝ) (hA : (K.link 0).RespectsAffineHyperplane A.toAffineMap)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.closedStar 0).space ∩ frontier C : Set E),
      e.IsFinitePL ∧ ∀ x : (K.link 0).space, A (e x : E) = 0 ↔ A (x : E) = 0 := by
  obtain ⟨e, he, heA⟩ := (K.link 0).exists_finitePL_radial_frontier_section_preserving_zero
    (finite_link_faces hK 0) (fun _ hs => linearIndependent_of_mem_link_zero hs)
    K.injOn_normalize_link A hA hC hcv hzero L hL hrep
  have heq := K.radial_frontier_section_eq_closedStar_inter hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq, heA⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RadialRescalingHalfspaces
section
/-!
# Aligned sides survive radial vertex interpolation

The actual piecewise affine radial rescaling preserves the whole
closed sides of every aligned linear plane. Positivity is checked
on vertices and extended across each complete simplex.
See Cairns 1940, pp.801--802 and M76 derivation351.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → E}

/-- Positive vertex rescaling preserves both complete sides of an
aligned plane under the actual interpolated map. This does not assert
a pointwise radial formula away from vertices. See derivation351. -/
theorem AffineOnFaces.linear_nonneg_iff_of_positive_vertex_rescaling
    (hf : K.AffineOnFaces f) (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x)
    (hvertex : EqOn f (fun x => r x • x) K.vertices)
    (C : E →ₗ[ℝ] ℝ) (hC : K.RespectsAffineHyperplane C.toAffineMap) :
    ∀ x ∈ K.space, 0 ≤ C (f x) ↔ 0 ≤ C x := by
  intro x hx
  have hzero := hf.linear_zero_iff_of_positive_vertex_rescaling r hr hvertex C hC x hx
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have hpositive (L : E →ₗ[ℝ] ℝ) (hL : ∀ v ∈ s, 0 ≤ L v) : 0 ≤ L (f x) := by
    rw [ha hxs]
    apply convexHull_min (t := (L.toAffineMap.comp a.toAffineMap) ⁻¹' Ici 0) ?_
      ((convex_Ici (0 : ℝ)).affine_preimage (L.toAffineMap.comp a.toAffineMap)) hxs
    intro v hv
    change 0 ≤ L (a v)
    rw [← ha (subset_convexHull ℝ _ hv), hvertex (K.face_subset_vertices hs hv),
      map_smul, smul_eq_mul]
    exact mul_nonneg (hr v (K.face_subset_vertices hs hv)).le (hL v hv)
  rcases hC s hs with hneg | hpos
  · have hnx : C x ≤ 0 := hneg x hxs
    have hnf : C (f x) ≤ 0 := by
      have h := hpositive (-C) (fun v hv =>
        neg_nonneg.mpr (hneg v (subset_convexHull ℝ _ hv)))
      exact neg_nonneg.mp h
    constructor
    · intro h
      exact (hzero.mp (le_antisymm hnf h)).ge
    · intro h
      exact (hzero.mpr (le_antisymm hnx h)).ge
  · exact iff_of_true
      (hpositive C (fun v hv => hpos v (subset_convexHull ℝ _ hv))) (hpos x hxs)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.RadialFrontierAlignedCharts
section
/-!
# One radial frontier chart retains every aligned halfspace

The same positive vertex interpolation preserves all original aligned
linear planes and their complete sides simultaneously. This retains
both the actual region boundary and disk marks in a vertex block.
See Cairns 1940, pp.801--802 and M76 derivation351.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One actual finite PL radial-section map simultaneously retains
every aligned linear zero plane and closed positive halfspace.
Its interpolation is not asserted pointwise radial. See derivation351. -/
theorem exists_finitePL_radial_frontier_section_preserving_halfspaces
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlinK : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
    (hradK : InjOn (NormedSpace.normalize : E → E) K.space)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : K.space ≃ₜ
        (frontier C ∩ (NormedSpace.normalize ⁻¹'
          (NormedSpace.normalize '' K.space)) : Set E),
      e.IsFinitePL ∧ ∀ A : E →ₗ[ℝ] ℝ,
        K.RespectsAffineHyperplane A.toAffineMap → ∀ x : K.space,
          (A (e x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (e x : E) ↔ 0 ≤ A (x : E)) := by
  classical
  obtain ⟨D, hD, hDK, hmin⟩ := K.exists_finite_subdivision_min_affine hK
    (fun i => -(L i).toAffineMap)
  have hlin := hDK.linearIndependent_faces hlinK
  have hrad : InjOn (NormedSpace.normalize : E → E) D.space :=
    hradK.mono hDK.space_eq.subset
  have hDzero : (0 : E) ∉ D.space := by
    intro hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    exact (hlin s hs).zero_notMem_convexHull hzs
  let r : E → ℝ := fun x => (gauge C x)⁻¹
  have hfront (x : E) (hx : x ∈ D.space) :
      0 < r x ∧ r x • x ∈ frontier C :=
    hC.gauge_inv_smul_mem_frontier hcv hzero (fun he => hDzero (he ▸ hx))
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hfront x (D.vertices_subset_space hx)).1
  let R := D.radialRescale hlin hrad r hr
  have hRsub : R.space ⊆ frontier C := by
    intro y hy
    obtain ⟨_, ⟨s, hs, rfl⟩, hys⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hys
    obtain ⟨i, hi⟩ := hmin s hs
    have hvertices (v : E) (hv : v ∈ s) : L i (r v • v) = 1 := by
      apply linear_maximum_eq_one_of_radial_frontier L hL
        (hr v (D.face_subset_vertices hs hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hfront v (D.subset_space hs hv)).2
    have hyC : y ∈ C := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hC.isClosed.frontier_subset (hfront v (D.subset_space hs hv)).2) hcv hys
    have hyi : L i y = 1 := (L i).eqOn_const_convexHull (by
      rintro _ ⟨v, hv, rfl⟩
      exact hvertices v hv) y hys
    rw [hrep, frontier_finite_linear_unit_halfspaces L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyC, i, hyi⟩
  have hdirections : NormedSpace.normalize '' R.space =
      NormedSpace.normalize '' K.space := by
    rw [D.normalize_image_radialRescale_space hlin hrad r hr, hDK.space_eq]
  have hRs : R.space = (frontier C ∩ (NormedSpace.normalize ⁻¹'
      (NormedSpace.normalize '' K.space)) : Set E) := by
    apply Subset.antisymm
    · exact fun y hy => ⟨hRsub hy, hdirections ▸ mem_image_of_mem _ hy⟩
    · rintro y ⟨hyC, hydir⟩
      obtain ⟨z, hz, hzy⟩ := hdirections.symm ▸ hydir
      exact (hcv.injOn_normalize_frontier hzero (hRsub hz) hyC hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.exists_radialRescale_homeomorph hD hlin hrad r hr
  have he : e.IsFinitePL := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDK.space_eq.symm).trans
    (e.trans (Homeomorph.setCongr hRs)), he.setCongr hDK.space_eq hRs, ?_⟩
  intro A hA x
  change (A (e ⟨x, hDK.space_eq.symm.subset x.property⟩ : E) = 0 ↔ A (x : E) = 0) ∧
    (0 ≤ A (e ⟨x, hDK.space_eq.symm.subset x.property⟩ : E) ↔ 0 ≤ A (x : E))
  rw [hef]
  exact ⟨hf.linear_zero_iff_of_positive_vertex_rescaling r hr hfv A
      (hDK.respectsAffineHyperplane hA) x (hDK.space_eq.symm.subset x.property),
    hf.linear_nonneg_iff_of_positive_vertex_rescaling r hr hfv A
      (hDK.respectsAffineHyperplane hA) x (hDK.space_eq.symm.subset x.property)⟩

/-- The same whole-link frontier chart retains every originally
aligned plane and its positive side at once. See derivation351. -/
theorem exists_finitePL_link_convex_frontier_chart_preserving_halfspaces
    [DecidableEq E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : (K.link 0).space ≃ₜ ((K.closedStar 0).space ∩ frontier C : Set E),
      e.IsFinitePL ∧ ∀ A : E →ₗ[ℝ] ℝ,
        (K.link 0).RespectsAffineHyperplane A.toAffineMap → ∀ x : (K.link 0).space,
          (A (e x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (e x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨e, he, heA⟩ := (K.link 0).exists_finitePL_radial_frontier_section_preserving_halfspaces
    (finite_link_faces hK 0) (fun _ hs => linearIndependent_of_mem_link_zero hs)
    K.injOn_normalize_link hC hcv hzero L hL hrep
  have heq := K.radial_frontier_section_eq_closedStar_inter hC.isClosed hcv hzero hdisj
  exact ⟨e.trans (Homeomorph.setCongr heq), he.setCongr rfl heq, heA⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.ClosedStarSectionChart
section
/-!
# A marked chart of the whole star into its convex section

The same map preserves the complete original link and every aligned
linear zero plane and closed side. No ambient-interior hypothesis on
the original carrier is used. See Hudson pp.15--19,58--63 and
PrimeReduction derivation012, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- Coning the marked radial section retains its whole link and all
aligned sides on the entire original star. -/
theorem exists_finitePL_closedStar_section_chart
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (hne : (K.link 0).space.Nonempty)
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hC0 : (0 : E) ∈ interior C) (hdisj : Disjoint C (K.link 0).space)
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    ∃ H : (K.closedStar 0).space ≃ₜ ((K.closedStar 0).space ∩ C : Set E),
      H.IsFinitePL ∧
      (∀ x : (K.closedStar 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ A : E →ₗ[ℝ] ℝ, (K.link 0).RespectsAffineHyperplane A.toAffineMap →
        ∀ x : (K.closedStar 0).space,
          (A (H x : E) = 0 ↔ A (x : E) = 0) ∧
          (0 ≤ A (H x : E) ↔ 0 ≤ A (x : E)) := by
  obtain ⟨e, he, heA⟩ := K.exists_finitePL_link_convex_frontier_chart_preserving_halfspaces
    hK hC hcv hC0 hdisj L hL hrep
  obtain ⟨g, H, hH, hHg, hg0, hbase, hray⟩ :=
    he.exists_closedStar_section_extension_radial K hK hz hne hC hcv hC0 hdisj
  have hsub := space_subset_of_le (K.link_le_closedStar 0)
  have htarget : (K.closedStar 0).space ∩ frontier C ⊆
      (K.closedStar 0).space ∩ C :=
    fun _ hx => ⟨hx.1, hC.isClosed.frontier_subset hx.2⟩
  have hkeep (x : (K.link 0).space) :
      H ⟨x, hsub x.property⟩ = ⟨e x, htarget (e x).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨x, hsub x.property⟩).trans (hbase x)
  refine ⟨H, hH, ?_, ?_⟩
  · intro x
    have hb := H.mem_subset_iff_of_extension e hsub htarget hkeep x
    exact hb.trans (and_iff_right (H x).property.1)
  · intro A hA y
    by_cases hy0 : (y : E) = 0
    · have hHy : (H y : E) = 0 := (hHg y).trans (by rw [hy0, hg0])
      constructor <;> rw [hHy, hy0]
    · obtain ⟨z, hzlink, r, hr, hyr⟩ := exists_linkPoint_smul y.property hy0
      have hval : (H y : E) = r • (e ⟨z, hzlink⟩ : E) := by
        rw [hHg y, hyr]
        exact hray ⟨z, hzlink⟩ r ⟨hr.1.le, hr.2⟩
      have hmarks := heA A hA ⟨z, hzlink⟩
      rw [hval, hyr, map_smul, map_smul]
      simpa only [smul_eq_mul, mul_eq_zero, hr.1.ne', false_or,
        mul_nonneg_iff_of_pos_left hr.1] using hmarks

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.HalfspaceStarBall
section
/-!
# The actual boundary star from its original halfspace neighborhood

The carrier need only contain a relative halfspace neighborhood. Its
small convex section has two complete marked sides: the original link
and the original zero-plane portion. See Hudson pp.15--19,58--63 and
PrimeReduction derivation012, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- An actual halfspace neighborhood supplies the whole boundary-star
ball. The same finite PL chart retains the entire link and zero side. -/
theorem exists_finitePL_closedStar_half_body
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hz : (0 : E) ∈ K.vertices) (A : E →ₗ[ℝ] ℝ)
    (v : E) (hv : 0 < A v)
    (hside : K.space ⊆ {x | 0 ≤ A x})
    {U : Set E} (hU : IsOpen U) (h0U : (0 : E) ∈ U)
    (hhalf : U ∩ {x | 0 ≤ A x} ⊆ K.space)
    (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set E)
      (H : (K.closedStar 0).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set E)),
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ E, J.faces.Finite ∧ J.space = C) ∧
      IsFinitePLBallPair E (K.closedStar 0).space
        ((K.link 0).space ∪ ((K.closedStar 0).space ∩ {x | A x = 0})) ∧
      H.IsFinitePL ∧
      (∀ x : (K.closedStar 0).space,
        (x : E) ∈ (K.link 0).space ↔ (H x : E) ∈ frontier C) ∧
      ∀ x : (K.closedStar 0).space, A (H x : E) = 0 ↔ A (x : E) = 0 := by
  classical
  obtain ⟨C, L, _, hC, hcv, hC0, hCU, hdisj, hlocal, hL, hrep, _, _⟩ :=
    K.exists_small_closedStar_halfspace_neighborhood hK hz hU h0U c
  let : Fintype (ι ⊕ ι) := Fintype.ofFinite (ι ⊕ ι)
  let forms : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun i => (L i).toAffineMap - AffineMap.const ℝ E 1)
  have hforms : C = {x | ∀ a ∈ forms, a x ≤ 0} := by
    rw [hrep]
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      exact sub_nonpos.mp (hx _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hpoly := hC.exists_finite_triangulation_of_halfspaces forms hforms
  have hstarK : (K.closedStar 0).space ⊆ K.space :=
    space_subset_of_le (show K.closedStar 0 ≤ K from fun _ hs => hs.1)
  have hwhole : (K.closedStar 0).space ∩ C = C ∩ {x | 0 ≤ A x} := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨hx.2, hside (hstarK hx.1)⟩
    · intro x hx
      exact hlocal.subset ⟨hhalf ⟨hCU hx.1, hx.2⟩, hx.1⟩
  have hA : A ≠ 0 := by
    intro he
    simp only [he, LinearMap.zero_apply, lt_self_iff_false] at hv
  let Q : Set E := {x | 0 ≤ A x}
  have hQclosed : IsClosed Q :=
    isClosed_le continuous_const A.continuous_of_finiteDimensional
  have hQcv : Convex ℝ Q := (convex_Ici (0 : ℝ)).linear_preimage A
  have hQint : interior Q = {x | 0 < A x} := by
    have h := (-A.toAffineMap).interior_nonpos (by simpa using hA)
    simpa only [Q, AffineMap.coe_neg, Pi.neg_apply,
      LinearMap.coe_toAffineMap, neg_nonpos, neg_lt_zero] using h
  let T := C ∩ Q
  have hT : IsCompact T := hC.inter_right hQclosed
  have hTint : interior T = interior C ∩ {x | 0 < A x} := by
    change interior (C ∩ Q) = _
    rw [interior_inter, hQint]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hC0
  let r := ε / (‖v‖ + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  have hrv : r * ‖v‖ < ε := by
    change ε / (‖v‖ + 1) * ‖v‖ < ε
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hwC : r • v ∈ interior C := by
    apply hball
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact hrv
  have hwA : 0 < A (r • v) := by
    simpa only [map_smul, smul_eq_mul] using mul_pos hr hv
  have hTi : (interior T).Nonempty :=
    ⟨r • v, hTint.symm.subset ⟨hwC, hwA⟩⟩
  have hwstar : r • v ∈ (K.closedStar 0).space :=
    (hwhole.symm.subset ⟨interior_subset hwC, hwA.le⟩).1
  have hwzero : r • v ≠ (0 : E) := by
    intro he
    simp only [he, map_zero, lt_self_iff_false] at hwA
  obtain ⟨z, hzlink, _, _, _⟩ := exists_linkPoint_smul hwstar hwzero
  have hne : (K.link 0).space.Nonempty := ⟨z, hzlink⟩
  obtain ⟨H, hH, hboundary, hmarks⟩ := K.exists_finitePL_closedStar_section_chart
    hK hz hne hC hcv hC0 hdisj L hL hrep
  have halign : (K.link 0).RespectsAffineHyperplane A.toAffineMap := by
    intro s hs
    right
    intro x hx
    exact hside (hstarK (space_subset_of_le (K.link_le_closedStar 0)
      ((K.link 0).convexHull_subset_space hs hx)))
  let G := H.trans (Homeomorph.setCongr hwhole)
  have hG : G.IsFinitePL := hH.setCongr rfl hwhole
  have hGb (x : (K.closedStar 0).space) :
      (x : E) ∈ (K.link 0).space ↔ (G x : E) ∈ frontier C := hboundary x
  have hGzero (x : (K.closedStar 0).space) :
      A (G x : E) = 0 ↔ A (x : E) = 0 := (hmarks A halign x).1
  have hfront (x : E) : x ∈ frontier T ↔
      x ∈ T ∧ (x ∈ frontier C ∨ A x = 0) := by
    rw [frontier, hT.isClosed.closure_eq, hTint]
    change (x ∈ T ∧ ¬(x ∈ interior C ∧ 0 < A x)) ↔ _
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_cases hi : x ∈ interior C
      · exact Or.inr (le_antisymm (not_lt.mp (fun hp => hn ⟨hi, hp⟩)) hx.2)
      · exact Or.inl ⟨hC.isClosed.closure_eq.symm ▸ hx.1, hi⟩
    · rintro ⟨hx, hb | hzA⟩
      · exact ⟨hx, fun hi => hb.2 hi.1⟩
      · exact ⟨hx, fun hi => (ne_of_gt hi.2) hzA⟩
  have hpair : IsFinitePLBallPair E (K.closedStar 0).space
      ((K.link 0).space ∪ ((K.closedStar 0).space ∩ {x | A x = 0})) := by
    refine ⟨union_subset (space_subset_of_le (K.link_le_closedStar 0))
      inter_subset_left, T, hT, hcv.inter hQcv, hTi, G, hG, ?_⟩
    intro x
    rw [hfront]
    constructor
    · intro hx
      refine ⟨(G x).property, ?_⟩
      rcases hx with hb | hxzero
      · exact Or.inl ((hGb x).mp hb)
      · exact Or.inr ((hGzero x).mpr hxzero.2)
    · rintro ⟨_, hb | hxzero⟩
      · exact Or.inl ((hGb x).mpr hb)
      · exact Or.inr ⟨x.property, (hGzero x).mp hxzero⟩
  exact ⟨C, G, hC, hcv, hC0, hpoly, hpair, hG, hGb, hGzero⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.EmbeddedHalfspaceStarBall
section
/-!
# Transporting the marked half ball through the actual chart image

The literal face-affine embedding carries the complete original star
and link to its centered image complex. No ambient dimension is imposed
on the source graph carrier. See PrimeReduction derivation012, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [DecidableEq E]
  {ι : Type*} [Finite ι] [Nonempty ι]

/-- The original face-affine chart supplies a ball on the same complete
carrier, with its original link and whole zero-plane side separately marked. -/
theorem AffineOnFaces.exists_halfspace_star_ball
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {f : E → F} (hf : K.AffineOnFaces f) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hfp : f p = 0)
    (hself : (K.closedStar p).space = K.space)
    (A : F →ₗ[ℝ] ℝ) (v : F) (hv : 0 < A v)
    (hside : f '' K.space ⊆ {x | 0 ≤ A x})
    {U : Set F} (hU : IsOpen U) (h0U : (0 : F) ∈ U)
    (hhalf : U ∩ {x | 0 ≤ A x} ⊆ f '' K.space)
    (c : F ≃L[ℝ] (ι → ℝ)) :
    ∃ (C : Set F) (H : K.space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set F)),
      IsCompact C ∧ Convex ℝ C ∧ (0 : F) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧ J.space = C) ∧
      IsFinitePLBallPair F K.space
        ((K.link p).space ∪ (K.space ∩ {x | A (f x) = 0})) ∧
      H.IsFinitePL ∧
      (∀ x : K.space, (x : E) ∈ (K.link p).space ↔ (H x : F) ∈ frontier C) ∧
      ∀ x : K.space, A (H x : F) = 0 ↔ A (f x) = 0 := by
  classical
  let J := hf.embeddedImage hinj
  have hJ := hf.embeddedImage_finite hinj hK
  have hJs : J.space = f '' K.space := hf.embeddedImage_space hinj
  have hJp : (0 : F) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices hinj]
    exact ⟨p, hp, hfp⟩
  have hJstar : (J.closedStar 0).space = J.space := by
    have h := hf.embeddedImage_closedStar_space hinj hp
    change (J.closedStar (f p)).space = f '' (K.closedStar p).space at h
    simpa only [hfp, hself, ← hJs] using h
  have hJlink : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.embeddedImage_link_space hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  obtain ⟨C, H, hC, hcv, hC0, hpoly, hpair, hH, hboundary, hzero⟩ :=
    J.exists_finitePL_closedStar_half_body hJ hJp A v hv
      (hJs.subset.trans hside) hU h0U (hhalf.trans hJs.symm.subset) c
  let e := hf.embeddedHomeomorph hinj hK
  have he : e.IsFinitePL := ⟨f, ⟨K, hK, rfl, hf⟩, fun _ => rfl⟩
  let d := e.trans (Homeomorph.setCongr hJstar.symm)
  have hd : d.IsFinitePL := he.setCongr rfl hJstar.symm
  have hlinkK : (K.link p).space ⊆ K.space :=
    (space_subset_of_le (K.link_le_closedStar p)).trans hself.subset
  have hlink (x : K.space) : (x : E) ∈ (K.link p).space ↔
      (d x : F) ∈ (J.link 0).space := by
    change (x : E) ∈ (K.link p).space ↔ f x ∈ (J.link 0).space
    rw [hJlink]
    constructor
    · exact fun hx => mem_image_of_mem f hx
    · rintro ⟨y, hy, heq⟩
      exact hinj (hlinkK hy) x.property heq ▸ hy
  have hpairK : IsFinitePLBallPair F K.space
      ((K.link p).space ∪ (K.space ∩ {x | A (f x) = 0})) := by
    apply hpair.of_homeomorph (union_subset hlinkK inter_subset_left) d hd
    intro x
    change ((x : E) ∈ (K.link p).space ∨
      (x : E) ∈ K.space ∧ A (f x) = 0) ↔
      (d x : F) ∈ (J.link 0).space ∨
        (d x : F) ∈ (J.closedStar 0).space ∧ A (d x : F) = 0
    simp only [x.property, (d x).property, true_and]
    exact or_congr (hlink x) Iff.rfl
  exact ⟨C, d.trans H, hC, hcv, hC0, hpoly, hpairK, hd.trans hH,
    fun x => (hlink x).trans (hboundary (d x)), fun x => hzero (d x)⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.OriginalBoundaryStarBall
section
/-!
# The full original boundary star in its genuine halfspace chart

The literal inverse of the finite model supplies every centered-image
hypothesis. The two complete boundary sides are the actual star link
and its entire original-frontier portion. See PrimeReduction012, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

/-- The original boundary chart constructs the actual star half ball,
retaining the whole link and the complete original-frontier preimage. -/
theorem exists_original_boundary_star_half_ball
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ K.vertices) (hpb : (g p : X) ∈ frontier R)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (C : Set V3) (A : V3 →ₗ[ℝ] ℝ) (v : V3)
      (G : (K.closedStar p).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set V3)),
      A v = 1 ∧ IsCompact C ∧ Convex ℝ C ∧ (0 : V3) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = C) ∧
      IsFinitePLBallPair V3 (K.closedStar p).space
        (((K.closedStar p).link p).space ∪
          ((K.closedStar p).space ∩ {z | (g z : X) ∈ frontier R})) ∧
      G.IsFinitePL ∧
      (∀ x : (K.closedStar p).space,
        (x : E) ∈ ((K.closedStar p).link p).space ↔ (G x : V3) ∈ frontier C) ∧
      ∀ x : (K.closedStar p).space, A (G x : V3) = 0 ↔ (g x : X) ∈ frontier R := by
  classical
  let N := K.closedStar p
  have hpN : p ∈ N.vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hp, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hp)⟩
  have hpsource := hsource (N.vertices_subset_space hpN)
  rcases hregion with hinterior | ⟨ell, v, hv, hhalf⟩
  · exact False.elim (hpb.2 (interior_maximal hinterior B.open_source hpsource))
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hv' : ell.toAffineMap.linear v = 1 := hv
    rw [he] at hv'
    exact zero_ne_one hv'
  have hboundary (z : E) (hz : z ∈ N.space) :
      (g z : X) ∈ frontier R ↔ ell (B (g z)) = 0 :=
    ((B.isImage_frontier_of_affine_nonneg ell hlin hhalf).apply_mem_iff
      (hsource hz)).symm
  have hzeroell : ell (B (g p)) = 0 :=
    (hboundary p (N.vertices_subset_space hpN)).mp hpb
  obtain ⟨hinj, O, hO, hgpO, hOB, hOR⟩ :=
    K.exists_original_open_neighborhood_of_closedStar hK H g hg hp B hsource
  let q : V3 := B (g p)
  let t : V3 ≃ᴬ[ℝ] V3 := ContinuousAffineEquiv.constVAdd ℝ V3 (-q)
  let f : E → V3 := fun z => t (B (g z))
  let A : V3 →ₗ[ℝ] ℝ := ell.contLinear.toLinearMap
  have hcenter (y : V3) : A (t y) = ell y := by
    have he := ell.contLinear_map_vsub y q
    change ell.contLinear (y - q) = ell y - ell q at he
    have hq : ell q = 0 := hzeroell
    rw [hq, sub_zero] at he
    change ell.contLinear (-q + y) = ell y
    simpa only [sub_eq_add_neg, add_comm y (-q)] using he
  have hf : N.AffineOnFaces f := hface.postcomp t.toContinuousAffineMap
  have hfi : InjOn f N.space := by
    intro x hx y hy he
    exact hinj hx hy (t.injective he)
  have hfp : f p = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hself : (N.closedStar p).space = N.space := by
    have he : N.closedStar p = N := by
      ext s
      change ((s ∈ K.faces ∧ insert p s ∈ K.faces) ∧
        insert p s ∈ K.faces ∧ insert p (insert p s) ∈ K.faces) ↔
        s ∈ K.faces ∧ insert p s ∈ K.faces
      simp only [Finset.insert_idem]
      tauto
    rw [he]
  have hside : f '' N.space ⊆ {x | 0 ≤ A x} := by
    rintro _ ⟨z, hz, rfl⟩
    change 0 ≤ A (f z)
    rw [show f z = t (B (g z)) from rfl, hcenter]
    exact (hhalf (g z) (hsource hz)).mp (g z).property
  let U : Set V3 := t '' (B '' O)
  have hU : IsOpen U :=
    t.toHomeomorph.isOpenMap _ (B.isOpen_image_of_subset_source hO hOB)
  have h0U : (0 : V3) ∈ U := by
    have htq : t q = 0 := by change -q + q = 0; exact neg_add_cancel q
    exact ⟨q, mem_image_of_mem B hgpO, htq⟩
  have hUhalf : U ∩ {x | 0 ≤ A x} ⊆ f '' N.space := by
    rintro y ⟨⟨z, ⟨x, hxO, hxz⟩, hzy⟩, hyA⟩
    subst z
    subst y
    change 0 ≤ A (t (B x)) at hyA
    rw [hcenter] at hyA
    obtain ⟨w, hwN, hwx⟩ := hOR ⟨hxO, (hhalf x (hOB hxO)).mpr hyA⟩
    exact ⟨w, hwN, congrArg (fun y => t (B y)) hwx⟩
  obtain ⟨C, G, hC, hcv, hC0, hpoly, hpair, hG, hGb, hGzero⟩ :=
    hf.exists_halfspace_star_ball (SimplicialComplex.finite_closedStar_faces hK p)
      hfi hpN hfp hself A v (by change 0 < ell.contLinear v; rw [hv]; norm_num)
      hside hU h0U hUhalf (ContinuousLinearEquiv.refl ℝ V3)
  have hzero (z : E) : A (f z) = 0 ↔ ell (B (g z)) = 0 := by rw [hcenter]
  have hmarks : N.space ∩ {z | A (f z) = 0} =
      N.space ∩ {z | (g z : X) ∈ frontier R} := by
    ext z
    constructor
    · rintro ⟨hz, hz0⟩
      exact ⟨hz, (hboundary z hz).mpr ((hzero z).mp hz0)⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨hz, (hzero z).mpr ((hboundary z hz).mp hzb)⟩
  rw [hmarks] at hpair
  exact ⟨C, A, v, G, hv, hC, hcv, hC0, hpoly, hpair, hG, hGb,
    fun z => (hGzero z).trans ((hzero z).trans (hboundary z z.property).symm)⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.OriginalBoundaryDualBall
section
/-!
# The original boundary vertex dual block as a marked half ball

The actual barycentric star inherits the original chart formula.
Its zero side is exactly the retained boundary dual block, and its
other side is the entire actual link. See PrimeReduction012, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E] [TopologicalSpace X]

omit [FiniteDimensional ℝ E] in
private theorem barycentric_star_face_containment
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {p : E} (hp : p ∈ K.vertices) :
    ∀ s ∈ (K.barycentricSubdivision.closedStar p).faces,
      ∃ t ∈ (K.closedStar p).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  intro s hs
  obtain ⟨a, ha, hchain, rfl, hpa⟩ :=
    (K.barycentricSubdivision_closedStar_faces hp s).mp hs
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  refine ⟨m.val, ⟨m.property, ?_⟩, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  · simpa only [Finset.insert_eq_of_mem (hpa m hm)] using m.property
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have him : i.val ⊆ m.val := by
      rcases hchain i hi m hm with h | h
      · exact h
      · exact hmax hi h
    exact convexHull_mono him
      (i.val.centroid_mem_convexHull (K.nonempty_of_mem_faces i.property))

/-- Original chart stars and the literal boundary inverse construct
the entire boundary vertex block with both complete marked sides.
No ambient dimension is imposed on the finite graph model. -/
theorem exists_original_boundary_dual_half_ball
    (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
    (hLK : L ≤ K) {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (HB : L.space ≃ₜ frontier R)
    (hHB : ∀ z : L.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ L.vertices)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (C : Set V3) (A : V3 →ₗ[ℝ] ℝ) (v : V3)
      (G : (K.barycentricDualBlock {p}).space ≃ₜ (C ∩ {x | 0 ≤ A x} : Set V3)),
      A v = 1 ∧ IsCompact C ∧ Convex ℝ C ∧ (0 : V3) ∈ interior C ∧
      (∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = C) ∧
      IsFinitePLBallPair V3 (K.barycentricDualBlock {p}).space
        (((K.barycentricDualBlock {p}).link p).space ∪
          (L.barycentricDualBlock {p}).space) ∧
      G.IsFinitePL ∧
      (∀ x : (K.barycentricDualBlock {p}).space,
        (x : E) ∈ ((K.barycentricDualBlock {p}).link p).space ↔
          (G x : V3) ∈ frontier C) ∧
      ∀ x : (K.barycentricDualBlock {p}).space,
        A (G x : V3) = 0 ↔ (x : E) ∈ (L.barycentricDualBlock {p}).space := by
  classical
  have hpK : p ∈ K.vertices := hLK hp
  have hcontain := barycentric_star_face_containment K hpK
  have hstar : (K.barycentricSubdivision.closedStar p).space ⊆
      (K.closedStar p).space := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := hcontain s hs
    exact (K.closedStar p).convexHull_subset_space ht (hst hzs)
  have hbar := K.barycentricSubdivision_isSubdivision.space_eq
  let Hbar : R ≃ₜ K.barycentricSubdivision.space :=
    H.trans (Homeomorph.setCongr hbar.symm)
  have hgbar (z : K.barycentricSubdivision.space) :
      (g z : X) = (Hbar.symm z : X) :=
    hg ⟨z, hbar.subset z.property⟩
  have hpb : (g p : X) ∈ frontier R := by
    rw [← hHB ⟨p, L.vertices_subset_space hp⟩]
    exact (HB ⟨p, L.vertices_subset_space hp⟩).property
  have h := exists_original_boundary_star_half_ball K.barycentricSubdivision
    K.barycentricSubdivision_finite Hbar g hgbar
    (K.vertices_subset_barycentricSubdivision_vertices hpK) hpb B
    (fun z hz => hsource (hstar hz)) (hface.of_face_containment hcontain) hregion
  rw [← K.barycentricDualBlock_singleton_eq_closedStar hpK] at h
  obtain ⟨C, A, v, G, hv, hC, hcv, hC0, hpoly, hpair, hG, hGb, hG0⟩ := h
  have hginj : InjOn (fun z => (g z : X)) K.space := by
    intro z hz w hw he
    apply congrArg Subtype.val (H.symm.injective (show
      H.symm (⟨z, hz⟩ : K.space) = H.symm ⟨w, hw⟩ from ?_))
    exact Subtype.ext ((hg ⟨z, hz⟩).symm.trans (he.trans (hg ⟨w, hw⟩)))
  have hfront (z : E) (hz : z ∈ K.space) :
      (g z : X) ∈ frontier R ↔ z ∈ L.space := by
    constructor
    · intro hzb
      obtain ⟨w, hw⟩ := HB.surjective ⟨g z, hzb⟩
      have hgw : (g w : X) = (g z : X) :=
        (hHB w).symm.trans (congrArg Subtype.val hw)
      have hwz := hginj (SimplicialComplex.space_subset_of_le hLK w.property) hz hgw
      exact hwz ▸ w.property
    · intro hzL
      rw [← hHB ⟨z, hzL⟩]
      exact (HB ⟨z, hzL⟩).property
  have hNK : (K.barycentricDualBlock {p}).space ⊆ K.space :=
    (SimplicialComplex.space_subset_of_le (K.barycentricDualBlock_le {p})).trans
      hbar.subset
  have hmarks : (K.barycentricDualBlock {p}).space ∩
      {z | (g z : X) ∈ frontier R} = (L.barycentricDualBlock {p}).space := by
    rw [← K.barycentricDualBlock_space_inter_subcomplex L hLK {p}]
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      exact ⟨hz, (hfront z (hNK hz)).mp hzb⟩
    · rintro ⟨hz, hzL⟩
      exact ⟨hz, (hfront z (hNK hz)).mpr hzL⟩
  rw [hmarks] at hpair
  refine ⟨C, A, v, G, hv, hC, hcv, hC0, hpoly, hpair, hG, hGb, ?_⟩
  intro x
  rw [hG0 x, ← hmarks]
  exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryVertexHalfBall
section
/-!
# Both complete sides of an original boundary vertex half ball

Retain the actual half-body chart, the entire opposite link and the
entire old-boundary dual for subsequent prescribed extensions.
The constructor uses original chart stars; see PrimeReduction012.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

local notation "V3" => (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]

/-- An actual original dual half ball with both full boundary marks.
Its existence is proved below from the same original chart data. -/
structure BoundaryVertexHalfBall (p : E) where
  body : Set V3
  height : V3 →ₗ[ℝ] ℝ
  normal : V3
  chart : (K.barycentricDualBlock {p}).space ≃ₜ
    (body ∩ {x | 0 ≤ height x} : Set V3)
  normalized : height normal = 1
  compact : IsCompact body
  convex : Convex ℝ body
  center : (0 : V3) ∈ interior body
  polyhedral : ∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = body
  ball : IsFinitePLBallPair V3 (K.barycentricDualBlock {p}).space
    (((K.barycentricDualBlock {p}).link p).space ∪ (L.barycentricDualBlock {p}).space)
  piecewiseAffine : chart.IsFinitePL
  link : ∀ x : (K.barycentricDualBlock {p}).space,
    (x : E) ∈ ((K.barycentricDualBlock {p}).link p).space ↔
      (chart x : V3) ∈ frontier body
  boundary : ∀ x : (K.barycentricDualBlock {p}).space,
    height (chart x : V3) = 0 ↔ (x : E) ∈ (L.barycentricDualBlock {p}).space

/-- Every original boundary vertex constructs its marked half ball.
No ball or product supplier is consumed. See PrimeReduction012. -/
theorem exists_boundary_vertex_half_ball [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] (hLK : L ≤ K) {R : Set X}
    (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (HB : L.space ≃ₜ frontier R)
    (hHB : ∀ z : L.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ L.vertices)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (hregion : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Nonempty (BoundaryVertexHalfBall K L p) := by
  obtain ⟨C, A, v, G, hv, hC, hcv, hC0, hpoly, hball, hG, hGb, hG0⟩ :=
    PoincareMT.M76.exists_original_boundary_dual_half_ball K L hLK H g hg HB hHB
      hp B hsource hface hregion
  exact ⟨⟨C, A, v, G, hv, hC, hcv, hC0, hpoly, hball, hG, hGb, hG0⟩⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.ProtectedBoundaryVertexModel
section
/-!
# Original vertex half balls on the same protected finite model

Keep every original mark and the chosen triangle and edge family.
The same original chart stars construct all full vertex half balls.
No collar is assumed or asserted. See PrimeReduction012, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1

/-- The protected input constructs all original marked vertex half
balls on the model already carrying its prescribed edge products. -/
theorem exists_protected_boundary_vertex_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite)
      (hL : (A 0).faces.Finite),
      let : Fintype K.faces := hK.fintype
      let : Fintype (A 0).faces := hL.fintype
      ∃ T : SimplicialComplex.BoundaryTriangleFibers K (A 0),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).faceLink t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).faceLink {p}).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 →
        IsFinitePLBallPair ℝ (K.faceLink t).space ((A 0).faceLink t).space) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ∃ P : (s → ℝ × V3) × ℝ → (s → ℝ × V3),
        FinitePiecewiseAffineOn P (((A 0).barycentricDualBlock t).space ×ˢ I) ∧
        InjOn P (((A 0).barycentricDualBlock t).space ×ˢ I) ∧
        P '' (((A 0).barycentricDualBlock t).space ×ˢ I) = (K.barycentricDualBlock t).space ∧
        (∀ x ∈ ((A 0).barycentricDualBlock t).space, P (x, 0) = x) ∧
        (∀ u ∈ (A 0).faces, t ⊆ u → u.card = 3 → ∀ r ∈ I,
          P (u.centroid ℝ id, r) = T.map u r) ∧
        (∀ x ∈ ((A 0).barycentricDualBlock t).space ×ˢ I,
          P x ∈ (A 0).space ↔ x.2 = 0) ∧
        ∀ x ∈ ((A 0).barycentricDualBlock t).space ×ˢ I,
          P x ∈ ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ↔
            x.1 ∈ ((A 0).barycentricDualBlock t).space ∩
              ((K.barycentricDualBlock t).link (t.centroid ℝ id)).space ∨ x.2 = 1) ∧
      ∀ p ∈ (A 0).vertices,
        Nonempty (SimplicialComplex.BoundaryVertexHalfBall K (A 0) p) := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    hedge, hproducts⟩ := exists_protected_boundary_edge_products hR he hDR b
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := hL.fintype
  refine ⟨s, F, K, A, H, g, HB, hK, hL, T, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    hedge, hproducts, ?_⟩
  intro p hp
  obtain ⟨B, hsource, _, hface, hregion⟩ := hstars p ((hA 0).1 hp)
  exact K.exists_boundary_vertex_half_ball (A 0) (hA 0).1 H g hg HB hHB
    hp B hsource hface hregion

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.BallModelCoordinates
section
/-!
# Change only the linear coordinates of a finite PL ball model

The original carrier and its complete boundary stay fixed. This
permits the V3 half-ball to use the disk-prism model coordinates.
See PrimeReduction015, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Transport the model by an actual continuous linear equivalence,
retaining the literal carrier and its whole specified boundary. -/
theorem IsFinitePLBallPair.model_equiv {s b : Set X}
    (hs : IsFinitePLBallPair E s b) (a : E ≃L[ℝ] F) : IsFinitePLBallPair F s b := by
  obtain ⟨hb, C, hC, hcv, hne, G, hG, hGb⟩ := hs
  obtain ⟨_, ⟨J, hJ, hJC, _⟩, _⟩ := hG.symm
  have haPL : FinitePiecewiseAffineOn a C :=
    ⟨J, hJ, hJC, J.affineOnFaces_affine a.toContinuousAffineEquiv.toContinuousAffineMap⟩
  obtain ⟨A, hA, hAval⟩ := haPL.exists_homeomorph_image a.injective.injOn
  have hane : (interior (a '' C)).Nonempty := by
    change (interior (a.toHomeomorph '' C)).Nonempty
    rw [← a.toHomeomorph.image_interior C]
    exact hne.image a
  refine ⟨hb, a '' C, hC.image a.continuous, hcv.linear_image a.toLinearMap,
    hane, G.trans A, hG.trans hA, ?_⟩
  intro x
  rw [hGb]
  change (G x : E) ∈ frontier C ↔ (A (G x) : F) ∈ frontier (a '' C)
  rw [hAval]
  change (G x : E) ∈ frontier C ↔ a.toHomeomorph (G x) ∈ frontier (a.toHomeomorph '' C)
  rw [← a.toHomeomorph.image_frontier C]
  constructor
  · exact fun hx => ⟨G x, hx, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact a.injective he ▸ hz

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryEdgeFamily
section
/-!
# One original boundary-edge family for all vertex extensions

Choose each complete edge product once against the same triangle
fibers. The constructor uses the proved original edge geometry.
See Hudson1969 pp.8--19,58--63 and PrimeReduction015, sections1--2.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]

local notation "I" => Icc (0 : ℝ) 1

/-- The single family whose complete triangle restrictions are
shared by every later vertex product. See PrimeReduction015. -/
structure BoundaryEdgeFamily (T : BoundaryTriangleFibers K L) where
  map : Finset E → E × ℝ → E
  piecewiseAffine : ∀ s ∈ L.faces, s.card = 2 →
    FinitePiecewiseAffineOn (map s) ((L.barycentricDualBlock s).space ×ˢ I)
  injective : ∀ s ∈ L.faces, s.card = 2 →
    InjOn (map s) ((L.barycentricDualBlock s).space ×ˢ I)
  image_eq : ∀ s ∈ L.faces, s.card = 2 →
    map s '' ((L.barycentricDualBlock s).space ×ˢ I) = (K.barycentricDualBlock s).space
  central : ∀ s ∈ L.faces, s.card = 2 →
    ∀ x ∈ (L.barycentricDualBlock s).space, map s (x, 0) = x
  keep_triangle : ∀ s ∈ L.faces, s.card = 2 → ∀ t ∈ L.faces,
    s ⊆ t → t.card = 3 → ∀ r ∈ I, map s (t.centroid ℝ id, r) = T.map t r
  boundary : ∀ s ∈ L.faces, s.card = 2 →
    ∀ x ∈ (L.barycentricDualBlock s).space ×ˢ I, map s x ∈ L.space ↔ x.2 = 0

/-- Construct all complete edge products from the original link
intervals and the already chosen triangle fibers. No edge-family
supplier is assumed. See PrimeReduction015, sections1--2. -/
theorem BoundaryTriangleFibers.exists_edge_family [FiniteDimensional ℝ E] [DecidableEq E]
    (T : BoundaryTriangleFibers K L) (hLK : L ≤ K)
    (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hfull : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    (hends : ∀ s ∈ L.faces, s.card = 2 → (L.faceLink s).vertices.ncard = 2)
    (hlinks : ∀ s ∈ L.faces, s.card = 2 →
      IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space) :
    Nonempty (BoundaryEdgeFamily T) := by
  classical
  let J := {s : Finset E // s ∈ L.faces ∧ s.card = 2}
  have hex (s : J) := T.exists_edge_product hLK hLcard hfull
    s.property.1 s.property.2 (hends s s.property.1 s.property.2)
    (hlinks s s.property.1 s.property.2)
  choose f hf hi him hc hkeep hb hrim using hex
  let g : Finset E → E × ℝ → E := fun s =>
    if h : s ∈ L.faces ∧ s.card = 2 then f ⟨s, h⟩ else fun _ => 0
  have hval (s : J) : g s = f s := by
    simp only [g, dif_pos s.property]
    rfl
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hf ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hi ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact him ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hc ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hkeep ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hb ⟨s, hs, hsc⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryEdgeOverlap
section
/-!
# Complete shared images of the original boundary-edge products

Fullness of the original boundary mark makes every nonempty overlap
of distinct edge duals the one retained triangle fiber. This gives
whole product agreement and cross-piece injectivity for vertex bands.
See Hudson1969 pp.8--19 and PrimeReduction015, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
  {T : BoundaryTriangleFibers K L}

local notation "I" => Icc (0 : ℝ) 1

omit [Fintype K.faces] [Fintype L.faces] in
/-- Distinct original boundary edges with a nonempty ambient dual
intersection have one actual boundary triangle as their union. -/
theorem boundary_edge_union_triangle [DecidableEq E]
    (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2) (hne : s ≠ t)
    (hu : s ∪ t ∈ K.faces) : s ∪ t ∈ L.faces ∧ (s ∪ t).card = 3 := by
  have huL := hfull _ hu (fun p hp => (Finset.mem_union.mp hp).elim
    (fun hp => L.face_subset_vertices hs hp) (fun hp => L.face_subset_vertices ht hp))
  have hlo : 2 < (s ∪ t).card := by
    by_contra hn
    have hueq : s ∪ t = s := (Finset.eq_of_subset_of_card_le
      Finset.subset_union_left (by omega)).symm
    have hts : t ⊆ s := hueq ▸ Finset.subset_union_right
    exact hne (Finset.eq_of_subset_of_card_le hts (by omega)).symm
  exact ⟨huL, by have := hLcard _ huL; omega⟩

/-- The complete boundary dual of an original maximal triangle is
its actual centroid, retaining the same finite boundary complex. -/
theorem boundary_triangle_base_singleton
    (hLcard : ∀ u ∈ L.faces, u.card ≤ 3) {u : Finset E}
    (hu : u ∈ L.faces) (huc : u.card = 3) :
    (L.barycentricDualBlock u).space = {u.centroid ℝ id} := by
  apply L.barycentricDualBlock_space_eq_singleton_of_maximal hu
  intro v hv huv
  exact (Finset.eq_of_subset_of_card_le huv (by rw [huc]; exact hLcard v hv)).symm

/-- The same original edge family agrees on each entire common
base product. Agreement is proved from the whole triangle fibers. -/
theorem BoundaryEdgeFamily.agrees (P : BoundaryEdgeFamily T)
    (hLK : L ≤ K) (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2)
    (x : E × ℝ) (hx : x ∈
      ((L.barycentricDualBlock s).space ∩ (L.barycentricDualBlock t).space) ×ˢ I) :
    P.map s x = P.map t x := by
  classical
  by_cases hst : s = t
  · rw [hst]
  have hxU : x.1 ∈ (L.barycentricDualBlock (s ∪ t)).space :=
    (L.barycentricDualBlock_space_inter s t).subset hx.1
  have huL : s ∪ t ∈ L.faces := by
    by_contra hn
    rw [L.barycentricDualBlock_space_eq_empty_of_not_face
      ((L.nonempty_of_mem_faces hs).mono Finset.subset_union_left) hn] at hxU
    exact hxU
  obtain ⟨_, huc⟩ := boundary_edge_union_triangle hLcard hfull hs ht hsc htc hst (hLK huL)
  have hxc : x.1 = (s ∪ t).centroid ℝ id :=
    (boundary_triangle_base_singleton hLcard huL huc).subset hxU
  have heq : x = ((s ∪ t).centroid ℝ id, x.2) := Prod.ext hxc rfl
  rw [heq, P.keep_triangle s hs hsc _ huL Finset.subset_union_left huc _ hx.2,
    P.keep_triangle t ht htc _ huL Finset.subset_union_right huc _ hx.2]

/-- The image of the entire common base product is precisely the
whole intersection of the two original ambient duals. -/
theorem BoundaryEdgeFamily.overlap_image (P : BoundaryEdgeFamily T)
    (hLK : L ≤ K) (hLcard : ∀ u ∈ L.faces, u.card ≤ 3)
    (hfull : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    {s t : Finset E} (hs : s ∈ L.faces) (ht : t ∈ L.faces)
    (hsc : s.card = 2) (htc : t.card = 2) :
    P.map s '' (((L.barycentricDualBlock s).space ∩
      (L.barycentricDualBlock t).space) ×ˢ I) =
        (K.barycentricDualBlock s).space ∩ (K.barycentricDualBlock t).space := by
  classical
  by_cases hst : s = t
  · subst t
    simpa only [inter_self] using P.image_eq s hs hsc
  rw [L.barycentricDualBlock_space_inter, K.barycentricDualBlock_space_inter]
  by_cases hu : s ∪ t ∈ K.faces
  · obtain ⟨huL, huc⟩ := boundary_edge_union_triangle hLcard hfull hs ht hsc htc hst hu
    rw [boundary_triangle_base_singleton hLcard huL huc, ← T.image_eq _ huL huc]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hxc : x.1 = (s ∪ t).centroid ℝ id := hx.1
      refine ⟨x.2, hx.2, ?_⟩
      have heq : x = ((s ∪ t).centroid ℝ id, x.2) := Prod.ext hxc rfl
      rw [heq]
      exact (P.keep_triangle s hs hsc _ huL Finset.subset_union_left huc _ hx.2).symm
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨((s ∪ t).centroid ℝ id, r), ⟨rfl, hr⟩,
        P.keep_triangle s hs hsc _ huL Finset.subset_union_left huc r hr⟩
  · have hne : (s ∪ t).Nonempty :=
      (L.nonempty_of_mem_faces hs).mono Finset.subset_union_left
    have huL : s ∪ t ∉ L.faces := fun h => hu (hLK h)
    rw [L.barycentricDualBlock_space_eq_empty_of_not_face hne huL,
      K.barycentricDualBlock_space_eq_empty_of_not_face hne hu]
    simp only [empty_prod, image_empty]

end Geometry.SimplicialComplex
end
