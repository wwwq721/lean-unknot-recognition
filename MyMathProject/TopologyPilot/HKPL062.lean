-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL051
import MyMathProject.TopologyPilot.HKPL052
import MyMathProject.TopologyPilot.HKPL053
import MyMathProject.TopologyPilot.HKPL055
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL057
import MyMathProject.TopologyPilot.HKPL059
import MyMathProject.TopologyPilot.HKPL060
import MyMathProject.TopologyPilot.HKPL061

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.VertexCoordinateFaces
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- The actual vertex block has one whole axis interval and four
half-sheet disks. Each outer arc is the entire intersection with the
original vertex link. -/
theorem original_vertex_coordinate_faces
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (hvzero : ∀ i : Fin 2, B (g v) i.castSucc = 0) :
    let V := K.barycentricDualBlock {v}
    let Z := {z | z ∈ V.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0}
    let bZ := Z ∩ (V.link v).space
    IsFinitePLBallPair ℝ Z bZ ∧
      ∀ (i : Fin 2) (b : Bool),
        let F := {z | z ∈ V.space ∧ B (g z) i.castSucc = 0 ∧
          if b then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := F ∩ (V.link v).space
        IsFinitePLBallPair P2 F (Z ∪ O) ∧ IsFinitePLBallPair ℝ O bZ := by
  classical
  let V := K.barycentricDualBlock {v}
  let Z := {z | z ∈ V.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0}
  let bZ := Z ∩ (V.link v).space
  let f : E → V3 := fun z => B (g z) - B (g v)
  obtain ⟨C0, L, theta, hC, hcv, hC0, _, hrep, htheta, _, hlink, hmarks⟩ :=
    exists_original_vertex_coordinate_model K H g hg v hvK hvC B hsource hface
  have hc (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    simp only [f, Pi.sub_apply, hvzero i, sub_zero]
  have hc0 (z : E) : f z 0 = B (g z) 0 := hc z 0
  have hc1 (z : E) : f z 1 = B (g z) 1 := hc z 1
  have haxis := finitePL_coordinate_model_axis V.space (V.link v).space f
    C0 hC hcv hC0 L hrep theta htheta hlink hmarks
  have hZ : IsFinitePLBallPair ℝ Z bZ := by
    convert haxis using 1
    · ext z
      simp only [Z, mem_ofPred_eq, hc0, hc1]
    · ext z
      simp only [bZ, Z, mem_ofPred_eq, mem_inter_iff, hc0, hc1]
      tauto
  refine ⟨hZ, ?_⟩
  intro i b
  let F := {z | z ∈ V.space ∧ B (g z) i.castSucc = 0 ∧
    if b then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let O := F ∩ (V.link v).space
  have hplane := finitePL_coordinate_model_planes V.space (V.link v).space f
    C0 hC hcv hC0 L hrep theta htheta hlink hmarks i.castSucc ![true, false] ![b, true]
  have hFraw : IsFinitePLBallPair P2 F
      {z | z ∈ F ∧ (z ∈ (V.link v).space ∨ B (g z) i.rev.castSucc = 0)} := by
    convert hplane using 1
    · ext z
      fin_cases i <;>
        simp [F, coordinatePlaneIndex, Fin.forall_fin_two, hc0, hc1]
    · ext z
      fin_cases i <;>
        simp [F, coordinatePlaneIndex, Fin.forall_fin_two, Fin.exists_fin_two, hc0, hc1,
          and_assoc]
  have hZF : Z ⊆ F := by
    rintro z ⟨hz, hz0, hz1⟩
    fin_cases i <;> cases b <;> simp [F, hz, hz0, hz1]
  have hrim : {z | z ∈ F ∧ (z ∈ (V.link v).space ∨ B (g z) i.rev.castSucc = 0)} =
      Z ∪ O := by
    ext z
    constructor
    · rintro ⟨hz, hl | ho⟩
      · exact Or.inr ⟨hz, hl⟩
      · apply Or.inl
        fin_cases i
        · exact ⟨hz.1, hz.2.1, ho⟩
        · exact ⟨hz.1, ho, hz.2.1⟩
    · rintro (hz | hz)
      · refine ⟨hZF hz, Or.inr ?_⟩
        fin_cases i
        · exact hz.2.2
        · exact hz.2.1
      · exact ⟨hz.1, Or.inl hz.2⟩
  have hF : IsFinitePLBallPair P2 F (Z ∪ O) := hrim ▸ hFraw
  have hZO : Z ∩ O = bZ := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hZF h.1, h.2⟩⟩
  obtain ⟨x, y, hxy, hbpair⟩ := hZ.exists_boundary_eq_pair
  obtain ⟨O', hO', hwhole, hinter⟩ := hF.exists_boundary_arc_complement
    (hbpair ▸ hZ) subset_union_left hxy
  have hOeq : O' = O := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzZ : z ∈ Z
      · exact (hZO.symm.subset (hbpair.symm.subset (hinter.subset ⟨hzZ, hz⟩))).2
      · exact (hwhole.subset (Or.inr hz)).resolve_left hzZ
    · intro z hz
      by_cases hzZ : z ∈ Z
      · exact hO'.1 (hbpair.subset (hZO.subset ⟨hzZ, hz⟩))
      · exact (hwhole.symm.subset (Or.inr hz)).resolve_left hzZ
  exact ⟨hF, by simpa only [hOeq, ← hbpair] using hO'⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalVertexFaces
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

theorem ComponentBranchModel.vertex_mem_interior_core
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.inverse p : X) ∈ interior D.core := by
  apply D.core_neighborhood
  obtain ⟨a, ha, hap⟩ := D.axis_space.subset (D.axis.vertices_subset_space hp)
  refine ⟨a, ha, ?_⟩
  exact (D.graph_separates _ (D.inverse p).property _
    ((D.graph_inverse p (D.complex.vertices_subset_space (D.axis_le hp))).trans hap.symm)).symm

theorem ComponentBranchModel.vertex_dual_subset_star
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    (D.complex.barycentricDualBlock {p}).space ⊆ (D.complex.closedStar p).space := by
  intro z hz
  obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
  obtain ⟨t, ht, hst⟩ := D.complex.exists_original_star_face_of_vertex_dual_face (D.axis_le hp) hs
  exact (D.complex.closedStar p).convexHull_subset_space ht (hst hzs)

open Classical in
set_option maxHeartbeats 800000 in
/-- Apply the coordinate face construction to a fixed original raw chart.
The axis is the actual marked axis, and all four outer arcs are whole link intersections. -/
theorem ComponentBranchModel.local_vertex_faces
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source)
    (hface : (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar p).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) :
    let V := D.complex.barycentricDualBlock {p}
    let Z := V.space ∩ D.axis.space
    let bZ := Z ∩ (V.link p).space
    IsFinitePLBallPair ℝ Z bZ ∧
      ∀ (j : Fin 2) (b : Bool),
        let F := {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
          if b then 0 ≤ C.chart (D.inverse z) j.rev.castSucc
          else C.chart (D.inverse z) j.rev.castSucc ≤ 0}
        let O := F ∩ (V.link p).space
        IsFinitePLBallPair P2 F (Z ∪ O) ∧ IsFinitePLBallPair ℝ O bZ := by
  classical
  let V := D.complex.barycentricDualBlock {p}
  have hpstar : p ∈ (D.complex.closedStar p).space := by
    apply (D.complex.closedStar p).vertices_subset_space
    exact ⟨D.axis_le hp, by simpa using (show {p} ∈ D.complex.faces from D.axis_le hp)⟩
  have hpzero := (haxis p hpstar).mp (D.axis.vertices_subset_space hp)
  have hvzero : ∀ j : Fin 2, C.chart (D.inverse p) j.castSucc = 0 := by
    intro j
    fin_cases j
    · exact hpzero.2.1
    · exact hpzero.2.2
  have hgeom := original_vertex_coordinate_faces D.complex D.homeomorph D.inverse
    D.inverse_value p (D.axis_le hp) (D.vertex_mem_interior_core p hp) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert hface using 1; congr 2; exact Subsingleton.elim _ _) hvzero
  have hZ : {z | z ∈ V.space ∧ C.chart (D.inverse z) 0 = 0 ∧
      C.chart (D.inverse z) 1 = 0} = V.space ∩ D.axis.space := by
    ext z
    constructor
    · rintro ⟨hz, hz0, hz1⟩
      exact ⟨hz, (haxis z (D.vertex_dual_subset_star p hp hz)).mpr
        ⟨interior_subset (hcore (D.inverse z).property), hz0, hz1⟩⟩
    · rintro ⟨hz, ha⟩
      exact ⟨hz, ((haxis z (D.vertex_dual_subset_star p hp hz)).mp ha).2⟩
  dsimp only at hgeom ⊢
  dsimp only [V] at hZ
  convert hgeom using 1 <;> simp only [← hZ]
  · apply Iff.of_eq
    congr 12 <;> exact Subsingleton.elim _ _
  · apply forall_congr'
    intro j
    apply forall_congr'
    intro b
    apply Iff.of_eq
    congr 12 <;> exact Subsingleton.elim _ _

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalIncidentQuarter
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

theorem ComponentBranchModel.joint_subset_vertex_link
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s) :
    (D.complex.barycentricDualBlock s).space ⊆
      ((D.complex.barycentricDualBlock {v}).link v).space := by
  classical
  have hstrict : ({v} : Finset (D.sample → ℝ × V3)) ⊂ s := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.singleton_subset_iff.mpr hvs, ?_⟩
    intro he
    have hc := congrArg Finset.card he
    simp [hcard] at hc
  simpa only [Finset.centroid_singleton, id_eq] using
    space_subset_of_le (D.complex.barycentricDualBlock_le_link_of_ssubset
      (D.axis_le (D.axis.face_subset_vertices hs hvs)) hstrict)

open Classical in
/-- Construct the entire incident end quarter and radial attaching arc
in any fixed original vertex chart, allowing its two sheets to exchange. -/
theorem ComponentBranchModel.local_incident_quarter
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (s : Finset (D.sample → ℝ × V3)) (hs : s ∈ D.axis.faces) (hcard : s.card = 2)
    (v : D.sample → ℝ × V3) (hvs : v ∈ s)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (signs : Fin 2 → Bool) :
    let K := D.complex.barycentricDualBlock s
    let Q := {z | z ∈ K.space ∧ ∀ j : Fin 2,
      SignedJointCross.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let U := (Q ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
      (Q ∩ {z | C.chart (D.inverse z) 1 = 0})
    let O := Q ∩ (K.link (s.centroid ℝ id)).space
    ∃ a b, a ≠ b ∧ IsFinitePLBallPair P2 Q (O ∪ U) ∧
      IsFinitePLBallPair ℝ U {a, b} ∧ IsFinitePLBallPair ℝ O {a, b} ∧ U ∩ O = {a, b} ∧
      Q ⊆ (D.complex.barycentricDualBlock {v}).space ∧
      Q ⊆ ((D.complex.barycentricDualBlock {v}).link v).space := by
  classical
  obtain ⟨x0, y0, C0, J, hC0, _, _, hJ, hrim, hcoord, _, hcoface⟩ :=
    D.exists_signed_joint_cross hcore s hs hcard v hvs
  have hfin : D.complex_finite.fintype = (inferInstance : Fintype D.complex.faces) :=
    Subsingleton.elim _ _
  rw [hfin] at hJ hrim
  have hcoface' (j : Fin 2) (b : Bool) : ∃ t : Finset (D.sample → ℝ × V3),
      t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧ J.endpoint j b = t.centroid ℝ id := by
    obtain ⟨t, ht, hst, htc, he⟩ := hcoface j b
    exact ⟨t, ht.1.1, hst, htc, he⟩
  obtain ⟨swap, eta, hzero, _, hside⟩ := D.exists_incident_joint_transport hcore s hs hcard
    v v hvs hvs C0 C hC0 hC hface haxis hsheet J hJ hcoord hcoface'
  have hgeom := J.incident_quarter_geometry
    (fun j z => C.chart (D.inverse z) j.castSucc) swap eta signs hzero hside
  dsimp only at hgeom ⊢
  rw [hJ, hrim] at hgeom
  obtain ⟨a, b, hab, hQ, hU, hO, hUO⟩ := hgeom
  refine ⟨a, b, hab, hQ, hU, hO, hUO, ?_, ?_⟩
  · exact fun _ hz => space_subset_of_le (D.complex.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hvs)) hz.1
  · exact fun _ hz => D.joint_subset_vertex_link s hs hcard v hvs hz.1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalAxisEndpoints
section
set_option maxHeartbeats 1200000
/-!
# Ordered parameters on the actual local circle axis

The two incident joint centroids are distinct points of the entire
boundary of the local axis interval. They therefore exhaust that boundary
and prescribe a finite PL parameter, without a parameter on the whole circle.
The Boolean order may be chosen as preceding and following cyclic incidence.
See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- The actual local axis has exactly the two ordered incident joint centers as endpoints. -/
theorem ComponentBranchModel.exists_local_axis_parameter_of_ne
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hedges : s false ≠ s true) :
    let V := D.complex.barycentricDualBlock {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      IsFinitePLBallPair ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.IsFinitePL ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let Z := V.space ∩ D.axis.space
  let J := fun j ↦ (D.complex.barycentricDualBlock (s j)).space
  let center := fun j ↦ (s j).centroid ℝ id
  obtain ⟨x, y, C, hC, hface, haxis, _⟩ := D.exists_marked_raw_star v hv
  have hZ := (D.local_vertex_faces hcore v hv C hC hface haxis).1
  change IsFinitePLBallPair ℝ Z (Z ∩ (V.link v).space) at hZ
  have hJV (j : Bool) : J j ⊆ V.space :=
    space_subset_of_le (D.complex.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have hCenterJ (j : Bool) : center j ∈ J j :=
    (D.complex.barycentricDualBlock (s j)).vertices_subset_space
      (D.complex.faceCentroid_mem_barycentricDualBlock_vertices (D.axis_le (hs j)))
  have hCenterAxis (j : Bool) : center j ∈ D.axis.space := by
    let : Fintype D.axis.faces := (D.complex_finite.subset D.axis_le).fintype
    have hm := (D.axis.barycentricDualBlock (s j)).vertices_subset_space
      (D.axis.faceCentroid_mem_barycentricDualBlock_vertices (hs j))
    exact D.axis.barycentricSubdivision_isSubdivision.space_eq.subset
      (space_subset_of_le (D.axis.barycentricDualBlock_le (s j)) hm)
  have hCenterBoundary (j : Bool) : center j ∈ Z ∩ (V.link v).space :=
    ⟨⟨hJV j (hCenterJ j), hCenterAxis j⟩,
      D.joint_subset_vertex_link (s j) (hs j) (hcard j) v (hvs j) (hCenterJ j)⟩
  have hne : center false ≠ center true := by
    intro he
    exact hedges (congrArg Subtype.val (D.complex.faceCentroid_injective
      (a₁ := ⟨s false, D.axis_le (hs false)⟩) (a₂ := ⟨s true, D.axis_le (hs true)⟩) he))
  have hboundary : Z ∩ (V.link v).space = {center false, center true} := by
    obtain ⟨a, b, _, hp⟩ := hZ.exists_boundary_eq_pair
    have hm (j : Bool) : center j ∈ ({a, b} : Set (D.sample → ℝ × V3)) :=
      hp.subset (hCenterBoundary j)
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = b from h₁]
    · rw [h₀, show center true = a from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  rw [hboundary] at hZ
  exact ⟨hboundary, hne, hZ, hZ.exists_unitInterval_chart_with_endpoints hne⟩

open Classical in
/-- Disjoint actual joints prescribe the same ordered local axis parameter. -/
theorem ComponentBranchModel.exists_local_axis_parameter
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space) :
    let V := D.complex.barycentricDualBlock {v}
    let Z := V.space ∩ D.axis.space
    Z ∩ (V.link v).space = {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      (s false).centroid ℝ id ≠ (s true).centroid ℝ id ∧
      IsFinitePLBallPair ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ z : Icc (0 : ℝ) 1 ≃ₜ Z, z.IsFinitePL ∧
        (z ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
        (z ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id := by
  apply D.exists_local_axis_parameter_of_ne hcore v hv s hs hcard hvs
  intro he
  have hc := (D.complex.barycentricDualBlock (s false)).vertices_subset_space
    (D.complex.faceCentroid_mem_barycentricDualBlock_vertices (D.axis_le (hs false)))
  exact disjoint_left.mp hdisj hc (he ▸ hc)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalHalfFaceMaps
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Extend the actual incident diamond radii across the four local half-faces,
retaining a single constructed axis parameter and both whole end maps. -/
theorem ComponentBranchModel.exists_local_half_face_maps
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space)
    (G : ∀ b, signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock (s b)).space)
    (hG : ∀ b, (G b).IsFinitePL)
    (hQ : ∀ b eps delta (z : signedTubeDiamond),
      (z : P2) ∈ signedTubeQuarter eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ signedCoordinateSector
          (D.complex.barycentricDualBlock (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.barycentricDualBlock {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        SignedJointCross.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    let outer := fun j sign => face j sign ∩ (V.link v).space
    ∃ axis : Icc (0 : ℝ) 1 ≃ₜ Z, axis.IsFinitePL ∧
      (axis ⟨0, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) = (s false).centroid ℝ id ∧
      (axis ⟨1, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) = (s true).centroid ℝ id ∧
      ∀ j sign, ∃ map : ↥(signedTubeRadius j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign,
        map.IsFinitePL ∧
        (∀ t : Icc (0 : ℝ) 1,
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
        (∀ b (z : signedTubeRadius j sign),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G b ⟨z, signedTubeRadius_subset_diamond j sign z.property⟩) ∧
        (∀ z : ↥(signedTubeRadius j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ signedTubePrismAxis 0 1 ↔ (map z : D.sample → ℝ × V3) ∈ Z) ∧
        (∀ z : ↥(signedTubeRadius j sign ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ) ∈ signedTubePrismOuter j sign 0 1 ↔
            (map z : D.sample → ℝ × V3) ∈ outer j sign) ∧
        ∀ b (z : ↥(signedTubeRadius j sign ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ) ∈ signedTubeRadius j sign ×ˢ {if b then 1 else 0} ↔
            (map z : D.sample → ℝ × V3) ∈ signedCoordinateFace
              (D.complex.barycentricDualBlock (s b)).space
              (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) j sign := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.barycentricDualBlock (s b)).space
  let center := fun b => (s b).centroid ℝ id
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ SignedJointCross.side sign (c j.rev z)}
  let outer := fun j sign => face j sign ∩ (V.link v).space
  let rad := fun b j sign => signedCoordinateFace (J b) c (fun _ => true) j sign
  let corner := fun b j sign => (G b ⟨signedTubeCorner j sign,
    signedTubeRadius_subset_diamond j sign (right_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3)
  obtain ⟨_, hfaces⟩ := D.local_vertex_faces hcore v hv C hC hface haxis
  obtain ⟨hboundary, hne, hZ, axis, hAxis, hAxis0, hAxis1⟩ :=
    D.exists_local_axis_parameter hcore v hv s hs hcard hvs hdisj
  have hJV (b : Bool) : J b ⊆ V.space :=
    space_subset_of_le (D.complex.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (hvs b)))
  have hJlink (b : Bool) : J b ⊆ (V.link v).space :=
    D.joint_subset_vertex_link (s b) (hs b) (hcard b) v (hvs b)
  have hRad (b : Bool) (j : Fin 2) (sign : Bool) (z : signedTubeDiamond) :
      (z : P2) ∈ signedTubeRadius j sign ↔ (G b z : D.sample → ℝ × V3) ∈ rad b j sign :=
    signedDiamond_coordinate_radius_iff (J b) c (G b) (hQ b) j sign z
  have hRadTarget (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ J b :=
    fun _ hz => hz.1
  have hrad (b : Bool) (j : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (rad b j sign) {center b, corner b j sign} := by
    have h := isFinitePLBallPair_signed_diamond_radius_image (G b) (hG b) j sign
      (hRadTarget b j sign) (hRad b j sign)
    simpa only [hcenter] using h
  have hRadOuter (b : Bool) (j : Fin 2) (sign : Bool) : rad b j sign ⊆ outer j sign := by
    intro z hz
    exact ⟨⟨hJV b hz.1, hz.2.1, hz.2.2⟩, hJlink b hz.1⟩
  have hcorner (b : Bool) (j : Fin 2) (sign : Bool) : center b ≠ corner b j sign := by
    intro he
    have hx := (G b).injective (Subtype.ext ((hcenter b).trans he))
    exact signedTube_corner_ne_center j sign (congrArg Subtype.val hx).symm
  have houter (j : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (outer j sign) {center false, center true} := by
    have h := (hfaces j sign).2
    rw [hboundary] at h
    exact h
  have hcontact (j : Fin 2) (sign : Bool) : Z ∩ outer j sign = {center false, center true} := by
    rw [← hboundary]
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (hfaces j sign).1.1 (Or.inl h.1), h.2⟩⟩
  refine ⟨axis, hAxis, hAxis0, hAxis1, ?_⟩
  intro j sign
  have hrestr (b : Bool) := exists_signed_diamond_radius_restriction (G b) (hG b)
    j sign (hRadTarget b j sign) (hRad b j sign)
  choose radius hRadius hKeep using hrestr
  have hRa (b : Bool) : (radius b ⟨(0, 0), left_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
      center b := (hKeep b _).trans (hcenter b)
  have hRc (b : Bool) :
      (radius b ⟨signedTubeCorner j sign, right_mem_segment ℝ _ _⟩ : D.sample → ℝ × V3) =
        corner b j sign := hKeep b _
  obtain ⟨H, hH, hHA, hHE, hHZ, hHO, hHD⟩ := exists_signed_radius_prism_map
    j sign 0 1 zero_lt_one (fun b => rad b j sign) center (fun b => corner b j sign)
    (hfaces j sign).1 hZ (houter j sign) (hcontact j sign) (fun b => hrad b j sign)
    (fun b => hRadOuter b j sign) hne (fun b => hcorner b j sign)
    (hdisj.mono (hRadTarget false j sign) (hRadTarget true j sign))
    axis hAxis hAxis0 hAxis1 radius hRadius hRa hRc
  exact ⟨H, hH, hHA, fun b z => (hHE b z).trans (hKeep b z), hHZ, hHO, hHD⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalVertexExterior
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

open Classical in
set_option maxHeartbeats 800000 in
/-- A strict sector has an actual link point outside both entire incident
joints. The witness is constructed by connectedness in one convex chart. -/
theorem ComponentBranchModel.exists_local_vertex_exterior_point
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space) (signs : Fin 2 → Bool) :
    ∃ z ∈ (D.complex.barycentricDualBlock {v}).space,
      z ∈ ((D.complex.barycentricDualBlock {v}).link v).space ∧
      (∀ j, z ∉ (D.complex.barycentricDualBlock (s j)).space) ∧
      ∀ j : Fin 2, if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let J := fun j => (D.complex.barycentricDualBlock (s j)).space
  have hmodel := exists_original_vertex_coordinate_model D.complex D.homeomorph D.inverse
    D.inverse_value v (D.axis_le hv) (D.vertex_mem_interior_core v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert hface using 1; congr 2; exact Subsingleton.elim _ _)
  obtain ⟨C0, L, theta, hcompact, hconvex, hzero, _, _, _, _, hlink, hmarks⟩ := hmodel
  have hlink' (z : V.space) : (z : D.sample → ℝ × V3) ∈ (V.link v).space ↔
      (theta z : V3) ∈ frontier C0 := by
    convert hlink z using 1
    apply Iff.of_eq
    congr 4
    exact Subsingleton.elim _ _
  have hvstar : v ∈ (D.complex.closedStar v).space := by
    apply (D.complex.closedStar v).vertices_subset_space
    exact ⟨D.axis_le hv, by simpa using (show {v} ∈ D.complex.faces from D.axis_le hv)⟩
  have hvzero := (haxis v hvstar).mp (D.axis.vertices_subset_space hv)
  have hmarks' (j : Fin 2) (z : V.space) :
      ((theta z : V3) j.castSucc = 0 ↔ C.chart (D.inverse z) j.castSucc = 0) ∧
      (0 ≤ (theta z : V3) j.castSucc ↔ 0 ≤ C.chart (D.inverse z) j.castSucc) := by
    have hj : C.chart (D.inverse v) j.castSucc = 0 := by
      fin_cases j
      · exact hvzero.2.1
      · exact hvzero.2.2
    simpa only [Pi.sub_apply, hj, sub_zero] using hmarks j.castSucc z
  have hJV (j : Bool) : J j ⊆ V.space :=
    space_subset_of_le (D.complex.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJ (j : Bool) : IsCompact (J j) :=
    (D.complex.barycentricDualBlock (s j)).isCompact_space_of_finite
      (D.complex.barycentricDualBlock_finite (s j))
  have hmeet (b : Bool) : ∃ z : V.space, (z : D.sample → ℝ × V3) ∈ J b ∧
      (theta z : V3) ∈ frontier C0 ∧ (theta z : V3) ∈ strictCoordinateWedge signs := by
    obtain ⟨a, b', hab, hQ, _, _, _, _, hQlink⟩ := D.local_incident_quarter hcore (s b)
      (hs b) (hcard b) v (hvs b) C hC hface haxis hsheet signs
    obtain ⟨z, hzQ, hzboundary⟩ := hQ.sdiff_nonempty
    have hstrict (j : Fin 2) : if signs j then 0 < C.chart (D.inverse z) j.castSucc
        else C.chart (D.inverse z) j.castSucc < 0 := by
      have hne : C.chart (D.inverse z) j.castSucc ≠ 0 := by
        intro he
        apply hzboundary
        right
        fin_cases j
        · exact Or.inl ⟨hzQ, he⟩
        · exact Or.inr ⟨hzQ, he⟩
      have hw := hzQ.2 j
      cases hj : signs j <;> simp only [SignedJointCross.side, hj, Bool.false_eq_true,
        if_false, if_true] at hw ⊢
      · exact lt_of_le_of_ne hw hne
      · exact lt_of_le_of_ne hw (Ne.symm hne)
    let zv : V.space := ⟨z, hJV b hzQ.1⟩
    refine ⟨zv, hzQ.1, (hlink' zv).mp (hQlink hzQ), ?_⟩
    intro j
    have hj := hstrict j
    cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hj ((hmarks' j zv).2.mp h))
    · refine lt_of_le_of_ne ((hmarks' j zv).2.mpr hj.le) ?_
      intro heq
      exact hj.ne' ((hmarks' j zv).1.mp heq.symm)
  obtain ⟨z, hzfront, hzstrict, hzJ⟩ :=
    exists_strict_chart_frontier_point_outside_two_compact_sets theta hcompact hconvex hzero
      J hJ hJV hdisj signs hmeet
  refine ⟨z, z.property, (hlink' z).mpr hzfront, hzJ, ?_⟩
  intro j
  have hj := hzstrict j
  cases he : signs j <;> simp only [he, Bool.false_eq_true, if_false, if_true] at hj ⊢
  · exact lt_of_not_ge (fun h => not_le_of_gt hj ((hmarks' j z).2.mpr h))
  · refine lt_of_le_of_ne ((hmarks' j z).2.mp hj.le) ?_
    intro heq
    exact hj.ne' ((hmarks' j z).1.mpr heq.symm)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalSectorBoundary
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
set_option maxHeartbeats 800000 in
/-- Construct the prescribed boundary disk and its complementary disk
for an actual vertex sector with two disjoint incident joints. -/
theorem ComponentBranchModel.exists_local_sector_boundary
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space) (signs : Fin 2 → Bool) :
    let V := D.complex.barycentricDualBlock {v}
    let cuts := {z | ∀ j : Fin 2, SignedJointCross.side (signs j) (C.chart (D.inverse z) j.castSucc)}
    let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
      SignedJointCross.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
    let Q := fun b => (D.complex.barycentricDualBlock (s b)).space ∩ cuts
    let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
    let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
      (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
    ∃ rim, IsFinitePLBallPair P2 prescribed rim ∧ prescribed ⊆ boundary ∧
      (boundary \ prescribed).Nonempty ∧ IsFinitePLBallPair V3 (V.space ∩ cuts) boundary ∧
      IsFinitePLBallPair P2 (boundary \ (prescribed \ rim)) rim ∧
      face 0 ∩ face 1 = V.space ∩ D.axis.space ∧
      (∀ b j, Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0}) ∧
      Disjoint (Q false) (Q true) := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let Z := V.space ∩ D.axis.space
  let bZ := Z ∩ (V.link v).space
  let cuts := {z | ∀ j : Fin 2, SignedJointCross.side (signs j) (C.chart (D.inverse z) j.castSucc)}
  let face := fun j : Fin 2 => {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
    SignedJointCross.side (signs j.rev) (C.chart (D.inverse z) j.rev.castSucc)}
  let outer := fun j => face j ∩ (V.link v).space
  let Q := fun b => (D.complex.barycentricDualBlock (s b)).space ∩ cuts
  let U := fun b => (Q b ∩ {z | C.chart (D.inverse z) 0 = 0}) ∪
    (Q b ∩ {z | C.chart (D.inverse z) 1 = 0})
  let O := fun b => Q b ∩
    ((D.complex.barycentricDualBlock (s b)).link ((s b).centroid ℝ id)).space
  let prescribed := (face 0 ∪ face 1) ∪ (Q false ∪ Q true)
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
  obtain ⟨hZ, hfaces⟩ := D.local_vertex_faces hcore v hv C hC hface haxis
  have hgeometry (b : Bool) := D.local_incident_quarter hcore (s b) (hs b) (hcard b)
    v (hvs b) C hC hface haxis hsheet signs
  choose a b hab hQball hUball hOball hUO hQV hQlink using hgeometry
  have hZF (j : Fin 2) : Z ⊆ face j := by
    rintro z ⟨hz, ha⟩
    have hzero := ((haxis z (D.vertex_dual_subset_star v hv hz)).mp ha).2
    fin_cases j <;> cases he : signs (0 : Fin 2) <;> cases he' : signs (1 : Fin 2) <;>
      simp [face, SignedJointCross.side, hz, hzero.1, hzero.2]
  have hZO (j : Fin 2) : outer j ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF j h.1, h.2⟩, h.1⟩⟩
  have hFF : face 0 ∩ face 1 = Z := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0.1, (haxis z (D.vertex_dual_subset_star v hv h0.1)).mpr
        ⟨interior_subset (hcore (D.inverse z).property), h0.2.1, h1.2.1⟩⟩
    · exact fun hz => ⟨hZF 0 hz, hZF 1 hz⟩
  have hsheetDisk : IsFinitePLBallPair P2 (face 0 ∪ face 1) (outer 0 ∪ outer 1) := by
    apply IsFinitePLBallPair.union_of_interval_attachment (d := Z) (q := bZ)
    · simpa [face, outer, Z, V, SignedJointCross.side, union_comm] using (hfaces 0 (signs 1)).1
    · simpa [face, outer, Z, V, SignedJointCross.side, union_comm] using (hfaces 1 (signs 0)).1
    · exact (hfaces 0 (signs 1)).2
    · exact (hfaces 1 (signs 0)).2
    · exact hZ
    · exact hZO 0
    · exact hZO 1
    · exact hFF
  have hcontact (b : Bool) (j : Fin 2) :
      Q b ∩ face j = Q b ∩ {z | C.chart (D.inverse z) j.castSucc = 0} := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hQV b hz.1, hz.2, hz.1.2 j.rev⟩⟩
  have hmeet (b : Bool) : (face 0 ∪ face 1) ∩ Q b = U b := by
    rw [inter_comm, inter_union_distrib_left, hcontact b 0, hcontact b 1]
    rfl
  have hUrim (b : Bool) : U b ⊆ outer 0 ∪ outer 1 := by
    rintro z (hz | hz)
    · exact Or.inl ⟨((hcontact b 0).superset hz).2, hQlink b hz.1⟩
    · exact Or.inr ⟨((hcontact b 1).superset hz).2, hQlink b hz.1⟩
  have hQdisj : Disjoint (Q false) (Q true) := hdisj.mono inter_subset_left inter_subset_left
  have hjoined := isFinitePLBallPair_two_ended_sector_boundary Q O U a b hsheetDisk
    hQball hUball hab hUrim hmeet hQdisj
  obtain ⟨rim, hdisk⟩ : ∃ rim, IsFinitePLBallPair P2 prescribed rim :=
    ⟨_, by simpa only [prescribed, union_assoc] using hjoined⟩
  have hfaceCut (j : Fin 2) {z : D.sample → ℝ × V3} (hz : z ∈ face j) : z ∈ cuts := by
    intro k
    have hj := hz.2.1
    fin_cases j <;> fin_cases k
    · change SignedJointCross.side (signs 0) (C.chart (D.inverse z) 0)
      change C.chart (D.inverse z) 0 = 0 at hj
      rw [hj]
      cases signs 0 <;> exact le_rfl
    · exact hz.2.2
    · exact hz.2.2
    · change SignedJointCross.side (signs 1) (C.chart (D.inverse z) 1)
      change C.chart (D.inverse z) 1 = 0 at hj
      rw [hj]
      cases signs 1 <;> exact le_rfl
  have hsub : prescribed ⊆ boundary := by
    rintro z ((hz | hz) | hz | hz)
    · exact ⟨hz.1, hfaceCut 0 hz, Or.inr ⟨0, hz.2.1⟩⟩
    · exact ⟨hz.1, hfaceCut 1 hz, Or.inr ⟨1, hz.2.1⟩⟩
    · exact ⟨hQV false hz, hz.2, Or.inl (hQlink false hz)⟩
    · exact ⟨hQV true hz, hz.2, Or.inl (hQlink true hz)⟩
  have hout : (boundary \ prescribed).Nonempty := by
    obtain ⟨z, hzV, hzlink, hzJ, hzstrict⟩ := D.exists_local_vertex_exterior_point
      hcore v hv C hC hface haxis hsheet s hs hcard hvs hdisj signs
    have hweak (j : Fin 2) : SignedJointCross.side (signs j)
        (C.chart (D.inverse z) j.castSucc) := by
      have hj := hzstrict j
      cases he : signs j <;> simp only [SignedJointCross.side, he, Bool.false_eq_true,
        if_false, if_true] at hj ⊢ <;> exact hj.le
    have hn (j : Fin 2) : C.chart (D.inverse z) j.castSucc ≠ 0 := by
      intro he
      have hj := hzstrict j
      cases signs j <;> simp [he] at hj
    refine ⟨z, ⟨hzV, hweak, Or.inl hzlink⟩, ?_⟩
    rintro ((hz | hz) | hz | hz)
    · exact hn 0 hz.2.1
    · exact hn 1 hz.2.1
    · exact hzJ false hz.1
    · exact hzJ true hz.1
  have hvstar : v ∈ (D.complex.closedStar v).space := by
    apply (D.complex.closedStar v).vertices_subset_space
    exact ⟨D.axis_le hv, by simpa using (show {v} ∈ D.complex.faces from D.axis_le hv)⟩
  have hvzero := ((haxis v hvstar).mp (D.axis.vertices_subset_space hv)).2
  have hball := isFinitePLBallPair_original_vertex_coordinate_sector D.complex D.homeomorph
    D.inverse D.inverse_value v (D.axis_le hv) (D.vertex_mem_interior_core v hv) C.chart
    (by convert hC using 1; congr 3; exact Subsingleton.elim _ _)
    (by convert hface using 1; congr 2; exact Subsingleton.elim _ _)
    (by intro j; fin_cases j; exact hvzero.1; exact hvzero.2) signs
  have hball' : IsFinitePLBallPair V3 (V.space ∩ cuts) boundary := by
    dsimp only [V, cuts, boundary, SignedJointCross.side]
    convert hball using 1
    congr 8
    funext z
    congr 6
    exact Subsingleton.elim _ _
  exact ⟨rim, hdisk, hsub, hout, hball',
    hball'.boundary_disk_complement (by simp) hdisk hsub hout, hFF, hcontact, hQdisj⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalSectorMaps
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Fill the four actual local sectors while retaining all prescribed half-face
maps and both incident diamond maps. -/
theorem ComponentBranchModel.exists_local_sector_maps
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space)
    (G : ∀ b, signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock (s b)).space)
    (hG : ∀ b, (G b).IsFinitePL)
    (hQ : ∀ b eps delta (z : signedTubeDiamond),
      (z : P2) ∈ signedTubeQuarter eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ signedCoordinateSector
          (D.complex.barycentricDualBlock (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.barycentricDualBlock {v}
    let Z := V.space ∩ D.axis.space
    let face := fun (j : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ C.chart (D.inverse z) j.castSucc = 0 ∧
        SignedJointCross.side sign (C.chart (D.inverse z) j.rev.castSucc)}
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (halfMap : ∀ j sign, ↥(signedTubeRadius j sign ×ˢ Icc (0 : ℝ) 1) ≃ₜ face j sign),
      axis.IsFinitePL ∧ (∀ j sign, (halfMap j sign).IsFinitePL) ∧
      (∀ j sign (t : Icc (0 : ℝ) 1),
        (halfMap j sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      ∀ signs : Fin 2 → Bool,
        let cuts := {z | ∀ j : Fin 2, SignedJointCross.side (signs j) (C.chart (D.inverse z) j.castSucc)}
        let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
          (z ∈ (V.link v).space ∨ ∃ j : Fin 2, C.chart (D.inverse z) j.castSucc = 0)}
        ∃ map : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ≃ₜ ↥(V.space ∩ cuts),
          map.IsFinitePL ∧
          (∀ j (z : ↥(signedTubeRadius j (signs j.rev) ×ˢ Icc (0 : ℝ) 1)),
            (map ⟨z, signedTubeRadius_subset_quarter signs j z.property.1, z.property.2⟩ : D.sample → ℝ × V3) =
              halfMap j (signs j.rev) z) ∧
          (∀ b (z : signedTubeQuarter (signs 0) (signs 1)),
            (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
              G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩) ∧
          (∀ t : Icc (0 : ℝ) 1,
            (map ⟨((0, 0), t), signedTubeRadius_subset_quarter signs 0 (left_mem_segment ℝ _ _),
              t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
          ∀ z : ↥(signedTubeQuarter (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1),
            (z : P2 × ℝ) ∈ (signedTubeOuterArc (signs 0) (signs 1) ×ˢ Icc (0 : ℝ) 1) ∪
              signedTubeSectorPrescribed (signs 0) (signs 1) 0 1 ↔
                (map z : D.sample → ℝ × V3) ∈ boundary := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let Z := V.space ∩ D.axis.space
  let J := fun b => (D.complex.barycentricDualBlock (s b)).space
  let c := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ c j z = 0 ∧ SignedJointCross.side sign (c j.rev z)}
  obtain ⟨axis, hAxis, _, _, hHalf⟩ := D.exists_local_half_face_maps hcore v hv C hC hface
    haxis s hs hcard hvs hdisj G hG hQ hcenter
  choose halfMap hHalfPL hAxisVal hEnd hAxisMem hOuterMem hEndMem using hHalf
  have hJV (b : Bool) : J b ⊆ V.space :=
    space_subset_of_le (D.complex.barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr (hvs b)))
  refine ⟨axis, halfMap, hAxis, hHalfPL, hAxisVal, ?_⟩
  intro signs
  let cuts := {z | ∀ j : Fin 2, SignedJointCross.side (signs j) (c j z)}
  let faces := fun j => face j (signs j.rev)
  let quarters := fun b => J b ∩ cuts
  let boundary := {z | z ∈ V.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ ∃ j : Fin 2, c j z = 0)}
  have hQuarter (b : Bool) : ∃ qmap : signedTubeQuarter (signs 0) (signs 1) ≃ₜ quarters b,
      qmap.IsFinitePL ∧ ∀ z : signedTubeQuarter (signs 0) (signs 1),
        (qmap z : D.sample → ℝ × V3) =
          G b ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩ := by
    apply exists_signed_diamond_quarter_restriction (G b) (hG b)
      (signs 0) (signs 1) inter_subset_left
    intro z
    simpa [signedCoordinateSector, signedCoordinateCut, signedTubeReindex, quarters,
      cuts, c, SignedJointCross.side, Fin.forall_fin_two] using hQ b (signs 0) (signs 1) z
  choose qmap hqmap hqval using hQuarter
  obtain ⟨rim, hDisk, hSub, hOut, hBall, _, hInter, _, hDisj⟩ :=
    D.exists_local_sector_boundary hcore v hv C hC hface haxis hsheet s hs hcard hvs hdisj signs
  have hA (z : ↥(signedTubeRadius 0 (signs 1) ×ˢ Icc (0 : ℝ) 1)) :
      (z : P2 × ℝ).1 = (0, 0) ↔ (halfMap 0 (signs 1) z : D.sample → ℝ × V3) ∈ Z := by
    simpa only [signedTubePrismAxis, mem_prod, mem_singleton_iff, z.property.2, and_true]
      using hAxisMem 0 (signs 1) z
  have hContact (b : Bool) (j : Fin 2) (z : signedTubeQuarter (signs 0) (signs 1)) :
      (qmap b z : D.sample → ℝ × V3) ∈ faces j ↔ (z : P2) ∈ signedTubeRadius j (signs j.rev) := by
    rw [hqval]
    let zd : signedTubeDiamond := ⟨z, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, z.property⟩⟩⟩
    have hzJ := (G b zd).property
    have hzV := hJV b hzJ
    have hi : (G b zd : D.sample → ℝ × V3) ∈ faces j ↔
        (G b zd : D.sample → ℝ × V3) ∈ signedCoordinateFace (J b) c (fun _ => true) j (signs j.rev) :=
      ⟨fun h => ⟨hzJ, h.2⟩, fun h => ⟨hzV, h.2⟩⟩
    exact hi.trans (signedDiamond_coordinate_radius_iff (J b) c (G b) (hQ b) j (signs j.rev) zd).symm
  have hKeep (j : Fin 2) (b : Bool) (z : signedTubeRadius j (signs j.rev)) :
      (halfMap j (signs j.rev) ⟨(z, if b then 1 else 0), z.property,
        by cases b <;> simp⟩ : D.sample → ℝ × V3) =
          qmap b ⟨z, signedTubeRadius_subset_quarter signs j z.property⟩ := by
    rw [hqval]
    exact hEnd j (signs j.rev) b z
  obtain ⟨map, hmap, hFace, hEndQuarter, hBoundary⟩ := exists_signed_sector_volume_map
    signs 0 1 zero_lt_one faces quarters Z _ _ rim hBall hDisk hSub hOut
      (fun j => halfMap j (signs j.rev)) qmap
      (fun j => hHalfPL j (signs j.rev)) hqmap hInter hDisj
      (fun t => (axis t : D.sample → ℝ × V3)) hA
      (fun j => hAxisVal j (signs j.rev)) hContact hKeep
  refine ⟨map, hmap, hFace, ?_, ?_, hBoundary⟩
  · intro b z
    exact (hEndQuarter b z).trans (hqval b z)
  · intro t
    exact (hFace 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans
      (hAxisVal 0 (signs 1) t)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalVertexBlockMap
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- The actual local vertex block, with the whole incident maps and all
coordinate-sheet and axis preimages retained. -/
theorem ComponentBranchModel.exists_local_vertex_block_map
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    (v : D.sample → ℝ × V3) (hv : v ∈ D.axis.vertices)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hC : MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space C.chart.source)
    (hface : (D.complex.closedStar v).AffineOnFaces (fun z ↦ C.chart (D.inverse z)))
    (haxis : ∀ z ∈ (D.complex.closedStar v).space,
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0)
    (hsheet : ∀ j : Fin 2,
      ((D.complex.closedStar v).vertexSubcomplex
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
      (D.complex.closedStar v).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0})
    (s : Bool → Finset (D.sample → ℝ × V3)) (hs : ∀ j, s j ∈ D.axis.faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, v ∈ s j)
    (hdisj : Disjoint (D.complex.barycentricDualBlock (s false)).space
      (D.complex.barycentricDualBlock (s true)).space)
    (G : ∀ b, signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock (s b)).space)
    (hG : ∀ b, (G b).IsFinitePL)
    (hQ : ∀ b eps delta (z : signedTubeDiamond),
      (z : P2) ∈ signedTubeQuarter eps delta ↔
        (G b z : D.sample → ℝ × V3) ∈ signedCoordinateSector
          (D.complex.barycentricDualBlock (s b)).space
          (fun j w => C.chart (D.inverse w) j.castSucc) (fun _ => true) eps delta)
    (hcenter : ∀ b, (G b ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
        (s b).centroid ℝ id) :
    let V := D.complex.barycentricDualBlock {v}
    let Z := V.space ∩ D.axis.space
    ∃ (axis : Icc (0 : ℝ) 1 ≃ₜ Z)
      (map : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ V.space),
      axis.IsFinitePL ∧ map.IsFinitePL ∧
      (∀ b (z : signedTubeDiamond),
        (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z) ∧
      (∀ t : Icc (0 : ℝ) 1,
        (map ⟨((0, 0), t), signedTubeRadius_subset_diamond 0 false
          (left_mem_segment ℝ _ _), t.property⟩ : D.sample → ℝ × V3) = axis t) ∧
      (∀ eps delta (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ signedTubeQuarter eps delta ↔
          (map z : D.sample → ℝ × V3) ∈ V.space ∩ {w | ∀ j : Fin 2,
            if (![eps, delta] j) then 0 ≤ C.chart (D.inverse w) j.castSucc
              else C.chart (D.inverse w) j.castSucc ≤ 0}) ∧
      (∀ j (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
        (z : P2 × ℝ).1 ∈ signedTubeSheet j ↔ C.chart (D.inverse (map z)) j.castSucc = 0) ∧
      (∀ z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1),
        (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space) ∧
      ∀ b (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
        (map z : D.sample → ℝ × V3) ∈ (D.complex.barycentricDualBlock (s b)).space ↔
          (z : P2 × ℝ).2 = if b then 1 else 0 := by
  classical
  let V := D.complex.barycentricDualBlock {v}
  let Z := V.space ∩ D.axis.space
  let coords := fun (j : Fin 2) z => C.chart (D.inverse z) j.castSucc
  let sector := fun eps delta : Bool => V.space ∩ {z | ∀ j : Fin 2,
    if (![eps, delta] j) then 0 ≤ coords j z else coords j z ≤ 0}
  let face := fun (j : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ coords j z = 0 ∧ SignedJointCross.side sign (coords j.rev z)}
  obtain ⟨axis, halfMap, hAxis, _, _, hSectors⟩ := D.exists_local_sector_maps hcore v hv C
    hC hface haxis hsheet s hs hcard hvs hdisj G hG hQ hcenter
  have hSector (eps delta : Bool) : sector eps delta =
      signedCoordinateSector V.space coords (fun _ => true) eps delta := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2 0, hz.2 1⟩
    · rintro ⟨hd, h0, h1⟩
      refine ⟨hd, ?_⟩
      intro j
      fin_cases j
      · exact h0
      · exact h1
  have hFace (j : Fin 2) (sign : Bool) : face j sign =
      signedCoordinateFace V.space coords (fun _ => true) j sign := rfl
  have hAxisEq : {z | z ∈ V.space ∧ coords 0 z = 0 ∧ coords 1 z = 0} = Z := by
    ext z
    exact ⟨fun hz => ⟨hz.1, (haxis z (D.vertex_dual_subset_star v hv hz.1)).mpr
      ⟨interior_subset (hcore (D.inverse z).property), hz.2⟩⟩,
      fun hz => ⟨hz.1, ((haxis z (D.vertex_dual_subset_star v hv hz.1)).mp hz.2).2⟩⟩
  have hInter (eps delta : Bool) :
      sector eps delta ∩ sector eps (!delta) = face 1 eps ∧
      sector eps delta ∩ sector (!eps) delta = face 0 delta ∧
      sector eps delta ∩ sector (!eps) (!delta) = Z := by
    have h := signedCoordinateSector_incidence V.space coords (fun _ => true) eps delta
    rw [hSector, hSector, hSector, hSector, hFace, hFace, ← hAxisEq]
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hMeet (eps delta : Bool) : face 0 delta ∩ face 1 eps = Z := by
    rw [hFace, hFace, ← hAxisEq]
    exact (signedCoordinateSector_incidence V.space coords (fun _ => true) eps delta).2.2.2
  have hCover : (⋃ eps, ⋃ delta, sector eps delta) = V.space := by
    simp only [hSector]
    exact signedCoordinateSector_cover V.space coords (fun _ => true)
  choose maps hMaps hMapsFace hMapsEnd hMapsAxis hMapsBoundary using
    fun eps delta => hSectors ![eps, delta]
  have h0 (eps delta : Bool) (z : ↥(signedTubeRadius 0 delta ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inl z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          halfMap 0 delta z := hMapsFace eps delta 0 z
  have h1 (eps delta : Bool) (z : ↥(signedTubeRadius 1 eps ×ˢ Icc (0 : ℝ) 1)) :
      (maps eps delta ⟨z, (signedTube_quarter_ball eps delta).1
        (Or.inr (Or.inr z.property.1)), z.property.2⟩ : D.sample → ℝ × V3) =
          halfMap 1 eps z := hMapsFace eps delta 1 z
  obtain ⟨map, hmap, hkeep, hmem⟩ := exists_signed_sector_block_map 0 1 sector face Z V.space
    halfMap maps hMaps hInter hMeet hCover h0 h1
      (fun t => (axis t : D.sample → ℝ × V3)) hMapsAxis
  have hEnd (b : Bool) (z : signedTubeDiamond) :
      (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) = G b z := by
    obtain ⟨eps, heps⟩ := mem_iUnion.mp z.property
    obtain ⟨delta, hz⟩ := mem_iUnion.mp heps
    exact (hkeep eps delta ⟨(z, if b then 1 else 0), hz, by cases b <;> simp⟩).trans
      (hMapsEnd eps delta b ⟨z, hz⟩)
  refine ⟨axis, map, hAxis, hmap, hEnd, ?_, hmem, ?_, ?_, ?_⟩
  · intro t
    exact (hkeep false false ⟨((0, 0), t), signedTube_center_mem, t.property⟩).trans
      (hMapsAxis false false t)
  · exact signed_prism_coordinate_sheet_preimage map coords hmem
  · intro z
    exact (signed_prism_coordinate_axis_preimage map coords hmem hAxisEq z).trans
      (and_iff_right (map z).property)
  · intro b z
    exact signed_prism_end_preimage (by cases b <;> simp) map (G b) (hEnd b) z

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.JointCoordinateMaps
section
set_option maxHeartbeats 1200000
/-!
# Whole coordinate signs of the constructed joint diamond

The four complete quarter images determine both coordinate signs, so the
actual shared joint map can be reparametrized in either incident vertex
chart. See Dehn039 supplement, sections 7--8.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem signedTubeQuarter_side_iff (b c : Bool) (x : signedTubeDiamond) :
    (x : P2) ∈ signedTubeQuarter b c ↔
      SignedJointCross.side b x.val.1 ∧ SignedJointCross.side c x.val.2 := by
  have hside (b : Bool) (u : ℝ) :
      0 ≤ (if b then u else -u) ↔ SignedJointCross.side b u := by
    cases b <;> simp [SignedJointCross.side]
  have hbound (b : Bool) (u : ℝ) : (if b then u else -u) ≤ |u| := by
    cases b
    exacts [neg_le_abs u, le_abs_self u]
  rw [signedTubeQuarter_coordinate_iff, hside, hside]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2,
    (add_le_add (hbound b x.val.1) (hbound c x.val.2)).trans
      ((signedTubeDiamond_coordinate_iff x).mp x.property)⟩⟩

namespace SignedJointCross

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (J : SignedJointCross E)

omit [FiniteDimensional ℝ E] in
theorem diamond_map_coordinate_sides (G : signedTubeDiamond ≃ₜ J.disk)
    (hquarter : ∀ b c (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter b c ↔ (G x : E) ∈ J.quarter b c) :
    ∀ j b (x : signedTubeDiamond),
      side b (SignedAxisPermutation.coordinate j x) ↔ side b (J.coordinate j (G x)) := by
  have hex (u : ℝ) : ∃ b, side b u := by
    rcases le_total 0 u with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  intro j b x
  fin_cases j
  · change side b x.val.1 ↔ side b (J.coordinate 0 (G x))
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hex x.val.2
      exact ((hquarter b c x).mp ((signedTubeQuarter_side_iff b c x).mpr ⟨h, hc⟩)).2.1
    · intro h
      obtain ⟨c, hc⟩ := hex (J.coordinate 1 (G x))
      exact ((signedTubeQuarter_side_iff b c x).mp
        ((hquarter b c x).mpr ⟨(G x).property, h, hc⟩)).1
  · change side b x.val.2 ↔ side b (J.coordinate 1 (G x))
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hex x.val.1
      exact ((hquarter c b x).mp ((signedTubeQuarter_side_iff c b x).mpr ⟨hc, h⟩)).2.2
    · intro h
      obtain ⟨c, hc⟩ := hex (J.coordinate 0 (G x))
      exact ((signedTubeQuarter_side_iff c b x).mp
        ((hquarter c b x).mpr ⟨(G x).property, hc, h⟩)).2

theorem exists_diamond_map_with_sides :
    ∃ G : signedTubeDiamond ≃ₜ J.disk, G.IsFinitePL ∧
      (∀ j b (x : signedTubeDiamond),
        side b (SignedAxisPermutation.coordinate j x) ↔ side b (J.coordinate j (G x))) ∧
      (∀ j (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeSheet j ↔ (G x : E) ∈ J.axis j) ∧
      (G ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, signedTube_center_mem⟩⟩⟩ : E) =
        J.center ∧
      ∀ j b, (G ⟨signedTubeCorner j b,
        signedTubeRadius_subset_diamond j b (right_mem_segment ℝ _ _)⟩ : E) = J.endpoint j b := by
  obtain ⟨G, hG, hquarter, hsheet, hcenter, hcorner⟩ := J.exists_diamond_map
  exact ⟨G, hG, J.diamond_map_coordinate_sides G hquarter, hsheet, hcenter, hcorner⟩

end SignedJointCross
end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.IncidentDiamondMaps
section
set_option maxHeartbeats 1200000
/-!
# Incident coordinate frames of the actual shared joint map

The signed axis permutation computed from the two incident raw charts
reparametrizes their common diamond, preserving every whole coordinate
side. No extra incident joint map is supplied. See Dehn039 sections 7--8.
-/

set_option autoImplicit false
open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

theorem signed_diamond_quarters_of_coordinate_sides
    {E : Type*} [TopologicalSpace E] {T : Set E}
    (G : signedTubeDiamond ≃ₜ T) (ell : Fin 2 → E → ℝ)
    (hside : ∀ j b (x : signedTubeDiamond),
      SignedJointCross.side b (SignedAxisPermutation.coordinate j x) ↔
        SignedJointCross.side b (ell j (G x))) :
    ∀ b c (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter b c ↔
        (G x : E) ∈ signedCoordinateSector T ell (fun _ ↦ true) b c := by
  intro b c x
  rw [signedTubeQuarter_side_iff]
  change _ ↔ (G x : E) ∈ T ∧
    SignedJointCross.side b (ell 0 (G x)) ∧ SignedJointCross.side c (ell 1 (G x))
  rw [and_iff_right (G x).property]
  exact (hside 0 b x).and (hside 1 c x)

theorem SignedJointCross.incident_diamond_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : SignedJointCross E) (G : signedTubeDiamond ≃ₜ J.disk)
    (hG : ∀ j b (x : signedTubeDiamond),
      SignedJointCross.side b (SignedAxisPermutation.coordinate j x) ↔
        SignedJointCross.side b (J.coordinate j (G x)))
    (a : SignedAxisPermutation) (ell : Fin 2 → E → ℝ)
    (htrans : ∀ j b, ∀ z ∈ J.disk,
      SignedJointCross.side b (J.coordinate j z) ↔
        SignedJointCross.side (if a.sign j then b else !b) (ell (a.index j) z)) :
    ∀ j b (x : signedTubeDiamond),
      SignedJointCross.side b (SignedAxisPermutation.coordinate j x) ↔
        SignedJointCross.side b (ell j (G (a.symm.diamond x))) := by
  intro j b x
  have hii : a.index (a.index j) = j := by
    cases hs : a.swap <;> fin_cases j <;> simp [SignedAxisPermutation.index, jointSheetIndex, hs]
  let c := signedTubeReindex (a.sign (a.index j)) b
  have hc : signedTubeReindex (a.sign (a.index j)) c = b := by
    dsimp [c]
    cases a.sign (a.index j) <;> cases b <;> rfl
  have hlinear := a.side_iff (a.index j) c (a.symm.linear x)
  rw [a.linear_apply_symm, hii, hc] at hlinear
  have htarget := htrans (a.index j) c (G (a.symm.diamond x))
    (G (a.symm.diamond x)).property
  change SignedJointCross.side c (J.coordinate (a.index j) (G (a.symm.diamond x))) ↔
    SignedJointCross.side (signedTubeReindex (a.sign (a.index j)) c)
      (ell (a.index (a.index j)) (G (a.symm.diamond x))) at htarget
  rw [hii, hc] at htarget
  exact hlinear.symm.trans ((hG (a.index j) c (a.symm.diamond x)).trans htarget)

open Classical in
theorem ComponentBranchModel.exists_incident_diamond_maps
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (x y : D.axis.vertices → V2) (C : ∀ v, RawCrossingChart e f R (x v) (y v)),
      (∀ v : D.axis.vertices, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar v).space
        (C v).chart.source) ∧
      (∀ v : D.axis.vertices,
        (D.complex.closedStar v).AffineOnFaces (fun z ↦ (C v).chart (D.inverse z))) ∧
      (∀ (v : D.axis.vertices) z, z ∈ (D.complex.closedStar v).space →
        (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          (C v).chart (D.inverse z) 0 = 0 ∧ (C v).chart (D.inverse z) 1 = 0)) ∧
      (∀ (v : D.axis.vertices) (j : Fin 2),
        ((D.complex.closedStar v).vertexSubcomplex
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.closedStar v).space ∩
          {z | (D.inverse z : X) ∈ R ∧ (C v).chart (D.inverse z) j.castSucc = 0}) ∧
      ∀ s ∈ D.axis.faces, s.card = 2 →
        ∃ G : signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock s).space,
          G.IsFinitePL ∧
          (G ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, signedTube_center_mem⟩⟩⟩ :
            D.sample → ℝ × V3) = s.centroid ℝ id ∧
          (∀ j b, ∃ t : Finset (D.sample → ℝ × V3),
            t ∈ D.complex.faces ∧ s ⊆ t ∧ t.card = 3 ∧
              (G ⟨signedTubeCorner j b,
                signedTubeRadius_subset_diamond j b (right_mem_segment ℝ _ _)⟩ :
                  D.sample → ℝ × V3) = t.centroid ℝ id) ∧
          ∀ v : D.axis.vertices, (v : D.sample → ℝ × V3) ∈ s →
            ∃ a : SignedAxisPermutation,
              (a.symm.diamond.trans G).IsFinitePL ∧
              ∀ j b (z : signedTubeDiamond),
                SignedJointCross.side b (SignedAxisPermutation.coordinate j z) ↔
                  SignedJointCross.side b
                    ((C v).chart (D.inverse (G (a.symm.diamond z))) j.castSucc) := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨x, y, C, hC, hface, haxis, hsheet, hJ⟩ := D.exists_incident_joints hcore
  refine ⟨x, y, C, hC, hface, haxis, hsheet, ?_⟩
  intro s hs hcard
  obtain ⟨J, hJs, _, hcenter, hcoface, hinc⟩ := hJ s hs hcard
  obtain ⟨G, hG, hside, _, hGc, hGe⟩ := J.exists_diamond_map_with_sides
  let G' := G.trans (Homeomorph.setCongr hJs)
  have hG' : G'.IsFinitePL := by
    obtain ⟨g, hg, hgv⟩ := hG
    exact ⟨g, hg, hgv⟩
  refine ⟨G', hG', hGc.trans hcenter, ?_, ?_⟩
  · intro j b
    obtain ⟨t, ht, hst, htc, he⟩ := hcoface j b
    exact ⟨t, ht, hst, htc, (hGe j b).trans he⟩
  · intro v hv
    obtain ⟨swap, eta, _, htrans⟩ := hinc v hv
    let a : SignedAxisPermutation := ⟨swap, eta⟩
    refine ⟨a, (a.symm.diamond_isFinitePL hG').trans hG', ?_⟩
    exact J.incident_diamond_sides G hside a
      (fun j z ↦ (C v).chart (D.inverse z) j.castSucc) htrans

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SelfPairedSourceCircle
section
set_option maxHeartbeats 1200000
set_option autoImplicit false

open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A continuous self-map of an actual finite PL interval has a fixed point. -/
theorem finitePLInterval_exists_fixedPoint {U : Set E} {a b : E}
    (hU : IsFinitePLBallPair ℝ U {a, b}) (hab : a ≠ b)
    {p : E → E} (hp : ContinuousOn p U) (hpU : MapsTo p U U) :
    ∃ x ∈ U, p x = x := by
  classical
  obtain ⟨alpha, _, _, _⟩ := hU.exists_unitInterval_chart_with_endpoints hab
  let q : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
    fun t => alpha.symm ⟨p (alpha t), hpU (alpha t).property⟩
  have hq : Continuous q := alpha.symm.continuous.comp
    ((hp.comp_continuous (continuous_subtype_val.comp alpha.continuous)
      fun t => (alpha t).property).subtype_mk _)
  let Q : ℝ → ℝ := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then q ⟨t, ht⟩ else 0
  have hQval (t : Icc (0 : ℝ) 1) : Q t = q t := by
    dsimp only [Q]
    rw [dif_pos t.property]
  have hQ : ContinuousOn Q (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp hq using 1
    ext t
    exact hQval t
  have hQI : MapsTo Q (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro t ht
    rw [hQval ⟨t, ht⟩]
    exact (q ⟨t, ht⟩).property
  obtain ⟨t, ht, hfix⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hQ zero_le_one hQI
  have hqt : q ⟨t, ht⟩ = ⟨t, ht⟩ := Subtype.ext ((hQval ⟨t, ht⟩).symm.trans hfix)
  refine ⟨alpha ⟨t, ht⟩, (alpha ⟨t, ht⟩).property, ?_⟩
  have h := congrArg (fun z => (alpha z : E)) hqt
  change (alpha (alpha.symm _) : E) = _ at h
  simpa only [alpha.apply_symm_apply] using h

/-- A free involution on an actual circle exchanges the two arcs joining a
point to its partner. This proves the source order without supplying it. -/
theorem freeInvolution_exchanges_circle_arcs
    {U V : Set E} {a b : E} (hU : IsFinitePLBallPair ℝ U {a, b})
    (hV : IsFinitePLBallPair ℝ V {a, b}) (hab : a ≠ b)
    (hinter : U ∩ V = {a, b}) {p : E → E}
    (hp : ContinuousOn p (U ∪ V)) (hpUV : MapsTo p (U ∪ V) (U ∪ V))
    (hinv : ∀ x ∈ U ∪ V, p (p x) = x)
    (hfree : ∀ x ∈ U ∪ V, p x ≠ x) (hpa : p a = b) (hpb : p b = a) :
    p '' U = V ∧ p '' V = U := by
  have hside {S T : Set E} (hS : IsFinitePLBallPair ℝ S {a, b})
      (hT : IsFinitePLBallPair ℝ T {a, b}) (hST : S ∪ T = U ∪ V)
      (hinterST : S ∩ T = {a, b}) : MapsTo p S T := by
    have hSc : S ⊆ U ∪ V := subset_union_left.trans hST.subset
    have havoid : Disjoint (p '' (S \ {a, b})) ({a, b} : Set E) := by
      rw [disjoint_left]
      rintro y ⟨x, hx, rfl⟩ (ha | hb)
      · have heq : x = b := (hinv x (hSc hx.1)).symm.trans ((congrArg p ha).trans hpa)
        exact hx.2 (Or.inr heq)
      · have heq : x = a := (hinv x (hSc hx.1)).symm.trans ((congrArg p hb).trans hpb)
        exact hx.2 (Or.inl heq)
    have hconn := hS.isConnected_sdiff.image p (hp.mono (sdiff_subset.trans hSc))
    have hcover : p '' (S \ {a, b}) ⊆ S ∪ T := by
      rintro _ ⟨x, hx, rfl⟩
      exact hST.symm.subset (hpUV (hSc hx.1))
    have hchoose : p '' (S \ {a, b}) ⊆ S ∨ p '' (S \ {a, b}) ⊆ T := by
      by_cases hs : p '' (S \ {a, b}) ⊆ S
      · exact Or.inl hs
      · right
        obtain ⟨x, hx, hxs⟩ := not_subset.mp hs
        intro y hy
        by_contra hyt
        obtain ⟨z, hz, hzST⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected S T
          hS.isCompact.isClosed hT.isCompact.isClosed hcover
          ⟨y, hy, (hcover hy).resolve_right hyt⟩ ⟨x, hx, (hcover hx).resolve_left hxs⟩
        exact disjoint_left.mp havoid hz (hinterST.subset hzST)
    have hext {Z : Set E} (hZ : IsFinitePLBallPair ℝ Z {a, b})
        (hsub : p '' (S \ {a, b}) ⊆ Z) : MapsTo p S Z := by
      intro x hx
      by_cases hm : x ∈ ({a, b} : Set E)
      · rcases hm with rfl | rfl
        · exact hpa ▸ hZ.1 (Or.inr rfl)
        · exact hpb ▸ hZ.1 (Or.inl rfl)
      · exact hsub ⟨x, ⟨hx, hm⟩, rfl⟩
    rcases hchoose with hsame | hother
    · obtain ⟨x, hx, hfix⟩ := finitePLInterval_exists_fixedPoint hS hab
        (hp.mono hSc) (hext hS hsame)
      exact (hfree x (hSc hx) hfix).elim
    · exact hext hT hother
  have hUV := hside hU hV rfl hinter
  have hVU := hside hV hU (union_comm V U) ((inter_comm V U).trans hinter)
  constructor
  · apply Subset.antisymm (image_subset_iff.mpr hUV)
    intro x hx
    exact ⟨p x, hVU hx, hinv x (Or.inr hx)⟩
  · apply Subset.antisymm (image_subset_iff.mpr hVU)
    intro x hx
    exact ⟨p x, hUV hx, hinv x (Or.inl hx)⟩

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}

/-- The original self-paired component has two actual PL source arcs whose
parameters are related by the original free partner. Each arc traverses the
entire physical circle once, identifying precisely its two endpoints. -/
theorem OrdinaryDoubleCurveModel.exists_selfpaired_twofold_source_arcs
    [T2Space X] (M : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (hinside : MapsTo f D2 R)
    (hfrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hself : M.mate i = i) :
    ∃ (a b : V2) (U V : Set V2) (alpha : I01 ≃ₜ U) (beta : I01 ≃ₜ V),
      a ≠ b ∧ IsFinitePLBallPair ℝ U {a, b} ∧ IsFinitePLBallPair ℝ V {a, b} ∧
      U ∪ V = M.pieces i ∧ U ∩ V = {a, b} ∧
      alpha.IsFinitePL ∧ beta.IsFinitePL ∧
      (alpha 0 : V2) = a ∧ (alpha 1 : V2) = b ∧
      (beta 0 : V2) = b ∧ (beta 1 : V2) = a ∧
      (∀ u : I01, ∃ hx : (alpha u : V2) ∈ doubleLocusOn f D2,
        (beta u : V2) = (M.partner ⟨alpha u, hx⟩ : V2)) ∧
      (∀ u : I01, f (alpha u) = f (beta u)) ∧
      (∀ u v : I01, f (alpha u) = f (alpha v) ↔
        u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)) ∧
      f '' U = f '' M.pieces i ∧ f '' V = f '' M.pieces i := by
  classical
  obtain ⟨n, P, hPi, hP, hPs, _⟩ : ∃ (n : ℕ) (P : Polygon V2 (n + 3)),
      Function.Injective P ∧ P.HasSimplicialEdges ∧ P.boundary ℝ = M.pieces i ∧
      Disjoint (M.pieces i) Q2 := by
    rcases M.models i with hball | hcircle
    · exact ((M.exists_interval_arc_parameters hf hinside hfrontier i hball).1 hself).elim
    · exact hcircle
  obtain ⟨p, hp, hpval⟩ := M.partnerPL
  have hsub := M.piece_subset_double i
  have hpval' (x : V2) (hx : x ∈ doubleLocusOn f D2) :
      p x = (M.partner ⟨x, hx⟩ : V2) := (hpval ⟨x, hx⟩).symm
  have hpM : MapsTo p (M.pieces i) (M.pieces i) := by
    intro x hx
    rw [hpval' x (hsub hx)]
    simpa only [hself] using M.partner_component i ⟨x, hsub hx⟩ hx
  have hinv (x : V2) (hx : x ∈ M.pieces i) : p (p x) = x := by
    calc
      p (p x) = p (M.partner ⟨x, hsub hx⟩) := congrArg p (hpval' x (hsub hx))
      _ = (M.partner (M.partner ⟨x, hsub hx⟩) : V2) := (hpval _).symm
      _ = x := congrArg Subtype.val (M.partner_involutive ⟨x, hsub hx⟩)
  have hfree (x : V2) (hx : x ∈ M.pieces i) : p x ≠ x := by
    rw [hpval' x (hsub hx)]
    exact M.partner_free ⟨x, hsub hx⟩
  obtain ⟨a, ha⟩ := (M.connected i).nonempty
  let b := p a
  have hb : b ∈ M.pieces i := hpM ha
  have hab : a ≠ b := (hfree a ha).symm
  obtain ⟨U, V, hU, hV, hUV, hinter⟩ := P.exists_arcs_at_marks hP hPi
    (hPs.symm ▸ ha) (hPs.symm ▸ hb) hab
  have hcover : U ∪ V = M.pieces i := hUV.trans hPs
  have hUG : U ⊆ doubleLocusOn f D2 := subset_union_left.trans (hcover.subset.trans hsub)
  have hVG : V ⊆ doubleLocusOn f D2 := subset_union_right.trans (hcover.subset.trans hsub)
  have hswap : p '' U = V ∧ p '' V = U := freeInvolution_exchanges_circle_arcs
    hU hV hab hinter (hp.continuousOn.mono (hcover.subset.trans hsub))
    (by simpa only [hcover] using hpM) (by simpa only [hcover] using hinv)
    (by simpa only [hcover] using hfree) rfl (hinv a ha)
  have hmem (x : doubleLocusOn f D2) :
      (x : V2) ∈ U ↔ (M.partner x : V2) ∈ V := by
    rw [← hpval' x x.property]
    constructor
    · intro hx
      exact hswap.1.subset ⟨x, hx, rfl⟩
    · intro hx
      have hpx := hswap.2.subset (mem_image_of_mem p hx)
      have hxx : p (p x) = (x : V2) := by
        calc
          p (p x) = p (M.partner x) := congrArg p (hpval x).symm
          _ = (M.partner (M.partner x) : V2) := (hpval _).symm
          _ = x := congrArg Subtype.val (M.partner_involutive x)
      exact hxx ▸ hpx
  let d := M.partner.restrictSubsets hUG hVG hmem
  have htri := hU
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := htri
  have hd : d.IsFinitePL := M.partnerPL.restrictSubsets hUG hVG hmem K hK hKs
  obtain ⟨alpha, halpha, ha0, ha1⟩ := hU.exists_unitInterval_chart_with_endpoints hab
  change (alpha (0 : I01) : V2) = a at ha0
  change (alpha (1 : I01) : V2) = b at ha1
  let beta := alpha.trans d
  have hbeta : beta.IsFinitePL := halpha.trans hd
  have hbetaval (u : I01) : (beta u : V2) = p (alpha u) :=
    (hpval' (alpha u) (hUG (alpha u).property)).symm
  have hb0 : (beta 0 : V2) = b := by rw [hbetaval, ha0]
  have hb1 : (beta 1 : V2) = a := by rw [hbetaval, ha1]; exact hinv a ha
  have hsync (u : I01) : f (alpha u) = f (beta u) :=
    (M.partner_value ⟨alpha u, hUG (alpha u).property⟩).symm
  have hend : f (alpha (0 : I01)) = f (alpha (1 : I01)) := by
    rw [hsync, hb0, ha1]
  have hfib (u v : I01) : f (alpha u) = f (alpha v) ↔
      u = v ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    constructor
    · intro huv
      by_cases heq : (alpha u : V2) = (alpha v : V2)
      · exact Or.inl (alpha.injective (Subtype.ext heq))
      · have hvp := M.unique_partner ⟨alpha u, hUG (alpha u).property⟩ (alpha v)
          (hUG (alpha v).property).1 huv heq
        have hvV : (alpha v : V2) ∈ V := hvp ▸ (hmem ⟨alpha u,
          hUG (alpha u).property⟩).mp (alpha u).property
        rcases hinter.subset ⟨(alpha v).property, hvV⟩ with hv0 | hv1
        · have hv : v = 0 := alpha.injective (Subtype.ext (hv0.trans ha0.symm))
          have hu : u = 1 := by
            have h := congrArg p hvp
            rw [← hpval' (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv0] at h
            exact alpha.injective (Subtype.ext (h.symm.trans ha1.symm))
          exact Or.inr (Or.inr ⟨hu, hv⟩)
        · have hv : v = 1 := alpha.injective (Subtype.ext (hv1.trans ha1.symm))
          have hu : u = 0 := by
            have h := congrArg p hvp
            rw [← hpval' (alpha u) (hUG (alpha u).property),
              hinv _ (hcover.subset (Or.inl (alpha u).property)), hv1] at h
            have h' : a = (alpha u : V2) := (hinv a ha).symm.trans h
            exact alpha.injective (Subtype.ext (h'.symm.trans ha0.symm))
          exact Or.inr (Or.inl ⟨hu, hv⟩)
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact hend
      · exact hend.symm
  have hphysical : f '' U = f '' V := by
    rw [← hswap.1, image_image]
    apply image_congr
    intro x hx
    rw [hpval' x (hUG hx)]
    exact (M.partner_value ⟨x, hUG hx⟩).symm
  refine ⟨a, b, U, V, alpha, beta, hab, hU, hV, hcover, hinter, halpha, hbeta,
    ha0, ha1, hb0, hb1, fun u => ⟨hUG (alpha u).property, rfl⟩, hsync, hfib, ?_, ?_⟩
  · rw [← hcover, image_union, ← hphysical, union_self]
  · rw [← hcover, image_union, hphysical, union_self]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.EndpointLoopPolygon
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite PL closed interval map with exactly its endpoints identified
has an actual simple simplicial polygon as its whole image. -/
theorem exists_partitioned_polygon_of_endpoint_loop {f : ℝ → E}
    (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hfib : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f x = f y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ) (Q : Polygon E (n + 1)),
      3 ≤ n + 1 ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (n + 1)) = 1 ∧
      Function.Injective Q ∧ Q.HasSimplicialEdges ∧
      Q.boundary ℝ = f '' Icc (0 : ℝ) 1 ∧
      (∀ j, Q j = f (t j.castSucc)) ∧
      ∀ j, Q.edgeSet ℝ j = f '' Icc (t j.castSucc) (t j.succ) := by
  classical
  obtain ⟨B, hB, hB0, hB1, hformula⟩ := hf.exists_interval_breakpoints zero_le_one
  let T := B ∪ ({(1 : ℝ) / 3, 2 / 3} : Finset ℝ)
  have hBT : (B : Set ℝ) ⊆ T := fun x hx => Finset.mem_union_left _ hx
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hB hx
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> norm_num
  obtain ⟨n, t, ht, ht0, ht1, hrange, hgap⟩ := T.exists_ordered_partition
    zero_lt_one hT (hBT hB0) (hBT hB1)
  have hmem (j : Fin (n + 2)) : t j ∈ Icc (0 : ℝ) 1 := hT (hrange ▸ mem_range_self j)
  have hsize : 3 ≤ n + 1 := by
    obtain ⟨j, hj⟩ := hrange.symm ▸ (show (1 : ℝ) / 3 ∈ (T : Set ℝ) by simp [T])
    obtain ⟨k, hk⟩ := hrange.symm ▸ (show (2 : ℝ) / 3 ∈ (T : Set ℝ) by simp [T])
    have h0j : (0 : Fin (n + 2)) < j := ht.lt_iff_lt.mp (by rw [ht0, hj]; norm_num)
    have hjk : j < k := ht.lt_iff_lt.mp (by rw [hj, hk]; norm_num)
    have hkl : k < Fin.last (n + 1) := ht.lt_iff_lt.mp (by rw [ht1, hk]; norm_num)
    change 0 < j.val at h0j
    change j.val < k.val at hjk
    change k.val < n + 1 at hkl
    omega
  let Q : Polygon E (n + 1) := ⟨fun j => f (t j.castSucc)⟩
  have hend : f 0 = f 1 := (hfib _ ⟨le_rfl, zero_le_one⟩ _ ⟨zero_le_one, le_rfl⟩).mpr
    (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hrotate (j : Fin (n + 1)) : Q (finRotate _ j) = f (t j.succ) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [finRotate_last]
      change f (t 0) = f (t (Fin.last (n + 1)))
      rw [ht0, ht1]
      exact hend
    · have hk : finRotate (n + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
      rw [hk]
      rfl
  have hQ (j : Fin (n + 1)) : Q j = f (t j.castSucc) := rfl
  have hedge (j : Fin (n + 1)) : Q.edgeSet ℝ j = f '' Icc (t j.castSucc) (t j.succ) := by
    obtain ⟨A, hA⟩ := hformula _ _ (hmem _).1 (hmem _).2
      (ht Fin.castSucc_lt_succ) ((hgap j).mono_right hBT)
    have hseg : A '' affineSegment ℝ (t j.castSucc) (t j.succ) =
        affineSegment ℝ (A (t j.castSucc)) (A (t j.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [Polygon.edgeSet, hQ, hrotate, hA (left_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le),
      hA (right_mem_Icc.mpr (ht Fin.castSucc_lt_succ).le), ← hseg,
      affineSegment_eq_segment, segment_eq_Icc (ht Fin.castSucc_lt_succ).le]
    exact hA.image_eq.symm
  have hQi : Function.Injective Q := by
    intro j k hjk
    rcases (hfib _ (hmem _) _ (hmem _)).mp hjk with heq | ⟨_, hk⟩ | ⟨hj, _⟩
    · exact Fin.castSucc_injective _ (ht.injective heq)
    · have hlt := ht (show k.castSucc < Fin.last (n + 1) from k.isLt)
      rw [ht1, hk] at hlt
      exact (lt_irrefl _ hlt).elim
    · have hlt := ht (show j.castSucc < Fin.last (n + 1) from j.isLt)
      rw [ht1, hj] at hlt
      exact (lt_irrefl _ hlt).elim
  have hwhole (j : Fin (n + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(hmem _).1.trans hr.1, hr.2.trans (hmem _).2⟩
  have hvertex (j : Fin (n + 1)) {r : ℝ}
      (hr : r = t j.castSucc ∨ r = t j.succ) : f r ∈ (Q.edgeVertices j : Set E) := by
    rcases hr with rfl | rfl
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    · rw [← hrotate]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hextreme (j : Fin (n + 1)) {r : ℝ}
      (hr : r ∈ Icc (t j.castSucc) (t j.succ)) (he : r = 0 ∨ r = 1) :
      r = t j.castSucc ∨ r = t j.succ := by
    rcases he with rfl | rfl
    · exact Or.inl (le_antisymm (hmem _).1 hr.1)
    · exact Or.inr (le_antisymm hr.2 (hmem _).2)
  have hQs : Q.HasSimplicialEdges := by
    intro j k x hx
    by_cases hjk : j = k
    · subst k
      rw [inter_self, ← Q.edgeSet_eq_convexHull]
      exact hx.1
    · obtain ⟨r, hr, hrx⟩ := (hedge j).subset hx.1
      obtain ⟨s, hs, hsx⟩ := (hedge k).subset hx.2
      apply subset_convexHull ℝ _
      rcases (hfib _ (hwhole j hr) _ (hwhole k hs)).mp (hrx.trans hsx.symm) with
        hrs | ⟨hr0, hs1⟩ | ⟨hr1, hs0⟩
      · subst s
        obtain ⟨hj, hk⟩ := ht.eq_endpoints_of_mem_consecutive_Icc hjk hr hs
        exact ⟨hrx ▸ hvertex j hj, hsx ▸ hvertex k hk⟩
      · exact ⟨hrx ▸ hvertex j (hextreme j hr (Or.inl hr0)),
          hsx ▸ hvertex k (hextreme k hs (Or.inr hs1))⟩
      · exact ⟨hrx ▸ hvertex j (hextreme j hr (Or.inr hr1)),
          hsx ▸ hvertex k (hextreme k hs (Or.inl hs0))⟩
  have hQb : Q.boundary ℝ = f '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨r, hr, rfl⟩ := (hedge j).subset hj
      exact ⟨r, hwhole j hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨j, hj⟩ := ht.monotone.exists_mem_consecutive_Icc
        (show r ∈ Icc (t 0) (t (Fin.last (n + 1))) by rwa [ht0, ht1])
      exact mem_iUnion.mpr ⟨j, (hedge j).symm.subset ⟨r, hj, rfl⟩⟩
  exact ⟨n, t, Q, hsize, ht, ht0, ht1, hQi, hQs, hQb, hQ, hedge⟩

/-- Forgetting the explicit ordered subdivision gives the usual simple
polygon statement for an endpoint-only finite PL loop. -/
theorem exists_polygon_of_endpoint_loop {f : ℝ → E}
    (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hfib : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      f x = f y ↔ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ Q.boundary ℝ = f '' Icc (0 : ℝ) 1 := by
  obtain ⟨n, _, Q, hsize, _, _, _, hQi, hQs, hQb, _, _⟩ :=
    exists_partitioned_polygon_of_endpoint_loop hf hfib
  refine ⟨n + 1 - 3, ?_⟩
  rw [Nat.sub_add_cancel hsize]
  exact ⟨Q, hQi, hQs, hQb⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SelfPairedPhysicalPolygon
section
set_option maxHeartbeats 1200000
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

/-- The physical image of a self-paired source component is a simple
polygon in every faithful finite PL common model. -/
theorem OrdinaryDoubleCurveModel.exists_selfpaired_physical_polygon
    (M : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (hinside : MapsTo f D2 R)
    (hfrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hself : M.mate i = i)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → E) (hF : FinitePiecewiseAffineOn (F ∘ f) (M.pieces i))
    (hFi : InjOn F (f '' M.pieces i)) :
    ∃ (N : ℕ) (Q : Polygon E (N + 3)), Function.Injective Q ∧
      Q.HasSimplicialEdges ∧ Q.boundary ℝ = (F ∘ f) '' M.pieces i := by
  obtain ⟨a, b, U, V, alpha, beta, _, _, _, hcover, _, halpha, _, _, _, _, _, _, _,
    hfib, himage, _⟩ := M.exists_selfpaired_twofold_source_arcs hf hinside hfrontier i hself
  obtain ⟨l, hl, hlval⟩ := halpha
  have hU : U ⊆ M.pieces i := subset_union_left.trans hcover.subset
  have hlmaps : MapsTo l (Icc (0 : ℝ) 1) (M.pieces i) := by
    intro t ht
    rw [← hlval ⟨t, ht⟩]
    exact hU (alpha ⟨t, ht⟩).property
  have hloopPL : FinitePiecewiseAffineOn ((F ∘ f) ∘ l) (Icc (0 : ℝ) 1) :=
    hF.comp hl hlmaps
  have hloopFib : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ((F ∘ f) ∘ l) x = ((F ∘ f) ∘ l) y ↔
        x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
    intro x hx y hy
    have hFiff : F (f (l x)) = F (f (l y)) ↔ f (l x) = f (l y) :=
      ⟨fun h => hFi (mem_image_of_mem f (hlmaps hx))
        (mem_image_of_mem f (hlmaps hy)) h, congrArg F⟩
    change F (f (l x)) = F (f (l y)) ↔ _
    rw [hFiff, ← hlval ⟨x, hx⟩, ← hlval ⟨y, hy⟩, hfib]
    simp only [Subtype.ext_iff]
    rfl
  obtain ⟨N, Q, hQi, hQs, hQb⟩ := exists_polygon_of_endpoint_loop hloopPL hloopFib
  refine ⟨N, Q, hQi, hQs, hQb.trans ?_⟩
  have hlimage : l '' Icc (0 : ℝ) 1 = U := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [← hlval ⟨t, ht⟩]
      exact (alpha ⟨t, ht⟩).property
    · intro hx
      refine ⟨alpha.symm ⟨x, hx⟩, (alpha.symm ⟨x, hx⟩).property, ?_⟩
      rw [← hlval, alpha.apply_symm_apply]
  rw [image_comp (F ∘ f) l, hlimage, image_comp F f, himage, image_comp F f]

/-- The common marked model of an original self-paired component contains
an actual simple physical polygon. All local whole-axis and affine-star
data from the component construction are retained for tube assembly. -/
theorem OrdinaryDoubleCurveModel.exists_selfpaired_component_axis_model
    (M : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R)
    (hinside : MapsTo f D2 R)
    (hfrontier : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : M.Index) (hself : M.mate i = i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ (s : Finset (f '' M.pieces i)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (B : f '' M.pieces i → OpenPartialHomeomorph X V3),
      IsCompact C ∧ f '' M.pieces i ⊆ interior C ∧ C ⊆ W ∧ Continuous F ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧ A ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' C ∧ A.space = (F ∘ f) '' M.pieces i ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z ↦ (g z : X)) K.space ∧
      FinitePiecewiseAffineOn (F ∘ f) (M.pieces i) ∧
      (∀ y, (y : X) ∈ (B y).source ∧ (B y).source ⊆ W ∧
        (∀ k, (e k).symm.trans (B y) ∈ piecewiseAffineGroupoid V3) ∧
        ∀ z ∈ (B y).source,
          z ∈ f '' M.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      (∀ p ∈ A.vertices, ∃ y : f '' M.pieces i,
        MapsTo (fun z ↦ (g z : X)) (K.closedStar p).space (B y).source ∧
        (K.closedStar p).AffineOnFaces (fun z ↦ B y (g z))) ∧
      ∃ (N : ℕ) (Q : Polygon (s → ℝ × V3) (N + 3)),
        Function.Injective Q ∧ Q.HasSimplicialEdges ∧ Q.boundary ℝ = A.space := by
  obtain ⟨P, hP, hPs, _⟩ := (M.models i).finitePL_id
  obtain ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, hfull,
    hKs, hAs, hH, hg, hgPL, hF, hB, hstar⟩ :=
    M.exists_component_axis_model hf he i P hP hPs hW hAW
  obtain ⟨N, Q, hQi, hQs, hQb⟩ := M.exists_selfpaired_physical_polygon
    hf hinside hfrontier i hself F hF (fun x hx y _ hxy => hsep x (interior_subset (hAC hx)) y hxy)
  exact ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, hfull,
    hKs, hAs, hH, hg, hgPL, hF, hB, hstar, N, Q, hQi, hQs, hQb.trans hAs.symm⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SelfPairedCircleModel
section
set_option maxHeartbeats 1200000
/-!
# The original self-paired circle model with exact cyclic order

Construct the common model while retaining its whole source preimage,
disk-image mark, and raw local branches. The physical polygon then orders
the vertices and edges of the unchanged axis complex. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The actual self-paired physical circle orders precisely the existing model axis faces. -/
theorem ComponentBranchModel.exists_selfpaired_axis_order
    (D : ComponentBranchModel old i)
    (hf : PolyhedralPLInCharts e f D2) (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) (hself : old.mate i = i) :
    ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
      p.HasSimplicialEdges ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
      ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
        ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  classical
  have hfaithful : InjOn D.graph (f '' old.pieces i) := by
    intro x hx y _ hxy
    exact D.graph_separates x (interior_subset (D.core_neighborhood hx)) y hxy
  obtain ⟨n, P, hPi, hP, hPs⟩ := old.exists_selfpaired_physical_polygon
    hf hin hfront i hself D.graph D.selected_PL hfaithful
  have hconn : IsConnected D.axis.space := by
    rw [D.axis_space]
    exact (old.connected i).image (D.graph ∘ f) D.selected_PL.continuousOn
  exact D.axis.exists_exact_cyclic_polygon_of_polygon_carrier
    (D.complex_finite.subset D.axis_le) hconn P hP hPi (hPs.trans D.axis_space.symm)

/-- Construct the interior circle model and its exact cyclic axis order from the
original ordinary disk, preserving all actual source and raw-branch data. -/
theorem OrdinaryDoubleCurveModel.exists_selfpaired_circle_model
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R) (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hself : old.mate i = i) (hiQ : Disjoint (old.pieces i) Q2) :
    ∃ D : ComponentBranchModel old i, D.core ⊆ interior R ∧
      (∀ y, (D.charts y).source ⊆ interior R) ∧
      ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
        p.HasSimplicialEdges ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
        (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
          ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
        ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
          ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  have hinside : f '' old.pieces i ⊆ interior R := by
    rintro y ⟨x, hx, rfl⟩
    have hxD := (old.piece_subset_double i hx).1
    rw [← self_sdiff_frontier]
    exact ⟨hin hxD, fun h ↦ disjoint_left.mp hiQ hx ((hfront x hxD).mp h)⟩
  obtain ⟨D, hD, hcharts⟩ :=
    old.exists_component_branch_model hf he i isOpen_interior hinside
  exact ⟨D, hD, hcharts, D.exists_selfpaired_axis_order hf hin hfront hself⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentCircleBlocks
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The constructed cyclic blocks retain one actual raw chart per vertex and
one actual diamond per edge; the incident frames include sheet exchanges. -/
structure ComponentCircleBlockData (D : ComponentBranchModel old i)
    [Fintype D.complex.faces] {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3) where
  x : Fin (n + 3) → V2
  y : Fin (n + 3) → V2
  chart : ∀ j, RawCrossingChart e f R (x j) (y j)
  source : ∀ j, MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar (p j)).space
    (chart j).chart.source
  affine : ∀ j, (D.complex.closedStar (p j)).AffineOnFaces
    (fun z ↦ (chart j).chart (D.inverse z))
  axisChart : ∀ j z, z ∈ (D.complex.closedStar (p j)).space →
    (z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
      (chart j).chart (D.inverse z) 0 = 0 ∧ (chart j).chart (D.inverse z) 1 = 0)
  sheetChart : ∀ j (k : Fin 2),
    ((D.complex.closedStar (p j)).vertexSubcomplex
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}).space =
    (D.complex.closedStar (p j)).space ∩
      {z | (D.inverse z : X) ∈ R ∧ (chart j).chart (D.inverse z) k.castSucc = 0}
  joint : ∀ j, signedTubeDiamond ≃ₜ
    (D.complex.barycentricDualBlock {p j, p (finRotate (n + 3) j)}).space
  jointPL : ∀ j, (joint j).IsFinitePL
  left : Fin (n + 3) → SignedAxisPermutation
  right : Fin (n + 3) → SignedAxisPermutation
  map : ∀ j, ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ
    (D.complex.barycentricDualBlock {p j}).space
  mapPL : ∀ j, (map j).IsFinitePL
  lower : ∀ j (z : signedTubeDiamond),
    (map j ⟨(z, 0), z.property, le_rfl, zero_le_one⟩ : D.sample → ℝ × V3) =
      joint ((finRotate (n + 3)).symm j) ((left j).diamond z)
  upper : ∀ j (z : signedTubeDiamond),
    (map j ⟨(z, 1), z.property, zero_le_one, le_rfl⟩ : D.sample → ℝ × V3) =
      joint j ((right j).diamond z)
  sheets : ∀ j k (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 ∈ signedTubeSheet k ↔ (chart j).chart (D.inverse (map j z)) k.castSucc = 0
  axis : ∀ j (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
    (z : P2 × ℝ).1 = (0, 0) ↔ (map j z : D.sample → ℝ × V3) ∈ D.axis.space

open Classical in
/-- Construct all cyclic blocks from the actual axis order and the raw local
branches. The edge diamonds and their incident frames are constructed here. -/
theorem ComponentBranchModel.exists_component_circle_blocks
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    Nonempty (ComponentCircleBlockData D p) := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨x, y, C, hC, hface, haxis, hsheet, hJoint⟩ := D.exists_incident_diamond_maps hcore
  let Edge := {s : Finset (D.sample → ℝ × V3) // s ∈ D.axis.faces ∧ s.card = 2}
  have hJoint' (s : Edge) := hJoint s s.property.1 s.property.2
  choose G hG hcenter hcorners hincidentFrame using hJoint'
  have hnext (j : Fin (n + 3)) : j ≠ finRotate (n + 3) j := by
    intro h
    have h' : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
    have := congrArg Fin.val h'
    norm_num at this
  let vertex (j : Fin (n + 3)) : D.axis.vertices := ⟨p j, hpv ▸ mem_range_self j⟩
  let edge (j : Fin (n + 3)) : Edge :=
    ⟨{p j, p (finRotate (n + 3) j)},
      (hpf _).mpr ⟨Finset.insert_nonempty _ _, j, subset_rfl⟩,
      Finset.card_pair (hpi.ne (hnext j))⟩
  let incident (j : Fin (n + 3)) (b : Bool) :=
    if b then j else (finRotate (n + 3)).symm j
  have hincident (j : Fin (n + 3)) (b : Bool) :
      (vertex j : D.sample → ℝ × V3) ∈ (edge (incident j b) : Finset _) := by
    cases b <;> simp [vertex, edge, incident]
  have hframe (j : Fin (n + 3)) (b : Bool) :=
    hincidentFrame (edge (incident j b)) (vertex j) (hincident j b)
  choose a ha hside using hframe
  have hjointDisj := (D.complex.full_cyclic_dual_contacts D.axis D.axis_le
    D.axis_full p hpi hpv hpf).2.2.2.1
  have hblock (j : Fin (n + 3)) :
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1) ≃ₜ
        (D.complex.barycentricDualBlock {p j}).space,
        map.IsFinitePL ∧
        (∀ b (z : signedTubeDiamond),
          (map ⟨(z, if b then 1 else 0), z.property, by cases b <;> simp⟩ : D.sample → ℝ × V3) =
            G (edge (incident j b)) ((a j b).symm.diamond z)) ∧
        (∀ k (z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1)),
          (z : P2 × ℝ).1 ∈ signedTubeSheet k ↔ (C (vertex j)).chart (D.inverse (map z)) k.castSucc = 0) ∧
        ∀ z : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) 1),
          (z : P2 × ℝ).1 = (0, 0) ↔ (map z : D.sample → ℝ × V3) ∈ D.axis.space := by
    have hne : (finRotate (n + 3)).symm j ≠ j := by
      intro h
      exact hnext j (by simpa only [Equiv.apply_symm_apply] using congrArg (finRotate (n + 3)) h)
    have hdisj := hjointDisj ((finRotate (n + 3)).symm j) j hne
    let s : Bool → Finset (D.sample → ℝ × V3) := fun b => edge (incident j b)
    let Gj : ∀ b, signedTubeDiamond ≃ₜ (D.complex.barycentricDualBlock (s b)).space :=
      fun b => (a j b).symm.diamond.trans (G (edge (incident j b)))
    have hGj (b : Bool) : (Gj b).IsFinitePL := ha j b
    have hGq (b : Bool) := signed_diamond_quarters_of_coordinate_sides (Gj b)
      (fun k z => (C (vertex j)).chart (D.inverse z) k.castSucc) (hside j b)
    have hGc (b : Bool) : (Gj b ⟨(0, 0),
        signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : D.sample → ℝ × V3) =
          (s b).centroid ℝ id := by
      change (G (edge (incident j b)) ((a j b).symm.diamond _) : D.sample → ℝ × V3) = _
      have hz : (a j b).symm.diamond ⟨(0, 0),
          signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
          ⟨(0, 0), mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false, signedTube_center_mem⟩⟩⟩ :=
        Subtype.ext (a j b).symm.linear_zero
      rw [hz]
      exact hcenter (edge (incident j b))
    obtain ⟨_, map, _, hm, hend, _, _, hms, hma, _⟩ :=
      D.exists_local_vertex_block_map hcore (vertex j) (vertex j).property (C (vertex j))
        (hC (vertex j)) (hface (vertex j)) (haxis (vertex j)) (hsheet (vertex j)) s
        (fun b => (edge (incident j b)).property.1)
        (fun b => (edge (incident j b)).property.2) (hincident j)
        (by simpa only [s, edge, incident, Bool.false_eq_true, ↓reduceIte] using hdisj)
        Gj hGj hGq hGc
    exact ⟨map, hm, hend, hms, hma⟩
  choose map hmap hend hmaps hmapa using hblock
  exact ⟨{
    x := fun j => x (vertex j)
    y := fun j => y (vertex j)
    chart := fun j => C (vertex j)
    source := fun j => hC (vertex j)
    affine := fun j => hface (vertex j)
    axisChart := fun j => haxis (vertex j)
    sheetChart := fun j => hsheet (vertex j)
    joint := fun j => G (edge j)
    jointPL := fun j => hG (edge j)
    left := fun j => (a j false).symm
    right := fun j => (a j true).symm
    map := map
    mapPL := hmap
    lower := fun j z => hend j false z
    upper := fun j z => hend j true z
    sheets := hmaps
    axis := hmapa }⟩

/-- The self-paired component constructs its own physical cyclic order and
every local block, with no supplied polygon or local map. -/
theorem ComponentBranchModel.exists_selfpaired_circle_blocks [T2Space X]
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (hf : PolyhedralPLInCharts e f (closedBall (0 : V2) 1))
    (hin : MapsTo f (closedBall (0 : V2) 1) R)
    (hfront : ∀ z ∈ closedBall (0 : V2) 1, f z ∈ frontier R ↔ z ∈ sphere (0 : V2) 1)
    (hself : old.mate i = i) :
    letI : Fintype D.complex.faces := D.complex_finite.fintype
    ∃ (n : ℕ) (p : Polygon (D.sample → ℝ × V3) (n + 3)),
      Function.Injective p ∧ p.HasSimplicialEdges ∧ range p = D.axis.vertices ∧
      p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) ∧
      Nonempty (ComponentCircleBlockData D p) := by
  obtain ⟨n, p, hpi, hP, hpv, hpbd, hpf, _⟩ := D.exists_selfpaired_axis_order hf hin hfront hself
  exact ⟨n, p, hpi, hP, hpv, hpbd, hpf,
    D.exists_component_circle_blocks hcore p hpi hpv hpf⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ReflectedCyclicFrames
section
set_option maxHeartbeats 1200000
/-!
# Cyclic frames with exchanged sheet coordinates

The incident signed axis permutations determine every frame along the
cut cycle. Their actual compositions determine the closing permutation;
no globally consistent sheet labeling is assumed.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

/-- The closing identification read from the two actual end frames. -/
def reflectedCycleClosingFrame (first last frameFirst frameLast : SignedAxisPermutation) :
    SignedAxisPermutation :=
  (frameFirst.trans first).trans (frameLast.trans last).symm

theorem reflectedCycleClosingFrame_agreement
    (first last frameFirst frameLast : SignedAxisPermutation) (x : signedTubeDiamond) :
    last.diamond (frameLast.diamond
      ((reflectedCycleClosingFrame first last frameFirst frameLast).diamond x)) =
        first.diamond (frameFirst.diamond x) := by
  rw [reflectedCycleClosingFrame,
    SignedAxisPermutation.diamond_trans_apply (frameFirst.trans first) (frameLast.trans last).symm,
    ← SignedAxisPermutation.diamond_trans_apply frameLast last,
    SignedAxisPermutation.diamond_apply_symm, SignedAxisPermutation.diamond_trans_apply]

/-- Propagate the actual finite frames and compute their closing monodromy. -/
theorem exists_reflected_cycle_frames (n : ℕ)
    (left right : Fin (n + 2) → SignedAxisPermutation)
    (first last initial : SignedAxisPermutation) :
    ∃ (frame : Fin (n + 3) → SignedAxisPermutation) (closing : SignedAxisPermutation),
      frame 0 = initial ∧
      (∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
        (left e).diamond ((frame e.castSucc).diamond x) =
          (right e).diamond ((frame e.succ).diamond x)) ∧
      closing = reflectedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))) ∧
      ∀ x : signedTubeDiamond,
        last.diamond ((frame (Fin.last (n + 2))).diamond (closing.diamond x)) =
          first.diamond ((frame 0).diamond x) := by
  let f : ℕ → SignedAxisPermutation := Nat.rec initial (fun k prev ↦
    if hk : k < n + 2 then
      (prev.trans (left ⟨k, hk⟩)).trans (right ⟨k, hk⟩).symm
    else prev)
  let frame : Fin (n + 3) → SignedAxisPermutation := fun i ↦ f i.val
  have hframe (e : Fin (n + 2)) (x : signedTubeDiamond) :
      (left e).diamond ((frame e.castSucc).diamond x) =
        (right e).diamond ((frame e.succ).diamond x) := by
    change (left e).diamond ((f e.val).diamond x) =
      (right e).diamond ((f (e.val + 1)).diamond x)
    rw [show f (e.val + 1) = ((f e.val).trans (left e)).trans (right e).symm by
      simp only [f, dif_pos e.isLt]]
    rw [SignedAxisPermutation.diamond_trans_apply,
      SignedAxisPermutation.diamond_apply_symm, SignedAxisPermutation.diamond_trans_apply]
  exact ⟨frame, reflectedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))),
    rfl, hframe, rfl, reflectedCycleClosingFrame_agreement _ _ _ _⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ReflectedCyclicTubeMap
section
set_option maxHeartbeats 1200000
/-!
# Assemble a cyclic tube with signed axis monodromy

All internal joint maps are used unchanged. Propagated signed axis
permutations align the block ends, and the remaining incident frames
construct the closing permutation and the exact global fiber relation.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)

/-- The finite cyclic block family constructs its whole tube and signed
axis monodromy from the actual incident frames. -/
theorem exists_reflected_cyclic_tube_of_incident_frames
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (t : Fin (n + 4) → ℝ) (ht : StrictMono t)
    (B : Fin (n + 3) → Set E) (J : Fin (n + 2) → Set E)
    (G : ∀ e, signedTubeDiamond ≃ₜ J e) (hG : ∀ e, (G e).IsFinitePL)
    (map : ∀ i, ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ)) ≃ₜ B i)
    (hmap : ∀ i, (map i).IsFinitePL)
    (left right : Fin (n + 2) → SignedAxisPermutation)
    (first last initial : SignedAxisPermutation)
    (hcontact : ∀ e : Fin (n + 2), B e.castSucc ∩ B e.succ = J e)
    (hupper : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          G e ((left e).diamond x))
    (hlower : ∀ (e : Fin (n + 2)) (x : signedTubeDiamond),
      (map e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) =
          G e ((right e).diamond x))
    (Jclose : Set E) (Gclose : signedTubeDiamond ≃ₜ Jclose)
    (hclose : B 0 ∩ B (Fin.last (n + 2)) = Jclose)
    (hfirst : ∀ x : signedTubeDiamond,
      (map 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) =
          Gclose (first.diamond x))
    (hlast : ∀ x : signedTubeDiamond,
      (map (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) =
          Gclose (last.diamond x))
    (hfar : ∀ i j : Fin (n + 3), i.val + 1 < j.val →
      ¬ (i = 0 ∧ j = Fin.last (n + 2)) → Disjoint (B i) (B j)) :
    ∃ (frame : Fin (n + 3) → SignedAxisPermutation) (closing : SignedAxisPermutation)
      (τ : P2 × ℝ → E),
      frame 0 = initial ∧
      closing = reflectedCycleClosingFrame first last (frame 0) (frame (Fin.last (n + 2))) ∧
      FinitePiecewiseAffineOn τ (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) ∧
      (∀ i (x : ↥(signedTubeDiamond ×ˢ Icc (t i.castSucc) (t i.succ))),
        τ x = map i (signedTubePrismReparametrization
          (frame i).diamond (t i.castSucc) (t i.succ) x)) ∧
      τ '' (signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))) = ⋃ i, B i ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (t 0) (t (Fin.last (n + 3)))),
        τ x = τ y ↔ x = y ∨
          ((x : P2 × ℝ).2 = t 0 ∧ (y : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            closing.linear (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
          ((y : P2 × ℝ).2 = t 0 ∧ (x : P2 × ℝ).2 = t (Fin.last (n + 3)) ∧
            closing.linear (y : P2 × ℝ).1 = (x : P2 × ℝ).1) := by
  obtain ⟨frame, closing, h0, hframe, hclosing, hclosingValue⟩ :=
    exists_reflected_cycle_frames n left right first last initial
  let maps := fun i ↦ (signedTubePrismReparametrization
    (frame i).diamond (t i.castSucc) (t i.succ)).trans (map i)
  have hmaps (i) : (maps i).IsFinitePL :=
    (signedTubePrismReparametrization_isFinitePL
      (SignedAxisPermutation.diamond_isFinitePL (hG 0) (frame i)) (ht Fin.castSucc_lt_succ)).trans
        (hmap i)
  let joint := fun e ↦ ((frame e.castSucc).diamond.trans
    (left e).diamond).trans (G e)
  have hu (e) (x : signedTubeDiamond) :
      (maps e.castSucc ⟨(x, t e.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = joint e x :=
    hupper e ((frame e.castSucc).diamond x)
  have hl (e) (x : signedTubeDiamond) :
      (maps e.succ ⟨(x, t e.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : E) = joint e x := by
    exact (hlower e ((frame e.succ).diamond x)).trans
      (congrArg (fun z : signedTubeDiamond ↦ (G e z : E)) (hframe e x)).symm
  let closeJoint := ((frame (Fin.last (n + 2))).diamond.trans last.diamond).trans Gclose
  have hfirst' (x : signedTubeDiamond) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ by
          change (0 : ℕ) < 1; omega)).le⟩ : E) =
          closeJoint (closing.diamond x) := by
    exact (hfirst ((frame 0).diamond x)).trans
      (congrArg (fun z : signedTubeDiamond ↦ (Gclose z : E)) (hclosingValue x)).symm
  have hlast' (x : signedTubeDiamond) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : E) = closeJoint x :=
    hlast ((frame (Fin.last (n + 2))).diamond x)
  obtain ⟨τ, hτ, hval, himage, hfib⟩ := exists_signed_prism_cycle_map t ht B J joint maps
    hmaps hcontact hu hl Jclose closeJoint closing.diamond
      hclose hfirst' hlast' hfar
  exact ⟨frame, closing, τ, h0, hclosing, hτ, hval, himage, hfib⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentCyclicTube
section
set_option maxHeartbeats 1200000
/-!
# The actual cyclic tube of a component with local sheet labels

Glue the constructed vertex blocks along their actual edge diamonds.
The same signed frames determine the closing fibers and the local sheet
permutations used to lift the tube back into the original source disk.
See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Geometry.SimplicialComplex Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

def SignedAxisPermutation.sheetPermutation (a : SignedAxisPermutation) : Equiv.Perm (Fin 2) where
  toFun := a.index
  invFun := a.index
  left_inv := by
    intro j
    cases h : a.swap <;> simp [SignedAxisPermutation.index, jointSheetIndex, h]
  right_inv := by
    intro j
    cases h : a.swap <;> simp [SignedAxisPermutation.index, jointSheetIndex, h]

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The actual dual carriers retain the original finite raw-chart source data. -/
theorem ComponentCircleBlockData.local_source_geometry
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpv : range p = D.axis.vertices) (C : ComponentCircleBlockData D p) :
    ∀ k, (D.complex.barycentricDualBlock {p k}).faces.Finite ∧
      (D.complex.barycentricDualBlock {p k}).space ⊆ D.complex.space ∧
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.barycentricDualBlock {p k}).space
        (C.chart k).chart.source := by
  intro k
  have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
  have hs := D.vertex_dual_subset_star (p k) hv
  exact ⟨D.complex.barycentricDualBlock_finite _, hs.trans
    (space_subset_of_le (show D.complex.closedStar (p k) ≤ D.complex from fun _ ht ↦ ht.1)),
    fun z hz ↦ C.source k (hs hz)⟩

/-- The constructed blocks and actual cyclic dual contacts give the same tube,
whole fibers, and local sheet coordinates used by the source-strip construction. -/
theorem ComponentCircleBlockData.exists_cyclic_map
    (D : ComponentBranchModel old i) [Fintype D.complex.faces]
    (hcore : D.core ⊆ interior R)
    {n : ℕ} (p : Fin (n + 3) → D.sample → ℝ × V3)
    (hpi : Function.Injective p) (hpv : range p = D.axis.vertices)
    (hpf : ∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔
      s.Nonempty ∧ ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)})
    (C : ComponentCircleBlockData D p) :
    ∃ (frame : Fin (n + 3) → SignedAxisPermutation) (closing : SignedAxisPermutation)
      (sigma : C3 → D.sample → ℝ × V3),
      frame 0 = SignedAxisPermutation.refl ∧
      closing = reflectedCycleClosingFrame (C.left 0) (C.right (Fin.last (n + 2)))
        (frame 0) (frame (Fin.last (n + 2))) ∧
      FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) ∧
      sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
        (D.complex.barycentricNeighborhood D.axis).space ∧
      (∀ k : Fin (n + 3), FinitePiecewiseAffineOn sigma
        (signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1))) ∧
      (∀ k, MapsTo sigma (signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1))
        (D.complex.barycentricDualBlock {p k}).space) ∧
      (∀ k (x : ↥(signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1))),
        sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
          ((frame k).mem_diamond _).mp x.property.1,
          by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩) ∧
      (∀ k j z, z ∈ signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1) →
        ((C.chart k).chart (D.inverse (sigma z)) ((frame k).sheetPermutation j).castSucc = 0 ↔
          z.1 ∈ signedTubeSheet j)) ∧
      (∀ z ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.diskImage.space ↔ z.1 ∈ signedTubeSheet 0 ∪ signedTubeSheet 1) ∧
      (∀ z ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3),
        sigma z ∈ D.axis.space ↔ z.1 = (0, 0)) ∧
      (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) = D.axis.space ∧
      ∀ x y : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)),
        sigma x = sigma y ↔ x = y ∨
          ((x : C3).2 = 0 ∧ (y : C3).2 = n + 3 ∧
            closing.linear (x : C3).1 = (y : C3).1) ∨
          ((y : C3).2 = 0 ∧ (x : C3).2 = n + 3 ∧
            closing.linear (y : C3).1 = (x : C3).1) := by
  classical
  let t : Fin (n + 4) → ℝ := fun j ↦ j.val
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hsucc (j : Fin (n + 2)) : finRotate (n + 3) j.castSucc = j.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have hprev (j : Fin (n + 2)) : (finRotate (n + 3)).symm j.succ = j.castSucc :=
    (Equiv.symm_apply_eq _).mpr (hsucc j).symm
  have hlast : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  have hfirst : (finRotate (n + 3)).symm 0 = Fin.last (n + 2) :=
    (Equiv.symm_apply_eq _).mpr hlast.symm
  let B := fun j ↦ (D.complex.barycentricDualBlock {p j}).space
  let J := fun j : Fin (n + 2) ↦
    (D.complex.barycentricDualBlock {p j.castSucc, p (finRotate (n + 3) j.castSucc)}).space
  let Jclose := (D.complex.barycentricDualBlock
    {p (Fin.last (n + 2)), p (finRotate (n + 3) (Fin.last (n + 2)))}).space
  obtain ⟨hcontact, hclose, _, _, hfar, _, _, hcover⟩ :=
    D.complex.full_cyclic_dual_contacts_linear D.axis
      D.axis_le D.axis_full p hpi hpv hpf
  have hmaps (j : Fin (n + 3)) :
      ∃ map : ↥(signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ)) ≃ₜ B j,
        map.IsFinitePL ∧ ∀ x,
          (map x : D.sample → ℝ × V3) = C.map j
            ⟨((x : C3).1, (x : C3).2 - (j.val : ℝ)), x.property.1,
              by
                have h0 := x.property.2.1
                have h1 := x.property.2.2
                simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h0 h1
                constructor <;> linarith⟩ := by
    obtain ⟨map, hm, hv⟩ :=
      exists_translated_unit_diamond_block (C.map j) (C.mapPL j) (j.val : ℝ)
    have hsource : signedTubeDiamond ×ˢ Icc (j.val : ℝ) (j.val + 1) =
        signedTubeDiamond ×ˢ Icc (t j.castSucc) (t j.succ) := by simp [t]
    let map' := (Homeomorph.setCongr hsource.symm).trans (map.trans (Homeomorph.setCongr rfl))
    refine ⟨map', hm.setCongr hsource rfl, ?_⟩
    intro x
    exact hv ⟨x, hsource.symm ▸ x.property⟩
  choose maps hmapsPL hmapsVal using hmaps
  have hupper (j : Fin (n + 2)) (x : signedTubeDiamond) :
      (maps j.castSucc ⟨(x, t j.castSucc.succ), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.right j.castSucc).diamond x) := by
    rw [hmapsVal]
    convert C.upper j.castSucc x using 1
    norm_num [t, Nat.cast_add]
  have hlower (j : Fin (n + 2)) (x : signedTubeDiamond) :
      (maps j.succ ⟨(x, t j.succ.castSucc), x.property,
        le_rfl, (ht Fin.castSucc_lt_succ).le⟩ : D.sample → ℝ × V3) =
          C.joint j.castSucc ((C.left j.succ).diamond x) := by
    rw [hmapsVal]
    have h := C.lower j.succ x
    rw [hprev] at h
    simpa only [t, Fin.val_castSucc, sub_self] using h
  have hfirst' (x : signedTubeDiamond) :
      (maps 0 ⟨(x, t 0), x.property, le_rfl,
        (ht (show (0 : Fin (n + 4)) < (0 : Fin (n + 3)).succ from by
          change (0 : ℕ) < 1; omega)).le⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2)) ((C.left 0).diamond x) := by
    rw [hmapsVal]
    have h := C.lower 0 x
    rw [hfirst] at h
    simpa only [t, Fin.val_zero, Nat.cast_zero, sub_self] using h
  have hlast' (x : signedTubeDiamond) :
      (maps (Fin.last (n + 2)) ⟨(x, t (Fin.last (n + 3))), x.property,
        (ht Fin.castSucc_lt_succ).le, le_rfl⟩ : D.sample → ℝ × V3) =
        C.joint (Fin.last (n + 2))
          ((C.right (Fin.last (n + 2))).diamond x) := by
    rw [hmapsVal]
    convert C.upper (Fin.last (n + 2)) x using 1
    norm_num [t, Nat.cast_add]
  obtain ⟨frame, closing, sigma, hf0, hc, hPL, hval, himage, hfib⟩ :=
    exists_reflected_cyclic_tube_of_incident_frames t ht B J
      (fun j ↦ C.joint j.castSucc) (fun j ↦ C.jointPL j.castSucc) maps hmapsPL
      (fun j ↦ C.right j.castSucc) (fun j ↦ C.left j.succ)
      (C.left 0) (C.right (Fin.last (n + 2))) SignedAxisPermutation.refl
      (by intro j; simpa only [J, B, hsucc] using hcontact j)
      hupper hlower Jclose (C.joint (Fin.last (n + 2)))
      (by simpa only [Jclose, B, hlast] using hclose) hfirst' hlast' hfar
  have htime : t 0 = 0 ∧ t (Fin.last (n + 3)) = (n : ℝ) + 3 := by
    simp [t]
  have hpiece (x : ↥(signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3))) :
      ∃ j : Fin (n + 3), (x : C3).2 ∈ Icc (t j.castSucc) (t j.succ) := by
    apply ht.monotone.exists_mem_consecutive_Icc
    simpa only [htime.1, htime.2] using x.property.2
  have hlocalValue (k : Fin (n + 3))
      (x : ↥(signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1))) :
      sigma x = C.map k ⟨((frame k).linear (x : C3).1, (x : C3).2 - k.val),
        ((frame k).mem_diamond _).mp x.property.1,
        by constructor <;> linarith [x.property.2.1, x.property.2.2]⟩ := by
    let y : ↥(signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ)) :=
      ⟨x, by
        simp only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        exact x.property⟩
    exact (hval k y).trans (hmapsVal k _)
  have hlocalMaps (k : Fin (n + 3)) :
      MapsTo sigma (signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1)) (B k) := by
    intro x hx
    rw [hlocalValue k ⟨x, hx⟩]
    exact (C.map k _).property
  have hlocalPL (k : Fin (n + 3)) : FinitePiecewiseAffineOn sigma
      (signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1)) := by
    have hm := (signedTubePrismReparametrization_isFinitePL
      (SignedAxisPermutation.diamond_isFinitePL (C.jointPL 0) (frame k))
      (ht Fin.castSucc_lt_succ)).trans (hmapsPL k)
    obtain ⟨g, hg, hgval⟩ := hm
    have hh := hg.congr (fun x hx ↦
      (hgval ⟨x, hx⟩).symm.trans (hval k ⟨x, hx⟩).symm)
    simpa [t] using hh
  have hcoords (k : Fin (n + 3)) (j : Fin 2) (z : C3)
      (hz : z ∈ signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1)) :
      (C.chart k).chart (D.inverse (sigma z)) ((frame k).sheetPermutation j).castSucc = 0 ↔
        z.1 ∈ signedTubeSheet j := by
    rw [hlocalValue k ⟨z, hz⟩, ← C.sheets]
    exact (frame k).mem_sheet ⟨z.1, hz.1⟩ j
  have haxis (z : C3) (hz : z ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.axis.space ↔ z.1 = (0, 0) := by
    obtain ⟨k, hk⟩ := hpiece ⟨z, hz⟩
    have hz' : z ∈ signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    rw [hlocalValue k ⟨z, hz'⟩, ← C.axis]
    exact (frame k).linear.map_eq_zero_iff
  have himage' : sigma '' (signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) =
      (D.complex.barycentricNeighborhood D.axis).space := by
    apply Eq.trans _ hcover
    simpa only [htime.1, htime.2] using himage
  have haxisImage : (fun t : ℝ ↦ sigma ((0, 0), t)) '' Icc (0 : ℝ) (n + 3) =
      D.axis.space := by
    let : Fintype D.axis.faces := (D.complex_finite.subset D.axis_le).fintype
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (haxis _ ⟨signedTubeRadius_subset_diamond 0 false
        (left_mem_segment ℝ _ _), ht⟩).mpr rfl
    · intro hz
      have hzN := D.complex.space_subset_barycentricNeighborhood D.axis_le hz
      obtain ⟨x, hx, rfl⟩ := himage'.symm.subset hzN
      have hx0 := (haxis x hx).mp hz
      exact ⟨x.2, hx.2, congrArg sigma (Prod.ext hx0.symm rfl)⟩
  have hdisk (z : C3) (hz : z ∈ signedTubeDiamond ×ˢ Icc (0 : ℝ) (n + 3)) :
      sigma z ∈ D.diskImage.space ↔ z.1 ∈ signedTubeSheet 0 ∪ signedTubeSheet 1 := by
    obtain ⟨k, hk⟩ := hpiece ⟨z, hz⟩
    have hz' : z ∈ signedTubeDiamond ×ˢ Icc (k.val : ℝ) (k.val + 1) := by
      simpa [t] using (show z ∈ signedTubeDiamond ×ˢ Icc (t k.castSucc) (t k.succ) from
        ⟨hz.1, hk⟩)
    have hv : p k ∈ D.axis.vertices := hpv ▸ mem_range_self k
    have hstar := D.vertex_dual_subset_star (p k) hv (hlocalMaps k hz')
    have hcomplex := space_subset_of_le
      (show D.complex.closedStar (p k) ≤ D.complex from fun _ ht ↦ ht.1) hstar
    rw [D.mem_diskImage _ hcomplex, (C.chart k).disk_image_iff _ (C.source k hstar)]
    have hregion : (D.inverse (sigma z) : X) ∈ R :=
      interior_subset (hcore (D.inverse (sigma z)).property)
    have h0 := hcoords k 0 z hz'
    have h1 := hcoords k 1 z hz'
    cases hs : (frame k).swap <;>
      simpa [SignedAxisPermutation.sheetPermutation, SignedAxisPermutation.index,
        jointSheetIndex, hs, Fin.rev, hregion, or_comm] using (or_congr h0 h1)
  refine ⟨frame, closing, sigma, hf0, hc, ?_, himage', hlocalPL, hlocalMaps,
    hlocalValue, hcoords, hdisk, haxis, haxisImage, ?_⟩
  · simpa only [htime.1, htime.2] using hPL
  · rw [htime.1, htime.2] at hfib
    exact hfib

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.OriginalReflectedAnnulus
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- A self-paired ordinary component constructs its reflection tube and its
entire original source annulus, including the full two-period parameter law. -/
theorem ComponentBranchModel.nonempty_original_reflected_annulus
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i) (hcore : D.core ⊆ interior R)
    (hf : PolyhedralPLInCharts e f (closedBall (0 : V2) 1))
    (hin : MapsTo f (closedBall (0 : V2) 1) R)
    (hfront : ∀ x ∈ closedBall (0 : V2) 1, f x ∈ frontier R ↔ x ∈ sphere (0 : V2) 1)
    (hself : old.mate i = i) {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) :
    Nonempty (ComponentReflectionAnnulusData old i L d) := by
  classical
  let : Fintype D.complex.faces := D.complex_finite.fintype
  obtain ⟨m, P, hPi, hP, hPs, _⟩ : ∃ (m : ℕ) (P : Polygon V2 (m + 3)),
      Function.Injective P ∧ P.HasSimplicialEdges ∧ P.boundary ℝ = old.pieces i ∧
      Disjoint (old.pieces i) (sphere (0 : V2) 1) := by
    rcases old.models i with hball | hcircle
    · exact ((old.exists_interval_arc_parameters hf hin hfront i hball).1 hself).elim
    · exact hcircle
  obtain ⟨n, p, hpi, _hP, hpv, _hpbd, hpf, ⟨C⟩⟩ :=
    D.exists_selfpaired_circle_blocks hcore hf hin hfront hself
  obtain ⟨frame, closing, sigma, _hframe, _hclosing, _hPL, _himage,
      hlocalPL, hlocalMaps, _hblock, hcoords, _hdisk, haxis, haxisImage, hfib⟩ :=
    C.exists_cyclic_map D hcore p hpi hpv hpf
  let t : Fin (n + 4) → ℝ := fun k => k.val
  have ht : StrictMono t := fun _ _ h => Nat.cast_lt.mpr h
  let K := fun k : Fin (n + 3) => D.complex.barycentricDualBlock {p k}
  have hgeometry := C.local_source_geometry D p hpv
  refine D.nonempty_reflected_annulus_of_cyclic_map hself hcore hfront t ht K
    (fun k => (hgeometry k).1) (fun k => (hgeometry k).2.1) C.x C.y C.chart
    (fun k => (hgeometry k).2.2) sigma
    (fun k => by
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hlocalPL k)
    (fun k => by
      simpa only [t, K, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hlocalMaps k)
    (fun k => (frame k).sheetPermutation)
    (fun k j z hz => by
      apply hcoords k j z
      simpa only [t, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hz)
    closing ?_ ?_ ?_ P hP hPi hPs hd hwidth
  · simpa [t, Nat.add_assoc, add_assoc] using hfib
  · simpa [t, Nat.add_assoc, add_assoc] using haxis
  · simpa [t, Nat.add_assoc, add_assoc] using haxisImage

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.InPlaceReplacement
section
set_option maxHeartbeats 1200000
/-!
# In-place replacement of one double-circle annulus

Paste an embedded replacement into its literal source annulus, keeping
the complementary source points fixed. Its singleton fibers at every
annulus point, including the seams, identify the full new double relation
with the retained old relation. This constructs the new ordinary model
and its strict circle-count decrease. See Dehn022, section 10.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_in_place_circle_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R)
    (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (K A : SimplicialComplex ℝ V2) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hcover : K.space ∪ A.space = D2) (hAQ : Disjoint A.space Q2)
    (a : V2 → X) (ha : PolyhedralPLInCharts e a A.space)
    (haR : MapsTo a A.space (interior R)) (haj : InjOn a A.space)
    (hagree : ∀ x ∈ K.space, x ∈ A.space → f x = a x)
    (hcross : ∀ x ∈ A.space, ∀ y ∈ K.space, a x = f y → x = y)
    (i : old.Index) (htrace : A.space ∩ doubleLocusOn f D2 = old.pieces i)
    (hremoved : Disjoint K.space (old.pieces i)) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧
      EqOn g f K.space ∧ EqOn g a A.space ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      g '' D2 = f '' K.space ∪ a '' A.space ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  have hKD : K.space ⊆ D2 := fun x hx ↦ hcover.subset (Or.inl hx)
  have hAD : A.space ⊆ D2 := fun x hx ↦ hcover.subset (Or.inr hx)
  have hwhole : ∀ j, old.pieces j ⊆ K.space ∨ Disjoint (old.pieces j) K.space := by
    intro j
    by_cases hji : j = i
    · subst j
      exact Or.inr hremoved.symm
    · apply Or.inl
      intro x hx
      have hxdouble : x ∈ doubleLocusOn f D2 :=
        old.cover.subset (mem_iUnion.mpr ⟨j, hx⟩)
      apply (hcover.symm.subset hxdouble.1).resolve_right
      intro hxA
      exact disjoint_left.mp (old.disjoint hji) hx (htrace.subset ⟨hxA, hxdouble⟩)
  have havoid : Disjoint (K.space ∩ doubleLocusOn f D2) A.space := by
    apply disjoint_left.mpr
    intro x hx hxA
    exact disjoint_left.mp hremoved hx.1 (htrace.subset ⟨hxA, hx.2⟩)
  have hiQ : Disjoint (old.pieces i) Q2 :=
    hAQ.mono_left (htrace.symm.subset.trans inter_subset_left)
  have hiK : ¬ old.pieces i ⊆ K.space := by
    intro hi
    obtain ⟨x, hx⟩ := (old.connected i).nonempty
    exact disjoint_left.mp hremoved (hi hx) hx
  obtain ⟨g, hg, hgK, hgA⟩ := _root_.Dehn.exists_circle_attachment_map_union
    he.compatible K A hK hA (hf.restrict_finite K hK hKD) ha hagree
  have hgD : PolyhedralPLInCharts e g D2 := hcover ▸ hg
  let j : K.space → V2 := Subtype.val
  have hjs : range j = K.space := Subtype.range_val
  have hjcover : range j ∪ A.space = D2 := by rw [hjs, hcover]
  have hsingle : ∀ z ∈ A.space, ∀ w ∈ D2, g w = g z → w = z := by
    intro z hz w hw hwz
    rcases hcover.symm.subset hw with hwK | hwA
    · rw [hgK hwK, hgA hz] at hwz
      exact (hcross z hz w hwK hwz.symm).symm
    · rw [hgA hwA, hgA hz] at hwz
      exact haj hwA hz hwz
  have facts : RetainedSquareMapFacts f g K.space j := {
    old_subset := hKD
    injective := Subtype.val_injective
    continuous := continuous_subtype_val
    mapsTo := fun x ↦ hKD x.property
    keep := fun x ↦ hgK x.property
    boundary := fun _ ↦ Iff.rfl
    double_relation := retained_double_relation_eq j Subtype.val_injective
      hjcover (fun x ↦ hgK x.property) hsingle
    double_locus := retained_double_locus_eq j Subtype.val_injective
      hjcover (fun x ↦ hgK x.property) hsingle }
  have hid : FinitePiecewiseAffineOn (id : V2 → V2) K.space :=
    ⟨K, hK, rfl, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ V2)⟩
  have hAcompact : IsCompact A.space :=
    (show FinitePiecewiseAffineOn (id : V2 → V2) A.space from
      ⟨A, hA, rfl, A.affineOnFaces_affine (ContinuousAffineMap.id ℝ V2)⟩).isCompact
  obtain ⟨H⟩ := facts.nonempty_open_source_restriction hid.isCompact
    hAcompact.isClosed hAcompact.isClosed hcover.symm.subset hjcover.symm.subset
    (fun _ hx ↦ hx) (fun x hx ↦ disjoint_left.mp havoid ⟨x.property, hx⟩)
  obtain ⟨model, hboundary, hinterior⟩ := facts.ordinary_circle_resolution old
    hf.continuousOn hgD.continuousOn ⟨id, hid, fun _ ↦ rfl⟩ H hwhole i hiQ hiK
  have hrim : EqOn g f Q2 := by
    intro x hx
    exact hgK ((hcover.symm.subset (sphere_subset_closedBall hx)).resolve_right
      (fun hxa ↦ disjoint_left.mp hAQ hxa hx))
  refine ⟨g, hgD, hgK, hgA, ?_, hrim, ?_, ?_, hboundary, hinterior, model⟩
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact hin hx
    · rw [hgA hxA]
      exact interior_subset (haR hxA)
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact hfront x hx
    · rw [hgA hxA]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (haR hxA) h)
        (fun h ↦ disjoint_left.mp hAQ hxA h)
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hcover.symm.subset hx with hxK | hxA
      · exact Or.inl ⟨x, hxK, (hgK hxK).symm⟩
      · exact Or.inr ⟨x, hxA, (hgA hxA).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, hKD hx, hgK hx⟩
      · exact ⟨x, hAD hx, hgA hx⟩

end PoincareMT.M76.Dehn
end
