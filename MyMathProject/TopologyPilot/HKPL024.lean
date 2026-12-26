-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Module
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL022
import MyMathProject.TopologyPilot.HKPL023

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.TranslatedOriginalEventBody
section
/-!
# Event bodies in actual centered affine coordinates

The fixed affine image of the original surface supplies the
centered event construction. Its literal inverse body retains
the prescribed original point, neighborhood and face incidence.
See Cairns 1940, pp. 799, 801--802, Hudson 1969, pp. 8--9,
12--19, Alexander 1924, pp. 6--8 and M76 derivation 286bi.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A fixed original affine centering gives an actual event
body with complete normalized surface data. Its literal
inverse image retains the original point and face incidence
inside the prescribed original neighborhood. All choices
precede endpoint cuts. See Cairns pp. 801--802, Alexander
pp. 6--8 and M76 derivation 286bi. -/
theorem exists_original_event_body_in_centered_coordinates
    {ι : Type*} [Finite ι] [Nonempty ι]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (hcofaces : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (hlinks : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.space) (e : E ≃ᴬ[ℝ] E) (hep : e p = 0)
    {U : Set E} (hU : IsOpen U) (hpU : p ∈ U) (c : E ≃L[ℝ] (ι → ℝ)) :
    let K0 := (K.affineOnFaces_affine e.toContinuousAffineMap).embeddedImage e.injective.injOn
    ∃ (M : SimplicialComplex ℝ E) (C : Set E)
      (L : (ι ⊕ ι) → E →ₗ[ℝ] ℝ) (J : SimplicialComplex ℝ E),
      K0.faces.Finite ∧ K0.space = e '' K.space ∧
      (∀ s ∈ K0.faces, s.card ≤ 3) ∧
      M.faces.Finite ∧ M.space = K0.space ∧ (0 : E) ∈ M.vertices ∧
      (∀ s ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ s ⊆ t) ∧
      (∀ s ∈ M.faces, s.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2) ∧
      (M.link 0).vertexAbstractComplex.edgeGraph.Connected ∧
      IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ interior C ∧ C ⊆ e '' U ∧
      Disjoint C (M.link 0).space ∧
      M.space ∩ C = (M.closedStar 0).space ∩ C ∧
      (∀ s ∈ K0.faces, (convexHull ℝ (s : Set E) ∩ C).Nonempty →
        (0 : E) ∈ convexHull ℝ (s : Set E)) ∧
      (∀ i, L i ≠ 0) ∧ C = {x | ∀ i, L i x ≤ 1} ∧
      J.faces.Finite ∧ J.space = frontier C ∧
      IsCompact (e.symm '' C) ∧ Convex ℝ (e.symm '' C) ∧
      p ∈ interior (e.symm '' C) ∧ e.symm '' C ⊆ U ∧
      ∀ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ (e.symm '' C)).Nonempty →
        p ∈ convexHull ℝ (s : Set E) := by
  classical
  let hf := K.affineOnFaces_affine e.toContinuousAffineMap
  let K0 := hf.embeddedImage e.injective.injOn
  have hK0 : K0.faces.Finite := hf.embeddedImage_finite e.injective.injOn hK
  have hK0space : K0.space = e '' K.space := hf.embeddedImage_space e.injective.injOn
  have hpure0 : ∀ s ∈ K0.faces, ∃ t ∈ K0.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, hcard⟩ := hf.embeddedImage_pure e.injective.injOn
      (fun s hs => (hpure s hs).imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩) s hs
    exact ⟨t, ht, hcard, hst⟩
  have hcofaces0 : ∀ s ∈ K0.faces, s.card = 2 →
      {t : Finset E | t ∈ K0.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 :=
    hf.embeddedImage_coface_count e.injective.injOn hcofaces
  have hlinks0 : ∀ q ∈ K0.vertices, IsConnected (K0.link q).space := by
    intro q hq
    rw [hf.embeddedImage_vertices e.injective.injOn] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    rw [hf.embeddedImage_link_space e.injective.injOn hv]
    exact (hlinks v hv).image e e.continuous.continuousOn
  have hzeroK0 : (0 : E) ∈ K0.space := hK0space.symm.subset ⟨p, hp, hep⟩
  obtain ⟨M, C, L, J, hM, hMK0, hzeroM, hpureM, hcofacesM, hconnM,
      hC, hcv, hzeroC, hCU, hdisj, hlocal, hfaceC, hL, hrep, hJ, hJC⟩ :=
    K0.exists_centered_original_event_body hK0 hpure0 hcofaces0 hlinks0 hzeroK0
      (e.toHomeomorph.isOpenMap U hU) ⟨p, hpU, hep⟩ c
  have hbound0 (s : Finset E) (hs : s ∈ K0.faces) : s.card ≤ 3 := by
    obtain ⟨t, _, htc, hst⟩ := hpure0 s hs
    exact (Finset.card_le_card hst).trans_eq htc
  have hbackzero : e.symm 0 = p := by
    rw [← hep, e.symm_apply_apply]
  have hpbody : p ∈ interior (e.symm '' C) := by
    exact (e.symm.toHomeomorph.image_interior C).subset ⟨0, hzeroC, hbackzero⟩
  have hbodyU : e.symm '' C ⊆ U := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hCU hy
    change e z = y at hzy
    rwa [← hzy, e.symm_apply_apply]
  refine ⟨M, C, L, J, hK0, hK0space, hbound0, hM, hMK0, hzeroM, hpureM,
    hcofacesM, hconnM, hC, hcv, hzeroC, hCU, hdisj, hlocal, hfaceC, hL,
    hrep, hJ, hJC, hC.image e.symm.continuous,
    hcv.affine_image e.symm.toAffineEquiv.toAffineMap, hpbody, hbodyU, ?_⟩
  intro s hs hmeet
  obtain ⟨x, hxs, y, hy, hyx⟩ := hmeet
  have hexy : e x = y := by rw [← hyx, e.apply_symm_apply]
  have hs0 : s.image e ∈ K0.faces := by
    rw [hf.embeddedImage_faces e.injective.injOn]
    exact mem_image_of_mem _ hs
  have hexs : e x ∈ convexHull ℝ ((s.image e : Finset E) : Set E) := by
    have hhull : e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E)) :=
      hf.image_convexHull hs
    rw [Finset.coe_image, ← hhull]
    exact mem_image_of_mem e hxs
  have hz := hfaceC (s.image e) hs0 ⟨e x, hexs, hexy.symm ▸ hy⟩
  have hhull : e '' convexHull ℝ (s : Set E) = convexHull ℝ (e '' (s : Set E)) :=
    hf.image_convexHull hs
  rw [Finset.coe_image, ← hhull] at hz
  obtain ⟨z, hzs, hze⟩ := hz
  exact (e.injective (hze.trans hep.symm)) ▸ hzs

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CarrierChartInterior
section
/-!
# Interior images of relative carrier neighborhoods

A chart on a subset transports a neighborhood in a larger
carrier to an ambient neighborhood whenever the chart's value
is interior to its target carrier. This is the disk-chart
restriction used in Cairns 1940, pp. 798--800, 804--807;
see M76 derivation 272.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A coordinate representative of a carrier homeomorphism is
injective on a prescribed subset and maps its central point
to ambient interior when that subset is a neighborhood in a
containing carrier. Values outside the chart domain are unused.
See Cairns pp. 798--800 and M76 derivation 272. -/
theorem injOn_and_interior_image_of_carrier_neighborhood
    {s d a : Set X} {C : Set Y} (e : d ≃ₜ C) (f : X → Y)
    (he : ∀ x : d, (e x : Y) = f x) (hds : d ⊆ s) (had : a ⊆ d)
    {p : X} (hp : p ∈ d)
    (hint : (e ⟨p, hp⟩ : Y) ∈ interior C)
    (ha : (Subtype.val ⁻¹' a : Set s) ∈ 𝓝 (⟨p, hds hp⟩ : s)) :
    InjOn f a ∧ f p ∈ interior (f '' a) := by
  let j : d → s := fun x => ⟨x, hds x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjp : Tendsto j (𝓝 (⟨p, hp⟩ : d)) (𝓝 (⟨p, hds hp⟩ : s)) :=
    hj.continuousAt
  have hna : (Subtype.val ⁻¹' a : Set d) ∈ 𝓝 (⟨p, hp⟩ : d) :=
    hjp.eventually ha
  have hmap : map (fun x : d => (e x : Y)) (𝓝 (⟨p, hp⟩ : d)) =
      𝓝 (e ⟨p, hp⟩ : Y) := by
    change map (Subtype.val ∘ e) (𝓝 (⟨p, hp⟩ : d)) = _
    rw [← map_map, e.map_nhds_eq, map_nhds_subtype_val,
      nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hxy' : e ⟨x, had hx⟩ = e ⟨y, had hy⟩ := by
      apply Subtype.ext
      simpa only [he] using hxy
    exact congrArg Subtype.val (e.injective hxy')
  · have him : f '' a ∈ map (fun x : d => (e x : Y)) (𝓝 (⟨p, hp⟩ : d)) := by
      change {x : d | (e x : Y) ∈ f '' a} ∈ 𝓝 (⟨p, hp⟩ : d)
      exact mem_of_superset hna (fun x hx => ⟨x, hx, (he x).symm⟩)
    rw [hmap, he] at him
    exact mem_interior_iff_mem_nhds.mpr him

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.FinitePLDiskStarSubdivision
section
/-!
# Face-affine stars from an actual finite PL disk cover

Extend the disk coordinates, take a common subdivision, align
with the prescribed height, and finally fit whole closed stars
inside the disk interiors. The actual disk homeomorphisms then
give injective star maps with interior central images. See
Hudson 1969, pp. 12--19, Cairns 1940, pp. 798--800, 804--807,
and M76 derivation 272.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Finitely many actual disk interiors covering a finite
carrier supply a height-aligned subdivision with face-affine
vertex-star charts. The target dimension is that of the disk
models, independently of the source ambient dimension.
See Cairns pp. 798--800 and M76 derivation 272. -/
theorem exists_faceAffine_vertex_stars_of_finite_ball_cover
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {ι : Type*} [Finite ι] (d q : ι → Set E)
    (hball : ∀ i, IsFinitePLBallPair F (d i) (q i))
    (hsub : ∀ i, d i ⊆ K.space)
    (hopen : ∀ i, IsOpen ((Subtype.val : K.space → E) ⁻¹' (d i \ q i)))
    (hcover : ∀ x : K.space, ∃ i, (x : E) ∈ d i \ q i)
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      L.RespectsAffineHyperplane A ∧
      ∀ p : E, {p} ∈ L.faces → ∃ f : E → F,
        (L.closedFaceStar {p}).AffineOnFaces f ∧
        InjOn f (L.closedFaceStar {p}).space ∧
        f p ∈ interior (f '' (L.closedFaceStar {p}).space) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose C hC hcv hne e he hboundary using fun i => (hball i).2
  choose f hf heval using he
  choose g hg hgf _ _ using fun i =>
    (hf i).exists_supported_extension K hK (hsub i) isOpen_univ (subset_univ _)
  obtain ⟨R, hR, hRK, hgR⟩ := FinitePiecewiseAffineOn.pi_on_complex K hK hg
  obtain ⟨T, hT, hTK, hTR⟩ :=
    K.exists_common_finite_subdivision R hK hR hRK.symm
  have hgT (i : ι) : T.AffineOnFaces (g i) :=
    (hTR.affineOnFaces hgR).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  let N := hT.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ T.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hT.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨D, hD, hDT, _, hDA⟩ := T.exists_subdivision_respectsAffineHyperplane hT hN A
  have hDK : D.IsSubdivision K := hDT.trans hTK
  let U : ι → Set D.space := fun i => Subtype.val ⁻¹' (d i \ q i)
  have hU (i : ι) : IsOpen (U i) :=
    (hopen i).preimage (Homeomorph.setCongr hDK.space_eq).continuous
  have hUcover (x : D.space) : ∃ i, x ∈ U i :=
    hcover ⟨x, hDK.space_eq.subset x.property⟩
  obtain ⟨L, hL, hLD, hstars⟩ := D.exists_finite_subdivision_stars hD U hU hUcover
  have hLK := hLD.trans hDK
  refine ⟨L, hL, hLK, hLD.respectsAffineHyperplane hDA, ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := hstars p hp
  let S := (L.closedFaceStar {p}).space
  have hSL : S ⊆ L.space := space_subset_of_le (fun _ ht => ht.1)
  have hSdq : S ⊆ d i \ q i := by
    intro x hx
    exact hi ⟨x, hLD.space_eq.subset (hSL hx)⟩ hx
  have hpL : p ∈ L.space := L.convexHull_subset_space hp (by simp)
  have hnS : (Subtype.val ⁻¹' S : Set L.space) ∈ 𝓝 (⟨p, hpL⟩ : L.space) :=
    L.closedFaceStar_mem_nhds_of_intrinsicInterior hL hp ⟨p, hpL⟩ (by
      simp [intrinsicInterior_singleton])
  have hpS : p ∈ S :=
    (show (⟨p, hpL⟩ : L.space) ∈ Subtype.val ⁻¹' S from mem_of_mem_nhds hnS)
  have hpd : p ∈ d i := (hSdq hpS).1
  have hpint : (e i ⟨p, hpd⟩ : F) ∈ interior (C i) := by
    by_contra hnot
    exact (hSdq hpS).2 ((hboundary i ⟨p, hpd⟩).mpr
      ⟨subset_closure (e i ⟨p, hpd⟩).property, hnot⟩)
  have hrep (x : d i) : (e i x : F) = g i x :=
    (heval i x).trans ((hgf i x.property).symm)
  have hdsL : d i ⊆ L.space := fun x hx => hLK.space_eq.symm.subset (hsub i hx)
  have hchart := (e i).injOn_and_interior_image_of_carrier_neighborhood
    (g i) hrep hdsL (hSdq.trans sdiff_subset) hpd hpint hnS
  have hgL : L.AffineOnFaces (g i) := (hLD.trans hDT).affineOnFaces (hgT i)
  exact ⟨g i, (fun s hs => hgL s hs.1), hchart⟩

/-- Local finite PL disk neighborhoods on an actual finite
carrier give one height-aligned subdivision with face-affine
star charts. Compactness constructs the finite disk subcover;
no incidence hypothesis on any subdivision is assumed.
See Cairns pp. 798--800 and M76 derivation 272. -/
theorem exists_faceAffine_vertex_stars_of_local_ball_pairs
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlocal : ∀ x : K.space, ∃ d q : Set E,
      IsFinitePLBallPair F d q ∧ d ⊆ K.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)))
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      L.RespectsAffineHyperplane A ∧
      ∀ p : E, {p} ∈ L.faces → ∃ f : E → F,
        (L.closedFaceStar {p}).AffineOnFaces f ∧
        InjOn f (L.closedFaceStar {p}).space ∧
        f p ∈ interior (f '' (L.closedFaceStar {p}).space) := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hK)
  choose d q hball hsub hx hopen using hlocal
  let U : K.space → Set K.space := fun x => Subtype.val ⁻¹' (d x \ q x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  apply K.exists_faceAffine_vertex_stars_of_finite_ball_cover hK
    (fun x : t => d x) (fun x : t => q x) (fun x => hball x)
    (fun x => hsub x) (fun x => hopen x) ?_ A
  intro x
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨⟨y, hyt⟩, hy⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneSurfaceCharts
section
/-!
# Actual ambient charts for the complementary surface

Local finite PL disk neighborhoods give surface incidence on a finite
subdivision. The checked centered-star construction and convex sphere cut
then supply an ambient PL chart at every original surface point. See
Hamilton 1976, pp.67--68, Alexander 1924, pp.6--8, and M76 derivation338.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V" => ((ℝ × ℝ) × ℝ)

/-- Every point of the complete finite PL surface has an actual ambient
chart carrying the whole surface in that chart to the central plane.
The point may lie anywhere in an original face. The local disk premise
is supplied by the marked complementary frontier in derivation338. -/
theorem exists_surface_chart_of_local_ball_pairs {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hlocal : ∀ x : K.space, ∃ d q : Set E,
      IsFinitePLBallPair (ℝ × ℝ) d q ∧ d ⊆ K.space ∧ (x : E) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → E) ⁻¹' (d \ q)))
    {p : E} (hp : p ∈ K.space) :
    ∃ H : OpenPartialHomeomorph E V, p ∈ H.source ∧ H p = 0 ∧
      H.target = interior (CoordinateHalfBoxes.box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧
      ∀ x ∈ H.source, x ∈ K.space ↔ (H x).2 = 0 := by
  classical
  obtain ⟨T, hT, hTK, _, hstars⟩ :=
    K.exists_faceAffine_vertex_stars_of_local_ball_pairs hK hlocal (0 : E →ᵃ[ℝ] ℝ)
  have hdim2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hpure : ∀ s ∈ T.faces, ∃ t ∈ T.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := T.exists_full_coface_of_faceAffine_vertex_stars
      hT hstars s hs
    exact ⟨t, ht, by simpa only [hdim2] using htc, hst⟩
  have hcofaces : ∀ s ∈ T.faces, s.card = 2 →
      {t : Finset E | t ∈ T.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2 := by
    intro s hs hsc
    have hlink := T.faceLink_ncard_eq_two_of_faceAffine_vertex_stars hT hstars s hs
      (hsc.trans hdim2.symm)
    rw [T.ncard_faceLink_vertices_eq_cofaces, hsc] at hlink
    exact hlink
  have hlinks : ∀ x ∈ T.vertices, IsConnected (T.link x).space := by
    intro x hx
    have hlink := T.isConnected_faceLink_of_faceAffine_vertex_stars hT hstars {x} hx
      (by simp [hdim2])
    simpa only [SimplicialComplex.faceLink_singleton_eq_link] using hlink
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hτp : τ p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [hdim])
  obtain ⟨M, C, L, J, _, hT0, _, hM, hMT, hzeroM, hpureM, hcofacesM,
    hconn, hC, hcv, hzeroC, _, hdisj, hstar, _, hL, hrep, hJ, hJC, _⟩ :=
    T.exists_original_event_body_in_centered_coordinates hT hpure hcofaces hlinks
      (hTK.space_eq.symm ▸ hp) τ hτp isOpen_univ (mem_univ p) coords
  have hMspace : M.space = τ '' K.space := by
    rw [hMT, hT0, hTK.space_eq]
  obtain ⟨n, P, hPi, hPe, hPb⟩ :=
    M.exists_surface_link_polygon hM hpureM hcofacesM 0 hconn
  obtain ⟨N, Q, hQi, hQe, hQb⟩ :=
    M.exists_polygon_closedStar_convex_frontier hM P hPe hPi hPb
      hC hcv hzeroC hdisj L hL hrep
  have hQne : ((M.closedStar 0).space ∩ frontier C).Nonempty := by
    rw [← hQb]
    exact ⟨Q 0, Q.vertex_mem_boundary 0⟩
  have hcone : M.space ∩ C = convexJoin ℝ {0} (Q.boundary ℝ) := by
    rw [hQb, M.convexJoin_closedStar_frontier_eq_inter hC hcv hzeroC hdisj hQne]
    exact hstar
  have hint : interior M.space = ∅ := by
    apply M.interior_space_eq_empty_of_card_le hM
    intro s hs
    obtain ⟨t, _, htc, hst⟩ := hpureM s hs
    rw [hdim]
    exact (Finset.card_le_card hst).trans_eq htc
  obtain ⟨a, ha⟩ := M.exists_frontier_notMem_closedStar hint
    (M.vertices_subset_space hzeroM) hC hcv hzeroC
  have hQC : Q.boundary ℝ ⊆ frontier C := hQb.subset.trans inter_subset_right
  have haQ : (a : E) ∉ Q.boundary ℝ := fun hx => ha (hQb.subset hx).1
  obtain ⟨d₀, d₁, hd₀, hd₁, hcover, hinter, _⟩ :=
    J.exists_convex_sphere_polygon_cut hJ hC hcv ⟨0, hzeroC⟩ hJC hdim Q hQe hQi hQC a haQ
  obtain ⟨H, hHs, hHt, hHPL, hHiPL, hH0, hHS⟩ :=
    exists_conical_surface_chart hdim hC hcv hzeroC hd₀ hd₁ hcover hinter hcone
  let B := τ.toHomeomorph.toOpenPartialHomeomorph.trans H
  have hpB : p ∈ B.source := by
    change p ∈ (univ : Set E) ∧ τ p ∈ H.source
    exact ⟨mem_univ p, by rw [hτp, hHs]; exact hzeroC⟩
  have hBt : B.target = interior (CoordinateHalfBoxes.box 1) := by
    change H.target ∩ H.symm ⁻¹' (univ : Set E) = _
    simp only [preimage_univ, inter_univ, hHt]
  have hBPL : LocallyPiecewiseAffineOn B B.source :=
    hHPL.comp (locallyPiecewiseAffineOn_affine τ.toContinuousAffineMap isOpen_univ)
  have hBiPL : LocallyPiecewiseAffineOn B.symm B.target :=
    (locallyPiecewiseAffineOn_affine τ.symm.toContinuousAffineMap isOpen_univ).comp hHiPL
  refine ⟨B, hpB, ?_, hBt, hBPL, hBiPL, ?_⟩
  · change H (τ p) = 0
    rw [hτp, hH0]
  · intro x hx
    have hτx : τ x ∈ M.space ↔ x ∈ K.space := by
      rw [hMspace]
      constructor
      · rintro ⟨y, hy, heq⟩
        exact τ.injective heq ▸ hy
      · intro h
        exact mem_image_of_mem τ h
    exact hτx.symm.trans (hHS (τ x) hx.2)

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.LocalRegionSideIncidence
section
/-!
# Exact region labels for two local complementary sides

At a boundary point of a regular closed region, every open
neighborhood meets both its interior and its exterior. Two
preconnected local sides avoiding the boundary consequently
have opposite labels. Their full closures give exact closed
region intersections. See Erickson, Simple Polygons, pp. 2--4,
Alexander 1924, pp. 6--8 and M76 derivation 283.
-/

set_option autoImplicit false

open Set

namespace IsClosed

variable {X : Type*} [TopologicalSpace X]

/-- Two preconnected sides in an open neighborhood of a
regular closed region's boundary point lie on opposite sides
of that region. Empty sides are allowed in the premises;
the boundary witnesses force both to be nonempty.
See Alexander pp. 6--8 and M76 derivation 283. -/
theorem local_complementary_sides {D U L R : Set X} (hD : IsClosed D)
    (hreg : closure (interior D) = D) {p : X} (hp : p ∈ frontier D)
    (hU : IsOpen U) (hpU : p ∈ U)
    (hL : IsPreconnected L) (hR : IsPreconnected R)
    (hcover : U \ frontier D = L ∪ R) :
    (L ⊆ interior D ∧ R ⊆ Dᶜ) ∨ (R ⊆ interior D ∧ L ⊆ Dᶜ) := by
  have hLR : L ∪ R ⊆ (frontier D)ᶜ := by
    rw [← hcover]
    exact fun _ hx => hx.2
  have hside_in {T : Set X} (hT : IsPreconnected T)
      (hTfront : T ⊆ (frontier D)ᶜ) (hmeet : (T ∩ interior D).Nonempty) :
      T ⊆ interior D := by
    apply hT.m76_subset_of_disjoint_frontier isOpen_interior ?_ hmeet
    exact Set.disjoint_left.mpr
      (fun _ hx hy => hTfront hy (frontier_interior_subset hx))
  have hside_out {T : Set X} (hT : IsPreconnected T)
      (hTfront : T ⊆ (frontier D)ᶜ) (hmeet : (T ∩ Dᶜ).Nonempty) : T ⊆ Dᶜ := by
    apply hT.m76_subset_of_disjoint_frontier hD.isOpen_compl ?_ hmeet
    rw [frontier_compl]
    exact Set.disjoint_left.mpr (fun _ hx hy => hTfront hy hx)
  have hpD : p ∈ D := hD.closure_eq ▸ hp.1
  have hpI : p ∈ closure (interior D) := hreg.symm ▸ hpD
  have hpO : p ∈ closure Dᶜ := by
    rw [closure_compl]
    exact hp.2
  obtain ⟨x, hxU, hxI⟩ := mem_closure_iff.mp hpI U hU hpU
  obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hpO U hU hpU
  have hxLR : x ∈ L ∪ R := hcover.subset ⟨hxU, fun h => h.2 hxI⟩
  have hyLR : y ∈ L ∪ R :=
    hcover.subset ⟨hyU, fun h => hyO (hD.closure_eq ▸ h.1)⟩
  rcases hxLR with hxL | hxR
  · have hLI := hside_in hL (subset_union_left.trans hLR) ⟨x, hxL, hxI⟩
    have hyR : y ∈ R := hyLR.resolve_left
      (fun hyL => hyO (interior_subset (hLI hyL)))
    exact Or.inl ⟨hLI, hside_out hR (subset_union_right.trans hLR) ⟨y, hyR, hyO⟩⟩
  · have hRI := hside_in hR (subset_union_right.trans hLR) ⟨x, hxR, hxI⟩
    have hyL : y ∈ L := hyLR.resolve_right
      (fun hyR => hyO (interior_subset (hRI hyR)))
    exact Or.inr ⟨hRI, hside_out hL (subset_union_left.trans hLR) ⟨y, hyL, hyO⟩⟩

/-- Once the two open sides have opposite region labels,
their full closures have an exact intersection with the
closed region. The outside closure may meet the region only
along boundary points already in the inside closure.
See Alexander pp. 6--8 and M76 derivation 283. -/
theorem inter_union_closure_eq_of_sides {D L R : Set X} (hD : IsClosed D)
    (hL : L ⊆ interior D) (hR : R ⊆ Dᶜ)
    (hrim : closure R ∩ frontier D ⊆ closure L) :
    D ∩ (closure L ∪ closure R) = closure L := by
  have hclL : closure L ⊆ D := closure_minimal (hL.trans interior_subset) hD
  have hclR : closure R ⊆ (interior D)ᶜ := by
    simpa only [closure_compl] using closure_mono hR
  apply Subset.antisymm
  · rintro x ⟨hxD, hxL | hxR⟩
    · exact hxL
    · exact hrim ⟨hxR, subset_closure hxD, hclR hxR⟩
  · intro x hx
    exact ⟨hclL hx, Or.inl hx⟩

end IsClosed
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Handles.HamiltonPLChartRestriction
section
/-!
# Restricting the actual PL transitions during atlas insertion

Finite local formulas on the overlap give a PL coordinate
transition. Restricting either chart preserves compatibility;
restricting both into a controlled overlap uses only that local
transition. See Hamilton 1976, p. 69 and M76 derivation 258.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A chart's self transition is locally the affine identity
on its actual source. See Hamilton p. 69 and derivation 258. -/
theorem self_transition_mem_piecewiseAffineGroupoid
    (c : OpenPartialHomeomorph M E) : c.symm.trans c ∈ piecewiseAffineGroupoid E := by
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  have hid := locallyPiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ E)
    (c.symm.trans c).open_source
  apply hid.congr
  intro x hx
  change x = c (c.symm x)
  exact (c.right_inv hx.1).symm

/-- Restricting both coordinate charts preserves their PL
transition, including when either restricted source is empty.
See Hamilton p. 69 and derivation 258. -/
theorem restricted_transition_mem_piecewiseAffineGroupoid
    (c d : OpenPartialHomeomorph M E)
    (hcd : c.symm.trans d ∈ piecewiseAffineGroupoid E) (U V : Set M) :
    (c.restr U).symm.trans (d.restr V) ∈ piecewiseAffineGroupoid E := by
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  have hf := (mem_piecewiseAffineGroupoid_iff_forward _).mp hcd
  apply hf.mono ((c.restr U).symm.trans (d.restr V)).open_source
  intro x hx
  exact ⟨hx.1.1, hx.2.1⟩

/-- Two restricted chart domains meeting only in a controlled
open region use only the PL transition already certified on
that region. See Hamilton p. 69 and M76 derivation 258. -/
theorem restricted_transition_mem_of_overlap
    (c d : OpenPartialHomeomorph M E) {U V N : Set M}
    (hN : IsOpen N) (hUV : U ∩ V ⊆ N)
    (hcd : c.symm.trans (d.restr N) ∈ piecewiseAffineGroupoid E) :
    (c.restr U).symm.trans (d.restr V) ∈ piecewiseAffineGroupoid E := by
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  have hf := (mem_piecewiseAffineGroupoid_iff_forward _).mp hcd
  apply hf.mono ((c.restr U).symm.trans (d.restr V)).open_source
  intro x hx
  refine ⟨hx.1.1, hx.2.1, ?_⟩
  rw [hN.interior_eq]
  exact hUV ⟨interior_subset hx.1.2, interior_subset hx.2.2⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonIndexOneDomainCharts
section
/-!
# Full halfspace charts for the actual complementary domain

The regular-closed identity supplies both sides at a frontier point.
An actual ambient surface chart then identifies one entire half-cube
with the domain. See Hamilton 1976, pp.67--68 and M76 derivation338.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V" => ((ℝ × ℝ) × ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- A complete frontier-plane chart of a regular closed region has
exactly one inside halfspace. No prior domain or local-flatness premise
is used. See the final side-selection paragraph of derivation338. -/
theorem halfspace_of_regular_closed_frontier_chart {X : Type*} [TopologicalSpace X]
    {R : Set X} (hR : IsClosed R) (hreg : closure (interior R) = R)
    {p : X} (hp : p ∈ frontier R) (H : OpenPartialHomeomorph X V)
    (hpH : p ∈ H.source) (hT : H.target = interior (CoordinateHalfBoxes.box 1))
    (hfront : ∀ x ∈ H.source, x ∈ frontier R ↔ (H x).2 = 0) :
    (∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).2) ∨
      (∀ x ∈ H.source, x ∈ R ↔ (H x).2 ≤ 0) := by
  let P : Set V := H.target ∩ (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' Ioi 0
  let N : Set V := H.target ∩ (LinearMap.snd ℝ (ℝ × ℝ) ℝ) ⁻¹' Iio 0
  have hcv : Convex ℝ H.target := by
    rw [hT, CoordinateHalfBoxes.box_eq_closedBall]
    exact (convex_closedBall (0 : V) 1).interior
  have hP : IsPreconnected (H.symm '' P) :=
    (hcv.inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ))).isPreconnected.image H.symm
        (H.continuousOn_symm.mono inter_subset_left)
  have hN : IsPreconnected (H.symm '' N) :=
    (hcv.inter ((convex_Iio (0 : ℝ)).linear_preimage
      (LinearMap.snd ℝ (ℝ × ℝ) ℝ))).isPreconnected.image H.symm
        (H.continuousOn_symm.mono inter_subset_left)
  have hPmem (x : X) (hx : x ∈ H.source) :
      x ∈ H.symm '' P ↔ 0 < (H x).2 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have hNmem (x : X) (hx : x ∈ H.source) :
      x ∈ H.symm '' N ↔ (H x).2 < 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [H.right_inv hy.1]
      exact hy.2
    · intro ht
      exact ⟨H x, ⟨H.map_source hx, ht⟩, H.left_inv hx⟩
  have hcover : H.source \ frontier R = (H.symm '' P) ∪ (H.symm '' N) := by
    ext x
    constructor
    · rintro ⟨hx, hxf⟩
      have hne : (H x).2 ≠ 0 := fun heq => hxf ((hfront x hx).mpr heq)
      rcases lt_or_gt_of_ne hne with ht | ht
      · exact Or.inr ((hNmem x hx).mpr ht)
      · exact Or.inl ((hPmem x hx).mpr ht)
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (hfront (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_gt hy.2) heq
      · refine ⟨H.map_target hy.1, ?_⟩
        intro hf
        have heq := (hfront (H.symm y) (H.map_target hy.1)).mp hf
        rw [H.right_inv hy.1] at heq
        exact (ne_of_lt hy.2) heq
  have hzero (x : X) (hx : x ∈ H.source) (ht : (H x).2 = 0) : x ∈ R :=
    hR.frontier_subset ((hfront x hx).mpr ht)
  rcases hR.local_complementary_sides hreg hp H.open_source hpH hP hN hcover with h | h
  · left
    intro x hx
    constructor
    · intro hxR
      by_contra hn
      exact h.2 ((hNmem x hx).mpr (lt_of_not_ge hn)) hxR
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq.symm
      · exact interior_subset (h.1 ((hPmem x hx).mpr hlt))
  · right
    intro x hx
    constructor
    · intro hxR
      by_contra hn
      exact h.2 ((hPmem x hx).mpr (lt_of_not_ge hn)) hxR
    · intro ht
      rcases eq_or_lt_of_le ht with heq | hlt
      · exact hzero x hx heq
      · exact interior_subset (h.1 ((hNmem x hx).mpr hlt))

/-- A regular closed region whose complete frontier has actual local
finite PL disk neighborhoods is a domain in the fixed standard atlas.
The surface chart and the choice of inside halfspace are both derived.
The marked complementary frontier supplies these neighborhoods in
derivation338, before the named proper Dehn disk is used. -/
theorem plDomain_of_regular_closed_local_ball_pairs
    {R : Set V3} (hR : IsClosed R) (hreg : closure (interior R) = R)
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hKs : K.space = frontier R)
    (hlocal : ∀ x : K.space, ∃ d q : Set V3,
      IsFinitePLBallPair (ℝ × ℝ) d q ∧ d ⊆ K.space ∧ (x : V3) ∈ d \ q ∧
        IsOpen ((Subtype.val : K.space → V3) ⁻¹' (d \ q))) :
    PLDomain (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) R := by
  classical
  refine ⟨fun x => ⟨(), mem_univ x⟩, ?_, hR, ?_⟩
  · intro i j
    exact (Homeomorph.refl V3).toOpenPartialHomeomorph.self_transition_mem_piecewiseAffineGroupoid
  · intro x hx
    obtain ⟨H, hxH, hHx, hHt, hHPL, _, hHS⟩ :=
      exists_surface_chart_of_local_ball_pairs (by simp) K hK hlocal (hKs.symm ▸ hx)
    have hfront : ∀ y ∈ H.source, y ∈ frontier R ↔ (H y).2 = 0 := by
      simpa only [hKs] using hHS
    let c : V3 ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp)
    let B := H.transHomeomorph c.symm.toHomeomorph
    have hBPL : B ∈ piecewiseAffineGroupoid V3 := by
      apply (mem_piecewiseAffineGroupoid_iff_forward B).mpr
      have h := (locallyPiecewiseAffineOn_affine
        c.symm.toContinuousAffineEquiv.toContinuousAffineMap isOpen_univ).comp hHPL
      change LocallyPiecewiseAffineOn (fun y => c.symm (H y)) H.source
      simpa only [preimage_univ, inter_univ, Function.comp_def,
        ContinuousLinearEquiv.coe_toContinuousAffineEquiv,
        ContinuousAffineEquiv.coe_toContinuousAffineMap] using h
    let ell : V3 →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.comp
        c.toContinuousAffineEquiv.toContinuousAffineMap
    have hell (y : V3) : ell (B y) = (H y).2 := by
      change (c (c.symm (H y))).2 = (H y).2
      rw [c.apply_symm_apply]
    have hw : ell.contLinear (c.symm ((0 : ℝ × ℝ), 1)) = 1 := by
      change (c (c.symm ((0 : ℝ × ℝ), 1))).2 = 1
      rw [c.apply_symm_apply]
    have hxB : x ∈ B.source := hxH
    have hzero : ell (B x) = 0 := by rw [hell, hHx]; rfl
    have hcompat (i : Unit) :
        (Homeomorph.refl V3).toOpenPartialHomeomorph.symm.trans B ∈
          piecewiseAffineGroupoid V3 := by
      exact (piecewiseAffineGroupoid V3).trans (piecewiseAffineGroupoid V3).id_mem hBPL
    rcases halfspace_of_regular_closed_frontier_chart hR hreg hx H hxH hHt hfront with h | h
    · refine ⟨ell, c.symm ((0 : ℝ × ℝ), 1), B, hw, hxB, hzero, hcompat, ?_⟩
      intro y hy
      rw [hell]
      exact h y hy
    · refine ⟨-ell, -(c.symm ((0 : ℝ × ℝ), 1)), B, ?_, hxB, ?_, hcompat, ?_⟩
      · change - (ell.contLinear (- (c.symm ((0 : ℝ × ℝ), 1)))) = 1
        rw [map_neg, neg_neg, hw]
      · change -ell (B x) = 0
        rw [hzero, neg_zero]
      · intro y hy
        change y ∈ R ↔ 0 ≤ -ell (B y)
        rw [hell, neg_nonneg]
        exact h y hy

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Affine.Mathlib.FiniteConvexDomain
section
/-!
# Standard PL domains from actual finite convex bodies

At each frontier point one of two distinct actual frontier poles is
avoided. The complete finite convex-frontier disk construction then
supplies every local chart premise. See rigidity038, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

local notation "V3" => (Fin 3 → ℝ)

/-- An actual finite compact convex three-body with two distinct
frontier points constructs its standard PLDomain. The whole local
disk patches are derived from the same frontier complex. See038. -/
theorem plDomain_convex_of_frontier_points
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite) {C : Set V3}
    (hC : IsCompact C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hKC : K.space = C) {p q : V3} (hp : p ∈ frontier C)
    (hq : q ∈ frontier C) (hpq : p ≠ q) :
    PoincareMT.M76.PLDomain
      (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph) C := by
  let J := K.frontierSubcomplex C
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite C hK
  have hJS : J.space = frontier C :=
    K.frontierSubcomplex_space hC.isClosed hcv hne hKC
  have hpatch (x : frontier C) : ∃ d r : Set V3,
      IsFinitePLBallPair (ℝ × ℝ) d r ∧ d ⊆ frontier C ∧ (x : V3) ∈ d \ r ∧
        IsOpen ((Subtype.val : frontier C → V3) ⁻¹' (d \ r)) := by
    have hpole : ∃ y : frontier C, (y : V3) ≠ (x : V3) := by
      by_cases hpx : p = (x : V3)
      · exact ⟨⟨q, hq⟩, fun h => hpq (hpx.trans h.symm)⟩
      · exact ⟨⟨p, hp⟩, hpx⟩
    obtain ⟨y, hy⟩ := hpole
    obtain ⟨d, r, hd, hds, hxd, _, hopen⟩ :=
      J.exists_convex_frontier_disk_of_compact_with_open_interior hJ hC hcv hne hJS
        (F := ℝ × ℝ) (by simp [Module.finrank_prod]) y isCompact_singleton
        (singleton_subset_iff.mpr x.property) (by simpa only [mem_singleton_iff] using hy)
    exact ⟨d, r, hd, hds, hxd (mem_singleton _), hopen⟩
  have hreg : closure (interior C) = C := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne, hC.isClosed.closure_eq]
  apply PoincareMT.M76.HamiltonIndexOne.plDomain_of_regular_closed_local_ball_pairs
    hC.isClosed hreg J hJ hJS
  rw [hJS]
  exact hpatch

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.ParameterPrismDomain
section
/-!
# The actual fixed three-dimensional parameter prism

Its entire finite body and frontier give the standard PLDomain used
only inside the parameter-space correction. No original-X ambient
dimension is assumed. See rigidity038, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

/-- Fixed affine coordinates for the actual parameter space.
This equivalence is never applied to the original ambient X. -/
noncomputable def originalParameterPrismCoordinates : E ≃ᴬ[ℝ] V3 :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    E ≃L[ℝ] V3).toContinuousAffineEquiv

/-- The complete fixed prism is a finite PL ball with its entire
lateral cylinder and both whole outer caps as boundary. See038. -/
theorem originalParameterPrism_ballPair :
    IsFinitePLBallPair E (D ×ˢ I)
      ((Q ×ˢ I) ∪ (D ×ˢ ({(-1 : ℝ), 1} : Set ℝ))) :=
  (isFinitePLBallPair_unit_cube (ι := Fin 2)).prod (isFinitePLBallPair_Icc (by norm_num))

/-- The whole parameter prism has its actual finite carrier. See038. -/
theorem exists_finite_originalParameterPrism :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = D ×ˢ I := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
    originalParameterPrism_ballPair
  exact ⟨K, hK, hKS⟩

/-- The whole frontier is the complete lateral cylinder and both
outer caps, including all their intersections. See038. -/
theorem originalParameterPrism_frontier :
    frontier (D ×ˢ I) = (Q ×ˢ I) ∪ (D ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) := by
  rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
    frontier_closedBall _ one_ne_zero, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    union_comm]

/-- The actual finite prism constructs all standard halfspace charts
in its fixed affine three-coordinates. See rigidity038, section1. -/
theorem plDomain_originalParameterPrism :
    PLDomain (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph)
      (originalParameterPrismCoordinates '' (D ×ˢ I)) := by
  classical
  let c := originalParameterPrismCoordinates
  obtain ⟨K, hK, hKS⟩ := exists_finite_originalParameterPrism
  have hcK : K.AffineOnFaces c := K.affineOnFaces_affine c.toContinuousAffineMap
  let J := hcK.embeddedImage c.injective.injOn
  have hJ : J.faces.Finite := hcK.embeddedImage_finite _ hK
  have hJS : J.space = c '' (D ×ˢ I) := by rw [hcK.embeddedImage_space, hKS]
  have hcompact : IsCompact (c '' (D ×ˢ I)) :=
    ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc).image c.continuous
  have hcv : Convex ℝ (c '' (D ×ˢ I)) :=
    ((convex_closedBall (0 : V2) 1).prod (convex_Icc (-1 : ℝ) 1)).affine_image
      c.toAffineEquiv.toAffineMap
  have hzero : ((0 : V2), (0 : ℝ)) ∈ interior (D ×ˢ I) := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by norm_num⟩
  have hne : (interior (c '' (D ×ˢ I))).Nonempty := by
    change (interior (c.toHomeomorph '' (D ×ˢ I))).Nonempty
    rw [← c.toHomeomorph.image_interior]
    exact ⟨c (0, 0), mem_image_of_mem c hzero⟩
  have hfront (t : ℝ) (ht : t = -1 ∨ t = 1) :
      c ((0 : V2), t) ∈ frontier (c '' (D ×ˢ I)) := by
    change c.toHomeomorph ((0 : V2), t) ∈ frontier (c.toHomeomorph '' (D ×ˢ I))
    rw [← c.toHomeomorph.image_frontier, originalParameterPrism_frontier]
    apply mem_image_of_mem
    exact Or.inr ⟨mem_closedBall_self zero_le_one, ht⟩
  apply J.plDomain_convex_of_frontier_points hJ hcompact hcv hne hJS
    (hfront (-1) (Or.inl rfl)) (hfront 1 (Or.inr rfl))
  intro heq
  have h := congrArg (fun x : E => x.2) (c.injective heq)
  norm_num at h

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.CubePrismBoundary
section
/-!
# Complete finite carriers for a cube prism and its boundary

The entire lateral cylinder and both closed caps form the exact
frontier. The finite sphere source is constructed by its own cube
frontier subcomplex. See rigidity042, sections1 and4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The entire parameter boundary with both whole caps retained. -/
def cubePrismBoundary (a b : ℝ) : Set E :=
  (Q ×ˢ Icc a b) ∪ (D ×ˢ ({a, b} : Set ℝ))

/-- The actual prism is a finite PL ball with the whole stated
boundary, including every rim corner. See rigidity042, section1. -/
theorem isFinitePLBallPair_cubePrism {a b : ℝ} (hab : a < b) :
    IsFinitePLBallPair E (D ×ˢ Icc a b) (cubePrismBoundary a b) :=
  (isFinitePLBallPair_unit_cube (ι := Fin 2)).prod (isFinitePLBallPair_Icc hab)

/-- The specified complete parameter boundary is the literal
ambient frontier of the closed prism. See rigidity042, section1. -/
theorem frontier_cubePrism {a b : ℝ} (hab : a ≤ b) :
    frontier (D ×ˢ Icc a b) = cubePrismBoundary a b := by
  rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
    frontier_closedBall _ one_ne_zero, frontier_Icc hab, union_comm]
  rfl

/-- Construct an exact finite triangulation of the entire prism
frontier from the actual convex body. See rigidity042, section1. -/
theorem exists_finite_cubePrismBoundary {a b : ℝ} (hab : a < b) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = cubePrismBoundary a b := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_cubePrism hab
  have hne : (interior (D ×ˢ Icc a b)).Nonempty := by
    refine ⟨(0, (a + b) / 2), ?_⟩
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by linarith, by linarith⟩
  refine ⟨K.frontierSubcomplex (D ×ˢ Icc a b),
    K.frontierSubcomplex_finite _ hK, ?_⟩
  rw [K.frontierSubcomplex_space (isClosed_closedBall.prod isClosed_Icc)
    ((convex_closedBall _ _).prod (convex_Icc a b)) hne hKS,
    frontier_cubePrism hab.le]

/-- Every complete parameter cap has its own actual finite
carrier by affine insertion of its fixed time. See042, section1. -/
theorem exists_finite_cubePrismCap (t : ℝ) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.space = D ×ˢ ({t} : Set ℝ) := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJD, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  let A : V2 →ᴬ[ℝ] E :=
    (ContinuousAffineMap.id ℝ V2).prod (ContinuousAffineMap.const ℝ V2 t)
  have hA : J.AffineOnFaces A := J.affineOnFaces_affine A
  have hi : InjOn A J.space := by
    intro x _ y _ heq
    exact congrArg (fun z : E => z.1) heq
  refine ⟨hA.embeddedImage hi, hA.embeddedImage_finite hi hJ, ?_⟩
  rw [hA.embeddedImage_space hi, hJD]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · intro hz
    exact ⟨z.1, hz.1, Prod.ext rfl (show t = z.2 from hz.2.symm)⟩

/-- The entire literal cube sphere has a finite triangulation.
It is not obtained by assuming a linear map preserves norms. See042. -/
theorem exists_finite_unitCubeSphere {ι : Type*} [Fintype ι] :
    ∃ K : SimplicialComplex ℝ (ι → ℝ),
      K.faces.Finite ∧ K.space = sphere (0 : ι → ℝ) 1 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := ι)
  refine ⟨K.frontierSubcomplex (closedBall (0 : ι → ℝ) 1),
    K.frontierSubcomplex_finite _ hK, ?_⟩
  rw [K.frontierSubcomplex_space isClosed_closedBall (convex_closedBall _ _)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
    frontier_closedBall _ one_ne_zero]

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Levels.Mathlib.SquareRimZeroHeight
section
/-!
# A bounded finite PL height with the entire square rim as zero set

The actual finite square and whole cube-sphere triangulations feed
the checked full-subpolyhedron zero-set construction. All edges,
corners and interior source points retain the exact equivalence.
See Dehn derivation 026, section 4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- Construct the actual finite PL source height, bounded by one
half and zero precisely on the whole square rim. See Dehn026. -/
theorem exists_finitePL_square_rim_height :
    ∃ h : V2 → ℝ, FinitePiecewiseAffineOn h D ∧
      ∀ x ∈ D, h x ∈ Icc (0 : ℝ) (1 / 2) ∧ (h x = 0 ↔ x ∈ Q) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨J, hJ, hJQ⟩ := exists_finite_unitCubeSphere (ι := Fin 2)
  obtain ⟨h, hPL, hh⟩ := K.exists_finitePL_subpolyhedron_zero_set J hK hJ
    (hJQ.subset.trans (sphere_subset_closedBall.trans hKD.symm.subset))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨h, hKD ▸ hPL, ?_⟩
  intro x hx
  have hbound := hh x (hKD.symm.subset hx)
  simpa only [hJQ] using hbound

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineInterpolationBound
section
/-!
# Error bounds for affine vertex interpolation

The value of an affine interpolant is a convex combination of
its vertex values. A uniform bound relative to one reference
value therefore controls the interpolation error. See Hudson
1969, pp. 15--19, Hamilton 1976, pp. 67--68 and M76 derivation 87.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- A bound on all vertex distances to a fixed reference value
bounds every interpolated value on that face. The bound may be
chosen separately for each evaluation point. See Hudson
pp. 15--19 and M76 derivation 87. -/
theorem AffineOnFaces.norm_sub_le_of_vertex_bound (hf : K.AffineOnFaces f)
    {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ convexHull ℝ (s : Set E))
    (z : F) {B : ℝ} (hB : ∀ v ∈ s, ‖f v - z‖ ≤ B) : ‖f x - z‖ ≤ B := by
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨w, hw, hsum, hval⟩ := Finset.mem_convexHull'.mp hx
  have hmap := Finset.map_affineCombination (s := s) id w hsum a.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply] at hmap
  rw [hval] at hmap
  change a x = ∑ v ∈ s, w v • a v at hmap
  have hfx : f x = ∑ v ∈ s, w v • f v := by
    rw [ha hx, hmap]
    apply Finset.sum_congr rfl
    intro v hv
    rw [ha (subset_convexHull ℝ _ hv)]
  have he : f x - z = ∑ v ∈ s, w v • (f v - z) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul, hfx]
  rw [he]
  calc
    ‖∑ v ∈ s, w v • (f v - z)‖ ≤ ∑ v ∈ s, ‖w v • (f v - z)‖ := norm_sum_le _ _
    _ = ∑ v ∈ s, w v * ‖f v - z‖ := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw v hv)]
    _ ≤ ∑ v ∈ s, w v * B :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hB v hv) (hw v hv)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RelativeFinitePLApproximation
section
/-!
# Relative finite PL approximation in a coordinate region

Fine subdivisions aligned with the prescribed PL subpolyhedron
allow interpolation of the original continuous vertex values.
The approximant keeps that whole subpolyhedron pointwise. In an
open target, the complete straight homotopy remains in the same
coordinate region. See Hudson 1969, pp. 15--19, the disk-map
approximation in Hatcher's 3-manifold notes, Theorem 3.1, p. 45,
and M76 derivation 270. No target-atlas gluing is asserted here.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous map on a finite carrier has arbitrarily close
finite PL approximants fixing its prescribed PL subpolyhedron.
The same actual subdivision and original vertex values are
retained. See Hudson pp. 15--19, Hatcher Theorem 3.1, p. 45
and M76 derivation 270. -/
theorem exists_relative_finitePL_approximation
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : ContinuousOn f K.space) {S : Set E}
    (hSK : S ⊆ K.space) (hfS : FinitePiecewiseAffineOn f S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (R : SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧ R.AffineOnFaces g ∧
      EqOn g f R.vertices ∧ EqOn g f S ∧
      ∀ x ∈ K.space, ‖g x - f x‖ < ε := by
  classical
  have huc := (K.isCompact_space_of_finite hK).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδf⟩ := (Metric.uniformContinuousOn_iff.mp huc) (ε / 2) (half_pos hε)
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, hLN, hLd⟩ :=
    K.exists_finite_subdivision_mesh hK hN (half_pos hδ)
  obtain ⟨J, hJ, hJS, hfJ⟩ := hfS
  let : Fintype J.faces := hJ.fintype
  choose H hH using fun t : J.faces =>
    t.val.exists_affine_halfspaces_convexHull (J.indep t.property)
  let Htotal := Finset.univ.biUnion H
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.exists_subdivision_respectsAffineHyperplanes hL hLN Htotal
  have hRK : R.IsSubdivision K := hRL.trans hLK
  have hRd (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ δ / 2 := by
    obtain ⟨t, ht, hst⟩ := hRL.face_subset s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hLd t ht)
  obtain ⟨g, hg, hgv⟩ := R.exists_affineOnFaces_eqOn_vertices f
  have hverts (s : Finset E) (hs : s ∈ R.faces) : (s : Set E) ⊆ R.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  refine ⟨g, R, hR, hRK, hg, hgv, ?_, ?_⟩
  · intro x hx
    have hxR : x ∈ R.space := hRK.space_eq.symm ▸ hSK hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hJS.symm ▸ hx)
    let i : J.faces := ⟨t, ht⟩
    have hHi : ∀ A ∈ H i, R.RespectsAffineHyperplane A := fun A hA =>
      hRH A (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩)
    have hxH : ∀ A ∈ H i, A x ≤ 0 := by
      change x ∈ {y | ∀ A ∈ H i, A y ≤ 0}
      rw [← hH i]
      exact hxt
    obtain ⟨s, hs, hxs, hsH⟩ := R.exists_face_in_halfspaces (H i) hHi hxR hxH
    have hst : (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro v hv
      rw [hH i]
      exact hsH v hv
    obtain ⟨a, ha⟩ := hg s hs
    obtain ⟨b, hb⟩ := hfJ t ht
    have hab : EqOn a.toAffineMap b.toAffineMap (s : Set E) := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ hv)).symm.trans
        ((hgv (hverts s hs hv)).trans (hb (hst hv)))
    have hxold : x ∈ convexHull ℝ (t : Set E) :=
      convexHull_min hst (convex_convexHull ℝ _) hxs
    exact (ha hxs).trans
      ((AffineMap.eqOn_affineSpan hab (convexHull_subset_affineSpan _ hxs)).trans
        (hb hxold).symm)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hRK.space_eq.symm ▸ hx)
    apply lt_of_le_of_lt (hg.norm_sub_le_of_vertex_bound hs hxs (f x) ?_)
      (half_lt_self hε)
    intro v hv
    have hvR := hverts s hs hv
    have hvK : v ∈ K.space := hRK.space_eq ▸ R.vertices_subset_space hvR
    have hdist : dist v x < δ :=
      ((dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
        (subset_convexHull ℝ _ hv) hxs).trans (hRd s hs)).trans_lt (half_lt_self hδ)
    rw [hgv hvR]
    exact (show ‖f v - f x‖ < ε / 2 from
      by simpa only [dist_eq_norm] using hδf v hvK x hx hdist).le

/-- A continuous map into an open coordinate region admits a
finite PL approximation fixed on the prescribed PL subpolyhedron,
with every complete straight interpolation segment still inside
that same region. See Hatcher Theorem 3.1, p. 45, Hudson
pp. 15--19 and M76 derivation 270. -/
theorem exists_relative_finitePL_approximation_in_open
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : ContinuousOn f K.space) {S : Set E}
    (hSK : S ⊆ K.space) (hfS : FinitePiecewiseAffineOn f S)
    {W : Set F} (hW : IsOpen W) (hfW : MapsTo f K.space W) :
    ∃ g : E → F, FinitePiecewiseAffineOn g K.space ∧ EqOn g f S ∧
      ∀ x ∈ K.space, segment ℝ (f x) (g x) ⊆ W := by
  have himage : IsCompact (f '' K.space) :=
    (K.isCompact_space_of_finite hK).image_of_continuousOn hf
  have hsub : f '' K.space ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨ρ, hρ, hρW⟩ := himage.exists_thickening_subset_open hW hsub
  obtain ⟨g, R, hR, hRK, hg, _, hgS, herr⟩ :=
    K.exists_relative_finitePL_approximation hK hf hSK hfS hρ
  refine ⟨g, ⟨R, hR, hRK.space_eq, hg⟩, hgS, ?_⟩
  intro x hx
  have hsegment : segment ℝ (f x) (g x) ⊆ ball (f x) ρ :=
    (convex_ball (f x) ρ).segment_subset (mem_ball_self hρ)
      (by simpa only [mem_ball, dist_eq_norm] using herr x hx)
  intro y hy
  exact hρW (mem_thickening_iff.mpr ⟨f x, mem_image_of_mem f hx, hsegment hy⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.RelativePolyhedronApproximation
section
/-!
# Relative PL approximation into a finite polyhedron

Approximate in an actual ambient neighborhood and compose with
its finite PL retraction. The retracted straight homotopy stays
in the complete original target and fixes all prescribed PL
data. This supplies relative PL disk maps, without an embedding
conclusion. See Hudson 1969, pp. 15--19, Hatcher's 3-manifold
notes, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A continuous map between actual finite polyhedra is
homotopic, relative to any prescribed finite PL subpolyhedron,
to a finite PL map into the same complete target. The homotopy
retains the original domain and target at every time. See
Hudson pp. 15--19, Hatcher Theorem 3.1, p. 45 and derivation 270. -/
theorem exists_relative_finitePL_map_to_polyhedron
    (K : SimplicialComplex ℝ E) (J : SimplicialComplex ℝ F)
    (hK : K.faces.Finite) (hJ : J.faces.Finite)
    {f : E → F} (hf : ContinuousOn f K.space) (hfJ : MapsTo f K.space J.space)
    {S : Set E} (hSK : S ⊆ K.space) (hfS : FinitePiecewiseAffineOn f S) :
    ∃ g : E → F, FinitePiecewiseAffineOn g K.space ∧ EqOn g f S ∧
      MapsTo g K.space J.space ∧
      ∃ H : C(I × K.space, F), (∀ z, H z ∈ J.space) ∧
        (∀ x : K.space, H (0, x) = f x) ∧
        (∀ x : K.space, H (1, x) = g x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ S → H (t, x) = f x := by
  obtain ⟨N, r, hN, hJN, _, hr, hrJ, hrfix⟩ :=
    J.exists_finitePL_neighborhood_retraction hJ isOpen_univ (subset_univ _)
  obtain ⟨a, ha, haS, hsegment⟩ := K.exists_relative_finitePL_approximation_in_open
    hK hf hSK hfS isOpen_interior (fun _ hx => hJN (hfJ hx))
  have haN : MapsTo a K.space N.space := fun x hx =>
    interior_subset (hsegment x hx (right_mem_segment ℝ (f x) (a x)))
  let g := r ∘ a
  have hg : FinitePiecewiseAffineOn g K.space :=
    (hr.finitePiecewiseAffineOn hN).comp ha haN
  have hgS : EqOn g f S := by
    intro x hx
    change r (a x) = f x
    rw [haS hx]
    exact hrfix (hfJ (hSK hx))
  let B : I × K.space → F := fun z =>
    (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • a z.2
  have ht : Continuous (fun z : I × K.space => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hfc : Continuous (fun z : I × K.space => f z.2) :=
    (hf.comp_continuous continuous_subtype_val (fun x => x.property)).comp continuous_snd
  have hac : Continuous (fun z : I × K.space => a z.2) :=
    (ha.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)).comp
      continuous_snd
  have hB : Continuous B := ((continuous_const.sub ht).smul hfc).add (ht.smul hac)
  have hBN (z : I × K.space) : B z ∈ N.space := by
    apply interior_subset
    apply hsegment z.2 z.2.property
    exact ⟨1 - (z.1 : ℝ), (z.1 : ℝ), sub_nonneg.mpr z.1.property.2,
      z.1.property.1, sub_add_cancel 1 (z.1 : ℝ), rfl⟩
  let H : C(I × K.space, F) :=
    ⟨r ∘ B, (hr.continuousOn hN).comp_continuous hB hBN⟩
  refine ⟨g, hg, hgS, hrJ.comp haN, H, fun z => hrJ (hBN z), ?_, ?_, ?_⟩
  · intro x
    change r ((1 - (0 : ℝ)) • f x + 0 • a x) = f x
    simpa only [sub_zero, one_smul, zero_smul, add_zero, id_eq] using hrfix (hfJ x.property)
  · intro x
    change r ((1 - (1 : ℝ)) • f x + 1 • a x) = r (a x)
    simp only [sub_self, zero_smul, one_smul, zero_add]
  · intro t x hx
    change r ((1 - (t : ℝ)) • f x + (t : ℝ) • a x) = f x
    rw [haS hx, ← add_smul, sub_add_cancel, one_smul]
    exact hrfix (hfJ x.property)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RelativeManifoldPLApproximation
section
/-!

# Relative PL approximation in the original manifold

Model a compact image by actual finite graph coordinates,
approximate relative to the complete prescribed PL data,
and return through the value-retaining carrier homeomorphism.
The same graph projections recover PL formulas in the original
atlas, and the whole homotopy stays in the chosen open region.
See Hudson 1969, pp. 15--19, Hamilton 1976, p. 69, Hatcher's
3-manifold notes, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

variable {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M]

/-- A continuous map from a finite polyhedron into an actual
PL atlas has a chartwise PL approximation relative to every
prescribed finite PL subpolyhedron. The complete homotopy
retains that original data and stays in the chosen open subset
of the original manifold. No embedding is asserted.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_relative_polyhedralPL_approximation
    (e : ι → OpenPartialHomeomorph M F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hLK : L.space ⊆ K.space) {f : E → M} (hf : ContinuousOn f K.space)
    (hfL : PolyhedralPLInCharts e f L.space)
    {W : Set M} (hW : IsOpen W) (hfW : MapsTo f K.space W) :
    ∃ q : E → M, PolyhedralPLInCharts e q K.space ∧ EqOn q f L.space ∧
      MapsTo q K.space W ∧
      ∃ R : C(I × K.space, M), (∀ z, R z ∈ W) ∧
        (∀ x : K.space, R (0, x) = f x) ∧
        (∀ x : K.space, R (1, x) = q x) ∧
        ∀ (t : I) (x : K.space), (x : E) ∈ L.space → R (t, x) = f x := by
  classical
  let A := f '' K.space
  have hA : IsCompact A := (K.isCompact_space_of_finite hK).image_of_continuousOn hf
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  obtain ⟨s, Fmap, C, J, H, _, hAC, hCW, hJ, hFc, hFPL, hH, hcharts⟩ :=
    exists_compact_PL_neighborhood_model e hcompat hcover hA hW hAW
  have hfC : MapsTo f K.space C := fun x hx =>
    interior_subset (hAC (mem_image_of_mem f hx))
  have hfJ : MapsTo (Fmap ∘ f) K.space J.space := by
    intro x hx
    rw [Function.comp_apply, ← hH ⟨f x, hfC hx⟩]
    exact (H ⟨f x, hfC hx⟩).property
  have hFfL : FinitePiecewiseAffineOn (Fmap ∘ f) L.space :=
    hfL.finitePiecewiseAffineOn_comp L hL hFPL
  obtain ⟨g, hg, hgfix, hgJ, T, hTJ, hT0, hT1, hTfix⟩ :=
    K.exists_relative_finitePL_map_to_polyhedron J hK hJ
      (hFc.comp_continuousOn hf) hfJ hLK hFfL
  let q : E → M := fun x => if hx : x ∈ K.space then
    (H.symm ⟨g x, hgJ hx⟩ : M) else f x
  have hq (x : E) (hx : x ∈ K.space) :
      q x = (H.symm ⟨g x, hgJ hx⟩ : M) := by
    dsimp only [q]
    rw [dif_pos hx]
  have hgc : Continuous (fun x : K.space => (⟨g x, hgJ x.property⟩ : J.space)) :=
    (hg.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property)).subtype_mk _
  have hqc : ContinuousOn q K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (H.symm.continuous.comp hgc)).congr
      (fun x => (hq x x.property).symm)
  have hqC : MapsTo q K.space C := by
    intro x hx
    rw [hq x hx]
    exact (H.symm ⟨g x, hgJ hx⟩).property
  have hFq : EqOn (Fmap ∘ q) g K.space := by
    intro x hx
    change Fmap (q x) = g x
    rw [hq x hx]
    exact (hH (H.symm ⟨g x, hgJ hx⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨g x, hgJ hx⟩))
  have hqPL : PolyhedralPLInCharts e q K.space :=
    polyhedralPLInCharts_of_affine_projections e Fmap C hcharts K hK hqc hqC hg hFq
  have hHinv (x : E) (hx : x ∈ K.space) (z : J.space)
      (hz : (z : s → ℝ × F) = Fmap (f x)) : (H.symm z : M) = f x := by
    have hzH : z = H ⟨f x, hfC hx⟩ :=
      Subtype.ext (hz.trans (hH ⟨f x, hfC hx⟩).symm)
    rw [hzH, H.symm_apply_apply]
  let R : C(I × K.space, M) :=
    ⟨fun z => (H.symm ⟨T z, hTJ z⟩ : M),
      continuous_subtype_val.comp (H.symm.continuous.comp
        (T.continuous.subtype_mk hTJ))⟩
  refine ⟨q, hqPL, ?_, fun x hx => hCW (hqC hx), R, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hq x (hLK hx)]
    exact hHinv x (hLK hx) ⟨g x, hgJ (hLK hx)⟩ (hgfix hx)
  · intro z
    exact hCW (H.symm ⟨T z, hTJ z⟩).property
  · intro x
    exact hHinv x x.property ⟨T (0, x), hTJ (0, x)⟩ (hT0 x)
  · intro x
    change (H.symm ⟨T (1, x), hTJ (1, x)⟩ : M) = q x
    rw [hq x x.property]
    apply congrArg (fun z : J.space => (H.symm z : M))
    exact Subtype.ext (hT1 x)
  · intro t x hx
    exact hHinv x x.property ⟨T (t, x), hTJ (t, x)⟩ (hTfix t x hx)

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.SimplyConnectedDiskExtension
section
/-!
# Actual continuous disks in simply connected subsets

An endpoint-fixed path homotopy descends through the circle
quotient. The existing radial quotient extension then fills
the complete original circle map by a continuous closed disk.
For a simply connected subset, the entire disk stays in that
same subset and has compact image. See Hamilton 1976, Lemma 2,
pp. 64--66, Hatcher's 3-manifold notes, Theorem 3.1, pp. 45--48,
and M76 derivation 270. No embedding or PL disk is asserted.
-/

set_option autoImplicit false

open Set Metric unitInterval

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y]

/-- Every continuous map from the additive unit circle to a
simply connected space is nullhomotopic. The homotopy descends
through the actual interval endpoint quotient. See Hatcher
Theorem 3.1, pp. 45--48 and M76 derivation 270. -/
theorem nullhomotopic_addCircle (f : C(UnitAddCircle, Y)) : f.Nullhomotopic := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let p : Path (f 0) (f 0) :=
    { toFun := fun s => f ((s : ℝ) : UnitAddCircle)
      continuous_toFun := f.continuous.comp
        ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)
      source' := by simp
      target' := by
        change f ((1 : ℝ) : UnitAddCircle) = f 0
        rw [AddCircle.coe_period] }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl (f 0))
  let F : C(I, C(I, Y)) :=
    (H.toHomotopy.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  let F' : C(ℝ, C(I, Y)) := F.IccExtend zero_le_one
  have hF' (s : I) : F' (s : ℝ) = F s :=
    Set.IccExtend_of_mem zero_le_one F s.property
  have hends : F' 0 = F' 1 := by
    change F' ((0 : I) : ℝ) = F' ((1 : I) : ℝ)
    rw [hF', hF']
    ext t
    exact (H.source t).trans (H.target t).symm
  let L : C(UnitAddCircle, C(I, Y)) :=
    ⟨AddCircle.liftIco 1 0 F',
      AddCircle.liftIco_zero_continuous hends F'.continuous.continuousOn⟩
  have hL (s : ℝ) (hs : s ∈ Ico 0 1) (t : I) :
      L (s : UnitAddCircle) t = H (t, ⟨s, hs.1, hs.2.le⟩) := by
    change AddCircle.liftIco 1 0 F' (s : UnitAddCircle) t = _
    rw [AddCircle.liftIco_zero_coe_apply hs]
    exact congrArg (fun g : C(I, Y) => g t) (hF' ⟨s, hs.1, hs.2.le⟩)
  have hrep (x : UnitAddCircle) : ∃ s ∈ Ico (0 : ℝ) 1, (s : UnitAddCircle) = x := by
    have hx : x ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 (0 + 1 : ℝ) :=
      (AddCircle.coe_image_Ico_eq (1 : ℝ) 0).symm ▸ mem_univ x
    simpa only [zero_add, mem_image] using hx
  refine ⟨f 0, ⟨{
    toContinuousMap := L.uncurry.comp ⟨Prod.swap, continuous_swap⟩
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨s, hs, rfl⟩ := hrep x
    change L (s : UnitAddCircle) 0 = f (s : UnitAddCircle)
    rw [hL s hs]
    exact H.toHomotopy.apply_zero ⟨s, hs.1, hs.2.le⟩
  · intro x
    obtain ⟨s, hs, rfl⟩ := hrep x
    change L (s : UnitAddCircle) 1 = f 0
    rw [hL s hs]
    exact H.toHomotopy.apply_one ⟨s, hs.1, hs.2.le⟩

/-- Every continuous map from the complex unit circle to a
simply connected target is nullhomotopic. See the continuous
disk input to Hatcher Theorem 3.1 and M76 derivation 270. -/
theorem nullhomotopic_circle (f : C(Circle, Y)) : f.Nullhomotopic := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let ec : C(UnitAddCircle, Circle) := ⟨e, e.continuous⟩
  let ei : C(Circle, UnitAddCircle) := ⟨e.symm, e.symm.continuous⟩
  have h := (f.comp ec).nullhomotopic_addCircle.comp_left ei
  have he : (f.comp ec).comp ei = f := by
    ext x
    exact congrArg f (e.apply_symm_apply x)
  rwa [he] at h

/-- A circle map into a simply connected target extends over
the actual complex closed unit disk, keeping every original
boundary value. See Hatcher Theorem 3.1, pp. 45--48 and
M76 derivation 270. -/
theorem exists_closedDisk_extension_of_simplyConnected (f : C(Circle, Y)) :
    ∃ g : C(closedBall (0 : ℂ) 1, Y),
      ∀ x : Circle, g ⟨x, sphere_subset_closedBall x.property⟩ = f x :=
  f.nullhomotopic_circle.exists_closedBall_extension f

end ContinuousMap

/-- A continuous circle map in an actual simply connected
subset extends to a continuous closed disk in that same
subset with compact image and the complete original boundary
map. No separation assumption or embedded disk is required.
See Hamilton Lemma 2, Hatcher Theorem 3.1 and derivation 270. -/
theorem IsSimplyConnected.exists_circle_extension
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsSimplyConnected U)
    (f : C(Circle, X)) (hf : ∀ x, f x ∈ U) :
    ∃ g : C(closedBall (0 : ℂ) 1, X),
      (∀ x : Circle, g ⟨x, sphere_subset_closedBall x.property⟩ = f x) ∧
      range g ⊆ U ∧ IsCompact (range g) := by
  let : SimplyConnectedSpace U := hU
  let f' : C(Circle, U) := ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
  obtain ⟨G, hG⟩ := f'.exists_closedDisk_extension_of_simplyConnected
  let g : C(closedBall (0 : ℂ) 1, X) :=
    ⟨fun x => (G x : X), continuous_subtype_val.comp G.continuous⟩
  refine ⟨g, fun x => congrArg Subtype.val (hG x), ?_, isCompact_range g.continuous⟩
  rintro _ ⟨x, rfl⟩
  exact (G x).property
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.SimplyConnectedDiskPairExtension
section
/-!

# Continuous fillings of actual topological disk pairs

One compatible disk model identifies the complete original
boundary with the circle. Its simply connected filling returns
to the original disk with every prescribed boundary value.
See Hatcher's 3-manifold notes, Theorem 3.1, pp. 45--48,
Hamilton 1976, Lemma 2, pp. 64--66 and M76 derivation 270.
-/

set_option autoImplicit false

open Metric

namespace Set

/-- Every continuous boundary map of an actual topological
two-disk pair extends into a simply connected target, with
literal agreement on the complete original boundary.
See Hatcher Theorem 3.1 and M76 derivation 270. -/
theorem IsUnitBallPair.exists_continuous_disk_extension
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {S B : Set X}
    (hS : IsUnitBallPair ℂ S B) (f : C(B, Y)) :
    ∃ g : C(S, Y), ∀ x : B, g ⟨x, hS.1 x.property⟩ = f x := by
  obtain ⟨hBS, e, he⟩ := hS
  let a : B ≃ₜ Circle := e.restrictSubsets hBS sphere_subset_closedBall he
  obtain ⟨g, hg⟩ :=
    (f.comp ⟨a.symm, a.symm.continuous⟩).exists_closedDisk_extension_of_simplyConnected
  refine ⟨g.comp ⟨e, e.continuous⟩, ?_⟩
  intro x
  have hexa : e ⟨x, hBS x.property⟩ =
      ⟨a x, sphere_subset_closedBall (a x).property⟩ := Subtype.ext rfl
  change g (e ⟨x, hBS x.property⟩) = f x
  rw [hexa, hg]
  exact congrArg f (a.symm_apply_apply x)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolyhedralPLDiskExtension
section
/-!

# PL disk fillings with the complete original boundary

Fill the original boundary map in its actual simply connected
open region, then apply relative approximation in that same
region. The source is an actual finite polyhedral disk pair;
the round disk occurs only in the continuous filling step.
See Hamilton 1976, Lemma 2, pp. 64--66, Hatcher's 3-manifold
notes, Theorem 3.1, pp. 45--48 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- The actual chartwise PL property on a closed source
depends only on the original map's values on that whole
source. See Hudson 1969, pp. 15--19 and derivation 270. -/
theorem PolyhedralPLInCharts.congr
    {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M F} {f g : E → M} {S : Set E}
    (hf : PolyhedralPLInCharts e f S) (hfg : EqOn f g S) :
    PolyhedralPLInCharts e g S := by
  refine ⟨hf.continuousOn.congr hfg.symm, ?_⟩
  intro x
  obtain ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, hfJ, hcoords⟩ := hf.coordinates x
  refine ⟨i, J, V, hJ, hJS, hV, hxV, hVJ, ?_, ?_⟩
  · intro y hy
    rw [← hfg (hJS hy)]
    exact hfJ hy
  · exact hcoords.congr (fun y hy => congrArg (e i) (hfg (hJS hy)))

end Geometry

namespace OpenPartialHomeomorph

/-- An actual PL boundary map of a finite topological disk
pair has a PL disk filling in the same simply connected open
region of the original manifold. Every prescribed boundary
value is retained. No injectivity or compression is concluded.
See Hatcher Theorem 3.1, pp. 45--48 and M76 derivation 270. -/
theorem exists_polyhedralPL_disk_extension
    {E F M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace M]
    (e : ι → OpenPartialHomeomorph M F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hball : IsUnitBallPair ℂ K.space L.space)
    {b : E → M} (hb : PolyhedralPLInCharts e b L.space)
    {W : Set M} (hW : IsOpen W) (hsc : IsSimplyConnected W)
    (hbW : MapsTo b L.space W) :
    ∃ q : E → M, PolyhedralPLInCharts e q K.space ∧ EqOn q b L.space ∧
      MapsTo q K.space W := by
  classical
  let : SimplyConnectedSpace W := hsc
  let bW : C(L.space, W) :=
    ⟨fun x => ⟨b x, hbW x.property⟩,
      hb.continuousOn.domRestrict.subtype_mk (fun x => hbW x.property)⟩
  obtain ⟨G, hG⟩ := hball.exists_continuous_disk_extension bW
  let f : E → M := fun x => if hx : x ∈ K.space then (G ⟨x, hx⟩ : M) else b x
  have hf (x : E) (hx : x ∈ K.space) : f x = (G ⟨x, hx⟩ : M) := by
    dsimp only [f]
    rw [dif_pos hx]
  have hfc : ContinuousOn f K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp G.continuous).congr
      (fun x => (hf x x.property).symm)
  have hfW : MapsTo f K.space W := by
    intro x hx
    rw [hf x hx]
    exact (G ⟨x, hx⟩).property
  have hfb : EqOn f b L.space := by
    intro x hx
    rw [hf x (hball.1 hx)]
    exact congrArg Subtype.val (hG ⟨x, hx⟩)
  have hfL : PolyhedralPLInCharts e f L.space := hb.congr hfb.symm
  obtain ⟨q, hq, hqf, hqW, _⟩ := exists_relative_polyhedralPL_approximation
    e hcompat hcover K L hK hL hball.1 hfc hfL hW hfW
  exact ⟨q, hq, hqf.trans hfb, hqW⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Collars.InwardCollarCoordinates
section
/-!
# The actual sphere parameter in the constructed collar base

The literal base identity and actual product injection supply a
finite PL inverse lift of the whole original sphere. No PL property
of the auxiliary base homeomorphism is assumed. See043, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ)} {c : E × ℝ → X}

/-- Affine time insertion gives the original-atlas certificate
on every complete finite collar-base slice. See043, section3. -/
theorem PolyhedralPLInCharts.finite_product_slice
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hc : PolyhedralPLInCharts e c (L.space ×ˢ Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PolyhedralPLInCharts e (fun z => c (z, t)) L.space := by
  let A : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)
  have hA : FinitePiecewiseAffineOn A L.space :=
    ⟨L, hL, rfl, L.affineOnFaces_affine A⟩
  exact hc.comp_finitePiecewiseAffineOn L hL hA (fun _ hz => ⟨hz, ht⟩)

end Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
local notation "I" => Icc (0 : ℝ) 1

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X}

/-- The actual full base coordinate of the given original sphere
has a finite PL representative, derived by the injective PL lift.
No regularity of HB is supplied. See rigidity043, section3. -/
theorem ChartwisePLSphere.exists_finitePL_collar_base_parameter
    (s : ChartwisePLSphere e (frontier R))
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier R) (c : E × ℝ → X)
    (hc : PolyhedralPLInCharts e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x) :
    ∃ q : V3 → E, FinitePiecewiseAffineOn q Q3 ∧
      ∀ x : Q3, q x = (HB.symm (s.parametrization x) : E) := by
  classical
  let q : V3 → E := fun x => if hx : x ∈ Q3 then HB.symm (s.parametrization ⟨x, hx⟩) else 0
  have hqval (x : Q3) : q x = (HB.symm (s.parametrization x) : E) := by
    simp only [q, dif_pos x.property]
  have hqcont : ContinuousOn q Q3 := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp s.parametrization.continuous)
    convert h using 1
    funext x
    exact hqval x
  have hqmap : MapsTo q Q3 L.space := by
    intro x hx
    rw [hqval ⟨x, hx⟩]
    exact (HB.symm (s.parametrization ⟨x, hx⟩)).property
  have hbasePL : PolyhedralPLInCharts e (fun z => c (z, 0)) L.space :=
    PolyhedralPLInCharts.finite_product_slice L hL hc (by norm_num)
  have hbaseInj : InjOn (fun z => c (z, 0)) L.space := by
    intro x hx y hy hxy
    have hpairs := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    have hfirst := congrArg Prod.fst hpairs
    exact hfirst
  have hcomposite : PolyhedralPLInCharts e ((fun z => c (z, 0)) ∘ q) Q3 :=
    s.piecewiseAffine.congr (by
      intro x hx
      change s.map x = c (q x, 0)
      rw [hqval ⟨x, hx⟩, hbase, HB.apply_symm_apply]
      exact s.map_eq ⟨x, hx⟩)
  obtain ⟨K, hK, hKQ⟩ := exists_finite_unitCubeSphere (ι := Fin 3)
  have h := hbasePL.finitePiecewiseAffineOn_lift hcompat hbaseInj K hK
    (hqcont.mono hKQ.subset) (fun _ hx => hqmap (hKQ.subset hx))
    (hKQ.symm ▸ hcomposite)
  exact ⟨q, hKQ ▸ h, hqval⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Collars.Mathlib.BoundaryDiskCollarCoordinates
section
/-!
# The actual full disk parameter in the constructed collar base

The literal zero-slice equation recovers the original disk through
an injective original-atlas PL map. Its actual continuous inverse
lift is therefore finite PL on the entire closed square. No PL
regularity of the auxiliary base homeomorphism is assumed.
See Dehn derivation 026, section 3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1

/-- The complete original boundary disk has actual finite PL
coordinates in the constructed collar base, derived from its
injective zero slice. See Dehn026, section 3. -/
theorem exists_finitePL_boundary_disk_collar_parameter
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {N : Set X} {j : V2 → X}
    (hcompat : ∀ i k, (e i).symm.trans (e k) ∈ piecewiseAffineGroupoid V3)
    (hj : PolyhedralPLInCharts e j D) (hjB : MapsTo j D (frontier N))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier N) (c : E × ℝ → X)
    (hc : PolyhedralPLInCharts e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x) :
    ∃ q : V2 → E, FinitePiecewiseAffineOn q D ∧
      ∀ x : D, q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
  classical
  let q : V2 → E := fun x =>
    if hx : x ∈ D then HB.symm ⟨j x, hjB hx⟩ else 0
  have hqval (x : D) : q x = (HB.symm ⟨j x, hjB x.property⟩ : E) := by
    simp only [q, dif_pos x.property]
  have hqcont : ContinuousOn q D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h := continuous_subtype_val.comp (HB.symm.continuous.comp
      (hj.continuousOn.domRestrict.subtype_mk (fun x => hjB x.property)))
    convert h using 1
    funext x
    exact hqval x
  have hqmap : MapsTo q D L.space := by
    intro x hx
    rw [hqval ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have hbasePL : PolyhedralPLInCharts e (fun z => c (z, 0)) L.space :=
    PolyhedralPLInCharts.finite_product_slice L hL hc (by norm_num)
  have hbaseInj : InjOn (fun z => c (z, 0)) L.space := by
    intro x hx y hy hxy
    have hpairs := congrArg Subtype.val (hi.injective
      (a₁ := ⟨(x, 0), ⟨hx, by norm_num⟩⟩)
      (a₂ := ⟨(y, 0), ⟨hy, by norm_num⟩⟩) hxy)
    exact congrArg Prod.fst hpairs
  have hcomposite : PolyhedralPLInCharts e ((fun z => c (z, 0)) ∘ q) D :=
    hj.congr (by
      intro x hx
      change j x = c (q x, 0)
      rw [hqval ⟨x, hx⟩, hbase, HB.apply_symm_apply])
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKD, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  have h := hbasePL.finitePiecewiseAffineOn_lift hcompat hbaseInj K hK
    (hqcont.mono hKD.subset) (fun _ hx => hqmap (hKD.subset hx))
    (hKD.symm ▸ hcomposite)
  exact ⟨q, hKD ▸ h, hqval⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Collars.Mathlib.BoundaryDiskCollarPush
section
/-!
# Push the actual boundary disk along its constructed collar

The finite PL graph of the actual base coordinate and the exact
rim-zero height remains embedded in the whole collar product.
Every point of the complete rim is fixed; every other closed-source
point leaves the whole original frontier. See Dehn026, sections4--5.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1

/-- The actual collar and its complete frontier equation turn the
original embedded boundary disk into an embedded proper PL disk,
fixing every point of its whole rim. See Dehn026, sections4--5. -/
theorem exists_collar_pushed_boundary_disk
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {N : Set X} {j : V2 → X}
    (hcompat : ∀ i k, (e i).symm.trans (e k) ∈ piecewiseAffineGroupoid V3)
    (hj : PolyhedralPLInCharts e j D)
    (hjemb : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N))
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (HB : L.space ≃ₜ frontier N) (c : E × ℝ → X)
    (hc : PolyhedralPLInCharts e c (L.space ×ˢ I))
    (hi : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (E × ℝ)) => c z))
    (hinside : MapsTo c (L.space ×ˢ I) N)
    (hbase : ∀ x : L.space, c ((x : E), 0) = HB x)
    (hproper : ∀ z : (L.space ×ˢ I : Set (E × ℝ)),
      c z ∈ frontier N ↔ (z : E × ℝ).2 = 0) :
    ∃ k : V2 → X, PolyhedralPLInCharts e k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧ MapsTo k D N ∧
      EqOn k j Q ∧ ∀ x : D, k x ∈ frontier N ↔ (x : V2) ∈ Q := by
  obtain ⟨q, hq, hqval⟩ := exists_finitePL_boundary_disk_collar_parameter
    hcompat hj hjB L hL HB c hc hi hbase
  obtain ⟨h, hh, hheight⟩ := exists_finitePL_square_rim_height
  have hqmap : MapsTo q D L.space := by
    intro x hx
    rw [hqval ⟨x, hx⟩]
    exact (HB.symm ⟨j x, hjB hx⟩).property
  have hrecover (x : D) : c (q x, 0) = j x := by
    rw [hqval x, hbase, HB.apply_symm_apply]
  let a : V2 → E × ℝ := fun x => (q x, h x)
  have hamap : MapsTo a D (L.space ×ˢ I) := by
    intro x hx
    exact ⟨hqmap hx, (hheight x hx).1.1,
      (hheight x hx).1.2.trans (by norm_num)⟩
  have haPL : FinitePiecewiseAffineOn a D := hq.prod_mk hh
  let k : V2 → X := c ∘ a
  have hkPL : PolyhedralPLInCharts e k D := by
    obtain ⟨T, hT, hTD, hTa⟩ := haPL
    have haT : FinitePiecewiseAffineOn a T.space := ⟨T, hT, rfl, hTa⟩
    have h := hc.comp_finitePiecewiseAffineOn T hT haT
      (fun _ hx => hamap (hTD.subset hx))
    exact hTD ▸ h
  have hkinj : InjOn k D := by
    intro x hx y hy hxy
    have hpair : (⟨a x, hamap hx⟩ : (L.space ×ˢ I : Set (E × ℝ))) =
        ⟨a y, hamap hy⟩ := hi.injective hxy
    have hqeq : q x = q y := congrArg
      (fun z : (L.space ×ˢ I : Set (E × ℝ)) => z.val.1) hpair
    have hjxy : j x = j y := by
      rw [← hrecover ⟨x, hx⟩, ← hrecover ⟨y, hy⟩, hqeq]
    have hsub : (⟨x, hx⟩ : D) = ⟨y, hy⟩ := hjemb.injective hjxy
    exact congrArg Subtype.val hsub
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  have hkemb : Topology.IsEmbedding (fun x : D => k x) :=
    (hkPL.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hkinj x.property y.property hxy))).isEmbedding
  refine ⟨k, hkPL, hkemb, fun x hx => hinside (hamap hx), ?_, ?_⟩
  · intro x hx
    have hzero := (hheight x (sphere_subset_closedBall hx)).2.mpr hx
    change c (q x, h x) = j x
    rw [hzero]
    exact hrecover ⟨x, sphere_subset_closedBall hx⟩
  · intro x
    exact (hproper ⟨a x, hamap x.property⟩).trans (hheight x x.property).2

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Graphs.ProtectedGraphImages
section
/-!
# Finite images of the whole protected ball and its boundary

The original parametrization and its complete PL coordinate formulas
give both image polyhedra under the same graph map. No frontier in the
graph ambient space is substituted for the original boundary image.
See Hudson pp. 15--19 and PrimeReduction derivation 003.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X G ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A chartwise PL graph map has finite polyhedral images of both the
entire original marked ball and its entire specified boundary. The
image sets retain every original point. See PrimeReduction003. -/
theorem ChartwisePLBall.exists_finite_graph_images
    {e : ι → OpenPartialHomeomorph X V3} {D S : Set X}
    (b : ChartwisePLBall e D S) (F : X → G)
    (hF : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) :
    ∃ P Q : SimplicialComplex ℝ G,
      P.faces.Finite ∧ Q.faces.Finite ∧ P.space = F '' D ∧ Q.space = F '' S := by
  have hmapD : b.map '' closedBall (0 : V3) 1 = D := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [b.map_eq ⟨x, hx⟩]
      exact (b.parametrization ⟨x, hx⟩).property
    · intro x hx
      obtain ⟨z, hz⟩ := b.parametrization.surjective ⟨x, hx⟩
      refine ⟨z, z.property, ?_⟩
      rw [b.map_eq z, hz]
  have hmapS : b.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      let z : closedBall (0 : V3) 1 := ⟨x, sphere_subset_closedBall hx⟩
      rw [b.map_eq z]
      exact (b.boundary_eq z).mpr hx
    · intro x hx
      obtain ⟨z, hz⟩ := b.parametrization.surjective ⟨x, b.boundary_subset hx⟩
      have hzS : (b.parametrization z : X) ∈ S := by rw [hz]; exact hx
      refine ⟨z, (b.boundary_eq z).mp hzS, ?_⟩
      rw [b.map_eq z, hz]
  obtain ⟨_, C, _, _, _, c, hc, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 3)
  obtain ⟨f, ⟨K, hK, hKD, _⟩, _⟩ := hc
  let J := K.frontierSubcomplex (closedBall (0 : V3) 1)
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite _ hK
  have hJS : J.space = sphere (0 : V3) 1 := by
    rw [K.frontierSubcomplex_space isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKD,
      frontier_closedBall _ one_ne_zero]
  have hbK : PolyhedralPLInCharts e b.map K.space := hKD.symm ▸ b.piecewiseAffine
  have hbJ : PolyhedralPLInCharts e b.map J.space :=
    b.piecewiseAffine.restrict_finite J hJ (hJS.subset.trans sphere_subset_closedBall)
  obtain ⟨P, hP, hPs⟩ :=
    (hbK.finitePiecewiseAffineOn_comp K hK hF).exists_finite_triangulation_image
  obtain ⟨Q, hQ, hQs⟩ :=
    (hbJ.finitePiecewiseAffineOn_comp J hJ hF).exists_finite_triangulation_image
  refine ⟨P, Q, hP, hQ, ?_, ?_⟩
  · rw [hPs, hKD, image_comp, hmapD]
  · rw [hQs, hJS, image_comp, hmapS]

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CompatibleChartPLMaps
section
/-!

# Local PL maps in an actual compatible chart

A map given in a complete original PL atlas remains locally
PL in every supplied compatible chart, on its full actual
target. Inverse transitions and exact chart identities keep
all values in their original domains. This supplies scalar
formulas in boundary charts for Hatcher's relative regular
neighborhood, Theorem 3.1, pp. 45--46; see M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- Original atlas formulas give the same actual map a
local PL expression in every compatible chart. No global
injectivity, compactness or Hausdorff premise is required.
See Hatcher Theorem 3.1, pp. 45--46, Hamilton p. 69 and
M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_compatible_chart
    {M E F ι : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {f : M → F}
    (hf : ∀ i, LocallyPiecewiseAffineOn (f ∘ (e i).symm) (e i).target)
    (A : OpenPartialHomeomorph M E)
    (hA : ∀ i, (e i).symm.trans A ∈ piecewiseAffineGroupoid E) :
    LocallyPiecewiseAffineOn (f ∘ A.symm) A.target := by
  apply LocallyPiecewiseAffineOn.locality
  intro x hx
  obtain ⟨i, hi⟩ := hcover (A.symm x)
  let T := A.symm.trans (e i)
  have hT : T ∈ piecewiseAffineGroupoid E := by
    simpa only [T, trans_symm_eq_symm_trans_symm, symm_symm] using
      (piecewiseAffineGroupoid E).symm (hA i)
  have hcomp : LocallyPiecewiseAffineOn ((f ∘ (e i).symm) ∘ T) T.source :=
    ((hf i).comp ((mem_piecewiseAffineGroupoid_iff E T).mp hT).1).mono
      T.open_source (fun y hy => ⟨hy, (e i).mapsTo hy.2⟩)
  have hlocal : LocallyPiecewiseAffineOn (f ∘ A.symm) T.source := by
    apply hcomp.congr
    intro y hy
    change f ((e i).symm ((e i) (A.symm y))) = f (A.symm y)
    have hyi : A.symm y ∈ (e i).source := hy.2
    exact congrArg f ((e i).left_inv hyi)
  exact ⟨T.source, ⟨hx, hi⟩,
    hlocal.mono (A.open_target.inter T.open_source) inter_subset_right⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.Mathlib.CompactPLDomainImage
section
/-!
# Exact finite images of a compact PL region and its whole frontier

Original compatible halfspace charts construct the positive and zero
pieces of the same local finite complexes. Interior patches avoid the
whole original frontier. A finite subcover then gives the exact two
geometric images under the unchanged map. See Hudson 1969, Lemma 1.5
and Corollaries 1.6--1.7, pp. 12--14, and M76 Dehn derivation 003.
These are actual pair data for Hatcher's terminal stage, p. 46;
no boundary classification is assumed or concluded.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E G : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [T2Space M] [FiniteDimensional ℝ G] in
private theorem exists_local_halfspace_image_pair
    {N : Set M} {F : M → G} (hinj : InjOn F N)
    (B : OpenPartialHomeomorph M E) (psi : E →ᴬ[ℝ] ℝ)
    (hpsi : psi.toAffineMap.linear ≠ 0)
    (hBN : ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y))
    (hF : LocallyPiecewiseAffineOn (F ∘ B.symm) B.target)
    {x : M} (hxB : x ∈ B.source) :
    ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
      IsOpen U ∧ x ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
      K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
  classical
  obtain ⟨J, hJ, hxJ, hJt, hFJ⟩ := hF (B x) (B.mapsTo hxB)
  let A : E →ᵃ[ℝ] ℝ := psi.toAffineMap
  let cuts : Finset (E →ᵃ[ℝ] ℝ) := {A, -A}
  let n := hJ.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨T, hT, hTJ, _, hcuts⟩ :=
    J.exists_subdivision_respectsAffineHyperplanes hJ hn cuts
  let P := T.affineHalfspaceSubcomplex {-A}
  let Z := T.affineHalfspaceSubcomplex cuts
  have hP : P.faces.Finite := T.affineHalfspaceSubcomplex_finite {-A} hT
  have hZ : Z.faces.Finite := T.affineHalfspaceSubcomplex_finite cuts hT
  have hPspace : P.space = T.space ∩ {y | 0 ≤ psi y} := by
    rw [T.affineHalfspaceSubcomplex_space {-A} (by
      intro a ha
      rcases Finset.mem_singleton.mp ha with rfl
      exact hcuts (-A) (by simp [cuts]))]
    ext y
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    change (y ∈ T.space ∧ -psi y ≤ 0) ↔ (y ∈ T.space ∧ 0 ≤ psi y)
    rw [neg_nonpos]
  have hZspace : Z.space = T.space ∩ {y | psi y = 0} := by
    rw [T.affineHalfspaceSubcomplex_space cuts hcuts]
    ext y
    simp only [cuts, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    change (y ∈ T.space ∧ psi y ≤ 0 ∧ -psi y ≤ 0) ↔
      (y ∈ T.space ∧ psi y = 0)
    rw [neg_nonpos]
    exact and_congr_right fun _ => ⟨fun h => le_antisymm h.1 h.2,
      fun h => ⟨h.le, h.ge⟩⟩
  have hPt : P.space ⊆ B.target := by
    rw [hPspace, hTJ.space_eq]
    exact inter_subset_left.trans hJt
  have hZP : Z.space ⊆ P.space := by
    rw [hZspace, hPspace]
    exact fun _ hy => ⟨hy.1, hy.2.ge⟩
  have hmapN : MapsTo B.symm P.space N := by
    intro y hy
    apply (hBN (B.symm y) (B.symm.mapsTo (hPt hy))).mpr
    rw [B.right_inv (hPt hy)]
    exact (hPspace ▸ hy).2
  have hinjP : InjOn (F ∘ B.symm) P.space := by
    intro y hy z hz hyz
    exact B.symm.injOn (hPt hy) (hPt hz) (hinj (hmapN hy) (hmapN hz) hyz)
  have hFT : T.AffineOnFaces (F ∘ B.symm) := hTJ.affineOnFaces hFJ
  have hFP : P.AffineOnFaces (F ∘ B.symm) := fun s hs => hFT s hs.1
  have hFZ : Z.AffineOnFaces (F ∘ B.symm) := fun s hs => hFT s hs.1
  let D : Set M := B.symm '' P.space
  let U : Set M := B.source ∩ B ⁻¹' interior J.space
  have hU : IsOpen U :=
    B.continuousOn.isOpen_inter_preimage B.open_source isOpen_interior
  have hUN : U ∩ N ⊆ D := by
    intro y hy
    refine ⟨B y, ?_, B.left_inv hy.1.1⟩
    rw [hPspace, hTJ.space_eq]
    exact ⟨interior_subset hy.1.2, (hBN y hy.1.1).mp hy.2⟩
  have hfront := B.isImage_frontier_of_affine_nonneg psi hpsi hBN
  have hDfront : B.symm '' Z.space = D ∩ frontier N := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hZP hz, rfl⟩, ?_⟩
      exact (hfront.symm_apply_mem_iff (hPt (hZP hz))).mpr ((hZspace ▸ hz).2)
    · rintro ⟨⟨z, hz, rfl⟩, hzfront⟩
      refine ⟨z, ?_, rfl⟩
      rw [hZspace]
      exact ⟨(hPspace ▸ hz).1, (hfront.symm_apply_mem_iff (hPt hz)).mp hzfront⟩
  refine ⟨U, D, hFP.embeddedImage hinjP, hFZ.embeddedImage (hinjP.mono hZP),
    hU, ⟨hxB, hxJ⟩, ?_, hUN, hFP.embeddedImage_finite hinjP hP,
    hFZ.embeddedImage_finite (hinjP.mono hZP) hZ, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hmapN hy
  · rw [hFP.embeddedImage_space]
    exact (image_image F B.symm P.space).symm
  · rw [hFZ.embeddedImage_space]
    exact (image_image F B.symm Z.space).symm.trans
      (congrArg (fun Q : Set M => F '' Q) hDfront)

omit [T2Space M] [FiniteDimensional ℝ G] in
private theorem exists_local_interior_image_pair
    {N : Set M} {F : M → G} (hinj : InjOn F N)
    (B : OpenPartialHomeomorph M E)
    (hF : LocallyPiecewiseAffineOn (F ∘ B.symm) B.target)
    {x : M} (hxB : x ∈ B.source) (hxN : x ∈ interior N) :
    ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
      IsOpen U ∧ x ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
      K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
  classical
  obtain ⟨J, hJ, hxJ, _, hFJ⟩ := hF (B x) (B.mapsTo hxB)
  let V : Set E := B.target ∩ B.symm ⁻¹' interior N
  have hV : IsOpen V :=
    B.symm.continuousOn.isOpen_inter_preimage B.open_target isOpen_interior
  have hxV : B x ∈ V := by
    refine ⟨B.mapsTo hxB, ?_⟩
    change B.symm (B x) ∈ interior N
    rw [B.left_inv hxB]
    exact hxN
  obtain ⟨T, hT, hxT, hTV, hFT⟩ := hFJ.exists_finite_neighborhood hJ
    (isCompact_singleton (x := B x)) hV (singleton_subset_iff.mpr ⟨hxJ, hxV⟩)
  have hTt : T.space ⊆ B.target := fun _ hy => (hTV hy).2.1
  have hTNi : MapsTo B.symm T.space (interior N) := fun _ hy => (hTV hy).2.2
  have hinjT : InjOn (F ∘ B.symm) T.space := by
    intro y hy z hz hyz
    exact B.symm.injOn (hTt hy) (hTt hz)
      (hinj (interior_subset (hTNi hy)) (interior_subset (hTNi hz)) hyz)
  let D : Set M := B.symm '' T.space
  let U : Set M := B.source ∩ B ⁻¹' interior T.space
  have hU : IsOpen U :=
    B.continuousOn.isOpen_inter_preimage B.open_source isOpen_interior
  have hDNi : D ⊆ interior N := by
    rintro _ ⟨y, hy, rfl⟩
    exact hTNi hy
  have hDfront : D ∩ frontier N = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact disjoint_left.mp disjoint_interior_frontier (hDNi hy.1) hy.2
  refine ⟨U, D, hFT.embeddedImage hinjT, ⊥, hU,
    ⟨hxB, hxT (mem_singleton _)⟩, hDNi.trans interior_subset, ?_,
    hFT.embeddedImage_finite hinjT hT, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨B y, interior_subset hy.1.2, B.left_inv hy.1.1⟩
  · exact Set.finite_empty
  · rw [hFT.embeddedImage_space]
    exact (image_image F B.symm T.space).symm
  · rw [SimplicialComplex.space_bot, hDfront, image_empty]

/-- The unchanged chartwise PL injection on a compact halfspace region
gives finite triangulations of its exact image and the image of its
entire original frontier. The two local image families are constructed
from the original charts. See Hudson pp. 12--17, Hatcher p. 46, and
Dehn derivation 003. -/
theorem exists_finite_triangulations_domain_frontier_image
    {ι : Type*} (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {F : M → G} (hF : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    {N : Set M} (hN : IsCompact N) (hinj : InjOn F N)
    (hboundary : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ K L : SimplicialComplex ℝ G, K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N := by
  classical
  have hlocal (x : N) :
      ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
        IsOpen U ∧ (x : M) ∈ U ∧ D ⊆ N ∧ U ∩ N ⊆ D ∧
        K.faces.Finite ∧ L.faces.Finite ∧
        K.space = F '' D ∧ L.space = F '' (D ∩ frontier N) := by
    by_cases hx : (x : M) ∈ frontier N
    · obtain ⟨psi, v, B, hnorm, hxB, _, hBPL, hBN⟩ := hboundary x hx
      have hpsi : psi.toAffineMap.linear ≠ 0 := by
        intro hzero
        have hv : psi.toAffineMap.linear v = 1 := hnorm
        rw [hzero, LinearMap.zero_apply] at hv
        exact zero_ne_one hv
      exact exists_local_halfspace_image_pair hinj B psi hpsi hBN
        (locallyPiecewiseAffineOn_compatible_chart e hcover hF B hBPL) hxB
    · obtain ⟨i, hxi⟩ := hcover x
      exact exists_local_interior_image_pair hinj (e i) (hF i) hxi
        ((mem_interior_iff_notMem_frontier x.property).mpr hx)
  choose U D K L hU hxU hDN hUD hK hL hKD hLD using hlocal
  obtain ⟨s, hs⟩ := hN.elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hDcover : (⋃ a : s, D a) = N := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
      exact hDN a hxa
    · intro x hx
      obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨a, has⟩, hUD a ⟨hxa, hx⟩⟩
  obtain ⟨K', hK', hKs, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_iUnion (fun a : s => K a) (fun a => hK a)
  obtain ⟨L', hL', hLs, _⟩ :=
    SimplicialComplex.exists_finite_triangulation_iUnion (fun a : s => L a) (fun a => hL a)
  refine ⟨K', L', hK', hL', ?_, ?_⟩
  · rw [hKs]
    simp_rw [hKD]
    rw [← image_iUnion, hDcover]
  · rw [hLs]
    simp_rw [hLD]
    rw [← image_iUnion, ← iUnion_inter, hDcover,
      inter_eq_self_of_subset_right hN.isClosed.frontier_subset]

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteTerminalPair
section
/-!
# A finite pair model of the original compact PL region

Refine the actual image and boundary image to one finite pair. The
homeomorphism remains the original graph map; its local affine chart
projections are retained for subsequent PL constructions. See Hudson
1969, Corollary 1.6, pp. 13--14, Hatcher Theorem 3.1, p. 46, and M76
Dehn derivation 003. No purity, link classification or sphere type is
asserted by this finite pair construction.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A fixed continuous chartwise PL injection identifies the compact
original region and its entire frontier with an actual finite complex
and subcomplex. The pointwise formula retains the same original map.
See Hudson Corollary 1.6, pp. 13--14, and Dehn derivation 003. -/
theorem exists_finite_PL_domain_image_pair
    (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {F : M → G} (hFc : Continuous F)
    (hF : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    {N : Set M} (hN : IsCompact N) (hinj : InjOn F N)
    (hboundary : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ (K L : SimplicialComplex ℝ G) (H : N ≃ₜ K.space),
      K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N ∧
      (∀ x : N, (H x : G) = F x) ∧
      ∀ x : N, (H x : G) ∈ L.space ↔ (x : M) ∈ frontier N := by
  obtain ⟨K, L, hK, hL, hKs, hLs⟩ :=
    exists_finite_triangulations_domain_frontier_image e hcover hF hN hinj hboundary
  have hLK : L.space ⊆ K.space := by
    rw [hLs, hKs]
    exact image_mono hN.isClosed.frontier_subset
  obtain ⟨R, S, hR, hRK, hSR, hSL⟩ :=
    K.exists_subdivision_with_polyhedron_subcomplex L hK hL hLK
  have hRs : R.space = F '' N := hRK.space_eq.trans hKs
  have hSs : S.space = F '' frontier N := hSL.trans hLs
  let : CompactSpace N := isCompact_iff_compactSpace.mp hN
  let H0 : N ≃ₜ F '' N := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn F N hinj)
    ((hFc.comp continuous_subtype_val).subtype_mk _)
  let H : N ≃ₜ R.space := H0.trans (Homeomorph.setCongr hRs.symm)
  have hHF (x : N) : (H x : G) = F x := rfl
  refine ⟨R, S, H, hR, hSR, hR.subset hSR, hRs, hSs, hHF, ?_⟩
  intro x
  rw [hHF, hSs]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact hinj (hN.isClosed.frontier_subset hy) x.property hyx ▸ hy
  · exact fun hx => mem_image_of_mem F hx

/-- The given PL charts construct a finite pair for the actual compact
region and its entire frontier. The same constructed graph map retains
local affine projections to original chart coordinates; this is stronger
than a bare homeomorphism of the underlying sets. See Hudson pp. 12--17,
Hatcher p. 46, and Dehn derivation 003. -/
theorem exists_compact_PL_domain_finite_pair [LocallyCompactSpace M]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {N : Set M} (hN : IsCompact N)
    (hboundary : ∀ x ∈ frontier N,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) :
    ∃ (s : Finset N) (F : M → (s → ℝ × E))
      (K L : SimplicialComplex ℝ (s → ℝ × E)) (H : N ≃ₜ K.space),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
      K.space = F '' N ∧ L.space = F '' frontier N ∧
      (∀ x : N, (H x : (s → ℝ × E)) = F x) ∧
      (∀ x : N, (H x : (s → ℝ × E)) ∈ L.space ↔ (x : M) ∈ frontier N) ∧
      ∀ x ∈ N, ∃ (i : ι) (V : Set M) (a : (s → ℝ × E) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  obtain ⟨s, F, C, J, H, _, hNC, _, _, hFc, hFPL, hHF, hproj⟩ :=
    exists_compact_PL_neighborhood_model e hcompat hcover hN isOpen_univ (subset_univ _)
  have hFinj : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  obtain ⟨K, L, T, hK, hLK, hL, hKs, hLs, hTF, hbound⟩ :=
    exists_finite_PL_domain_image_pair e hcover hFc hFPL hN
      (hFinj.mono (hNC.trans interior_subset)) hboundary
  exact ⟨s, F, K, L, T, hFc, hFPL, hK, hLK, hL, hKs, hLs, hTF, hbound,
    fun x hx => hproj x (interior_subset (hNC hx))⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.General.FiniteDomainTriangulation
section
/-!
# One finite model retaining the original protected data

The domain, its frontier, the protected ball and that ball's full
frontier have their literal images in one graph model. Simultaneous
subdivision makes all three marked subcomplexes full without changing
the map or its affine projections to the original charts. See Hudson
pp. 12--19 and PrimeReduction derivation 003.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- One actual finite triangulation retains the complete old boundary,
protected ball and protected boundary as full subcomplexes. It makes
no purity, link or decomposition assertion. See PrimeReduction003. -/
theorem exists_protected_finite_domain_triangulation
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3)) (H : R ≃ₜ K.space),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ i, A i ≤ K ∧ (A i).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A i).vertices) → t ∈ (A i).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      (∀ x : R,
        ((H x : s → ℝ × V3) ∈ (A 0).space ↔ (x : X) ∈ frontier R) ∧
        ((H x : s → ℝ × V3) ∈ (A 1).space ↔ (x : X) ∈ D) ∧
        ((H x : s → ℝ × V3) ∈ (A 2).space ↔ (x : X) ∈ frontier D)) ∧
      ∀ x ∈ R, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  let : LocallyCompactSpace X := he.locallyCompactSpace
  obtain ⟨s, F, K0, B0, H0, hFc, hF, hK0, _, hB0, hK0s, hB0s, hH0, _, hproj⟩ :=
    OpenPartialHomeomorph.exists_compact_PL_domain_finite_pair
      e he.compatible he.cover hR he.halfspace
  obtain ⟨P0, Q0, hP0, hQ0, hP0s, hQ0s⟩ := b.exists_finite_graph_images F hF
  let J : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3) := ![B0, P0, Q0]
  have hJ : ∀ i, (J i).faces.Finite := by
    intro i
    fin_cases i
    · exact hB0
    · exact hP0
    · exact hQ0
  have hJK : ∀ i, (J i).space ⊆ K0.space := by
    intro i
    fin_cases i
    · change B0.space ⊆ K0.space
      rw [hB0s, hK0s]
      exact image_mono he.closed.frontier_subset
    · change P0.space ⊆ K0.space
      rw [hP0s, hK0s]
      exact image_mono hDR
    · change Q0.space ⊆ K0.space
      rw [hQ0s, hK0s]
      exact image_mono (b.boundary_subset.trans hDR)
  obtain ⟨K, A, hK, hKK0, hA⟩ :=
    K0.exists_subdivision_with_finite_full_polyhedra hK0 J hJ hJK
  let H : R ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  have hHF (x : R) : (H x : s → ℝ × V3) = F x := hH0 x
  have hB : (A 0).space = F '' frontier R := (hA 0).2.1.trans hB0s
  have hP : (A 1).space = F '' D := (hA 1).2.1.trans hP0s
  have hQ : (A 2).space = F '' frontier D := (hA 2).2.1.trans hQ0s
  have hinj : InjOn F R := by
    intro x hx y hy hxy
    have hz : H0 ⟨x, hx⟩ = H0 ⟨y, hy⟩ := Subtype.ext
      ((hH0 ⟨x, hx⟩).trans (hxy.trans (hH0 ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H0.injective hz)
  have hmem (T : Set X) (hTR : T ⊆ R) (x : R) :
      F x ∈ F '' T ↔ (x : X) ∈ T := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hinj (hTR hy) x.property hyx ▸ hy
    · exact fun hx => mem_image_of_mem F hx
  refine ⟨s, F, K, A, H, hFc, hF, hK, ?_, hKK0.space_eq.trans hK0s,
    hB, hP, hQ, hHF, ?_, hproj⟩
  · exact fun i => ⟨(hA i).1, hK.subset (hA i).1, (hA i).2.2⟩
  · intro x
    rw [hHF, hB, hP, hQ]
    exact ⟨hmem _ he.closed.frontier_subset x, hmem _ hDR x,
      hmem _ (b.boundary_subset.trans hDR) x⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLFullChartStars
section
/-!
# Common full subcomplexes and whole face-affine chart stars

Extend a finite family of actual local formulas, retain all prescribed
polyhedra, and apply the original Lebesgue mesh bound after the final
barycentric subdivision. See Hudson 1969, pp.8--9,12--19 and M76
derivation355. No global product or compatible normal fibers are used.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι κ : Type*} [Finite ι] [Finite κ]

/-- Whole stars along a closed set fit inside its actual finite chart
patches, on one common face-affine subdivision retaining all specified
polyhedra as full subcomplexes. The original formulas are used on the
entire stars, not just their vertices. See Hudson pp.12--19 and
M76 derivation355. -/
theorem exists_full_subcomplex_faceAffine_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    {C : Set E} (hC : IsClosed C)
    (N : ι → SimplicialComplex ℝ E) (hN : ∀ i, (N i).faces.Finite)
    (hNK : ∀ i, (N i).space ⊆ K.space)
    (f : ι → E → F) (hf : ∀ i, (N i).AffineOnFaces (f i))
    (hcover : ∀ x ∈ C, ∃ i, x ∈ interior (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
      ∀ p ∈ R.vertices, p ∈ C → ∃ i,
        (R.closedStar p).space ⊆ interior (N i).space ∧
        (R.closedStar p).AffineOnFaces (f i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose g hg hgf _ _ using fun i =>
    ((hf i).finitePiecewiseAffineOn (hN i)).exists_supported_extension
      K hK (hNK i) isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTK, hgT⟩ := FinitePiecewiseAffineOn.pi_on_complex K hK hg
  obtain ⟨S, hS, hSK, hST⟩ := K.exists_common_finite_subdivision T hK hT hTK.symm
  have hgS (i : ι) : S.AffineOnFaces (g i) :=
    (hST.affineOnFaces hgT).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  let U : Option ι → Set K.space := fun i => match i with
    | none => Subtype.val ⁻¹' Cᶜ
    | some j => Subtype.val ⁻¹' interior (N j).space
  have hU (i : Option ι) : IsOpen (U i) := by
    cases i with
    | none => exact hC.isOpen_compl.preimage continuous_subtype_val
    | some i => exact isOpen_interior.preimage continuous_subtype_val
  have hUC (x : K.space) : ∃ i, x ∈ U i := by
    by_cases hx : (x : E) ∈ C
    · obtain ⟨i, hi⟩ := hcover x hx
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  obtain ⟨delta, hdelta, hstars⟩ := K.exists_mesh_for_subdivision_stars hK U hU hUC
  let n := hS.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ S.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hS.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨A, hA, hAS, _, hdiam⟩ := S.exists_finite_subdivision_mesh hS hn hdelta
  have hAK := hAS.trans hSK
  obtain ⟨R, L, hR, hRA, hL⟩ := A.exists_subdivision_with_finite_full_polyhedra hA J hJ
    (fun i x hx => hAK.space_eq.symm.subset (hJK i hx))
  have hRK := hRA.trans hAK
  have hRdiam (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ delta := by
    obtain ⟨t, ht, hst⟩ := hRA.face_subset s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hdiam t ht)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpC
  have hpface : {p} ∈ R.faces := hp
  have hstar : R.closedFaceStar {p} = R.closedStar p := by
    ext s
    simp only [closedFaceStar, closedStar, Finset.singleton_union]
  have hpstar : p ∈ (R.closedStar p).space := by
    apply (R.closedStar p).convexHull_subset_space (s := {p})
    · exact ⟨hpface, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
        using hpface⟩
    · simp
  have hpK : p ∈ K.space := hRK.space_eq.subset (R.vertices_subset_space hp)
  obtain ⟨i, hi⟩ := hstars R hRK hRdiam p hpface
  cases i with
  | none =>
      exact False.elim ((hi ⟨p, hpK⟩ (hstar.symm ▸ hpstar)) hpC)
  | some i =>
      have hsub : (R.closedStar p).space ⊆ interior (N i).space := by
        intro x hx
        have hxR : x ∈ R.space := by
          obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
          exact R.convexHull_subset_space hs.1 hxs
        exact hi ⟨x, hRK.space_eq.subset hxR⟩ (hstar.symm ▸ hx)
      have hgR : R.AffineOnFaces (g i) := (hRA.trans hAS).affineOnFaces (hgS i)
      refine ⟨i, hsub, ?_⟩
      exact (show (R.closedStar p).AffineOnFaces (g i) from
        fun s hs => hgR s hs.1).congr
          (fun x hx => hgf i (interior_subset (hsub hx)))

/-- Actual local PL formulas along a compact set produce the finite
patch cover internally. The final stars retain the same local formula
on their whole carriers and all prescribed polyhedra stay full.
See Hudson pp.12--19 and M76 derivation355. -/
theorem exists_full_subcomplex_faceAffine_local_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    {C : Set E} (hC : IsCompact C) (hCK : C ⊆ interior K.space)
    (f : C → E → F) (U : C → Set E)
    (hf : ∀ x, LocallyPiecewiseAffineOn (f x) (U x))
    (hpoint : ∀ x : C, (x : E) ∈ U x) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
      ∀ p ∈ R.vertices, p ∈ C → ∃ x : C,
        (R.closedStar p).space ⊆ U x ∧
        (R.closedStar p).AffineOnFaces (f x) := by
  classical
  have hlocal (x : C) : ∃ N : SimplicialComplex ℝ E,
      N.faces.Finite ∧ (x : E) ∈ interior N.space ∧
      N.space ⊆ U x ∩ interior K.space ∧ N.AffineOnFaces (f x) := by
    exact ((hf x).mono ((hf x).isOpen.inter isOpen_interior) inter_subset_left)
      x ⟨hpoint x, hCK x.property⟩
  choose N hN hxN hNU hfN using hlocal
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let V : C → Set C := fun x => Subtype.val ⁻¹' interior (N x).space
  have hV (x : C) : IsOpen (V x) := isOpen_interior.preimage continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxN x⟩)
  obtain ⟨R, L, hR, hRK, hL, hstars⟩ :=
    K.exists_full_subcomplex_faceAffine_chart_stars hK J hJ hJK hC.isClosed
      (fun x : t => N x) (fun x => hN x)
      (fun x y hy => interior_subset (hNU x hy).2)
      (fun x : t => f x) (fun x => hfN x) (by
        intro x hx
        obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (ht (mem_univ (⟨x, hx⟩ : C)))
        exact ⟨⟨y, hyt⟩, hy⟩)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp hpC
  obtain ⟨x, hsub, hface⟩ := hstars p hp hpC
  exact ⟨x, fun y hy => (hNU x (interior_subset (hsub hy))).1, hface⟩

end Geometry.SimplicialComplex
end
