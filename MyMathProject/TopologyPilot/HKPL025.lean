-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL017
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL024

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.RelativeChartStars
section
/-!
# Relative chart stars retaining the original finite formulas

Refine a finite carrier beneath a relative open cover while retaining
prescribed polyhedra as full subcomplexes. No local patch is required
to have interior in the ambient graph space. See Hudson pp.12--19
and PrimeReduction derivation004, section1.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ι κ : Type*} [Finite ι] [Finite κ]

/-- A relative open carrier cover gives whole face-affine vertex stars
for its actual local formulas, preserving all specified full polyhedra.
See PrimeReduction derivation004, section1. -/
theorem exists_full_subcomplex_faceAffine_relative_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space)
    (N : ι → SimplicialComplex ℝ E)
    (hNK : ∀ i, (N i).space ⊆ K.space)
    (W : ι → Set K.space) (hW : ∀ i, IsOpen (W i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ W i)
    (hWN : ∀ i, Subtype.val '' W i ⊆ (N i).space)
    (f : ι → E → F) (hf : ∀ i, FinitePiecewiseAffineOn (f i) (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ i,
        (∀ x : K.space, (x : E) ∈ (R.closedStar p).space → x ∈ W i) ∧
        (R.closedStar p).space ⊆ (N i).space ∧
        (R.closedStar p).AffineOnFaces (f i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose g hg hgf _ _ using fun i =>
    (hf i).exists_supported_extension K hK (hNK i) isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTK, hgT⟩ := FinitePiecewiseAffineOn.pi_on_complex K hK hg
  obtain ⟨S, hS, hSK, hST⟩ := K.exists_common_finite_subdivision T hK hT hTK.symm
  have hgS (i : ι) : S.AffineOnFaces (g i) :=
    (hST.affineOnFaces hgT).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  obtain ⟨delta, hdelta, hstars⟩ := K.exists_mesh_for_subdivision_stars hK W hW hcover
  let n := hS.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ S.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hS.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨A, hA, hAS, _, hdiam⟩ := S.exists_finite_subdivision_mesh hS hn hdelta
  have hAK := hAS.trans hSK
  obtain ⟨R, L, hR, hRA, hL⟩ := A.exists_subdivision_with_finite_full_polyhedra hA J hJ
    (fun a x hx => hAK.space_eq.symm.subset (hJK a hx))
  have hRK := hRA.trans hAK
  have hRdiam (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ delta := by
    obtain ⟨t, ht, hst⟩ := hRA.face_subset s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hdiam t ht)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  have hstar : R.closedFaceStar {p} = R.closedStar p := by
    ext s
    simp only [closedFaceStar, closedStar, Finset.singleton_union]
  obtain ⟨i, hi⟩ := hstars R hRK hRdiam p hp
  have hWi (x : K.space) (hx : (x : E) ∈ (R.closedStar p).space) : x ∈ W i :=
    hi x (hstar.symm ▸ hx)
  have hsub : (R.closedStar p).space ⊆ (N i).space := by
    intro x hx
    have hxR : x ∈ R.space := by
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      exact R.convexHull_subset_space hs.1 hxs
    let xK : K.space := ⟨x, hRK.space_eq.subset hxR⟩
    exact hWN i ⟨xK, hWi xK hx, rfl⟩
  have hgR : R.AffineOnFaces (g i) := (hRA.trans hAS).affineOnFaces (hgS i)
  refine ⟨i, hWi, hsub, ?_⟩
  exact (show (R.closedStar p).AffineOnFaces (g i) from
    fun s hs => hgR s hs.1).congr (fun x hx => hgf i (hsub hx))

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.CompatibleChartPatch
section
/-!
# Complete finite coordinates in an actual compatible chart

Restrict the original polyhedral certificate to an actual relative
neighborhood mapping into the chosen chart, then compose the whole
compatible transition formula. See Hudson pp.12--19 and rigidity012.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E V X ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X V}

/-- A chosen compatible chart gives a complete finite coordinate
patch about every original source point mapping into it. Its entire
carrier lies in the original finite source and its entire image
lies in the chosen chart source. See rigidity derivation012. -/
theorem PolyhedralPLInCharts.exists_finite_compatible_chart_patch
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (G : OpenPartialHomeomorph X V)
    (hcompat : ∀ i, (e i).symm.trans G ∈ piecewiseAffineGroupoid V)
    (x : K.space) (hxG : f x ∈ G.source) :
    ∃ (N : SimplicialComplex ℝ E) (W : Set K.space),
      N.faces.Finite ∧ N.space ⊆ K.space ∧ IsOpen W ∧ x ∈ W ∧
      Subtype.val '' W ⊆ N.space ∧ MapsTo f N.space G.source ∧
      FinitePiecewiseAffineOn (G ∘ f) N.space := by
  obtain ⟨i, J, U, _, _, hU, hxU, hUJ, hfi, hcoords⟩ := hf.coordinates x
  let O : Set K.space := U ∩ (fun y => f y) ⁻¹' G.source
  have hO : IsOpen O := hU.inter (G.open_source.preimage hf.continuousOn.domRestrict)
  obtain ⟨N, W, hN, hNK, hW, hxW, hWN, hNO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO ⟨hxU, hxG⟩
  have hNJ : N.space ⊆ J.space := by
    intro y hy
    exact hUJ ⟨⟨y, hNK hy⟩,
      (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).1,
      rfl⟩
  have hNG : MapsTo f N.space G.source := by
    intro y hy
    exact (hNO (show (⟨y, hNK hy⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hy)).2
  have hchange := ((mem_piecewiseAffineGroupoid_iff V _).mp (hcompat i)).1
  have hresult := hchange.comp_finitePiecewiseAffineOn (hcoords.restrict N hN hNJ) (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ G.source
    refine ⟨(e i).map_source (hfi (hNJ hy)), ?_⟩
    rw [(e i).left_inv (hfi (hNJ hy))]
    exact hNG hy)
  refine ⟨N, W, hN, hNK, hW, hxW, hWN, hNG, hresult.congr ?_⟩
  intro y hy
  change G ((e i).symm (e i (f y))) = G (f y)
  rw [(e i).left_inv (hfi (hNJ hy))]

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.CompatibleChartStars
section
/-!
# Finite stars in the original compatible charts

Compactness selects actual relative coordinate patches of a polyhedral
map. Their common refinement keeps each complete star in one original
chart source with the original coordinate formula affine on its faces.
See Hudson pp.12--19 and PrimeReduction derivation004, section2.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E V X ι κ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [Finite κ]
  {e : ι → OpenPartialHomeomorph X V}

/-- Subdivide in actual compatible chart coordinates, retaining full
marked subpolyhedra and the complete star formulas. No ambient interior
of a source patch is assumed. See PrimeReduction004, section2. -/
theorem PolyhedralPLInCharts.exists_full_compatible_chart_stars
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (G : K.space → OpenPartialHomeomorph X V)
    (hcompat : ∀ q i, (e i).symm.trans (G q) ∈ piecewiseAffineGroupoid V)
    (hpoint : ∀ q : K.space, f q ∈ (G q).source)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ q : K.space,
        MapsTo f (R.closedStar p).space (G q).source ∧
        (R.closedStar p).AffineOnFaces (G q ∘ f) := by
  classical
  choose N W _ hNK hW hxW hWN hNG hcoords using fun q : K.space =>
    hf.exists_finite_compatible_chart_patch K hK (G q) (hcompat q) q (hpoint q)
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hK)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hW
    (fun q _ => mem_iUnion.mpr ⟨q, hxW q⟩)
  obtain ⟨R, L, hR, hRK, hL, hstars⟩ :=
    K.exists_full_subcomplex_faceAffine_relative_chart_stars hK J hJ hJK
      (fun q : t => N q) (fun q => hNK q) (fun q : t => W q) (fun q => hW q)
      (by
        intro x
        obtain ⟨q, hqt, hq⟩ := mem_iUnion₂.mp (ht (mem_univ x))
        exact ⟨⟨q, hqt⟩, hq⟩)
      (fun q => hWN q) (fun q : t => G q ∘ f) (fun q => hcoords q)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  obtain ⟨q, _, hsub, hface⟩ := hstars p hp
  exact ⟨q, fun _ hx => hNG q (hsub hx), hface⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.OriginalDomainCharts
section
/-!
# Actual local region charts of the original PL domain

At an interior point restrict its original atlas chart to the interior.
At a boundary point retain the complete given halfspace chart. Both
choices keep compatibility with the original atlas. See Hudson pp.12--19
and PrimeReduction derivation004, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]

/-- Every original domain point has a compatible chart which lies wholly
in the region or retains its literal nondegenerate halfspace equation.
See PrimeReduction004, section2. -/
theorem PLDomain.exists_local_region_chart
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) (x : R) :
    ∃ B : OpenPartialHomeomorph X V3,
      (x : X) ∈ B.source ∧
      (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ell (B x) = 0 ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  by_cases hxf : (x : X) ∈ frontier R
  · obtain ⟨ell, v, B, hv, hxB, hzero, hcompat, hhalf⟩ := he.halfspace x hxf
    exact ⟨B, hxB, hcompat, Or.inr ⟨ell, v, hv, hzero, hhalf⟩⟩
  · have hxi : (x : X) ∈ interior R := by
      by_contra hnot
      exact hxf (he.closed.frontier_eq.symm.subset ⟨x.property, hnot⟩)
    obtain ⟨i, hi⟩ := he.cover x
    let B := (e i).restrOpen (interior R) isOpen_interior
    refine ⟨B, ⟨hi, hxi⟩, ?_, Or.inl (fun _ hy => interior_subset hy.2)⟩
    intro j
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (he.compatible j i)).mono
      ((e j).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.RelativeApproximation.General.ModelInverse
section
/-!
# The literal inverse of a compact PL graph model

The original chart projections certify the inverse map on the complete
finite carrier. Values outside that carrier are filled by a supplied
point of the original domain and play no role in the certificate.
See Hudson Lemma4.2, pp.92--94 and M76 RelativeApproximation derivation001.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

variable {X E ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {R C : Set X}

/-- The actual inverse model map is polyhedral PL in the original
atlas on its whole carrier. Affine chart projections retain its exact
values, including boundary points. See Hudson Lemma4.2 and derivation001. -/
theorem exists_polyhedral_PL_model_inverse
    (e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (H : C ≃ₜ K.space) (F : X → E) (hCR : C ⊆ R) (x0 : R)
    (hHF : ∀ x : C, (H x : E) = F x)
    (hcharts : ∀ x ∈ C,
      ∃ (i : ι) (V : Set X) (a : E →ᴬ[ℝ] (Fin 3 → ℝ)),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ f : E → R, ContinuousOn f K.space ∧
      (∀ z : K.space, (f z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (f z : X)) K.space := by
  classical
  let f : E → R := fun z => if hz : z ∈ K.space then
    ⟨H.symm ⟨z, hz⟩, hCR (H.symm ⟨z, hz⟩).property⟩ else x0
  have hval (z : E) (hz : z ∈ K.space) :
      (f z : X) = (H.symm ⟨z, hz⟩ : X) := by
    simp only [f, dif_pos hz]
  have hfc : ContinuousOn f K.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hcont : Continuous (fun z : K.space =>
        (⟨H.symm z, hCR (H.symm z).property⟩ : R)) :=
      (continuous_subtype_val.comp H.symm.continuous).subtype_mk _
    apply hcont.congr
    intro z
    exact Subtype.ext (hval z z.property).symm
  have hfC : MapsTo (fun z => (f z : X)) K.space C := by
    intro z hz
    change (f z : X) ∈ C
    rw [hval z hz]
    exact (H.symm ⟨z, hz⟩).property
  have hFf : EqOn (F ∘ (fun z => (f z : X))) id K.space := by
    intro z hz
    change F (f z) = z
    rw [hval z hz]
    exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  refine ⟨f, hfc, fun z => hval z z.property, ?_⟩
  exact polyhedralPLInCharts_of_affine_projections e F C hcharts K hK
    (continuous_subtype_val.comp_continuousOn hfc) hfC
    ((K.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)).finitePiecewiseAffineOn hK) hFf

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Coordinates.ProtectedDomainChartStars
section
/-!
# Original region charts on one protected finite model

Keep the same graph map and its literal inverse while making the old
boundary, protected ball and protected boundary full subcomplexes.
Every complete vertex star lies in an actual compatible interior or
halfspace chart. See PrimeReduction derivation004, sections1--2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- The original compact domain and protected ball produce one finite
model with full marked subcomplexes and whole original region-chart
stars. The inverse is the literal original homeomorphism inverse;
purity and boundary links are not assumed. See PrimeReduction004. -/
theorem exists_protected_domain_chart_stars
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  classical
  obtain ⟨s, F, K0, A0, H0, hFc, hF, hK0, hA0, hK0s, hB0s,
    hD0s, hS0s, hH0, _, hproj⟩ :=
    exists_protected_finite_domain_triangulation hR he hDR b
  let z0 : Metric.closedBall (0 : V3) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let x0 : R := ⟨b.parametrization z0, hDR (b.parametrization z0).property⟩
  obtain ⟨g, hgc, hgval, hgPL⟩ :=
    exists_polyhedral_PL_model_inverse e K0 hK0 H0 F (subset_refl R) x0 hH0 hproj
  choose G hGpoint hGcompat hGkind using
    fun q : K0.space => he.exists_local_region_chart (g q)
  obtain ⟨K, A, hK, hKK0, hA, hstars⟩ :=
    hgPL.exists_full_compatible_chart_stars K0 hK0 G hGcompat hGpoint A0
      (fun a => (hA0 a).2.1)
      (fun a => SimplicialComplex.space_subset_of_le (hA0 a).1)
  let H : R ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  have hHF (x : R) : (H x : s → ℝ × V3) = F x := hH0 x
  have hgval' (z : K.space) : (g z : X) = (H.symm z : X) :=
    hgval ⟨z, hKK0.space_eq.subset z.property⟩
  have hgc' : ContinuousOn g K.space := hKK0.space_eq.symm ▸ hgc
  have hgPL' : PolyhedralPLInCharts e (fun z => (g z : X)) K.space :=
    hKK0.space_eq.symm ▸ hgPL
  refine ⟨s, F, K, A, H, g, hFc, hF, hK, ?_, hKK0.space_eq.trans hK0s,
    (hA 0).2.1.trans hB0s, (hA 1).2.1.trans hD0s, (hA 2).2.1.trans hS0s,
    hHF, hgc', hgval', hgPL', ?_⟩
  · exact fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩
  · intro p hp
    obtain ⟨q, hmap, hface⟩ := hstars p hp
    refine ⟨G q, hmap, hGcompat q, hface, ?_⟩
    rcases hGkind q with hint | ⟨ell, v, hv, _, hhalf⟩
    · exact Or.inl hint
    · exact Or.inr ⟨ell, v, hv, hhalf⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.General.ProtectedPureDomainModel
section
/-!
# The actual protected finite domain model is tetrahedrally pure

Apply the original-chart purity proof to the same graph model, without
changing its maps or any of the three full marked subcomplexes.
See PrimeReduction derivation004, sections1--4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- Original compact domain and protected-ball data produce a pure
finite model with all exact marked images and original region charts.
Boundary links and cut carriers are separate obligations.
See PrimeReduction004. -/
theorem exists_protected_pure_domain_model
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hstars⟩ := exists_protected_domain_chart_stars hR he hDR b
  have hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 :=
    exists_tetrahedral_coface_of_original_chart_stars K hK H g hg (by
      intro p hp
      obtain ⟨B, hsource, _, hface, hregion⟩ := hstars p hp
      exact ⟨B, hsource, hface, hregion⟩)
  exact ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Simplicial.ProtectedFacetDomainModel
section
/-!
# Exact tetrahedral incidence on the protected original model

All maps and complete marked carriers from the original compact domain
are retained. The old-frontier mark determines exactly which triangles
have one tetrahedral coface; every other triangle has two.
See PrimeReduction005, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- The actual protected model has exact original one/two tetrahedron
incidence, without an incidence or link supplier. No collar or cut is
asserted. See PrimeReduction005. -/
theorem exists_protected_facet_domain_model
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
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
      ∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2) := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars⟩ := exists_protected_pure_domain_model hR he hDR b
  have hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact original_model_mem_image_iff H F g hHF hg he.closed.frontier_subset ⟨z, hz⟩
  have hinc := original_chart_stars_facet_incidence K hK (A 0)
    (hA 0).1 (hA 0).2.2 H g hg hboundary hpure (by
      intro p hp
      obtain ⟨B, hsource, _, hface, hregion⟩ := hstars p hp
      exact ⟨B, hsource, hface, hregion⟩)
  refine ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, ?_⟩
  intro t ht htc
  have hcount : (K.faceLink t).vertices.ncard =
      {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard := by
    simpa only [htc, Nat.reduceAdd] using K.ncard_faceLink_vertices_eq_cofaces t
  obtain ⟨hone, htwo⟩ := hinc t ht htc
  exact ⟨fun h => hcount.symm.trans (hone h), fun h => hcount.symm.trans (htwo h)⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.ProtectedBoundaryDomainModel
section
/-!
# The complete original boundary surface in the protected model

The same protected model retains its actual frontier homeomorphism,
tetrahedral facet counts and derived surface links. All full marked
carriers and literal original maps persist. See PrimeReduction006.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- The actual protected domain produces its complete boundary
surface incidence on the same finite model, with no chart or link
supplier. This asserts no collar or sphere. See PrimeReduction006. -/
theorem exists_protected_boundary_domain_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R),
      Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      K.faces.Finite ∧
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
      ∀ p ∈ (A 0).vertices, IsConnected ((A 0).faceLink {p}).space := by
  classical
  obtain ⟨s, F, K, A, H, g, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets⟩ :=
    exists_protected_facet_domain_model hR he hDR b
  have hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact original_model_mem_image_iff H F g hHF hg he.closed.frontier_subset ⟨z, hz⟩
  obtain ⟨HB, hHB, _⟩ := exists_original_boundary_homeomorph
    (SimplicialComplex.space_subset_of_le (hA 0).1)
    he.closed.frontier_subset H g hg hboundary
  have hsurface := original_boundary_surface_incidence K (A 0) hK (hA 0).1
    he.closed.frontier_subset H g hg hboundary (by
      intro p hp
      obtain ⟨B, hsource, _, hface, hregion⟩ := hstars p hp
      exact ⟨B, hsource, hface, hregion⟩)
  exact ⟨s, F, K, A, H, g, HB, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hsurface⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryDualIntervals
section
/-!
# The complete one-sided dual interval of a boundary facet

The unique actual coface determines the whole centroid segment.
Intersecting with the original boundary keeps exactly its initial
endpoint. See Hudson1969, pp.8--9 and PrimeReduction008.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- A face with exactly one possible strict coface has its entire
dual carrier equal to the actual centroid segment. See Prime008. -/
theorem barycentricDualBlock_space_of_single_coface
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t)
    (hcofaces : ∀ u ∈ K.faces, s ⊆ u → u = s ∨ u = t) :
    (K.barycentricDualBlock s).space =
      segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) := by
  classical
  let c : Finset E → E := fun u => u.centroid ℝ id
  have hedge : {c s, c t} ∈ (K.barycentricDualBlock s).faces := by
    refine ⟨?_, ?_⟩
    · apply (K.barycentricSubdivision_faces_of_face_chains _).mpr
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
        rfl
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨s, hs, Subset.rfl, rfl⟩
      · exact ⟨t, ht, hst, (Finset.mem_singleton.mp hx).symm⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
    rw [← convexHull_pair]
    apply convexHull_mono (s := (a : Set E)) ?_ hxa
    intro z hz
    obtain ⟨u, hu, hsu, huz⟩ := ha.2 z hz
    rcases hcofaces u hu hsu with rfl | rfl
    · exact Or.inl huz.symm
    · exact Or.inr huz.symm
  · intro x hx
    apply (K.barycentricDualBlock s).convexHull_subset_space hedge
    simpa only [Finset.coe_pair, convexHull_pair] using hx

/-- A maximal original face has a singleton dual carrier, with its
literal original centroid. See PrimeReduction008, section4. -/
theorem barycentricDualBlock_space_of_maximal
    {s : Finset E} (hs : s ∈ K.faces)
    (hmax : ∀ t ∈ K.faces, s ⊆ t → t = s) :
    (K.barycentricDualBlock s).space = {s.centroid ℝ id} := by
  simpa only [segment_same] using
    K.barycentricDualBlock_space_of_single_coface hs hs Subset.rfl
      (fun t ht hst => Or.inl (hmax t ht hst))

/-- A boundary facet's actual unique top coface gives the complete
one-sided interval and its exact contact with the whole boundary
subcomplex. No collar or side supplier occurs. See Prime008. -/
theorem barycentricDualBlock_boundary_interval
    (L : SimplicialComplex ℝ E) [Finite L.faces] (hLK : L ≤ K)
    {n : ℕ} (hKcard : ∀ u ∈ K.faces, u.card ≤ n + 1)
    (hLcard : ∀ u ∈ L.faces, u.card ≤ n)
    {s t : Finset E} (hs : s ∈ L.faces) (hscard : s.card = n)
    (ht : t ∈ K.faces) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (hunique : ∀ u ∈ K.faces, u.card = n + 1 → s ⊆ u → u = t) :
    (K.barycentricDualBlock s).space =
        segment ℝ (s.centroid ℝ id) (t.centroid ℝ id) ∧
      (K.barycentricDualBlock s).space ∩ L.space = {s.centroid ℝ id} ∧
      s.centroid ℝ id ≠ t.centroid ℝ id := by
  let : Fintype L.faces := Fintype.ofFinite _
  have hcofaces (u : Finset E) (hu : u ∈ K.faces) (hsu : s ⊆ u) :
      u = s ∨ u = t := by
    by_cases hus : u = s
    · exact Or.inl hus
    · have hlt := Finset.card_lt_card
        (hsu.ssubset_of_ne (fun h => hus h.symm))
      have hle := hKcard u hu
      exact Or.inr (hunique u hu (by omega) hsu)
  refine ⟨K.barycentricDualBlock_space_of_single_coface (hLK hs) ht hst hcofaces,
    ?_, ?_⟩
  · rw [K.barycentricDualBlock_space_inter_subcomplex L hLK]
    apply L.barycentricDualBlock_space_of_maximal hs
    intro u hu hsu
    exact (Finset.eq_of_subset_of_card_le hsu (by
      rw [hscard]
      exact hLcard u hu)).symm
  · intro h
    have he : (⟨s, hLK hs⟩ : K.faces) = ⟨t, ht⟩ := K.faceCentroid_injective h
    have hst' : s = t := congrArg Subtype.val he
    rw [hst'] at hscard
    omega

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Polygons.BoundaryTriangleProducts
section
/-!
# Actual one-sided products over boundary triangles

The unique original tetrahedron fixes an affine interval map once,
including its original zero section and entire boundary preimage.
See Hudson1969, pp.8--9 and PrimeReduction008, sections3--5.
-/

set_option autoImplicit false

open Set Geometry AffineMap

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K L : SimplicialComplex ℝ E)
  [Fintype K.faces] [Finite L.faces]

/-- Parametrize the complete original boundary dual interval and
retain exact contact with the whole boundary subcomplex. The unique
coface, not a normal-product supplier, determines the map. See Prime008. -/
theorem exists_boundary_facet_product (hLK : L ≤ K)
    {n : ℕ} (hKcard : ∀ u ∈ K.faces, u.card ≤ n + 1)
    (hLcard : ∀ u ∈ L.faces, u.card ≤ n)
    {s t : Finset E} (hs : s ∈ L.faces) (hscard : s.card = n)
    (ht : t ∈ K.faces) (htcard : t.card = n + 1) (hst : s ⊆ t)
    (hunique : ∀ u ∈ K.faces, u.card = n + 1 → s ⊆ u → u = t) :
    ∃ F : Icc (0 : ℝ) 1 ≃ₜ (K.barycentricDualBlock s).space,
      F.IsFinitePL ∧
      (∀ u, (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ)) ∧
      ∀ u, (F u : E) ∈ L.space ↔ (u : ℝ) = 0 := by
  obtain ⟨hcarrier, hcontact, hne⟩ := K.barycentricDualBlock_boundary_interval
    L hLK hKcard hLcard hs hscard ht htcard hst hunique
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ := hI
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap (s.centroid ℝ id) (t.centroid ℝ id)
  have hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1) :=
    ⟨J, hJ, hJs, J.affineOnFaces_affine f⟩
  have himage : f '' Icc (0 : ℝ) 1 = (K.barycentricDualBlock s).space := by
    rw [hcarrier]
    exact (segment_eq_image_lineMap ℝ _ _).symm
  have hex := hf.exists_homeomorph_image (lineMap_injective ℝ hne).injOn
  rw [himage] at hex
  obtain ⟨F, hF, hvalue⟩ := hex
  refine ⟨F, hF, hvalue, ?_⟩
  intro u
  constructor
  · intro hu
    have hz : (F u : E) = s.centroid ℝ id := hcontact.subset ⟨(F u).property, hu⟩
    have heq : lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ) =
        lineMap (s.centroid ℝ id) (t.centroid ℝ id) (0 : ℝ) := by
      change f (u : ℝ) = f 0
      rw [← hvalue]
      change (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (0 : ℝ)
      rw [lineMap_apply_zero]
      exact hz
    exact lineMap_injective ℝ hne heq
  · intro hu
    have hz : (F u : E) = s.centroid ℝ id := by
      rw [hvalue]
      change lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ) = _
      rw [hu, lineMap_apply_zero]
    exact (hcontact.symm.subset hz).2

/-- The same original tetrahedral purity, boundary purity and exact
one-coface incidence construct every boundary triangle product. All
these premises are outputs of the protected model006. See Prime008. -/
theorem exists_boundary_triangle_products (hLK : L ≤ K)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (hboundary : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3)
    (hfacets : ∀ s ∈ L.faces, s.card = 3 →
      {t | t ∈ K.faces ∧ t.card = 4 ∧ s ⊆ t}.ncard = 1)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 3) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4 ∧
      ∃ F : Icc (0 : ℝ) 1 ≃ₜ (K.barycentricDualBlock s).space,
        F.IsFinitePL ∧
        (∀ u, (F u : E) = lineMap (s.centroid ℝ id) (t.centroid ℝ id) (u : ℝ)) ∧
        ∀ u, (F u : E) ∈ L.space ↔ (u : ℝ) = 0 := by
  obtain ⟨t, ht⟩ := ncard_eq_one.mp (hfacets s hs hscard)
  have htmem : t ∈ {u | u ∈ K.faces ∧ u.card = 4 ∧ s ⊆ u} :=
    ht.symm.subset (mem_singleton t)
  obtain ⟨F, hF⟩ := K.exists_boundary_facet_product L hLK
    (n := 3) (fun u hu => by
      obtain ⟨v, _, huv, hvcard⟩ := hpure u hu
      simpa [hvcard] using Finset.card_le_card huv)
    (fun u hu => by
      obtain ⟨v, _, huv, hvcard⟩ := hboundary u hu
      simpa [hvcard] using Finset.card_le_card huv)
    hs hscard htmem.1 htmem.2.1 htmem.2.2 (fun u hu hucard hsu =>
      ht.subset ⟨hu, hucard, hsu⟩)
  exact ⟨t, htmem.1, htmem.2.2, htmem.2.1, F, hF⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Polygons.ProtectedBoundaryTriangleModel
section
/-!
# Original protected boundary triangle products

The same protected model supplies every actual tetrahedral coface
and every one-sided interval. The entire old frontier meets the
interval exactly at its original zero section. See PrimeReduction008.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- Construct the actual complete boundary triangle intervals from
one protected original-domain model. No interval or collar is supplied.
All original charts, marked carriers and inverse formulas persist.
See PrimeReduction008, section5. -/
theorem exists_protected_boundary_triangle_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite),
      let : Fintype K.faces := hK.fintype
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
      ∀ t ∈ (A 0).faces, t.card = 3 →
        ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 ∧
          ∃ J : Icc (0 : ℝ) 1 ≃ₜ (K.barycentricDualBlock t).space,
            J.IsFinitePL ∧
            (∀ x, (J x : s → ℝ × V3) =
              AffineMap.lineMap (t.centroid ℝ id) (u.centroid ℝ id) (x : ℝ)) ∧
            ∀ x, (J x : s → ℝ × V3) ∈ (A 0).space ↔ (x : ℝ) = 0 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn⟩ :=
    exists_protected_boundary_domain_model hR he hDR b
  refine ⟨s, F, K, A, H, g, HB, hK, ?_⟩
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := (hA 0).2.1.fintype
  refine ⟨hFc, hF, hA, hKs, hBs, hDs, hSs, hHF, hgc, hg, hgPL,
    hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn, ?_⟩
  intro t ht htcard
  exact K.exists_boundary_triangle_products (A 0) (hA 0).1 hpure hBpure
    (fun u hu hucard => (hfacets u ((hA 0).1 hu) hucard).1 hu) ht htcard

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePathLabels
section
/-!
# Linear labels for finite graphs of degree at most two

A degree-one vertex and connectedness exclude cycles. A longest
path starting at that vertex covers every vertex and edge, giving
linear labels. This is the graph classification used for the
residual arcs in Alexander 1924, p. 8; see M76 derivation 218.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- A longest simple path from a fixed vertex exists in a
finite graph, including an isolated start vertex.
See M76 derivation 218 and Mathlib's longest-path construction. -/
theorem exists_longest_path_from (G : SimpleGraph V) (a : V) :
    ∃ (b : V) (p : G.Walk a b), p.IsPath ∧
      ∀ (c : V) (r : G.Walk a c), r.IsPath → r.length ≤ p.length := by
  classical
  let := Fintype.ofFinite G.edgeSet
  let s : Set ℕ := {n | ∃ (b : V) (p : G.Walk a b), p.IsPath ∧ p.length = n}
  have hs : s.Finite := (finite_le_nat G.edgeFinset.card).subset
    (fun _ ⟨_, _, hp, hn⟩ => hn ▸ hp.isTrail.length_le_card_edgeFinset)
  obtain ⟨_, ⟨⟨b, p, hp, rfl⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨0, a, Walk.nil, by simp⟩
  refine ⟨b, p, hp, ?_⟩
  intro c r hr
  have h := hmax (show r.length ∈ s from ⟨c, r, hr, rfl⟩)
  omega

/-- In a finite connected graph of degree at most two, a path
from a degree-one vertex covers every vertex and every edge.
See Alexander p. 8 and M76 derivation 218. -/
theorem exists_spanning_path_from_leaf (G : SimpleGraph V) (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2) {a : V}
    (ha : (G.neighborSet a).ncard = 1) :
    ∃ (b : V) (p : G.Walk a b), p.IsPath ∧ ¬p.Nil ∧
      (∀ v, v ∈ p.support) ∧ ∀ v w, G.Adj v w ↔ p.toSubgraph.Adj v w := by
  classical
  obtain ⟨b, p, hp, hmax⟩ := G.exists_longest_path_from a
  obtain ⟨z, hz⟩ := ncard_eq_one.mp ha
  have haz : G.Adj a z := hz.symm.subset (mem_singleton z)
  have hpos : 0 < p.length := by
    have h := hmax z haz.toWalk (Walk.IsPath.of_adj haz)
    have : 1 ≤ p.length := by simpa using h
    omega
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
  have hstart : p.toSubgraph.neighborSet a = G.neighborSet a := by
    apply eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a)
    rw [hp.neighborSet_toSubgraph_startpoint hnil, ncard_singleton, ha]
  have hinternal (i : ℕ) (hi : i ≠ 0) (hil : i < p.length) :
      p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi hil]
    exact hdegree _
  have hend (w : V) (hw : G.Adj b w) : w ∈ p.support := by
    by_contra hwp
    have h := hmax w (p.concat hw) (hp.concat hwp hw)
    simp only [Walk.length_concat] at h
    omega
  have hclosed (v w : V) (hv : v ∈ p.support) (hvw : G.Adj v w) :
      w ∈ p.support := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hi0 : i = 0
    · have hwa : G.Adj a w := by simpa only [hi0, Walk.getVert_zero] using hvw
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert
        (show p.toSubgraph.Adj a w from hstart.symm.subset hwa).symm)
    by_cases hil : i = p.length
    · exact hend w (by simpa only [hil, Walk.getVert_length] using hvw)
    have hwpath : p.toSubgraph.Adj (p.getVert i) w :=
      (hinternal i hi0 (by omega)).symm.subset hvw
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hwpath.symm)
  have hall (v : V) : v ∈ p.support := by
    have hreach := (G.reachable_iff_reflTransGen a v).mp (hconn a v)
    induction hreach with
    | refl => exact p.start_mem_support
    | tail _ h ih => exact hclosed _ _ ih h
  have hnonend (v w : V) (hv : v ≠ b) (hvw : G.Adj v w) :
      p.toSubgraph.Adj v w := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    by_cases hi0 : i = 0
    · simpa only [hi0, Walk.getVert_zero] using
        (show p.toSubgraph.Adj a w from hstart.symm.subset
          (show G.Adj a w by simpa only [hi0, Walk.getVert_zero] using hvw))
    have hil : i < p.length := by
      by_contra h
      exact hv (by rw [show i = p.length by omega, Walk.getVert_length])
    exact (hinternal i hi0 hil).symm.subset hvw
  refine ⟨b, p, hp, hnil, hall, ?_⟩
  intro v w
  constructor
  · intro hvw
    by_cases hv : v = b
    · subst v
      exact (hnonend w b hvw.ne.symm hvw.symm).symm
    · exact hnonend v w hv hvw
  · exact p.toSubgraph.adj_sub

omit [Finite V] in
/-- A nonempty simple path containing every graph vertex and
edge has degree one exactly at its two endpoints. See Alexander
p. 8 and M76 derivation 218. -/
theorem Walk.IsPath.ncard_neighbors_eq_one_iff_endpoints {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hnil : ¬p.Nil)
    (hall : ∀ v, v ∈ p.support)
    (hadj : ∀ v w, G.Adj v w ↔ p.toSubgraph.Adj v w) (v : V) :
    (G.neighborSet v).ncard = 1 ↔ v = a ∨ v = b := by
  have hset (w : V) : G.neighborSet w = p.toSubgraph.neighborSet w :=
    Set.ext (fun z => hadj w z)
  constructor
  · intro hv
    by_contra h
    push Not at h
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    have hi0 : i ≠ 0 := by
      intro hi0
      exact h.1 (by rw [hi0, Walk.getVert_zero])
    have hil : i < p.length := by
      by_contra hil
      exact h.2 (by rw [show i = p.length by omega, Walk.getVert_length])
    rw [hset, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil] at hv
    omega
  · rintro (rfl | rfl)
    · rw [hset, hp.neighborSet_toSubgraph_startpoint hnil, ncard_singleton]
    · rw [hset, hp.neighborSet_toSubgraph_endpoint hnil, ncard_singleton]

/-- A finite connected graph of degree at most two with a
specified leaf has linear labels starting there. Its edges
are exactly the consecutive pairs and its degree-one vertices
are exactly the labeled endpoints. See Alexander p. 8 and
M76 derivation 218. -/
theorem exists_linear_labels_from_leaf_with_endpoints
    (G : SimpleGraph V) (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2) {a : V}
    (ha : (G.neighborSet a).ncard = 1) :
    ∃ (n : ℕ) (e : Fin (n + 2) ≃ V), e 0 = a ∧ (∀ v w,
      G.Adj v w ↔ ∃ i : Fin (n + 1),
        (e i.castSucc = v ∧ e i.succ = w) ∨
        (e i.castSucc = w ∧ e i.succ = v)) ∧
      ∀ v, (G.neighborSet v).ncard = 1 ↔ v = e 0 ∨ v = e (Fin.last (n + 1)) := by
  obtain ⟨b, p, hp, hnil, hall, hadj⟩ :=
    G.exists_spanning_path_from_leaf hconn hdegree ha
  let n := p.length - 1
  have hlength : n + 1 = p.length :=
    Nat.sub_add_cancel (Walk.not_nil_iff_lt_length.mp hnil)
  let f : Fin (n + 2) → V := fun i => p.getVert i.val
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn (by change i.val ≤ p.length; omega)
      (by change j.val ≤ p.length; omega) h
  have hfs : Function.Surjective f := by
    intro v
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    exact ⟨⟨i, by omega⟩, hi⟩
  let e : Fin (n + 2) ≃ V := Equiv.ofBijective f ⟨hfi, hfs⟩
  refine ⟨n, e, p.getVert_zero, ?_, ?_⟩
  · intro v w
    rw [hadj v w, p.toSubgraph_adj_iff]
    constructor
    · rintro ⟨i, hi, hil⟩
      exact ⟨⟨i, by omega⟩, Sym2.eq_iff.mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, Sym2.eq_iff.mpr hi, by omega⟩
  · intro v
    change (G.neighborSet v).ncard = 1 ↔
      v = p.getVert 0 ∨ v = p.getVert (n + 1)
    rw [hlength, Walk.getVert_zero, Walk.getVert_length]
    exact hp.ncard_neighbors_eq_one_iff_endpoints hnil hall hadj v

/-- A finite connected graph of degree at most two with a
specified leaf has linear vertex labels starting at that leaf.
Its edges are exactly the consecutive pairs, with either
orientation. See Alexander p. 8 and M76 derivation 218. -/
theorem exists_linear_labels_from_leaf (G : SimpleGraph V) (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2) {a : V}
    (ha : (G.neighborSet a).ncard = 1) :
    ∃ (n : ℕ) (e : Fin (n + 2) ≃ V), e 0 = a ∧ ∀ v w,
      G.Adj v w ↔ ∃ i : Fin (n + 1),
        (e i.castSucc = v ∧ e i.succ = w) ∨
        (e i.castSucc = w ∧ e i.succ = v) := by
  obtain ⟨n, e, he0, he, _⟩ :=
    G.exists_linear_labels_from_leaf_with_endpoints hconn hdegree ha
  exact ⟨n, e, he0, he⟩

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.GeometricPathIntervals
section
/-!
# Finite PL interval components of straight-edge graphs

Degree at most two and a leaf in each component give linear
labels. Faithful straight segments turn these into finite PL
intervals with exactly the degree-one vertices as boundary.
See Alexander 1924, p. 8 and M76 derivations 218--219.
-/

set_option autoImplicit false

open Set

namespace SimpleGraph

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear graph labels identify the segment carrier with
the union of consecutive labeled segments. See Alexander
p. 8 and M76 derivation 219. -/
theorem segmentCarrier_eq_linear_chain (G : SimpleGraph V) (p : V → E)
    {n : ℕ} (e : Fin (n + 2) ≃ V)
    (he : ∀ v w, G.Adj v w ↔ ∃ i : Fin (n + 1),
      (e i.castSucc = v ∧ e i.succ = w) ∨ (e i.castSucc = w ∧ e i.succ = v)) :
    G.segmentCarrier p = ⋃ i : Fin (n + 1), segment ℝ (p (e i.castSucc)) (p (e i.succ)) := by
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (he v w).mp hvw
    · exact mem_iUnion.mpr ⟨i, hx⟩
    · exact mem_iUnion.mpr ⟨i, by simpa only [segment_symm] using hx⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨e i.castSucc, e i.succ, (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩, hi⟩

variable [Finite V] [FiniteDimensional ℝ E]

/-- A connected faithful straight-edge graph with degree at
most two and a leaf is a finite PL interval. Its boundary is
exactly the images of its degree-one vertices. See Alexander
p. 8, Hudson pp. 15--19 and M76 derivation 219. -/
theorem isFinitePLBallPair_segmentCarrier_of_leaf (G : SimpleGraph V) (p : V → E)
    (hconn : G.Connected) (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (hleaf : ∃ v, (G.neighborSet v).ncard = 1) (hp : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    IsFinitePLBallPair ℝ (G.segmentCarrier p) (p '' {v | (G.neighborSet v).ncard = 1}) := by
  obtain ⟨a, ha⟩ := hleaf
  obtain ⟨n, e, _, he, hends⟩ :=
    G.exists_linear_labels_from_leaf_with_endpoints hconn hdegree ha
  have hadj (i : Fin (n + 1)) : G.Adj (e i.castSucc) (e i.succ) :=
    (he _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hball := isFinitePLBallPair_linear_chain (fun i => p (e i))
    (hp.comp e.injective) (fun i j => hinter (hadj i) (hadj j))
  have hset : {v | (G.neighborSet v).ncard = 1} = {e 0, e (Fin.last (n + 1))} :=
    Set.ext (fun v => hends v)
  rw [hset, image_pair, G.segmentCarrier_eq_linear_chain p e he]
  exact hball

/-- A finite faithful graph of degree at most two, with a leaf
in each component, decomposes into disjoint finite PL intervals.
Each boundary retains its original component's degree-one
vertex images. The empty graph gives an empty family.
See Alexander p. 8 and M76 derivation 219. -/
theorem finitePL_interval_components (G : SimpleGraph V) (p : V → E)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2)
    (hleaf : ∀ C : G.ConnectedComponent, ∃ v : C, (G.neighborSet v.val).ncard = 1)
    (hp : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    (∀ C : G.ConnectedComponent,
      IsFinitePLBallPair ℝ (C.toSimpleGraph.segmentCarrier (fun v => p v.val))
        (p '' {v | v ∈ C.supp ∧ (G.neighborSet v).ncard = 1})) ∧
    G.segmentCarrier p = ⋃ C : G.ConnectedComponent,
      C.toSimpleGraph.segmentCarrier (fun v => p v.val) ∧
    Pairwise (fun C D : G.ConnectedComponent =>
      Disjoint (C.toSimpleGraph.segmentCarrier (fun v => p v.val))
        (D.toSimpleGraph.segmentCarrier (fun v => p v.val))) := by
  refine ⟨?_, G.segmentCarrier_eq_iUnion_components p,
    G.pairwise_disjoint_component_segmentCarrier p hp hinter⟩
  intro C
  have hball := C.toSimpleGraph.isFinitePLBallPair_segmentCarrier_of_leaf
    (fun v => p v.val) C.connected_toSimpleGraph
    (fun v => (C.ncard_neighborSet G v).le.trans (hdegree v.val))
    (by
      obtain ⟨v, hv⟩ := hleaf C
      exact ⟨v, (C.ncard_neighborSet G v).trans hv⟩)
    (hp.comp Subtype.val_injective) (fun {_ _ _ _} h h' => hinter h h')
  have hboundary : (fun v : C => p v.val) ''
      {v : C | (C.toSimpleGraph.neighborSet v).ncard = 1} =
        p '' {v | v ∈ C.supp ∧ (G.neighborSet v).ncard = 1} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.val, ⟨v.property, (C.ncard_neighborSet G v).symm.trans hv⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv.1⟩, (C.ncard_neighborSet G ⟨v, hv.1⟩).trans hv.2, rfl⟩
  rwa [hboundary] at hball

end SimpleGraph
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Arcs.PureEdgeInterval
section
/-!
# A whole pure edge complex as a marked interval

Actual graph incidence and a leaf identify the full geometric carrier
with an interval whose boundary is precisely all degree-one vertices.
See Hudson pp.15--19 and PrimeReduction009, section5.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A finite connected pure edge complex with degrees at most two
and an actual leaf is a finite PL interval. Every degree-one vertex
is retained as its boundary. See PrimeReduction009, section5. -/
theorem isFinitePLBallPair_of_pure_edges_with_leaf
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 2 ∧ s ⊆ t)
    (hconn : K.vertexAbstractComplex.edgeGraph.Connected)
    (hdegree : ∀ v, (K.vertexAbstractComplex.edgeGraph.neighborSet v).ncard ≤ 2)
    (hleaf : ∃ v, (K.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1) :
    IsFinitePLBallPair ℝ K.space
      (Subtype.val '' {v : K.vertices |
        (K.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1}) := by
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
  have hball := G.isFinitePLBallPair_segmentCarrier_of_leaf
    ((↑) : K.vertices → E) hconn hdegree hleaf Subtype.val_injective
    (fun {_ _ _ _} hvw hab => hinter hvw hab)
  rwa [hcarrier] at hball

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryEdgeLinkInterval
section
/-!
# The whole boundary-edge link with its original endpoints

The actual one/two facet incidence identifies every leaf of the
complete edge link with the complete original boundary link.
See Hudson pp.15--19 and PrimeReduction009, sections2--5.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- Incidence is needed only along the selected edge. This permits
other boundary pieces away from that edge. See PrimeReduction009. -/
theorem isFinitePLBallPair_boundary_edge_link_of_local_incidence
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4)
    (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E}
    (hfacets : ∀ t ∈ K.faces, s ⊆ t → t.card = 3 →
      (t ∈ L.faces → (K.faceLink t).vertices.ncard = 1) ∧
      (t ∉ L.faces → (K.faceLink t).vertices.ncard = 2))
    (_hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hconn : IsConnected (K.faceLink s).space) :
    IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space := by
  classical
  let J := K.faceLink s
  have hJ : J.faces.Finite := finite_faceLink_faces hK s
  have hlinkle : L.faceLink s ≤ J := fun _ ht =>
    ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
  have hJpure : ∀ t ∈ J.faces, ∃ u ∈ J.faces, u.card = 2 ∧ t ⊆ u := by
    intro t ht
    obtain ⟨u, hu, hstu, hucard⟩ := hpure (s ∪ t) ht.2.2
    have hsu : s ⊆ u := Finset.subset_union_left.trans hstu
    have hcard : (u \ s).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsu, hucard, hscard]
    refine ⟨u \ s, ⟨K.down_closed hu Finset.sdiff_subset
      (Finset.card_pos.mp (by omega)), ?_, ?_⟩, hcard, ?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    · simpa only [Finset.union_sdiff_of_subset hsu] using hu
    · intro x hx
      exact Finset.mem_sdiff.mpr ⟨hstu (Finset.mem_union_right s hx),
        fun hxs => Finset.disjoint_left.mp ht.2.1 hxs hx⟩
  have hdegree (v : J.vertices) :
      (J.vertexAbstractComplex.edgeGraph.neighborSet v).ncard =
        if s ∪ {v.val} ∈ L.faces then 1 else 2 := by
    rw [K.ncard_faceLink_edgeGraph_neighborSet]
    have hv : v.val ∉ s := (K.faceLink_vertices_subset s v.property).2
    have htri : (s ∪ {v.val}).card = 3 := by
      rw [Finset.union_singleton, Finset.card_insert_of_notMem hv, hscard]
    by_cases h : s ∪ {v.val} ∈ L.faces
    · rw [if_pos h]
      exact (hfacets _ v.property.2.2 Finset.subset_union_left htri).1 h
    · rw [if_neg h]
      exact (hfacets _ v.property.2.2 Finset.subset_union_left htri).2 h
  have hleaf (v : J.vertices) :
      (J.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1 ↔
        v.val ∈ (L.faceLink s).vertices := by
    rw [hdegree]
    by_cases h : s ∪ {v.val} ∈ L.faces
    · rw [if_pos h]
      exact iff_of_true rfl ⟨L.down_closed h Finset.subset_union_right
        (Finset.singleton_nonempty _), v.property.2.1, h⟩
    · rw [if_neg h]
      exact iff_of_false (by omega) (fun hv => h hv.2.2)
  have hendne : (L.faceLink s).vertices.Nonempty := by
    by_contra hn
    have hzero := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hzero, Set.ncard_empty] at hends
    omega
  have hsome : ∃ v : J.vertices,
      (J.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1 := by
    obtain ⟨v, hv⟩ := hendne
    let w : J.vertices := ⟨v, hlinkle hv⟩
    exact ⟨w, (hleaf w).mpr hv⟩
  have hboundary : Subtype.val '' {v : J.vertices |
      (J.vertexAbstractComplex.edgeGraph.neighborSet v).ncard = 1} =
        (L.faceLink s).vertices := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hleaf v).mp hv
    · intro hx
      let v : J.vertices := ⟨x, hlinkle hx⟩
      exact ⟨v, (hleaf v).mpr hx, rfl⟩
  have hLspace : (L.faceLink s).space = (L.faceLink s).vertices := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      have hcard := hLcard _ ht.2.2
      rw [Finset.card_union_of_disjoint ht.2.1, hscard] at hcard
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht.1)
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hxt
      subst x
      exact ht
    · exact (L.faceLink s).vertices_subset_space
  have hball := J.isFinitePLBallPair_of_pure_edges_with_leaf hJ hJpure
    (J.connected_edgeGraph_of_isConnected hJ hconn)
    (fun v => by rw [hdegree]; split_ifs <;> omega) hsome
  rwa [hboundary, ← hLspace] at hball

/-- The original boundary-edge link is a finite PL interval with
the entire boundary-subcomplex link as its exact endpoint set.
All generic incidence premises are supplied by the original-model
consumer. See PrimeReduction009. -/
theorem isFinitePLBallPair_boundary_edge_link
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4)
    (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    (hfacets : ∀ t ∈ K.faces, t.card = 3 →
      (t ∈ L.faces → (K.faceLink t).vertices.ncard = 1) ∧
      (t ∉ L.faces → (K.faceLink t).vertices.ncard = 2))
    {s : Finset E} (_hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hconn : IsConnected (K.faceLink s).space) :
    IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space :=
  K.isFinitePLBallPair_boundary_edge_link_of_local_incidence L hK hLK hpure hLcard
    (fun t ht _ => hfacets t ht) _hs hscard hends hconn

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.ProtectedBoundaryEdgeModel
section
/-!
# Complete boundary-edge intervals in the same protected model

The unchanged model supplies the whole original link and its exact
two old-boundary endpoints. All original triangle products and
whole marked carriers persist. See PrimeReduction009.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- The same protected model constructs every complete boundary-edge
interval with the whole old-boundary link as its endpoint set. No
interval, endpoint or connectivity supplier is consumed.
See PrimeReduction009, sections2--5. -/
theorem exists_protected_boundary_edge_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : PLDomain e R) (hDR : D ⊆ R)
    (b : ChartwisePLBall e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite),
      let : Fintype K.faces := hK.fintype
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
      ∀ t ∈ (A 0).faces, t.card = 2 →
        IsFinitePLBallPair ℝ (K.faceLink t).space ((A 0).faceLink t).space := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn, htriangle⟩ :=
    exists_protected_boundary_triangle_model hR he hDR b
  let : Fintype K.faces := hK.fintype
  have hboundary : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ (A 0).space := by
    intro z hz
    rw [hBs]
    exact original_model_mem_image_iff H F g hHF hg
      (frontier_subset_closure.trans he.closed.closure_subset) ⟨z, hz⟩
  have hlocal : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) := by
    intro p hp
    obtain ⟨B, hsource, _, hface, hregion⟩ := hstars p hp
    exact ⟨B, hsource, hface, hregion⟩
  have hcounts := original_chart_stars_facet_incidence K hK (A 0) (hA 0).1
    (hA 0).2.2 H g hg hboundary hpure hlocal
  have hlinks := original_chart_stars_connected_links K hK (A 0) (hA 0).1
    (hA 0).2.2 H g hg hboundary hlocal
  have hBcard : ∀ t ∈ (A 0).faces, t.card ≤ 3 := by
    intro t ht
    obtain ⟨u, _, htu, hucard⟩ := hBpure t ht
    exact (Finset.card_le_card htu).trans (le_of_eq hucard)
  refine ⟨s, F, K, A, H, g, HB, hK, hFc, hF, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, hgPL, hpure, hstars, hfacets, hHB, hBpure, hBedge, hBconn,
    htriangle, ?_⟩
  intro t ht htcard
  exact K.isFinitePLBallPair_boundary_edge_link (A 0) hK (hA 0).1 hpure hBcard
    hcounts ht htcard (hBedge t ht htcard)
    (hlinks t ((hA 0).1 ht) (by omega))

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Simplicial.Mathlib.DualStrictCoface
section
/-!
# Complete coface duals lie in the whole centroid link

A strict coface excludes the smaller face's centroid from every
simplex of its dual. The smaller dual is its centroid's entire
closed star, so this gives literal link containment for whole joint
disks. See Wall013, section 4, Hudson 1969, pp. 8--9, 58--63.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- The whole dual block of a strict coface is a subcomplex of
the smaller face's entire centroid link. In particular a joint
disk lies in each neighboring vertex block's complete boundary.
See Wall013, section 4. -/
theorem barycentricDualBlock_le_link_of_ssubset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    {s t : Finset E} (hs : s ∈ K.faces) (hst : s ⊂ t) :
    K.barycentricDualBlock t ≤ (K.barycentricDualBlock s).link (s.centroid ℝ id) := by
  intro f hf
  have hsf := K.barycentricDualBlock_antitone hst.le hf
  have hjoin : f ∈ ((K.barycentricDualBlock s).closedStar (s.centroid ℝ id)).faces := by
    rw [K.barycentricDualBlock_closedStar_faceCentroid hs]
    exact hsf
  refine ⟨hsf, ?_, hjoin.2⟩
  intro hcenter
  obtain ⟨u, hu, htu, huc⟩ := hf.2 (s.centroid ℝ id) hcenter
  have heq : (⟨u, hu⟩ : K.faces) = ⟨s, hs⟩ := K.faceCentroid_injective huc
  have hus : u = s := congrArg Subtype.val heq
  have hts : t ⊆ s := hus ▸ htu
  exact hst.ne (Finset.Subset.antisymm hst.le hts)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Regions.BoundaryEdgeDualInterval
section
/-!
# The complete boundary-edge dual link with its original endpoints

The actual dual-link map carries each original singleton endpoint to
the corresponding original coface centroid. The entire interval pair
is transported through that same map. See Hudson1969 pp.8--9,58--63
and PrimeReduction010, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- The complete marked face-link interval gives the complete dual
link interval with precisely the original two coface centroids.
The protected boundary-edge model supplies these inputs on its same
complex. See PrimeReduction010, section2. -/
theorem isFinitePLBallPair_dualLink_of_interval
    {s : Finset E} (hs : s ∈ K.faces)
    (a b : (K.faceLink s).vertices)
    (hI : IsFinitePLBallPair ℝ (K.faceLink s).space {(a : E), (b : E)}) :
    IsFinitePLBallPair ℝ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space
      {(s ∪ {(a : E)}).centroid ℝ id, (s ∪ {(b : E)}).centroid ℝ id} := by
  obtain ⟨f, e, he, hvertex, hvalue⟩ := K.exists_finitePL_barycentricDualLink hs
  obtain ⟨g, hg, hge⟩ := he
  have hf : FinitePiecewiseAffineOn f (K.faceLink s).space := by
    apply hg.congr
    intro x hx
    exact (hge ⟨x, hx⟩).symm.trans (hvalue ⟨x, hx⟩)
  have hi : InjOn f (K.faceLink s).space := by
    intro x hx y hy hxy
    apply congrArg Subtype.val (e.injective (show e ⟨x, hx⟩ = e ⟨y, hy⟩ from ?_))
    apply Subtype.ext
    exact (hvalue ⟨x, hx⟩).trans (hxy.trans (hvalue ⟨y, hy⟩).symm)
  have himage : f '' (K.faceLink s).space =
      ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (hvalue ⟨x, hx⟩) ▸ (e ⟨x, hx⟩).property
    · intro y hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      exact (hvalue _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))
  have ha : f a = (s ∪ {(a : E)}).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using hvertex {(a : E)} a.property
  have hb : f b = (s ∪ {(b : E)}).centroid ℝ id := by
    simpa only [Finset.centroid_singleton, id_eq] using hvertex {(b : E)} b.property
  simpa only [himage, image_pair, ha, hb] using hI.image hf hi

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Arcs.IntervalConeModel
section
/-!
# The full triangular cone on a marked interval

The target of the actual boundary-edge dual cone has a level-one
base and its entire three-edge frontier. These are affine coordinates
for the target triangle in PrimeReduction derivation010, section3.
See Hudson1969, pp.15--19,58--63.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.PrimeReduction.IntervalCone

/-- The entire level-one base of the target cone. See derivation010. -/
def base : Set (ℝ × ℝ) := segment ℝ (1, 0) (0, 1)

/-- The actual cone carrier is the standard nondegenerate triangle.
See derivation010, section3. -/
theorem cone_eq_triangle : convexJoin ℝ {(0 : ℝ × ℝ)} base =
    convexHull ℝ (range TriangleDiskModel.rightTriangle) := by
  rw [base, convexJoin_singleton_segment]
  congr 1
  ext x
  simp [TriangleDiskModel.rightTriangle, Prod.zero_eq_mk, or_comm, or_left_comm]

/-- The whole planar frontier consists of the base and both endpoint
rays, including the apex. See derivation010, section3. -/
theorem frontier_cone : frontier (convexJoin ℝ {(0 : ℝ × ℝ)} base) =
    base ∪ convexJoin ℝ {0} {(1, 0), (0, 1)} := by
  rw [cone_eq_triangle,
    TriangleDiskModel.rightTriangle.frontier_convexHull_triangle
      TriangleDiskModel.independent_rightTriangle]
  have hp : ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) = {(1, 0)} ∪ {(0, 1)} := by
    ext x
    simp [or_comm]
  rw [hp, convexJoin_union_right, convexJoin_singletons, convexJoin_singletons]
  ext x
  simp only [Polygon.boundary, Polygon.edgeSet, mem_iUnion, mem_union]
  simp [TriangleDiskModel.rightTriangle, Fin.exists_fin_succ,
    affineSegment_eq_segment, base, Prod.zero_eq_mk, segment_symm,
    or_comm, or_left_comm, or_assoc]

/-- The full target cone, with its complete marked rim, is a finite
PL disk. See derivation010, section3. -/
theorem isFinitePLBallPair_cone :
    IsFinitePLBallPair (ℝ × ℝ) (convexJoin ℝ {(0 : ℝ × ℝ)} base)
      (base ∪ convexJoin ℝ {0} {(1, 0), (0, 1)}) := by
  rw [← frontier_cone, cone_eq_triangle]
  exact TriangleDiskModel.rightTriangle.isFinitePLBallPair_convexHull_triangle
    TriangleDiskModel.independent_rightTriangle

/-- The same base carries its two specified endpoints as a finite
PL interval pair. See derivation010, section3. -/
theorem isFinitePLBallPair_base :
    IsFinitePLBallPair ℝ base ({(1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  let f : ℝ →ᴬ[ℝ] (ℝ × ℝ) := ContinuousAffineMap.lineMap (1, 0) (0, 1)
  have hf : InjOn f (Icc (0 : ℝ) 1) :=
    (AffineMap.lineMap_injective ℝ (by norm_num : ((1, 0) : ℝ × ℝ) ≠ (0, 1))).injOn
  have h := isFinitePLBallPair_affine_interval zero_lt_one f hf
  change IsFinitePLBallPair ℝ ((AffineMap.lineMap (1, 0) (0, 1)) '' Icc 0 1)
    {AffineMap.lineMap (1, 0) (0, 1) (0 : ℝ),
      AffineMap.lineMap (1, 0) (0, 1) (1 : ℝ)} at h
  simpa only [segment_eq_image_lineMap, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, base] using h

/-- Every base point has the same nonzero linear level, so its rays
are distinct and its faces cone linearly. See derivation010, section3. -/
theorem level_base {x : ℝ × ℝ} (hx : x ∈ base) :
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ) x = 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  simpa using hab

end PoincareMT.M76.PrimeReduction.IntervalCone
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Disks.IntervalLinkClosedStarDisk
section
/-!
# The whole closed star of an interval link is a marked disk

Refine an actual interval chart into the original radial link and cone
its same affine formulas. The rim is the entire link and both endpoint
rays. See Hudson1969, pp.15--19,58--63 and PrimeReduction010, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

open PoincareMT.M76.PrimeReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- The literal closed star on an entire marked interval link is a
finite PL disk. Its full rim is precisely that link together with
the two endpoint rays; no convexity or ambient dimension is assumed
for the source star. See PrimeReduction010, section3. -/
theorem isFinitePLBallPair_closedStar_zero_of_interval
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) {a b : E}
    (hI : IsFinitePLBallPair ℝ (K.link 0).space {a, b}) :
    IsFinitePLBallPair (ℝ × ℝ) (K.closedStar 0).space
      ((K.link 0).space ∪ convexJoin ℝ {0} {a, b}) := by
  classical
  obtain ⟨e, he, heb⟩ := hI.exists_homeomorph IntervalCone.isFinitePLBallPair_base
  have hne : (K.link 0).space.Nonempty := ⟨a, hI.1 (by simp)⟩
  obtain ⟨f, ⟨J, hJ, hJs, hf⟩, hef⟩ := he
  obtain ⟨R, hR, hRJ, hRK⟩ := J.exists_finite_refinement_of_space_subset
    (K.link 0) hJ (finite_link_faces hK 0) hJs.subset
  have hRs : R.space = (K.link 0).space := hRJ.space_eq.trans hJs
  have hfR := hRJ.affineOnFaces hf
  have hinj : InjOn f R.space := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hRs ▸ hx⟩ = e ⟨y, hRs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  let L := hfR.embeddedImage hinj
  have hLs : L.space = IntervalCone.base := by
    rw [hfR.embeddedImage_space, hRs]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hef ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hef, e.apply_symm_apply]
  have hlinR := R.linearIndependent_faces_of_face_containment (K.link 0)
    (fun _ hs => linearIndependent_of_mem_link_zero hs) hRK
  have hradR : InjOn (NormedSpace.normalize : E → E) R.space :=
    hRs.symm ▸ K.injOn_normalize_link
  let M := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hM (x : ℝ × ℝ) (hx : x ∈ IntervalCone.base) : M x = 1 :=
    IntervalCone.level_base hx
  have hML (x : ℝ × ℝ) (hx : x ∈ L.space) : M x = 1 := hM x (hLs.subset hx)
  have hlinL := L.linearIndependent_faces_of_linear_level M one_ne_zero hML
  have hradL := M.injOn_normalize_of_level one_ne_zero hML
  have hstar : (K.closedStar 0).space = convexJoin ℝ {0} (K.link 0).space := by
    rw [← coneAtZero_link_eq_closedStar K hzero]
    exact (K.link 0).coneAtZero_space_eq_convexJoin _ _ hne
  have hconeR : (R.coneAtZero hlinR hradR).space = (K.closedStar 0).space := by
    rw [R.coneAtZero_space_eq_convexJoin hlinR hradR (hRs.symm ▸ hne), hRs, hstar]
  have hneL : L.space.Nonempty :=
    ⟨(1, 0), hLs.symm.subset (IntervalCone.isFinitePLBallPair_base.1 (by simp))⟩
  have hconeL : (L.coneAtZero hlinL hradL).space = convexJoin ℝ {0} IntervalCone.base := by
    rw [L.coneAtZero_space_eq_convexJoin hlinL hradL hneL, hLs]
  obtain ⟨g, H, hg, hg0, hbase, hH⟩ :=
    hfR.exists_cone_extension_affine hinj hR hlinR hradR hlinL hradL
  have hHPL : H.IsFinitePL :=
    ⟨g, hg.finitePiecewiseAffineOn (finite_coneAtZero_faces hR hlinR hradR), hH⟩
  let G := (Homeomorph.setCongr hconeR.symm).trans
    (H.trans (Homeomorph.setCongr hconeL))
  have hbd : (K.link 0).space ∪ convexJoin ℝ {0} {a, b} ⊆ (K.closedStar 0).space := by
    rw [hstar]
    exact union_subset (subset_convexJoin_right (singleton_nonempty (0 : E)))
      (convexJoin_mono_right hI.1)
  apply IntervalCone.isFinitePLBallPair_cone.of_homeomorph
    hbd G (hHPL.setCongr hconeR hconeL)
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (mem_convexJoin_zero_iff (K.link 0).space _).mp
    (hstar.subset x.property)
  have hval : (G x : ℝ × ℝ) = r • (e ⟨y, hy⟩ : ℝ × ℝ) := by
    change (H ⟨x, hconeR.symm ▸ x.property⟩ : ℝ × ℝ) = _
    rw [hH, hxy, hg.cone_extension_smul hg0 hbase (hRs.symm ▸ hy) hr, hef ⟨y, hy⟩]
  have hb0 : (0 : ℝ × ℝ) ∉ IntervalCone.base := by
    intro hz
    have h := hM 0 hz
    exact zero_ne_one (by simpa only [map_zero] using h)
  rw [hval, hxy,
    mem_base_union_convexJoin_iff_of_radial hI.1 (by simp) K.zero_notMem_link_space
      K.injOn_normalize_link hy hr,
    mem_base_union_convexJoin_iff_of_radial IntervalCone.isFinitePLBallPair_base.1
      (by simp) hb0 (M.injOn_normalize_of_level one_ne_zero hM) (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.AlexanderBaseConeExtension
section
/-!
# Finite PL extensions along the actual extreme-point rays

Homogenizing an affine formula on the plane L=1 gives a linear
formula on its cone. Thus finite PL maps extend radially without
losing finite PL control at the apex. See Alexander 1924, p. 7
and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace LinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Homogenize a function prescribed on the linear plane L=1.
The total formula is zero when L vanishes, including the apex.
See Alexander p. 7 and M76 derivation 248. -/
noncomputable def radialExtension (L : E →ₗ[ℝ] ℝ) (f : E → F) (x : E) : F :=
  L x • f ((L x)⁻¹ • x)

/-- Homogenization retains every radial parameter over the
prescribed plane, including parameter zero. See M76 derivation
248. -/
theorem radialExtension_smul (L : E →ₗ[ℝ] ℝ) (f : E → F)
    {y : E} (hy : L y = 1) (r : ℝ) :
    L.radialExtension f (r • y) = r • f y := by
  by_cases hr : r = 0
  · simp [radialExtension, hr]
  · simp [radialExtension, map_smul, hy, smul_eq_mul, inv_smul_smul₀ hr]

/-- The radial extension maps the whole cone onto precisely
the cone of the actual base image. See Alexander p. 7 and
M76 derivation 248. -/
theorem radialExtension_image_convexJoin (L : E →ₗ[ℝ] ℝ) (f : E → F)
    {s : Set E} (hL : ∀ x ∈ s, L x = 1) :
    L.radialExtension f '' convexJoin ℝ {0} s = convexJoin ℝ {0} (f '' s) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, r, hr, rfl⟩ := (mem_convexJoin_zero_iff s x).mp hx
    rw [L.radialExtension_smul f (hL y hy)]
    exact (mem_convexJoin_zero_iff _ _).mpr ⟨f y, mem_image_of_mem f hy, r, hr, rfl⟩
  · intro hz
    obtain ⟨w, ⟨y, hy, rfl⟩, r, hr, rfl⟩ :=
      (mem_convexJoin_zero_iff (f '' s) z).mp hz
    exact ⟨r • y, (mem_convexJoin_zero_iff s _).mpr ⟨y, hy, r, hr, rfl⟩,
      L.radialExtension_smul f (hL y hy) r⟩

/-- An embedding between two normalized transverse planes
extends injectively over their full cones. The target height
recovers the radial parameter before base injectivity is used.
See Alexander p. 7 and M76 derivation 248. -/
theorem injOn_radialExtension (L : E →ₗ[ℝ] ℝ) (M : F →ₗ[ℝ] ℝ)
    {f : E → F} {s : Set E} (hL : ∀ x ∈ s, L x = 1)
    (hM : ∀ x ∈ s, M (f x) = 1) (hf : InjOn f s) :
    InjOn (L.radialExtension f) (convexJoin ℝ {0} s) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, r, _, rfl⟩ := (mem_convexJoin_zero_iff s x).mp hx
  obtain ⟨v, hv, t, _, rfl⟩ := (mem_convexJoin_zero_iff s y).mp hy
  rw [L.radialExtension_smul f (hL u hu), L.radialExtension_smul f (hL v hv)] at hxy
  have hrt : r = t := by
    have h := congrArg M hxy
    simpa only [map_smul, hM u hu, hM v hv, smul_eq_mul, mul_one] using h
  subst t
  by_cases hr : r = 0
  · simp [hr]
  · rw [hf hu hv (smul_right_injective F hr hxy)]

end LinearMap

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → F}

/-- An affine formula on each base face homogenizes to a linear
formula on every coned face. This includes the apex face and
does not appeal to continuity of division there. See Alexander
p. 7 and M76 derivation 248. -/
theorem AffineOnFaces.radialExtension (hf : K.AffineOnFaces f)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ x ∈ K.space, L x = 1) :
    (K.coneAtZero (K.linearIndependent_faces_of_linear_level L one_ne_zero hL)
      (L.injOn_normalize_of_level one_ne_zero hL)).AffineOnFaces
      (L.radialExtension f) := by
  intro s hs
  rcases hs.2 with he | hbase
  · have hs0 : s = {0} :=
      ((Finset.erase_eq_empty_iff s 0).mp he).resolve_left hs.1.ne_empty
    refine ⟨ContinuousAffineMap.const ℝ E (0 : F), ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa [hs0] using hx
    simp [hx0, LinearMap.radialExtension]
  · obtain ⟨a, ha⟩ := hf _ hbase
    let b : E →ᴬ[ℝ] F :=
      (a.contLinear + L.toContinuousLinearMap.smulRight (a 0)).toContinuousAffineMap
    refine ⟨b, ?_⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0, LinearMap.radialExtension, b]
    · have hsub : (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
        intro y hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr (Finset.mem_erase.mpr ⟨hy0, hy⟩)
      obtain ⟨y, hy, r, _, rfl⟩ :=
        exists_pos_smul_of_mem_convexHull_insert_zero (convexHull_mono hsub hx) hx0
      have hLy : L y = 1 := hL y (K.convexHull_subset_space hbase hy)
      have haform : a y = a.contLinear y + a 0 :=
        congrFun (a : E →ᵃ[ℝ] F).decomp y
      rw [L.radialExtension_smul f hLy, ha hy, haform]
      simp [b, map_smul, hLy, smul_add]

end Geometry.SimplicialComplex

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite PL map on an actual transverse carrier has a
finite PL radial extension on its exact cone. See Alexander
p. 7 and M76 derivation 248. -/
theorem FinitePiecewiseAffineOn.radialExtension {f : E → F} {s : Set E}
    (hf : FinitePiecewiseAffineOn f s) (hne : s.Nonempty)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ x ∈ s, L x = 1) :
    FinitePiecewiseAffineOn (L.radialExtension f) (convexJoin ℝ {0} s) := by
  classical
  obtain ⟨K, hK, rfl, hf⟩ := hf
  let hlin := K.linearIndependent_faces_of_linear_level L one_ne_zero hL
  let hrad := L.injOn_normalize_of_level one_ne_zero hL
  refine ⟨K.coneAtZero hlin hrad, SimplicialComplex.finite_coneAtZero_faces hK hlin hrad,
    K.coneAtZero_space_eq_convexJoin hlin hrad hne, ?_⟩
  exact hf.radialExtension L hL

end Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite PL homeomorphism of two transverse carriers
extends to a finite PL homeomorphism of their actual cones,
retaining every base point and radial parameter. See Alexander
p. 7 and M76 derivation 248. -/
theorem IsFinitePL.exists_radial_cone_extension {s : Set E} {t : Set F}
    {e : s ≃ₜ t} (he : e.IsFinitePL) (hne : s.Nonempty)
    (L : E →ₗ[ℝ] ℝ) (M : F →ₗ[ℝ] ℝ)
    (hL : ∀ x ∈ s, L x = 1) (hM : ∀ y ∈ t, M y = 1) :
    ∃ H : convexJoin ℝ {0} s ≃ₜ convexJoin ℝ {0} t, H.IsFinitePL ∧
      ∀ (y : s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1),
        (H ⟨r • (y : E), (mem_convexJoin_zero_iff s _).mpr
          ⟨y, y.property, r, hr, rfl⟩⟩ : F) = r • (e y : F) := by
  obtain ⟨f, hf, hef⟩ := he
  have hfm : MapsTo f s t := fun x hx => by
    rw [← hef ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hfi : InjOn f s := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hft : f '' s = t := by
    apply Subset.antisymm (image_subset_iff.mpr hfm)
    intro y hy
    exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property,
      (hef _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  have hF := hf.radialExtension hne L hL
  have hFi := L.injOn_radialExtension M hL (fun x hx => hM _ (hfm hx)) hfi
  have him : L.radialExtension f '' convexJoin ℝ {0} s = convexJoin ℝ {0} t := by
    rw [L.radialExtension_image_convexJoin f hL, hft]
  obtain ⟨G, ⟨g, hg, hGg⟩, hG⟩ := hF.exists_homeomorph_image hFi
  let H := G.trans (Homeomorph.setCongr him)
  refine ⟨H, ⟨g, hg, hGg⟩, ?_⟩
  intro y r hr
  change (G _ : F) = _
  rw [hG, L.radialExtension_smul f (hL y y.property), ← hef]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.AlexanderBaseConeModel
section
/-!
# The tetrahedral model for an extreme-point disk cone

The cone from zero to the standard triangle at height one is
an explicit convex three-ball. Its frontier is exactly the top
triangle and the cone on its rim. See Alexander 1924, p. 7 and
M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace AlexanderBaseConeModel

/-- Place the standard planar triangle at height one, disjoint
from the cone apex. See M76 derivation 248. -/
def lift : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  (ContinuousAffineMap.id ℝ (ℝ × ℝ)).prod (ContinuousAffineMap.const ℝ (ℝ × ℝ) 1)

/-- The actual top disk of the model cone. See Alexander p. 7
and M76 derivation 248. -/
def top : Set ((ℝ × ℝ) × ℝ) := lift '' TriangularRoofModel.base

/-- The rim of the actual top disk. See Alexander p. 7 and
M76 derivation 248. -/
def rim : Set ((ℝ × ℝ) × ℝ) := lift '' frontier TriangularRoofModel.base

/-- Four affine inequalities defining the tetrahedral solid.
See Alexander p. 7 and M76 derivation 248. -/
def solid : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.1.1 + p.1.2 ≤ p.2 ∧ p.2 ≤ 1}

/-- The top disk is a finite PL disk with its exact rim.
See Alexander p. 7 and M76 derivation 248. -/
theorem isFinitePLBallPair_top : IsFinitePLBallPair (ℝ × ℝ) top rim :=
  TriangularRoofModel.isFinitePLBallPair_base.affine_image lift
    (fun _ _ _ _ h => congrArg Prod.fst h)

/-- Every model top point has normalized height one.
See M76 derivation 248. -/
theorem height_top (p : ((ℝ × ℝ) × ℝ)) (hp : p ∈ top) : p.2 = 1 := by
  obtain ⟨x, _, rfl⟩ := hp
  rfl

/-- The model rim is nonempty. This also supplies the common
apex of all its radial segments. See M76 derivation 248. -/
theorem rim_nonempty : rim.Nonempty := by
  refine ⟨lift (0, 0), mem_image_of_mem lift ?_⟩
  rw [TriangularRoofModel.frontier_base]
  norm_num [TriangularRoofModel.roof]

/-- The tetrahedral inequalities describe precisely the actual
cone over the top triangle. See Alexander p. 7 and derivation
248. -/
theorem solid_eq_convexJoin : solid = convexJoin ℝ {0} top := by
  ext p
  rw [mem_convexJoin_zero_iff]
  constructor
  · rintro ⟨hx, hy, hsum, hz⟩
    have hz0 : 0 ≤ p.2 := by linarith
    by_cases hpz : p.2 = 0
    · have hpx : p.1.1 = 0 := by linarith
      have hpy : p.1.2 = 0 := by linarith
      have hbase : ((0, 0) : ℝ × ℝ) ∈ TriangularRoofModel.base := by
        rw [TriangularRoofModel.base_eq_triangle, TriangleDiskModel.mem_right_region_iff]
        norm_num
      refine ⟨lift (0, 0), mem_image_of_mem lift hbase, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      ext <;> simp [hpx, hpy, hpz]
    · let x : ℝ × ℝ := p.2⁻¹ • p.1
      have hbase : x ∈ TriangularRoofModel.base := by
        rw [TriangularRoofModel.base_eq_triangle, TriangleDiskModel.mem_right_region_iff]
        refine ⟨mul_nonneg (inv_nonneg.mpr hz0) hx,
          mul_nonneg (inv_nonneg.mpr hz0) hy, ?_⟩
        have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hz0)
        change p.2⁻¹ * p.1.1 + p.2⁻¹ * p.1.2 ≤ 1
        simpa only [mul_add, inv_mul_cancel₀ hpz] using h
      refine ⟨lift x, mem_image_of_mem lift hbase, p.2, ⟨hz0, hz⟩, ?_⟩
      apply Prod.ext
      · change p.1 = p.2 • (p.2⁻¹ • p.1)
        rw [smul_inv_smul₀ hpz]
      · change p.2 = p.2 * 1
        ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩
    rw [TriangularRoofModel.base_eq_triangle, TriangleDiskModel.mem_right_region_iff] at hx
    change 0 ≤ r * x.1 ∧ 0 ≤ r * x.2 ∧ r * x.1 + r * x.2 ≤ r * 1 ∧ r * 1 ≤ 1
    exact ⟨mul_nonneg hr.1 hx.1, mul_nonneg hr.1 hx.2.1,
      by nlinarith [mul_le_mul_of_nonneg_left hx.2.2 hr.1], by simpa using hr.2⟩

/-- Affine halfspace forms for the model tetrahedron.
See M76 derivation 248. -/
def forms : Fin 4 → ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  let x := ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let y := ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)).toAffineMap
  let z := (LinearMap.snd ℝ (ℝ × ℝ) ℝ).toAffineMap
  ![-x, -y, x + y - z, z - AffineMap.const ℝ ((ℝ × ℝ) × ℝ) 1]

/-- Exact halfspace description of the cone model.
See M76 derivation 248. -/
theorem solid_eq_halfspaces : solid = {p | ∀ i, forms i p ≤ 0} := by
  ext p
  simp only [solid, forms, mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (0 ≤ p.1.1 ∧ 0 ≤ p.1.2 ∧ p.1.1 + p.1.2 ≤ p.2 ∧ p.2 ≤ 1) ↔
    (-p.1.1 ≤ 0 ∧ -p.1.2 ≤ 0 ∧ p.1.1 + p.1.2 - p.2 ≤ 0 ∧ p.2 - 1 ≤ 0)
  constructor <;> rintro ⟨hx, hy, hsum, hz⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

/-- Each tetrahedral face form is nonconstant.
See M76 derivation 248. -/
theorem forms_linear_ne_zero (i : Fin 4) : (forms i).linear ≠ 0 := by
  intro hzero
  have h := LinearMap.congr_fun hzero (((1, 1), 1) : (ℝ × ℝ) × ℝ)
  fin_cases i <;> norm_num [forms] at h

/-- The solid cone is closed. See M76 derivation 248. -/
theorem isClosed_solid : IsClosed solid := by
  rw [solid_eq_halfspaces]
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (forms i).continuous_of_finiteDimensional
    continuous_const

/-- Interior points satisfy all four inequalities strictly.
See Alexander p. 7 and M76 derivation 248. -/
theorem interior_solid : interior solid =
    {p | 0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.1 + p.1.2 < p.2 ∧ p.2 < 1} := by
  rw [solid_eq_halfspaces, interior_finite_affine_halfspaces _ forms_linear_ne_zero]
  ext p
  simp only [forms, mem_ofPred_eq, Fin.forall_fin_succ, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (-p.1.1 < 0 ∧ -p.1.2 < 0 ∧ p.1.1 + p.1.2 - p.2 < 0 ∧ p.2 - 1 < 0) ↔
    (0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.1 + p.1.2 < p.2 ∧ p.2 < 1)
  constructor <;> rintro ⟨hx, hy, hsum, hz⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith⟩

/-- The model cone has compact carrier in the ambient
three-dimensional space. See M76 derivation 248. -/
theorem isCompact_solid : IsCompact solid := by
  have hc : IsCompact (Icc (((0, 0), 0) : (ℝ × ℝ) × ℝ) ((1, 1), 1)) := isCompact_Icc
  apply hc.of_isClosed_subset isClosed_solid
  rintro p ⟨hx, hy, hsum, hz⟩
  exact ⟨⟨⟨hx, hy⟩, by linarith⟩, ⟨⟨by linarith, by linarith⟩, hz⟩⟩

/-- The model cone has nonempty three-dimensional interior.
See M76 derivation 248. -/
theorem interior_solid_nonempty : (interior solid).Nonempty := by
  refine ⟨((1 / 8, 1 / 8), 1 / 2), ?_⟩
  rw [interior_solid]
  norm_num

/-- The whole frontier is exactly the top disk together with
the cone on its rim, including the apex. See Alexander p. 7
and M76 derivation 248. -/
theorem frontier_solid : frontier solid = top ∪ convexJoin ℝ {0} rim := by
  rw [frontier, isClosed_solid.closure_eq, interior_solid]
  ext p
  constructor
  · rintro ⟨hp, hn⟩
    rw [solid_eq_convexJoin, mem_convexJoin_zero_iff] at hp
    obtain ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩ := hp
    by_cases hr0 : r = 0
    · right
      obtain ⟨z, hz⟩ := rim_nonempty
      exact (mem_convexJoin_zero_iff _ _).mpr ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩,
        by simp [hr0]⟩
    · by_cases hr1 : r = 1
      · left
        change r • lift x ∈ lift '' TriangularRoofModel.base
        simpa only [hr1, one_smul] using mem_image_of_mem lift hx
      · right
        have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
        have hrlt : r < 1 := lt_of_le_of_ne hr.2 hr1
        have hroof : TriangularRoofModel.roof x = 0 := by
          apply le_antisymm _ ((TriangularRoofModel.roof_nonneg_iff x).mpr hx)
          by_contra h
          have hpos : 0 < TriangularRoofModel.roof x := lt_of_not_ge h
          simp only [TriangularRoofModel.roof, lt_min_iff] at hpos
          apply hn
          change 0 < r * x.1 ∧ 0 < r * x.2 ∧ r * x.1 + r * x.2 < r * 1 ∧ r * 1 < 1
          exact ⟨mul_pos hrpos hpos.1, mul_pos hrpos hpos.2.1,
            by nlinarith [mul_pos hrpos hpos.2.2], by simpa using hrlt⟩
        have hxrim : lift x ∈ rim := mem_image_of_mem lift (by
          rw [TriangularRoofModel.frontier_base]
          exact hroof)
        exact (mem_convexJoin_zero_iff _ _).mpr ⟨lift x, hxrim, r, hr, rfl⟩
  · intro hp
    have hrt : rim ⊆ top := isFinitePLBallPair_top.1
    have hpS : p ∈ solid := by
      rw [solid_eq_convexJoin]
      rcases hp with hp | hp
      · exact (mem_convexJoin_zero_iff _ _).mpr ⟨p, hp, 1, ⟨zero_le_one, le_rfl⟩,
          by simp⟩
      · obtain ⟨y, hy, r, hr, hpr⟩ := (mem_convexJoin_zero_iff _ _).mp hp
        exact (mem_convexJoin_zero_iff _ _).mpr ⟨y, hrt hy, r, hr, hpr⟩
    refine ⟨hpS, ?_⟩
    intro hi
    rcases hp with hp | hp
    · exact (ne_of_lt hi.2.2.2) (height_top p hp)
    · obtain ⟨_, ⟨x, hx, rfl⟩, r, hr, rfl⟩ := (mem_convexJoin_zero_iff _ _).mp hp
      have hxroof : TriangularRoofModel.roof x = 0 := by
        rwa [TriangularRoofModel.frontier_base] at hx
      change 0 < r * x.1 ∧ 0 < r * x.2 ∧ r * x.1 + r * x.2 < r * 1 ∧ r * 1 < 1 at hi
      have hrpos : 0 < r := by
        by_contra hn
        have hr0 : r = 0 := le_antisymm (not_lt.mp hn) hr.1
        simp [hr0] at hi
      have hxpos : 0 < TriangularRoofModel.roof x := by
        simp only [TriangularRoofModel.roof, lt_min_iff]
        exact ⟨by nlinarith [hi.1], by nlinarith [hi.2.1],
          by nlinarith [hi.2.2.1]⟩
      exact hxpos.ne' hxroof

/-- The actual cone on the standard top disk is a finite PL
three-ball with its complete boundary explicitly retained.
See Alexander p. 7 and M76 derivation 248. -/
theorem isFinitePLBallPair_cone : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
    (convexJoin ℝ {0} top) (top ∪ convexJoin ℝ {0} rim) := by
  classical
  let H := Finset.univ.image forms
  have hrep : solid = {p | ∀ A ∈ H, A p ≤ 0} := by
    rw [solid_eq_halfspaces]
    ext p
    simp [H]
  have h := isFinitePLBallPair_of_affine_halfspaces isCompact_solid H hrep
    interior_solid_nonempty
  rwa [frontier_solid, solid_eq_convexJoin] at h

end AlexanderBaseConeModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.AlexanderBaseConeBall
section
/-!
# Actual finite PL three-balls coned from transverse disks

A finite PL disk in a transverse plane cones to a finite PL
three-ball. Its complete specified boundary is the original
disk together with the cone on its rim. See Alexander 1924,
p. 7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A radial point lies on the top or lateral boundary exactly
at the apex, at the top parameter, or over the base rim. The
rim is nonempty, so its cone contains the apex. See Alexander
p. 7 and M76 derivation 248. -/
theorem LinearMap.mem_base_union_convexJoin_iff (L : E →ₗ[ℝ] ℝ)
    {s b : Set E} (hb : b ⊆ s) (hbne : b.Nonempty)
    (hL : ∀ x ∈ s, L x = 1) {y : E} (hy : y ∈ s)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    r • y ∈ s ∪ convexJoin ℝ {0} b ↔ r = 0 ∨ r = 1 ∨ y ∈ b := by
  constructor
  · rintro (hs | hs)
    · right
      left
      have h := hL (r • y) hs
      simpa only [map_smul, hL y hy, smul_eq_mul, mul_one] using h
    · obtain ⟨z, hz, t, _, hrt⟩ := (mem_convexJoin_zero_iff b _).mp hs
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · have hrt' : r = t := by
          have h := congrArg L hrt
          simpa only [map_smul, hL y hy, hL z (hb hz), smul_eq_mul, mul_one] using h
        subst t
        exact Or.inr (Or.inr ((smul_right_injective E hr0 hrt).symm ▸ hz))
  · rintro (hr0 | hr1 | hyb)
    · right
      obtain ⟨z, hz⟩ := hbne
      exact (mem_convexJoin_zero_iff b _).mpr
        ⟨z, hz, 0, ⟨le_rfl, zero_le_one⟩, by simp [hr0]⟩
    · left
      simpa only [hr1, one_smul] using hy
    · right
      exact (mem_convexJoin_zero_iff b _).mpr ⟨y, hyb, r, hr, rfl⟩

namespace Set

variable [FiniteDimensional ℝ E]

/-- Coning an actual finite PL disk in a transverse plane
constructs a finite PL three-ball. The original disk and the
cone on its entire rim give its exact specified boundary.
See Alexander p. 7 and M76 derivation 248. -/
theorem IsFinitePLBallPair.convexJoin_zero {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (L : E →ₗ[ℝ] ℝ)
    (hL : ∀ x ∈ d, L x = 1) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (convexJoin ℝ {0} d)
      (d ∪ convexJoin ℝ {0} q) := by
  obtain ⟨e, he, heb⟩ := hd.exists_homeomorph AlexanderBaseConeModel.isFinitePLBallPair_top
  have hdne : d.Nonempty := hd.sdiff_nonempty.mono sdiff_subset
  have hqne : q.Nonempty := by
    obtain ⟨z, hz⟩ := AlexanderBaseConeModel.rim_nonempty
    let w : AlexanderBaseConeModel.top :=
      ⟨z, AlexanderBaseConeModel.isFinitePLBallPair_top.1 hz⟩
    refine ⟨e.symm w, (heb (e.symm w)).mpr ?_⟩
    simpa only [e.apply_symm_apply] using hz
  let M := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hM (z : ((ℝ × ℝ) × ℝ)) (hz : z ∈ AlexanderBaseConeModel.top) : M z = 1 :=
    AlexanderBaseConeModel.height_top z hz
  obtain ⟨H, hH, hHr⟩ := he.exists_radial_cone_extension hdne L M hL hM
  have hbd : d ∪ convexJoin ℝ {0} q ⊆ convexJoin ℝ {0} d := by
    apply union_subset
    · exact subset_convexJoin_right (singleton_nonempty (0 : E))
    · exact convexJoin_mono_right hd.1
  apply AlexanderBaseConeModel.isFinitePLBallPair_cone.of_homeomorph hbd H hH
  intro x
  obtain ⟨y, hy, r, hr, hxy⟩ := (mem_convexJoin_zero_iff d _).mp x.property
  have hval : (H x : (ℝ × ℝ) × ℝ) = r • (e ⟨y, hy⟩ : (ℝ × ℝ) × ℝ) := by
    have hx : x = ⟨r • y, (mem_convexJoin_zero_iff d _).mpr ⟨y, hy, r, hr, rfl⟩⟩ :=
      Subtype.ext hxy
    rw [hx]
    exact hHr ⟨y, hy⟩ r hr
  rw [hval, hxy, L.mem_base_union_convexJoin_iff hd.1 hqne hL hy hr,
    M.mem_base_union_convexJoin_iff AlexanderBaseConeModel.isFinitePLBallPair_top.1
      AlexanderBaseConeModel.rim_nonempty hM (e ⟨y, hy⟩).property hr,
    heb ⟨y, hy⟩]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AlexanderBaseConeAffine
section
/-!
# Endpoint cones in the original affine coordinates

Translate the actual extremum to zero and normalize the section
height. The resulting finite PL three-ball transports back to
the original apex and the original disk, with both boundary
pieces retained exactly. See Alexander 1924, p. 7 and M76
derivation 248.
-/

set_option autoImplicit false

open Set Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Affine maps preserve the union of actual joining segments,
including when either carrier is nonconvex. See the coordinate
transport in M76 derivation 248. -/
theorem AffineMap.image_convexJoin (f : E →ᵃ[ℝ] F) (s t : Set E) :
    f '' convexJoin ℝ s t = convexJoin ℝ (f '' s) (f '' t) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, hxab⟩ := mem_convexJoin.mp hx
    refine mem_convexJoin.mpr ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, ?_⟩
    rw [← image_segment ℝ f]
    exact mem_image_of_mem f hxab
  · intro hz
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hzab⟩ := mem_convexJoin.mp hz
    rw [← image_segment ℝ f] at hzab
    obtain ⟨x, hx, rfl⟩ := hzab
    exact ⟨x, mem_convexJoin.mpr ⟨a, ha, b, hb, hx⟩, rfl⟩

namespace Set

variable [FiniteDimensional ℝ E]

/-- The actual cone from an arbitrary point to a finite PL disk
in a disjoint affine plane is a finite PL three-ball. Its exact
specified boundary is the original disk and the cone on its
rim. No three-ball filling is a hypothesis. See Alexander p. 7
and M76 derivation 248. -/
theorem IsFinitePLBallPair.convexJoin_of_affine_level {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) (A : E →ᵃ[ℝ] ℝ)
    (p : E) {c : ℝ} (hpc : A p ≠ c) (hA : ∀ x ∈ d, A x = c) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (convexJoin ℝ {p} d)
      (d ∪ convexJoin ℝ {p} q) := by
  let down : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E - ContinuousAffineMap.const ℝ E p
  let up : E →ᴬ[ℝ] E := ContinuousAffineMap.id ℝ E + ContinuousAffineMap.const ℝ E p
  have hdown : Function.Injective down := by
    intro x y h
    have h' := congrArg (fun z : E => z + p) (show x - p = y - p from h)
    simpa only [sub_add_cancel] using h'
  have hup : Function.Injective up := by
    intro x y h
    exact add_right_cancel (show x + p = y + p from h)
  have hpair := hd.affine_image down hdown.injOn
  let L : E →ₗ[ℝ] ℝ := (c - A p)⁻¹ • A.linear
  have hL : ∀ x ∈ down '' d, L x = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    change (c - A p)⁻¹ * A.linear (x - p) = 1
    have hdiff : A.linear (x - p) = A x - A p := by
      simpa only [vsub_eq_sub] using A.linearMap_vsub x p
    rw [hdiff, hA x hx, inv_mul_cancel₀ (sub_ne_zero.mpr hpc.symm)]
  have hcone := (hpair.convexJoin_zero L hL).affine_image up hup.injOn
  have him (s : Set E) : up '' (down '' s) = s := by
    rw [image_image]
    exact (image_congr (fun x _ => show up (down x) = x by simp [up, down])).trans (image_id s)
  have hjoin (s : Set E) :
      up '' convexJoin ℝ {0} (down '' s) = convexJoin ℝ {p} s := by
    change (up : E →ᵃ[ℝ] E) '' convexJoin ℝ {0} (down '' s) = _
    rw [(up : E →ᵃ[ℝ] E).image_convexJoin, image_singleton]
    change convexJoin ℝ {up 0} (up '' (down '' s)) = convexJoin ℝ {p} s
    rw [him]
    simp [up]
  rwa [image_union, hjoin d, him d, hjoin q] at hcone

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Disks.TranslatedIntervalStarDisk
section
/-!
# Interval-link disks at the original geometric center

Translate the same complex to zero, cone its complete interval link,
and return by the same affine inverse. Both whole endpoint rays and
the entire link remain the rim. See Hudson1969, pp.58--63 and
PrimeReduction010, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- An original closed star with a complete interval link is a disk
whose whole boundary is the link and both original endpoint rays.
The center need not be zero. See PrimeReduction010, section3. -/
theorem isFinitePLBallPair_closedStar_of_interval
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p a b : E} (hp : p ∈ K.vertices)
    (hI : IsFinitePLBallPair ℝ (K.link p).space {a, b}) :
    IsFinitePLBallPair (ℝ × ℝ) (K.closedStar p).space
      ((K.link p).space ∪ convexJoin ℝ {p} {a, b}) := by
  classical
  let t : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have htp : t p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have hti0 : t.symm 0 = p := by rw [← htp, t.symm_apply_apply]
  let hf := K.affineOnFaces_affine t.toContinuousAffineMap
  let J := hf.embeddedImage t.injective.injOn
  have hJ : J.faces.Finite := hf.embeddedImage_finite t.injective.injOn hK
  have hJstar : (J.closedStar 0).space = t '' (K.closedStar p).space := by
    have h := hf.embeddedImage_closedStar_space t.injective.injOn hp
    change (J.closedStar (t p)).space = t '' (K.closedStar p).space at h
    simpa only [htp] using h
  have hJlink : (J.link 0).space = t '' (K.link p).space := by
    have h := hf.embeddedImage_link_space t.injective.injOn hp
    change (J.link (t p)).space = t '' (K.link p).space at h
    simpa only [htp] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices t.injective.injOn]
    exact ⟨p, hp, htp⟩
  have hIJ : IsFinitePLBallPair ℝ (J.link 0).space {t a, t b} := by
    rw [hJlink]
    have h := hI.affine_image t.toContinuousAffineMap t.injective.injOn
    change IsFinitePLBallPair ℝ (t '' (K.link p).space) (t '' {a, b}) at h
    simpa only [image_pair] using h
  have hball := J.isFinitePLBallPair_closedStar_zero_of_interval hJ hzJ hIJ
  have hback (S : Set E) : t.symm '' (t '' S) = S := by simp
  have hcone : t.symm '' convexJoin ℝ {(0 : E)} {t a, t b} =
      convexJoin ℝ {p} {a, b} := by
    change t.symm.toAffineEquiv.toAffineMap '' convexJoin ℝ {(0 : E)} {t a, t b} = _
    rw [AffineMap.image_convexJoin]
    change convexJoin ℝ (t.symm '' {(0 : E)}) (t.symm '' {t a, t b}) = _
    simp only [image_singleton, image_pair, hti0, t.symm_apply_apply]
  have himage := hball.affine_image t.symm.toContinuousAffineMap t.symm.injective.injOn
  change IsFinitePLBallPair (ℝ × ℝ) (t.symm '' (J.closedStar 0).space)
    (t.symm '' ((J.link 0).space ∪ convexJoin ℝ {0} {t a, t b})) at himage
  simpa only [image_union, hJstar, hJlink, hback, hcone] using himage

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.General.OriginalStarConeCarrier
section
/-!
# The complete radial carrier at an original vertex

The translated geometric cone identity retains every ray at the
original center. It identifies the entire boundary-edge boundary dual
from its two-point link. See Hudson1969, pp.8--9,58--63 and
PrimeReduction010, section4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- The whole original closed star is exactly the cone on its entire
nonempty link. The formula uses the actual center and original rays.
See PrimeReduction010, sections3--4. -/
theorem closedStar_space_eq_convexJoin_link (K : SimplicialComplex ℝ E)
    {p : E} (hp : p ∈ K.vertices) (hne : (K.link p).space.Nonempty) :
    (K.closedStar p).space = convexJoin ℝ {p} (K.link p).space := by
  classical
  let t : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have htp : t p = 0 := by change -p + p = 0; exact neg_add_cancel p
  have hti0 : t.symm 0 = p := by rw [← htp, t.symm_apply_apply]
  let hf := K.affineOnFaces_affine t.toContinuousAffineMap
  let J := hf.embeddedImage t.injective.injOn
  have hJstar : (J.closedStar 0).space = t '' (K.closedStar p).space := by
    have h := hf.embeddedImage_closedStar_space t.injective.injOn hp
    change (J.closedStar (t p)).space = t '' (K.closedStar p).space at h
    simpa only [htp] using h
  have hJlink : (J.link 0).space = t '' (K.link p).space := by
    have h := hf.embeddedImage_link_space t.injective.injOn hp
    change (J.link (t p)).space = t '' (K.link p).space at h
    simpa only [htp] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices t.injective.injOn]
    exact ⟨p, hp, htp⟩
  have hconeJ : (J.closedStar 0).space = convexJoin ℝ {0} (J.link 0).space := by
    rw [← coneAtZero_link_eq_closedStar J hzJ]
    exact (J.link 0).coneAtZero_space_eq_convexJoin _ _ (hJlink.symm ▸ hne.image t)
  have hback (S : Set E) : t.symm '' (t '' S) = S := by simp
  calc
    (K.closedStar p).space = t.symm '' (J.closedStar 0).space := by rw [hJstar, hback]
    _ = t.symm '' convexJoin ℝ {0} (J.link 0).space := congrArg (image t.symm) hconeJ
    _ = convexJoin ℝ {p} (K.link p).space := by
      change t.symm.toAffineEquiv.toAffineMap '' convexJoin ℝ {(0 : E)} (J.link 0).space = _
      rw [AffineMap.image_convexJoin]
      change convexJoin ℝ (t.symm '' {(0 : E)}) (t.symm '' (J.link 0).space) = _
      rw [image_singleton, hti0, hJlink, hback]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.PrimeReduction.Disks.BoundaryEdgeDualDisk
section
/-!
# The entire boundary-edge dual disk with its actual old-boundary arc

The original two boundary cofaces fix the complete endpoint set of
both dual links. The actual closed-star cone then identifies the whole
old-boundary dual, not a chosen subarc. See Hudson1969, pp.8--9,58--63
and PrimeReduction010, sections2--4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]

/-- The complete original interval fixes both triangle cofaces and
both full dual-link endpoint sets. These are the actual marks used
by the following disk and arc constructions. See Prime010, sections2--4. -/
theorem exists_boundary_edge_dual_link_data
    (hLK : L ≤ K) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hI : IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space) :
    ∃ t u : Finset E, t ∈ L.faces ∧ u ∈ L.faces ∧
      t.card = 3 ∧ u.card = 3 ∧ s ⊆ t ∧ s ⊆ u ∧ t ≠ u ∧
      (∀ v ∈ L.faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      ((L.barycentricDualBlock s).link (s.centroid ℝ id)).space =
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      IsFinitePLBallPair ℝ ((K.barycentricDualBlock s).link (s.centroid ℝ id)).space
        {t.centroid ℝ id, u.centroid ℝ id} := by
  classical
  obtain ⟨a, b, hab, hverts⟩ := Set.ncard_eq_two.mp hends
  have ha : a ∈ (L.faceLink s).vertices := hverts.symm.subset (by simp)
  have hb : b ∈ (L.faceLink s).vertices := hverts.symm.subset (by simp)
  have hlinkle : L.faceLink s ≤ K.faceLink s :=
    fun _ ht => ⟨hLK ht.1, ht.2.1, hLK ht.2.2⟩
  have hLspace : (L.faceLink s).space = {a, b} := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
      have hc := hLcard _ ht.2.2
      rw [Finset.card_union_of_disjoint ht.2.1, hscard] at hc
      have hpos := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht.1)
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxt
      subst x
      exact hverts.subset ht
    · exact hverts.symm.subset.trans (L.faceLink s).vertices_subset_space
  let t := s ∪ {a}
  let u := s ∪ {b}
  have ht : t ∈ L.faces := ha.2.2
  have hu : u ∈ L.faces := hb.2.2
  have hta : a ∉ s := (L.faceLink_vertices_subset s ha).2
  have hub : b ∉ s := (L.faceLink_vertices_subset s hb).2
  have htc : t.card = 3 := by
    change (s ∪ {a}).card = 3
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hta, hscard]
  have huc : u.card = 3 := by
    change (s ∪ {b}).card = 3
    rw [Finset.union_singleton, Finset.card_insert_of_notMem hub, hscard]
  have hcofaces (v : Finset E) (hv : v ∈ L.faces) (hsv : s ⊆ v)
      (hvc : v.card = 3) : v = t ∨ v = u := by
    have hc : (v \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsv, hvc, hscard]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzlink : v \ s ∈ (L.faceLink s).faces := by
      refine ⟨L.down_closed hv Finset.sdiff_subset (Finset.card_pos.mp (by omega)), ?_, ?_⟩
      · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
      · simpa only [Finset.union_sdiff_of_subset hsv] using hv
    have hzvert : z ∈ (L.faceLink s).vertices := by
      change {z} ∈ (L.faceLink s).faces
      rwa [hz] at hzlink
    have hzv : s ∪ {z} = v := by rw [← hz, Finset.union_sdiff_of_subset hsv]
    rcases hverts.subset hzvert with he | he
    · exact Or.inl (hzv.symm.trans (congrArg (fun w => s ∪ {w}) he))
    · exact Or.inr (hzv.symm.trans (congrArg (fun w => s ∪ {w}) he))
  have hMlink := L.barycentricDualBlock_link_space_of_paired_facet hLcard
    hs ht hu hscard htc huc Finset.subset_union_left Finset.subset_union_left hcofaces
  let ak : (K.faceLink s).vertices := ⟨a, hlinkle ha⟩
  let bk : (K.faceLink s).vertices := ⟨b, hlinkle hb⟩
  have hNlink := K.isFinitePLBallPair_dualLink_of_interval (hLK hs) ak bk
    (by simpa only [hLspace] using hI)
  refine ⟨t, u, ht, hu, htc, huc, Finset.subset_union_left,
    Finset.subset_union_left, ?_, hcofaces, hMlink, hNlink⟩
  intro he
  have hamem : a ∈ u := he ▸ (show a ∈ t from Finset.mem_union_right _ (by simp))
  rcases Finset.mem_union.mp hamem with has | hab'
  · exact hta has
  · exact hab (Finset.mem_singleton.mp hab')

/-- The original complete boundary-edge interval supplies a disk
whose entire rim includes the full old-boundary dual. All inputs
are supplied on the same protected model by Prime009; no disk or
collar is assumed. See PrimeReduction010, sections2--4. -/
theorem isFinitePLBallPair_boundary_edge_dual
    (hLK : L ≤ K) (hLcard : ∀ t ∈ L.faces, t.card ≤ 3)
    {s : Finset E} (hs : s ∈ L.faces) (hscard : s.card = 2)
    (hends : (L.faceLink s).vertices.ncard = 2)
    (hI : IsFinitePLBallPair ℝ (K.faceLink s).space (L.faceLink s).space) :
    IsFinitePLBallPair (ℝ × ℝ) (K.barycentricDualBlock s).space
      (((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∪
        (L.barycentricDualBlock s).space) := by
  obtain ⟨t, u, _, _, _, _, _, _, _, _, hMlink, hNlink⟩ :=
    K.exists_boundary_edge_dual_link_data L hLK hLcard hs hscard hends hI
  have hMne : ((L.barycentricDualBlock s).link (s.centroid ℝ id)).space.Nonempty := by
    rw [hMlink]
    simp
  have hMcone := (L.barycentricDualBlock s).closedStar_space_eq_convexJoin_link
    (L.faceCentroid_mem_barycentricDualBlock_vertices hs) hMne
  rw [L.barycentricDualBlock_closedStar_faceCentroid hs, hMlink] at hMcone
  have hball := (K.barycentricDualBlock s).isFinitePLBallPair_closedStar_of_interval
    (K.barycentricDualBlock_finite s) (K.faceCentroid_mem_barycentricDualBlock_vertices (hLK hs))
    hNlink
  change IsFinitePLBallPair (ℝ × ℝ)
    ((K.barycentricDualBlock s).closedStar (s.centroid ℝ id)).space
    (((K.barycentricDualBlock s).link (s.centroid ℝ id)).space ∪
      convexJoin ℝ {s.centroid ℝ id} {t.centroid ℝ id, u.centroid ℝ id}) at hball
  simpa only [K.barycentricDualBlock_closedStar_faceCentroid (hLK hs),
    ← hMcone] using hball

end Geometry.SimplicialComplex
end
