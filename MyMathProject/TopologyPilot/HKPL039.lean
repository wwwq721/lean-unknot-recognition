-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL033
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL038

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteChartFacePosition
section
set_option maxHeartbeats 1200000
/-!
# Actual coordinate motion for one original source-face step

Construct the clipped source and protected prefix, and the exact
lower images of every previously processed face. The proved finite
motion theorem then acts against those unchanged original targets.
All target simplex bounds retain their own original source face.
See Hudson1969, Lemma4.6, and Dehn032, sections4 and6.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Produce the actual small coordinate motion for one original
finite face step. Both protected carriers and every comparison
polyhedron are constructed from the two original chartwise PL maps.
No chosen general-position data is an input.
See Dehn032, sections4 and6. -/
theorem exists_original_face_coordinate_position
    {E F X Y ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → OpenPartialHomeomorph X F} {d : κ → OpenPartialHomeomorph Y F}
    (K K₀ K₁ : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {h : E → Y} (hh : PolyhedralPLInCharts d h K.space)
    (σ : Finset E) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (σ : Set E))
    (Q : OpenPartialHomeomorph X F) (B : OpenPartialHomeomorph Y F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (hB : ∀ i, (d i).symm.trans B ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (σ : Set E),
      x ∉ K₀.space → Q (f x) ∈ interior J.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P P₀ : SimplicialComplex ℝ F) (L : K₀.faces → SimplicialComplex ℝ F),
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (h '' convexHull ℝ (τ.val : Set E) ∩ B.source) ∩ J.space ∧
        ∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧
      ∃ R T T₀ : SimplicialComplex ℝ F,
        R.faces.Finite ∧ R.IsSubdivision J ∧ T ≤ R ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : PLCarrierMotion J.space P₀.space ε,
          R.AffineOnFaces (H.map 1) ∧
          (∃ V : SimplicialComplex ℝ F,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          ∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set F) ∪ (b : Set F)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set F))))
                (convexHull ℝ (b : Set F)) := by
  have hK₁fin : K₁.faces.Finite := hK.subset hK₁
  have hK₀fin : K₀.faces.Finite := hK₁fin.subset hK₀
  let : Finite K₀.faces := hK₀fin.to_subtype
  have hf₁ := hf.restrict_finite K₁ hK₁fin (SimplicialComplex.space_subset_of_le hK₁)
  obtain ⟨P, P₀, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront⟩ :=
    hf₁.exists_prefix_face_chart_carriers K₁ K₀ hK₁fin hK₀ hsource Q hQ J hJ hJQ hfree
  choose L hL hLs hLdim using fun τ : K₀.faces =>
    hh.exists_finite_face_chart_image K hK (hK₁ (hK₀ τ.property)) B hB J hJ hJB
  obtain ⟨R, T, T₀, hR, hRJ, hT, hTs, hT₀, hT₀s, hfull, H, hHaff, hHimage, hHfaces⟩ :=
    J.exists_protected_finite_polyhedron_position P P₀ hJ hP hP₀ hcv hP₀P hPJ hfront
      L hL hε
  exact ⟨P, P₀, L, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront,
    fun τ => ⟨hL τ, hLs τ, hLdim τ⟩,
    R, T, T₀, hR, hRJ, hT, hTs, hT₀, hT₀s, hfull, H, hHaff, hHimage, hHfaces⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.SupportedChartMotionMargin
section
set_option maxHeartbeats 1200000
/-!
# A concrete finite margin for retained original chart neighborhoods

Pull the compact parts of the given sets inside the actual support
back to coordinates. Their positive neighborhood margins control the
constructed small coordinate motion. Outside that support the map is
the identity. This asserts chart containment, not crossing stability.
See Hudson1969, Lemma4.6, and Dehn032, section4.
-/

set_option autoImplicit false

open Set Metric

namespace OpenPartialHomeomorph

/-- Choose one positive coordinate bound preserving finitely many
original compact sets inside their specified open neighborhoods.
The conclusion uses the actual full chart formula and exterior
identity of a supported motion. See Dehn032, section4. -/
theorem exists_supported_motion_margin
    {E X ι : Type*} [MetricSpace E] [TopologicalSpace X] [T2Space X] [Finite ι]
    (Q : OpenPartialHomeomorph E X) {C : Set E}
    (hC : IsCompact C) (hCQ : C ⊆ Q.source)
    (A U : ι → Set X) (hA : ∀ i, IsCompact (A i))
    (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, A i ⊆ U i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : E → E) (g : X → X),
      EqOn g (Q ∘ H ∘ Q.symm) Q.target → EqOn g id (Q '' C)ᶜ →
      (∀ z ∈ C, dist (H z) z < ε) → ∀ i, MapsTo g (A i) (U i) := by
  classical
  have hB : IsCompact (Q '' C) :=
    hC.image_of_continuousOn (Q.continuousOn.mono hCQ)
  have htarget (i : ι) : A i ∩ Q '' C ⊆ Q.target := by
    rintro x ⟨_, z, hz, rfl⟩
    exact Q.map_source (hCQ hz)
  let T (i : ι) : Set E := Q.symm '' (A i ∩ Q '' C)
  have hT (i : ι) : IsCompact (T i) :=
    ((hA i).inter_right hB.isClosed).image_of_continuousOn
      (Q.symm.continuousOn.mono (htarget i))
  have hTU (i : ι) : T i ⊆ Q.source ∩ Q ⁻¹' U i := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨Q.map_target (htarget i hx), ?_⟩
    change Q (Q.symm x) ∈ U i
    rw [Q.right_inv (htarget i hx)]
    exact hAU i hx.1
  choose δ hδ hδU using fun i =>
    (hT i).exists_thickening_subset_open (Q.isOpen_inter_preimage (hU i)) (hTU i)
  obtain ⟨ε, hε, hgap⟩ := (Set.toFinite (univ : Set ι)).exists_pos_lt_positive_values
    δ (by norm_num : (0 : ℝ) < 1)
  refine ⟨ε, hε.1, ?_⟩
  intro H g hchart hout hsmall i x hxA
  by_cases hxC : x ∈ Q '' C
  · obtain ⟨z, hz, rfl⟩ := hxC
    have hzT : z ∈ T i :=
      ⟨Q z, ⟨hxA, mem_image_of_mem Q hz⟩, Q.left_inv (hCQ hz)⟩
    have hzU := hδU i (mem_thickening_iff.mpr
      ⟨z, hzT, (hsmall z hz).trans (hgap i (mem_univ i) (hδ i))⟩)
    rw [hchart (Q.map_source (hCQ hz))]
    change Q (H (Q.symm (Q z))) ∈ U i
    rw [Q.left_inv (hCQ hz)]
    exact hzU.2
  · rw [hout hxC]
    exact hAU i hxA

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.InteriorFace
section
set_option maxHeartbeats 1200000
/-!
# One actual original interior-face motion with every old face retained

The unchanged Step constructs the lower comparison map. Choose the
actual full or half support and a finite compact margin for all original
face neighborhoods, perform the proved coordinate motion, and transport
it into the original upper atlas. The entire old prefix and frontier
are fixed, and every original face remains in its assigned neighborhood.
See Hudson1969, Lemma4.6, and Dehn032, sections4 and6.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct one original interior-phase face motion, with actual
finite comparison certificates, whole-prefix and whole-frontier
fixation, both original PL transition families and all retained face
neighborhoods. The coordinate motion is produced internally from the
original Step and finite surface. See Dehn032, sections4 and6. -/
theorem Step.exists_interior_surface_face_motion
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (hfaceK : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {boundary : Set V} (hrim : boundary ⊆ K₀.space)
    {R Fmark : Set M} (hF : Fmark ⊆ frontier R)
    {j : V → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (hproper : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary)
    (Q : OpenPartialHomeomorph t.Carrier E)
    (B : OpenPartialHomeomorph s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (hface : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (hmodel : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ τ, IsOpen (U τ))
    (hretain : ∀ τ : K.faces, MapsTo j (convexHull ℝ (τ.val : Set V)) (U τ)) :
    ∃ (Jrel P P₀ : SimplicialComplex ℝ E)
      (L : K₀.faces → SimplicialComplex ℝ E) (ε : ℝ),
      Jrel.faces.Finite ∧ Convex ℝ Jrel.space ∧ Jrel.space ⊆ J.space ∧
      (∀ x ∈ convexHull ℝ (face : Set V),
        x ∉ K₀.space → Q (j x) ∈ interior Jrel.space) ∧ 0 < ε ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (j '' K₁.space ∩ Q.source) ∩ Jrel.space ∧
      P₀.space = Q '' (j '' K₀.space ∩ Q.source) ∩ Jrel.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ Jrel.space ∧
      P.space ∩ frontier Jrel.space ⊆ P₀.space ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
          convexHull ℝ (τ.val : Set V) ∩ B.source) ∩ Jrel.space ∧
        ∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧
      ∃ R₀ T T₀ : SimplicialComplex ℝ E,
        R₀.faces.Finite ∧ R₀.IsSubdivision Jrel ∧ T ≤ R₀ ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : PLCarrierMotion Jrel.space P₀.space ε,
          R₀.AffineOnFaces (H.map 1) ∧
          (∃ V : SimplicialComplex ℝ E,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          (∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set E) ∪ (b : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set E))))
                (convexHull ℝ (b : Set E))) ∧
          ∃ G : I → t.Carrier ≃ₜ t.Carrier,
            Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
            Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ a, EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source) ∧
            (∀ a, EqOn (G a) id (Q.symm '' Jrel.space)ᶜ) ∧
            (∀ a, EqOn (G a) id (j '' K₀.space)) ∧
            (∀ a, EqOn (G a) id (frontier (t.projection ⁻¹' R))) ∧
            (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G a) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).toOpenPartialHomeomorph.trans (t.charts l)) ∈
                piecewiseAffineGroupoid E) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈
                piecewiseAffineGroupoid E) ∧
            ∀ a τ, MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
  classical
  let : Finite K.faces := hK.to_subtype
  obtain ⟨Jrel, hJrel, hrelcv, hrelJ, hfree, hrelmodel⟩ :=
    step.exists_interior_surface_face_carrier K K₀ hfaceK hrim hjR hproper Q B hval hmaps
      J hJ hcv hface hmodel
  have hrelQ : Jrel.space ⊆ Q.target := hrelJ.trans hJQ
  have hrelB : Jrel.space ⊆ B.target := hrelQ.trans htarget.subset
  let A (τ : K.faces) : Set t.Carrier := j '' convexHull ℝ (τ.val : Set V)
  have hA (τ : K.faces) : IsCompact (A τ) :=
    (τ.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hj.continuousOn.mono (K.convexHull_subset_space τ.property))
  obtain ⟨ε, hε, hmargin⟩ := Q.symm.exists_supported_motion_margin
    (Jrel.isCompact_space_of_finite hJrel) hrelQ A U hA hU
    (fun τ => by rintro _ ⟨x, hx, rfl⟩; exact hretain τ hx)
  have hproj : PolyhedralPLInCharts s.charts
      ((step.projection ∘ step.inclusion) ∘ j) K.space :=
    hj.project step.chartIndex (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ => congrFun (step.chart_forward k) x)
  obtain ⟨P, P₀, L, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront, hL,
    R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hHimage, hHfaces⟩ :=
    exists_original_face_coordinate_position K K₀ K₁ hK hK₀ hK₁ hj hproj face hsource
      Q B hQ hB Jrel hJrel hrelcv hrelQ hrelB hfree hε
  have huppermodel : Q.source ⊆ interior (t.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        Jrel.space ⊆ {z | 0 ≤ ell z} ∧
        ∀ z ∈ Q.target, Q.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ ell z := by
    rcases hrelmodel with ⟨_, hinside⟩ | ⟨ell, hell, hJs, hhalf, _⟩
    · exact Or.inl hinside
    · refine Or.inr ⟨ell, hell, hJs.subset.trans inter_subset_right, ?_⟩
      intro z hz
      simpa only [Q.right_inv hz] using hhalf (Q.symm z) (Q.map_target hz)
  have hFup : t.projection ⁻¹' Fmark ⊆ frontier (t.projection ⁻¹' R) := by
    rw [t.frontier_region R]
    exact preimage_mono hF
  obtain ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, _, _,
    hGfront, hGregion, hGPL, hGinvPL⟩ :=
    H.exists_interior_chart_motion Jrel hJrel Q.symm hrelQ
      (hP₀P.trans (hPJ.trans hrelQ)) t.charts t.compatible hQ hFup huppermodel
  have hformula (a : I) : EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source :=
    hGQ a
  have hprefix (a : I) : EqOn (G a) id (j '' K₀.space) :=
    Q.symm.eqOn_of_fixed_clipped_carrier hrelQ hP₀s (hprotected a) (hGout a)
  have hkeep (a : I) (τ : K.faces) :
      MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
    intro x hx
    exact hmargin (H.map a) (G a) (hformula a) (hGout a)
      (fun z _ => H.small a z) τ (mem_image_of_mem j hx)
  exact ⟨Jrel, P, P₀, L, ε, hJrel, hrelcv, hrelJ, hfree, hε,
    hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront, hL,
    R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hHimage, hHfaces, G, hG, hGinv, hzero, hformula, hGout,
    hprefix, hGfront, hGregion, hGPL, hGinvPL, hkeep⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineLevelPolyhedronPosition
section
set_option maxHeartbeats 1200000
/-!
# Actual affine-level motion of original finite polyhedra

The common source/protection/frontier refinement is constructed from
the original polyhedra. The finite level motion then returns to their
literal original carriers and retains the whole tangent-displacement
equation. See Dehn030, sections3--5.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.SimplicialComplex

/-- Construct the affine-level protected motion directly from original
finite polyhedra in a finite convex support carrier. The output retains
the exact original source image and whole protected carrier, with one
actual refinement for all original target faces. See Dehn030, section4. -/
theorem exists_protected_affine_level_polyhedron_position
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (hP₀P : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (hfront : P.space ∩ frontier J.space ⊆ P₀.space)
    (A : AffineSubspace ℝ E) (hPA : P.space ⊆ A)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    (hLA : ∀ i, (L i).space ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ R K K₀ : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      ∃ H : PLCarrierMotion J.space P₀.space ε,
        R.AffineOnFaces (H.map 1) ∧
        (∀ t x, H.map t x - x ∈ A.direction) ∧
        (∃ S : SimplicialComplex ℝ E,
          S.faces.Finite ∧ S.space = H.map 1 '' P.space) ∧
        ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
          affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = A ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
              (convexHull ℝ (t : Set E)) := by
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, hK₀s,
    hfull, hQ, hQs, hfree⟩ :=
    J.exists_protected_carrier_refinement P P₀ hJ hP hP₀ hcv hP₀P hPJ hfront
  have hRs : R.space = J.space := hRJ.space_eq
  have hRcv : Convex ℝ R.space := hRs.symm ▸ hcv
  have hRQfront : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have hK₀Q : K₀.space ⊆ Q.space := by
    rw [hK₀s, hQs]
    exact subset_union_left
  have hKA : K.space ⊆ A := by
    rw [hKs]
    exact hPA
  obtain ⟨H, hHaff, hHfixed, hHdir, hHfaces⟩ :=
    exists_protected_affine_level_complex_position R Q K K₀ hR hRcv hQ hRQfront hK
      hfull hK₀Q hfree A hKA L hL hLA hε
  let F : PLCarrierMotion J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      fixed_protected := fun t x hx => hHfixed t x (hK₀s.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      finitePL := by
        rw [← hRs]
        exact H.finitePL
      small := H.small }
  refine ⟨R, K, K₀, hR, hRJ, hK, hKs, hK₀, hK₀s, hfull,
    F, hHaff, hHdir, ?_, hHfaces⟩
  have hKaff : K.AffineOnFaces (H.map 1) := fun s hs => hHaff s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨hKaff.embeddedImage hinj, hKaff.embeddedImage_finite hinj (hR.subset hK), ?_⟩
  rw [hKaff.embeddedImage_space hinj, hKs]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteChartLevelFacePosition
section
set_option maxHeartbeats 1200000
/-!
# Actual affine-level coordinate motion for one original rim face

The complete original prefix and active face determine the clipped
source polyhedra. Each previously processed lower face gives its
literal comparison image in the same affine level. Apply the proved
finite level-motion construction on the full ambient support box.
See Hudson1969, Lemma4.6, and Dehn032, sections4--5.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Construct the small level-preserving motion from the actual
original chartwise PL maps and their complete affine-level equations.
The support is the full ambient carrier; it is not intersected with
the region halfspace. See Dehn032, section5. -/
theorem exists_original_level_face_coordinate_position
    {E F X Y ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → OpenPartialHomeomorph X F} {d : κ → OpenPartialHomeomorph Y F}
    (K K₀ K₁ : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    {h : E → Y} (hh : PolyhedralPLInCharts d h K.space)
    (σ : Finset E) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (σ : Set E))
    (Q : OpenPartialHomeomorph X F) (B : OpenPartialHomeomorph Y F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (hB : ∀ i, (d i).symm.trans B ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (σ : Set E),
      x ∉ K₀.space → Q (f x) ∈ interior J.space)
    (A : AffineSubspace ℝ F)
    (hsourceA : ∀ x ∈ K₁.space, f x ∈ Q.source → Q (f x) ∈ A)
    (htargetA : ∀ x ∈ K₀.space, h x ∈ B.source → B (h x) ∈ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (P P₀ : SimplicialComplex ℝ F) (L : K₀.faces → SimplicialComplex ℝ F),
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (f '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (f '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧ P.space ⊆ A ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (h '' convexHull ℝ (τ.val : Set E) ∩ B.source) ∩ J.space ∧
        (∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧ (L τ).space ⊆ A) ∧
      ∃ R T T₀ : SimplicialComplex ℝ F,
        R.faces.Finite ∧ R.IsSubdivision J ∧ T ≤ R ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : PLCarrierMotion J.space P₀.space ε,
          R.AffineOnFaces (H.map 1) ∧
          (∀ t x, H.map t x - x ∈ A.direction) ∧
          (∃ V : SimplicialComplex ℝ F,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          ∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set F) ∪ (b : Set F)) = A ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set F))))
                (convexHull ℝ (b : Set F)) := by
  have hK₁fin : K₁.faces.Finite := hK.subset hK₁
  have hK₀fin : K₀.faces.Finite := hK₁fin.subset hK₀
  let : Finite K₀.faces := hK₀fin.to_subtype
  have hf₁ := hf.restrict_finite K₁ hK₁fin (SimplicialComplex.space_subset_of_le hK₁)
  obtain ⟨P, P₀, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront⟩ :=
    hf₁.exists_prefix_face_chart_carriers K₁ K₀ hK₁fin hK₀ hsource Q hQ J hJ hJQ hfree
  have hPA : P.space ⊆ A := by
    intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, _⟩ := hPs.subset hz
    exact hsourceA x hx hfx
  choose L hL hLs hLdim using fun τ : K₀.faces =>
    hh.exists_finite_face_chart_image K hK (hK₁ (hK₀ τ.property)) B hB J hJ hJB
  have hLA (τ : K₀.faces) : (L τ).space ⊆ A := by
    intro z hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hhx⟩, rfl⟩, _⟩ := (hLs τ).subset hz
    exact htargetA x (K₀.convexHull_subset_space τ.property hx) hhx
  obtain ⟨R, T, T₀, hR, hRJ, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hHdir, hHimage, hHfaces⟩ :=
    J.exists_protected_affine_level_polyhedron_position P P₀ hJ hP hP₀ hcv hP₀P hPJ
      hfront A hPA L hL hLA hε
  exact ⟨P, P₀, L, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront, hPA,
    fun τ => ⟨hL τ, hLs τ, hLdim τ, hLA τ⟩,
    R, T, T₀, hR, hRJ, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hHdir, hHimage, hHfaces⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineLevelPreservation
section
set_option maxHeartbeats 1200000
/-!
# Complete level preservation from tangent displacements

The zero plane is the actual affine translate of the height kernel.
A homeomorphism whose displacement lies in that kernel preserves every
height and every corresponding preimage, including the closed and open
halfspaces. See Dehn030, section5.
-/

set_option autoImplicit false

open Set

namespace AffineMap

/-- Construct the entire zero affine plane of a nonconstant scalar
functional, with its exact direction kernel. No zero-level point is
supplied as an extra assumption. See Dehn030, section5. -/
theorem exists_zero_level_affineSubspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ell : E →ᵃ[ℝ] ℝ) (hell : ell.linear ≠ 0) :
    ∃ A : AffineSubspace ℝ E,
      (A : Set E) = {x | ell x = 0} ∧ A.direction = ell.linear.ker := by
  obtain ⟨p, hp⟩ := (ell.linear_surjective_iff.mp (LinearMap.surjective hell)) 0
  refine ⟨AffineSubspace.mk' p ell.linear.ker, ?_, AffineSubspace.direction_mk' _ _⟩
  ext x
  change ell.linear (x - p) = 0 ↔ ell x = 0
  have hval : ell.linear (x - p) = ell x - ell p := ell.linearMap_vsub x p
  rw [hval, hp, sub_zero]

end AffineMap

namespace Homeomorph

/-- Kernel-valued displacement preserves the full affine height at
every ambient point. See Dehn030, section5. -/
theorem affine_height_eq_of_displacement_mem_ker
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E ≃ₜ E) (ell : E →ᵃ[ℝ] ℝ)
    (hdir : ∀ x, H x - x ∈ ell.linear.ker) (x : E) :
    ell (H x) = ell x := by
  have hz : ell.linear (H x - x) = 0 := hdir x
  have heq : ell.linear (H x - x) = ell (H x) - ell x :=
    ell.linearMap_vsub (H x) x
  exact sub_eq_zero.mp (heq.symm.trans hz)

/-- The actual homeomorphism and inverse preserve every preimage of
the affine height. Closed halfspaces, zero planes and strict halfspaces
are all instances of this whole-set equality. See Dehn030, section5. -/
theorem affine_height_preimages_of_displacement_mem_ker
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E ≃ₜ E) (ell : E →ᵃ[ℝ] ℝ)
    (hdir : ∀ x, H x - x ∈ ell.linear.ker) (S : Set ℝ) :
    H ⁻¹' (ell ⁻¹' S) = ell ⁻¹' S ∧
      H.symm ⁻¹' (ell ⁻¹' S) = ell ⁻¹' S := by
  have hheight := H.affine_height_eq_of_displacement_mem_ker ell hdir
  constructor
  · ext x
    change ell (H x) ∈ S ↔ ell x ∈ S
    rw [hheight x]
  · ext x
    change ell (H.symm x) ∈ S ↔ ell x ∈ S
    have h := hheight (H.symm x)
    rw [H.apply_symm_apply] at h
    rw [h]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierMarkedChartMotion
section
set_option maxHeartbeats 1200000
/-!
# Actual original chart motion with its entire boundary mark

Assemble the constructed coordinate family, whole original transition
formulas and the literal region model. One actual family retains the
full region, frontier and marked boundary set at every time.
See Hudson1969, Lemma4.6, and Dehn031, sections2--4.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry.PLCarrierMotion

/-- Transport a constructed coordinate motion into the original atlas,
preserving the whole region and its entire marked boundary set.
All fields concern this same actual family. See Dehn031, sections2--4. -/
theorem exists_marked_chart_motion {E X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [T2Space X]
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    {P : Set E} {ε : ℝ} (H : PLCarrierMotion J.space P ε)
    (Q : OpenPartialHomeomorph E X) (hJQ : J.space ⊆ Q.source)
    (hPQ : P ⊆ Q.source) (e : ι → OpenPartialHomeomorph X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hQ : ∀ i, (e i).symm.trans Q.symm ∈ piecewiseAffineGroupoid E)
    {B : Set E} {R F W : Set X}
    (hmodel : ∀ z ∈ Q.source, Q z ∈ R ↔ z ∈ B)
    (hB : ∀ t z, H.map t z ∈ B ↔ z ∈ B)
    (hF : F = frontier R ∩ W) (hsupport : Q '' J.space ⊆ W) :
    ∃ G : I → X ≃ₜ X,
      Continuous (fun p : I × X => G p.1 p.2) ∧
      Continuous (fun p : I × X => (G p.1).symm p.2) ∧
      (∀ y, G 0 y = y) ∧
      (∀ t, EqOn (G t)
        (Q.symm.trans ((H.map t).toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t) id (Q '' J.space)ᶜ) ∧
      (∀ t, EqOn (G t) id (Q '' P)) ∧
      (∀ t, EqOn (G t).symm
        (Q.symm.trans ((H.map t).symm.toOpenPartialHomeomorph.trans Q)) Q.target) ∧
      (∀ t, EqOn (G t).symm id (Q '' J.space)ᶜ) ∧
      (∀ t, (G t) ⁻¹' R = R ∧ (G t) ⁻¹' frontier R = frontier R ∧
        (G t) ⁻¹' F = F) ∧
      (∀ t i j, (e i).symm.trans ((G t).toOpenPartialHomeomorph.trans (e j)) ∈
        piecewiseAffineGroupoid E) ∧
      (∀ t i j, (e i).symm.trans ((G t).symm.toOpenPartialHomeomorph.trans (e j)) ∈
        piecewiseAffineGroupoid E) := by
  obtain ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, hGinvQ, hGinvout⟩ :=
    exists_chart_motion J hJ H Q hJQ hPQ
  have hfix (t : I) : EqOn (H.map t) id J.spaceᶜ := by
    intro x hx
    exact H.outside t x (fun hi => hx (interior_subset hi))
  have hregion (t : I) : (G t) ⁻¹' R = R :=
    Q.supported_chart_preimage_region (H.map t) (G t) hJQ (hfix t)
      (hGQ t) (hGout t) hmodel (hB t)
  have hmark (t : I) :=
    (G t).preimage_frontier_mark_of_supported (hregion t) (hGout t) hsupport
  have htrans (t : I) := chart_transitions J hJ H Q hJQ e he hQ t (G t)
    (hGQ t) (hGout t)
  refine ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, hGinvQ, hGinvout,
    ?_, fun t => (htrans t).1, fun t => (htrans t).2⟩
  intro t
  refine ⟨hregion t, (hmark t).1, ?_⟩
  rw [hF]
  exact (hmark t).2

end Geometry.PLCarrierMotion
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.BoundaryFace
section
set_option maxHeartbeats 1200000
/-!
# Boundary-face motion for an arbitrary finite surface source

The actual frontier image forces the paired chart to be a boundary chart.
Construct level-preserving coordinate and ambient motions with the complete
original mark and all previously normalized faces retained. This generalizes
OriginalBoundaryFaceMotion to annulus sources with repeated projected rims.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct the actual original boundary-face motion from the unchanged
Step, frontier image and retained paired chart. Both the affine zero plane
and finite level-position data are constructed. The complete mark,
prefix, original PL atlas and all face neighborhoods are retained.
See Dehn032, sections4--5. -/
theorem Step.exists_boundary_surface_face_motion
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (hfaceK : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    {R Fmark W : Set M} (hF : Fmark = frontier R ∩ W)
    {j : V → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hfrontier : MapsTo j K₁.space (frontier (t.projection ⁻¹' R)))
    (Q : OpenPartialHomeomorph t.Carrier E)
    (B : OpenPartialHomeomorph s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (hmark : Q.source ⊆ t.projection ⁻¹' W)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (hface : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (hmodel : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ τ, IsOpen (U τ))
    (hretain : ∀ τ : K.faces, MapsTo j (convexHull ℝ (τ.val : Set V)) (U τ)) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (A : AffineSubspace ℝ E)
      (P P₀ : SimplicialComplex ℝ E) (L : K₀.faces → SimplicialComplex ℝ E) (ε : ℝ),
      ell.toAffineMap.linear ≠ 0 ∧ (A : Set E) = {z | ell z = 0} ∧
      A.direction = ell.toAffineMap.linear.ker ∧ 0 < ε ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = Q '' (j '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (j '' K₀.space ∩ Q.source) ∩ J.space ∧
      P₀.space ⊆ P.space ∧ P.space ⊆ J.space ∧
      P.space ∩ frontier J.space ⊆ P₀.space ∧ P.space ⊆ A ∧
      (∀ τ : K₀.faces, (L τ).faces.Finite ∧
        (L τ).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
          convexHull ℝ (τ.val : Set V) ∩ B.source) ∩ J.space ∧
        (∀ a ∈ (L τ).faces, a.card ≤ τ.val.card) ∧ (L τ).space ⊆ A) ∧
      ∃ R₀ T T₀ : SimplicialComplex ℝ E,
        R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ T ≤ R₀ ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        ∃ H : PLCarrierMotion J.space P₀.space ε,
          R₀.AffineOnFaces (H.map 1) ∧
          (∀ a z, ell (H.map a z) = ell z) ∧
          (∃ V : SimplicialComplex ℝ E,
            V.faces.Finite ∧ V.space = H.map 1 '' P.space) ∧
          (∀ τ a, a ∈ T.faces → a ∉ T₀.faces → ∀ b, b ∈ (L τ).faces →
            affineSpan ℝ (H.map 1 '' (a : Set E) ∪ (b : Set E)) = A ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (a : Set E))))
                (convexHull ℝ (b : Set E))) ∧
          ∃ G : I → t.Carrier ≃ₜ t.Carrier,
            Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
            Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ a, EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source) ∧
            (∀ a, EqOn (G a) id (Q.symm '' J.space)ᶜ) ∧
            (∀ a, EqOn (G a) id (j '' K₀.space)) ∧
            (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G a) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
              (G a) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).toOpenPartialHomeomorph.trans (t.charts l)) ∈
                piecewiseAffineGroupoid E) ∧
            (∀ a k l, (t.charts k).symm.trans
              ((G a).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈
                piecewiseAffineGroupoid E) ∧
            ∀ a τ, MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
  classical
  let : Finite K.faces := hK.to_subtype
  have hlowerfront (x : V) (hx : x ∈ K₁.space) :
      step.projection (step.inclusion (j x)) ∈ frontier (s.projection ⁻¹' R) := by
    have hxfront := hfrontier hx
    rw [step.frontier_preimage R] at hxfront
    exact hxfront
  have hboundary : ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
      (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
      ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0 := by
    rcases hmodel with hinside | hboundary
    · obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces hfaceK
      have hxσ : x ∈ convexHull ℝ (face : Set V) := subset_convexHull ℝ _ hx
      have hxK₁ : x ∈ K₁.space := hsource.symm.subset (Or.inr hxσ)
      exact False.elim ((hlowerfront x hxK₁).2 (hinside (hmaps (hface x hxσ).1)))
    · exact hboundary
  obtain ⟨ell, hell, hhalf, hfront⟩ := hboundary
  obtain ⟨A, hAs, hAdir⟩ := ell.toAffineMap.exists_zero_level_affineSubspace hell
  have hsourceA : ∀ x ∈ K₁.space, j x ∈ Q.source → Q (j x) ∈ A := by
    intro x hx hxQ
    change Q (j x) ∈ (A : Set E)
    rw [hAs]
    change ell (Q (j x)) = 0
    rw [hval]
    exact (hfront _ (hmaps hxQ)).mp (hlowerfront x hx)
  have htargetA : ∀ x ∈ K₀.space,
      step.projection (step.inclusion (j x)) ∈ B.source →
        B (step.projection (step.inclusion (j x))) ∈ A := by
    intro x hx hxB
    change B (step.projection (step.inclusion (j x))) ∈ (A : Set E)
    rw [hAs]
    exact (hfront _ hxB).mp
      (hlowerfront x (SimplicialComplex.space_subset_of_le hK₀ hx))
  let Z (τ : K.faces) : Set t.Carrier := j '' convexHull ℝ (τ.val : Set V)
  have hZ (τ : K.faces) : IsCompact (Z τ) :=
    (τ.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hj.continuousOn.mono (K.convexHull_subset_space τ.property))
  obtain ⟨ε, hε, hmargin⟩ := Q.symm.exists_supported_motion_margin
    (J.isCompact_space_of_finite hJ) hJQ Z U hZ hU
    (fun τ => by rintro _ ⟨x, hx, rfl⟩; exact hretain τ hx)
  have hproj : PolyhedralPLInCharts s.charts
      ((step.projection ∘ step.inclusion) ∘ j) K.space :=
    hj.project step.chartIndex (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ => congrFun (step.chart_forward k) x)
  obtain ⟨P, P₀, L, hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hPfront, hPA, hL,
    R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hHdir, hHimage, hHfaces⟩ :=
    exists_original_level_face_coordinate_position K K₀ K₁ hK hK₀ hK₁ hj hproj face hsource
      Q B hQ hB J hJ hcv hJQ (hJQ.trans htarget.subset)
      (fun x hx _ => (hface x hx).2) A hsourceA htargetA hε
  have hheight (a : I) (z : E) : ell (H.map a z) = ell z := by
    apply (H.map a).affine_height_eq_of_displacement_mem_ker ell.toAffineMap
    intro y
    rw [← hAdir]
    exact hHdir a y
  have hupper : ∀ z ∈ Q.target, Q.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ ell z := by
    intro z hz
    rw [step.region_preimage R]
    change step.projection (step.inclusion (Q.symm z)) ∈ s.projection ⁻¹' R ↔ _
    calc
      step.projection (step.inclusion (Q.symm z)) ∈ s.projection ⁻¹' R ↔
          0 ≤ ell (B (step.projection (step.inclusion (Q.symm z)))) :=
        hhalf _ (hmaps (Q.map_target hz))
      _ ↔ 0 ≤ ell z := by rw [← hval, Q.right_inv hz]
  have hFup : t.projection ⁻¹' Fmark =
      frontier (t.projection ⁻¹' R) ∩ t.projection ⁻¹' W := by
    rw [hF, preimage_inter, t.frontier_region R]
  have hsupport : Q.symm '' J.space ⊆ t.projection ⁻¹' W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hmark (Q.map_target (hJQ hz))
  obtain ⟨G, hG, hGinv, hzero, hGQ, hGout, hprotected, _, _,
    hGregion, hGPL, hGinvPL⟩ :=
    H.exists_marked_chart_motion J hJ Q.symm hJQ (hP₀P.trans (hPJ.trans hJQ))
      t.charts t.compatible hQ hupper
      (fun a z => by change 0 ≤ ell (H.map a z) ↔ 0 ≤ ell z; rw [hheight]) hFup hsupport
  have hformula (a : I) : EqOn (G a) (Q.symm ∘ H.map a ∘ Q) Q.source := hGQ a
  have hprefix (a : I) : EqOn (G a) id (j '' K₀.space) :=
    Q.symm.eqOn_of_fixed_clipped_carrier hJQ hP₀s (hprotected a) (hGout a)
  have hkeep (a : I) (τ : K.faces) :
      MapsTo (G a ∘ j) (convexHull ℝ (τ.val : Set V)) (U τ) := by
    intro x hx
    exact hmargin (H.map a) (G a) (hformula a) (hGout a)
      (fun z _ => H.small a z) τ (mem_image_of_mem j hx)
  exact ⟨ell, A, P, P₀, L, ε, hell, hAs, hAdir, hε,
    hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hPfront, hPA, hL,
    R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
    H, hHaff, hheight, hHimage, hHfaces,
    G, hG, hGinv, hzero, hformula, hGout, hprefix, hGregion, hGPL, hGinvPL, hkeep⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.FaceProducer
section
set_option maxHeartbeats 1200000
/-!
# Construct the actual face-motion data in either original phase

The literal boundary-first prefix decides which of the two proved
geometric producers applies. Both branches build their coordinate
polyhedra, small motion, original family and retained neighborhoods.
This is the constructor consumed inside the finite induction, with
no face-position or motion supplier among its inputs.
See Hudson1969, Lemma4.6, and the Dehn032 finite-assembly supplement,
sections1--4.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Build the complete geometric output record from the actual
Step, current proper map and retained original face chart. The
record is constructed in both phases, never assumed as a supplier.
See Dehn032 finite-assembly supplement, sections1--4. -/
theorem Step.exists_surface_face_motion_data
    {s t : Stage e S f r C} (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {face : Finset V} (hfaceK : face ∈ K.faces)
    (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (boundary : Bool) (rimSet : Set V)
    (hphase : (boundary = true → K₁.space ⊆ rimSet) ∧
      (boundary = false → rimSet ⊆ K₀.space))
    {R Fmark W : Set M} (hF : Fmark = frontier R ∩ W)
    {j : V → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (hproper : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ rimSet)
    (Q : OpenPartialHomeomorph t.Carrier E)
    (B : OpenPartialHomeomorph s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E)
    (htarget : Q.target = B.target)
    (hval : ∀ y, Q y = B (step.projection (step.inclusion y)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    (hmark : boundary = true → Q.source ⊆ t.projection ⁻¹' W)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target)
    (hface : ∀ x ∈ convexHull ℝ (face : Set V),
      j x ∈ Q.source ∧ Q (j x) ∈ interior J.space)
    (hmodel : B.source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ a, IsOpen (U a))
    (hretain : ∀ a : K.faces, MapsTo j (convexHull ℝ (a.val : Set V)) (U a)) :
    Nonempty (MarkedSurfaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary) := by
  cases boundary with
  | false =>
    obtain ⟨Jrel, P, P₀, L, ε, hJrel, hrelcv, hrelJ, hactive, hε,
      hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront, hL,
      R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
      H, hHaff, hHimage, hHfaces,
      G, hG, hGinv, hzero, hformula, hout, hprefix, hGfront, hregion,
      hGPL, hGinvPL, hkeep⟩ :=
      step.exists_interior_surface_face_motion K K₀ K₁ hK hK₀ hK₁ hfaceK hsource
        (hphase.2 rfl) (hF.subset.trans inter_subset_left) hj hjR hproper Q B hQ hB
        htarget hval hmaps J hJ hcv hJQ hface hmodel U hU hretain
    obtain ⟨V, hV, hVs⟩ := hHimage
    exact ⟨{
      support := Jrel
      source := P
      fixedSource := P₀
      targets := L
      plane := ⊤
      support_finite := hJrel
      support_convex := hrelcv
      support_subset := hrelJ
      support_upper := hrelJ.trans hJQ
      support_lower := (hrelJ.trans hJQ).trans htarget.subset
      source_finite := hP
      protected_finite := hP₀
      source_space := hPs
      protected_space := hP₀s
      protected_subset := hP₀P
      source_subset := hPJ
      active_supported := by
        intro x hx hxold
        rcases hsource.subset hx with hxprefix | hxface
        · exact False.elim (hxold hxprefix)
        · exact hactive x hxface hxold
      frontier_protected := hfront
      targets_finite := fun a => (hL a).1
      targets_space := fun a => (hL a).2.1
      targets_card := fun a => (hL a).2.2
      subdivision := R₀
      freeComplex := T
      fixedComplex := T₀
      subdivision_finite := hR₀
      subdivides := hR₀J
      free_le := hT
      free_space := hTs
      fixed_le := hT₀
      fixed_space := hT₀s
      fixed_full := hfull
      epsilon := ε
      epsilon_pos := hε
      coordinates := H
      endpoint_affine := hHaff
      endpointImage := V
      endpointImage_finite := hV
      endpointImage_space := hVs
      position := hHfaces
      boundary_support := fun h => Bool.noConfusion h
      boundary_plane := fun h => Bool.noConfusion h
      interior_plane := fun _ => rfl
      ambient := G
      continuous_ambient := hG
      continuous_inverse := hGinv
      zero := hzero
      chart_formula := hformula
      exterior := hout
      prefix_fixed := hprefix
      region := fun a => (hregion a).1
      mark := fun a => (hregion a).2
      frontier_fixed := fun _ => hGfront
      original_PL := hGPL
      original_inverse_PL := hGinvPL
      retained := hkeep }⟩
  | true =>
    obtain ⟨ell, A, P, P₀, L, ε, hell, hAs, hAdir, hε,
      hP, hP₀, hPs, hP₀s, hP₀P, hPJ, hfront, hPA, hL,
      R₀, T, T₀, hR₀, hR₀J, hT, hTs, hT₀, hT₀s, hfull,
      H, hHaff, hheight, hHimage, hHfaces,
      G, hG, hGinv, hzero, hformula, hout, hprefix, hregion,
      hGPL, hGinvPL, hkeep⟩ :=
      step.exists_boundary_surface_face_motion K K₀ K₁ hK hK₀ hK₁ hfaceK hsource
        hF hj (fun x hx ↦ (hproper x (SimplicialComplex.space_subset_of_le hK₁ hx)).mpr
          (hphase.1 rfl hx)) Q B hQ hB htarget hval hmaps (hmark rfl)
        J hJ hcv hJQ hface hmodel U hU hretain
    obtain ⟨V, hV, hVs⟩ := hHimage
    exact ⟨{
      support := J
      source := P
      fixedSource := P₀
      targets := L
      plane := A
      support_finite := hJ
      support_convex := hcv
      support_subset := Subset.rfl
      support_upper := hJQ
      support_lower := hJQ.trans htarget.subset
      source_finite := hP
      protected_finite := hP₀
      source_space := hPs
      protected_space := hP₀s
      protected_subset := hP₀P
      source_subset := hPJ
      active_supported := by
        intro x hx hxold
        rcases hsource.subset hx with hxprefix | hxface
        · exact False.elim (hxold hxprefix)
        · exact (hface x hxface).2
      frontier_protected := hfront
      targets_finite := fun a => (hL a).1
      targets_space := fun a => (hL a).2.1
      targets_card := fun a => (hL a).2.2.1
      subdivision := R₀
      freeComplex := T
      fixedComplex := T₀
      subdivision_finite := hR₀
      subdivides := hR₀J
      free_le := hT
      free_space := hTs
      fixed_le := hT₀
      fixed_space := hT₀s
      fixed_full := hfull
      epsilon := ε
      epsilon_pos := hε
      coordinates := H
      endpoint_affine := hHaff
      endpointImage := V
      endpointImage_finite := hV
      endpointImage_space := hVs
      position := hHfaces
      boundary_support := fun _ => rfl
      boundary_plane := fun _ =>
        ⟨ell, hell, hAs, hAdir, hPA, fun a => (hL a).2.2.2, hheight⟩
      interior_plane := fun h => Bool.noConfusion h
      ambient := G
      continuous_ambient := hG
      continuous_inverse := hGinv
      zero := hzero
      chart_formula := hformula
      exterior := hout
      prefix_fixed := hprefix
      region := fun a => (hregion a).1
      mark := fun a => (hregion a).2.2
      frontier_fixed := fun h => Bool.noConfusion h
      original_PL := hGPL
      original_inverse_PL := hGinvPL
      retained := hkeep }⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.FiniteHistory
section
set_option maxHeartbeats 1200000
/-!
# The actual finite history of original face motions

Induct over the fixed original boundary-first face order. At every
successor invoke the proved original geometric producer on the current
proper surface; retain its actual polyhedra, coordinate motion and ambient
family. Later maps agree pointwise with every earlier processed prefix.
See Hudson1969, Lemma4.6, and Dehn032 finite-assembly supplement,
sections2--5.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

variable {U E V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct a history containing the actual motion data at every
index of the given original finite face order. No per-step motion or
position supplier is an input. The final whole-prefix equalities
follow from the literal constructed transitions and full-prefix
fixation, not from perturbation stability.
See Dehn032 finite-assembly supplement, sections2--5. -/
theorem Step.exists_marked_surface_face_history
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {n : ℕ} (face : Fin n → Finset V) (hfaces : ∀ i, face i ∈ K.faces)
    (P : ℕ → SimplicialComplex ℝ V) (hmon : Monotone P)
    (hPK : ∀ k ≤ n, P k ≤ K)
    (hsucc : ∀ i : Fin n,
      (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (face i : Set V))
    (boundary : Fin n → Bool) (rimSet : Set V)
    (hphase : ∀ i : Fin n,
      (boundary i = true → (P (i.val + 1)).space ⊆ rimSet) ∧
      (boundary i = false → rimSet ⊆ (P i.val).space))
    {R Fmark W : Set M} (hF : Fmark = frontier R ∩ W)
    (Q : Fin n → OpenPartialHomeomorph t.Carrier E)
    (B : Fin n → OpenPartialHomeomorph s.Carrier E)
    (J : Fin n → SimplicialComplex ℝ E)
    (hQ : ∀ i k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid E)
    (hB : ∀ i k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid E)
    (htarget : ∀ i, (Q i).target = (B i).target)
    (hval : ∀ i y, Q i y = B i (step.projection (step.inclusion y)))
    (hmaps : ∀ i,
      MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source)
    (hmark : ∀ i, boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W)
    (hJ : ∀ i, (J i).faces.Finite) (hcv : ∀ i, Convex ℝ (J i).space)
    (hJQ : ∀ i, (J i).space ⊆ (Q i).target)
    (hmodel : ∀ i, (B i).source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : E →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ (B i).source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
        ∀ y ∈ (B i).source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)
    (U : K.faces → Set t.Carrier) (hU : ∀ a, IsOpen (U a))
    (hselected : ∀ i, U ⟨face i, hfaces i⟩ ⊆
      (Q i).source ∩ (Q i) ⁻¹' interior (J i).space)
    (initial : MarkedSurfaceState t K U R Fmark rimSet) :
    ∃ states : ℕ → MarkedSurfaceState t K U R Fmark rimSet,
      states 0 = initial ∧
      (∀ i (hi : i < n),
        ∃ motion : MarkedSurfaceMotionData step K (P i) (P (i + 1)) (states i).map
          (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R Fmark (boundary ⟨i, hi⟩),
          (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
      ∀ i k, i ≤ k → k ≤ n → EqOn (states k).map (states i).map (P i).space := by
  classical
  have hbuild : ∀ m (hm : m ≤ n),
      ∃ states : ℕ → MarkedSurfaceState t K U R Fmark rimSet,
        states 0 = initial ∧ ∀ i (hi : i < m),
          ∃ motion : MarkedSurfaceMotionData step K (P i) (P (i + 1)) (states i).map
            (Q ⟨i, hi.trans_le hm⟩) (B ⟨i, hi.trans_le hm⟩) (J ⟨i, hi.trans_le hm⟩)
            U R Fmark (boundary ⟨i, hi.trans_le hm⟩),
            (states (i + 1)).map = motion.ambient 1 ∘ (states i).map := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨fun _ => initial, rfl, ?_⟩
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
    | succ m ih =>
      intro hm
      have hmn : m < n := by omega
      let a : Fin n := ⟨m, hmn⟩
      obtain ⟨states, hzero, hsteps⟩ := ih (by omega)
      have hactive : ∀ x ∈ convexHull ℝ (face a : Set V),
          (states m).map x ∈ (Q a).source ∧
          Q a ((states m).map x) ∈ interior (J a).space :=
        fun x hx => hselected a ((states m).retained ⟨face a, hfaces a⟩ hx)
      obtain ⟨motion⟩ := step.exists_surface_face_motion_data K (P m) (P (m + 1)) hK
        (hmon (Nat.le_succ m)) (hPK _ hm) (hfaces a) (hsucc a) (boundary a) rimSet (hphase a)
        hF (states m).original_PL (states m).region (states m).proper
        (Q a) (B a) (hQ a) (hB a) (htarget a) (hval a) (hmaps a) (hmark a)
        (J a) (hJ a) (hcv a) (hJQ a) hactive (hmodel a) U hU (states m).retained
      let next := (states m).move hK motion
      let states' : ℕ → MarkedSurfaceState t K U R Fmark rimSet :=
        Function.update states (m + 1) next
      have hsame (i : ℕ) (hi : i ≤ m) : states' i = states i :=
        Function.update_of_ne (a := i) (a' := m + 1) (by omega) next states
      have hnext : states' (m + 1) = next := Function.update_self _ _ _
      refine ⟨states', (hsame 0 (Nat.zero_le m)).trans hzero, ?_⟩
      intro i hi
      by_cases him : i = m
      · subst i
        rw [hsame m le_rfl, hnext]
        exact ⟨motion, rfl⟩
      · have him' : i < m := by omega
        rw [hsame i (by omega), hsame (i + 1) (by omega)]
        exact hsteps i him'
  obtain ⟨states, hzero, hsteps⟩ := hbuild n le_rfl
  refine ⟨states, hzero, hsteps, ?_⟩
  intro i k hik
  induction k, hik using Nat.le_induction with
  | base =>
    intro _
    exact fun _ _ => rfl
  | succ k hik ih =>
    intro hkn
    obtain ⟨motion, htransition⟩ := hsteps k (by omega)
    intro x hx
    have hxk : x ∈ (P k).space := SimplicialComplex.space_subset_of_le (hmon hik) hx
    have hfix : motion.ambient 1 ((states k).map x) = (states k).map x :=
      motion.prefix_fixed 1 (mem_image_of_mem (states k).map hxk)
    calc
      (states (k + 1)).map x = motion.ambient 1 ((states k).map x) :=
        congrFun htransition x
      _ = (states k).map x := hfix
      _ = (states i).map x := ih (by omega) hx

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.ChartCubes
section
set_option maxHeartbeats 1200000
/-!
# Actual marked region charts with three retained coordinate boxes

Choose the original paired chart inside the region interior or the
given ambient representative of the boundary mark. The finite full
support cube and both smaller boxes are then constructed inside its
actual coordinate target. See Hudson1969, Lemma4.6, and Dehn032,
section3. The boundary support is the full ambient cube.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U M ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct the actual paired chart and three finite coordinate
boxes at an original region point. Interior centers retain an entire
interior source; boundary centers retain the requested whole marking
neighborhood. No finite chart cover is assumed. See Dehn032, section3. -/
theorem Step.exists_marked_surface_chart_cube
    {s t : Stage e S f r C} (step : Step s t) {R : Set M}
    (he : PoincareMT.M76.PLDomain e R) {W : Set M} (hW : IsOpen W)
    {x : t.Carrier} (hxR : x ∈ t.projection ⁻¹' R)
    (hxW : x ∈ frontier (t.projection ⁻¹' R) → t.projection x ∈ W) :
    ∃ (Q : OpenPartialHomeomorph t.Carrier V3)
      (B : OpenPartialHomeomorph s.Carrier V3)
      (a : ℝ) (J : SimplicialComplex ℝ V3),
      x ∈ Q.source ∧ InjOn (step.projection ∘ step.inclusion) Q.source ∧
      (∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ l, (s.charts l).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      Q.target = B.target ∧
      (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
      MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
      EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
      0 < a ∧ J.faces.Finite ∧ J.space = closedBall (Q x) (3 * a) ∧
      J.space ⊆ Q.target ∧ closure (ball (Q x) a) ⊆ ball (Q x) (2 * a) ∧
      closure (ball (Q x) (2 * a)) ⊆ interior J.space ∧
      (x ∈ interior (t.projection ⁻¹' R) →
        Q.source ⊆ interior (t.projection ⁻¹' R)) ∧
      (x ∈ frontier (t.projection ⁻¹' R) → Q.source ⊆ t.projection ⁻¹' W) ∧
      (B.source ⊆ interior (s.projection ⁻¹' R) ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
          ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) := by
  classical
  let V : Set t.Carrier := if x ∈ interior (t.projection ⁻¹' R)
    then interior (t.projection ⁻¹' R) else t.projection ⁻¹' W
  have hV : IsOpen V := by
    dsimp only [V]
    split_ifs
    · exact isOpen_interior
    · exact hW.preimage t.projection.continuous
  have hxV : x ∈ V := by
    dsimp only [V]
    split_ifs with hx
    · exact hx
    · exact hxW ⟨subset_closure hxR, hx⟩
  obtain ⟨Q, B, hxQ, hQV, hinj, hQ, hB, htarget, hval, hmaps, hinv, hmodel⟩ :=
    step.exists_paired_original_region_charts he hxR hV hxV
  obtain ⟨a, J, ha, hJ, hJs, hJQ, hsmall, hlarge⟩ :=
    SimplicialComplex.exists_nested_finite_coordinate_cubes Q.open_target (Q.map_source hxQ)
  refine ⟨Q, B, a, J, hxQ, hinj, hQ, hB, htarget, hval, hmaps, hinv,
    ha, hJ, hJs, hJQ, hsmall, hlarge, ?_, ?_, hmodel⟩
  · intro hx
    simpa only [V, if_pos hx] using hQV
  · intro hx
    simpa only [V, if_neg hx.2] using hQV

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteMarkedFaceCover
section
set_option maxHeartbeats 1200000
/-!
# One finite marked source subdivision subordinate to original charts

Fine closed stars fit the actual relative open cover. A further common
full-subcomplex refinement preserves those whole-face containments
and the complete original mark. The literal square application retains
its entire rim, including all corners. See Hudson1969, Lemma4.6, and
Dehn032, section3.
-/

set_option autoImplicit false

open Set Metric

namespace Geometry.SimplicialComplex

/-- Construct one finite source subdivision with an exact full
marked subcomplex and every complete face inside a member of the
given original relative open cover. See Dehn032, section3. -/
theorem exists_finite_marked_face_cover
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hAK : A.space ⊆ K.space)
    (U : ι → Set K.space) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ U i) :
    ∃ R B : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision K ∧ B.faces.Finite ∧ B ≤ R ∧
      B.space = A.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ B.vertices) → s ∈ B.faces) ∧
      ∀ s ∈ R.faces, ∃ i, ∀ x : K.space,
        (x : E) ∈ convexHull ℝ (s : Set E) → x ∈ U i := by
  classical
  obtain ⟨L, hL, hLK, hstars⟩ := K.exists_finite_subdivision_stars hK U hU hcover
  have hAL : A.space ⊆ L.space := hAK.trans hLK.space_eq.symm.subset
  obtain ⟨R, B, hR, hRL, hB⟩ :=
    L.exists_subdivision_with_finite_full_polyhedra hL (fun _ : Unit => A)
      (fun _ => hA) (fun _ => hAL)
  refine ⟨R, B (), hR, hRL.trans hLK, hR.subset (hB ()).1,
    (hB ()).1, (hB ()).2.1, (hB ()).2.2, ?_⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hRL.face_subset s hs
  obtain ⟨p, hpt⟩ := L.nonempty_of_mem_faces ht
  have hp : {p} ∈ L.faces :=
    L.down_closed ht (Finset.singleton_subset_iff.mpr hpt) (Finset.singleton_nonempty p)
  have hpt' : {p} ⊆ t := Finset.singleton_subset_iff.mpr hpt
  have htstar : t ∈ (L.closedFaceStar {p}).faces :=
    ⟨ht, by simpa only [Finset.union_eq_right.mpr hpt'] using ht⟩
  have hstar : convexHull ℝ (t : Set E) ⊆ (L.closedFaceStar {p}).space :=
    (L.closedFaceStar {p}).convexHull_subset_space htstar
  obtain ⟨i, hi⟩ := hstars p hp
  exact ⟨i, fun x hx => hi x (hstar (hst hx))⟩

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The literal source square and its whole rim have one finite
full marked triangulation subordinate to any actual relative open
cover of that square. No source triangulation is an input supplier.
See Dehn032, section3. -/
theorem exists_marked_square_face_cover
    {ι : Type*} (U : ι → Set D) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : D, ∃ i, x ∈ U i) :
    ∃ K A : SimplicialComplex ℝ V2,
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Q ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces) ∧
      ∀ s ∈ K.faces, ∃ i, ∀ x : D,
        (x : V2) ∈ convexHull ℝ (s : Set V2) → x ∈ U i := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₀, hK₀, hK₀s, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  let A₀ := K₀.frontierSubcomplex D
  have hA₀ : A₀.faces.Finite := K₀.frontierSubcomplex_finite D hK₀
  have hA₀s : A₀.space = Q := by
    rw [K₀.frontierSubcomplex_space isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hK₀s,
      frontier_closedBall _ one_ne_zero]
  have hA₀K₀ : A₀.space ⊆ K₀.space := by
    rw [hA₀s, hK₀s]
    exact sphere_subset_closedBall
  let H : K₀.space ≃ₜ D := Homeomorph.setCongr hK₀s
  let V (i : ι) : Set K₀.space := H ⁻¹' U i
  have hV (i : ι) : IsOpen (V i) := (hU i).preimage H.continuous
  have hcoverV (x : K₀.space) : ∃ i, x ∈ V i := hcover (H x)
  obtain ⟨K, A, hK, hKK₀, hA, hAK, hAs, hfull, hfaces⟩ :=
    K₀.exists_finite_marked_face_cover A₀ hK₀ hA₀ hA₀K₀ V hV hcoverV
  refine ⟨K, A, hK, hKK₀.space_eq.trans hK₀s, hA, hAK, hAs.trans hA₀s,
    hfull, ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := hfaces s hs
  exact ⟨i, fun x hx => hi ⟨x, hK₀s.symm.subset x.property⟩ hx⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.FaceCharts
section
set_option maxHeartbeats 1200000
/-!
# Marked finite surface faces in original branch charts

Construct one finite full triangulation of the finite source/boundary pair.
Every complete source face lies in an initial coordinate box inside
an actual injective Step branch. Boundary faces retain the original
ambient marking neighborhood, and both larger boxes remain available
for the finite motion induction. See Hudson1969, Lemma4.6, and Dehn032,
sections3--4.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The original proper embedded surface supplies one finite
marked source complex and the complete paired chart/box data for every
closed face. Its whole rim mark and each face's actual projected
injectivity are consequences of the original data, not input suppliers.
See Dehn032, sections3--4. -/
theorem Step.exists_marked_surface_face_charts
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (K₀ A₀ : SimplicialComplex ℝ V) (hK₀ : K₀.faces.Finite) (hA₀ : A₀.faces.Finite)
    (hA₀K₀ : A₀.space ⊆ K₀.space)
    (he : PoincareMT.M76.PLDomain e R)
    (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {j : V → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K₀.space)
    (hji : IsEmbedding (fun x : K₀.space => j x))
    (hjR : MapsTo j K₀.space (t.projection ⁻¹' R))
    (hproper : ∀ x : K₀.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V) ∈ A₀.space)
    (hjF : ∀ x : A₀.space, t.projection (j x) ∈ Fmark) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V),
      IsOpen W ∧ Fmark = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = K₀.space ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = A₀.space ∧
      (∀ σ ∈ K.faces, (∀ v ∈ σ, v ∈ A.vertices) → σ ∈ A.faces) ∧
      ∀ σ ∈ K.faces,
        ∃ (x : K₀.space) (Q : OpenPartialHomeomorph t.Carrier V3)
          (B : OpenPartialHomeomorph s.Carrier V3)
          (a : ℝ) (J : SimplicialComplex ℝ V3),
          j x ∈ Q.source ∧ InjOn (step.projection ∘ step.inclusion) Q.source ∧
          (∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
          (∀ l, (s.charts l).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
          Q.target = B.target ∧
          (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
          MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
          EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
          0 < a ∧ J.faces.Finite ∧ J.space = closedBall (Q (j x)) (3 * a) ∧
          J.space ⊆ Q.target ∧
          closure (ball (Q (j x)) a) ⊆ ball (Q (j x)) (2 * a) ∧
          closure (ball (Q (j x)) (2 * a)) ⊆ interior J.space ∧
          (σ ∈ A.faces → Q.source ⊆ t.projection ⁻¹' W) ∧
          (B.source ⊆ interior (s.projection ⁻¹' R) ∨
            ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
              ell.contLinear v = 1 ∧ ell (Q (j x)) = 0 ∧
              (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
              ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) ∧
          (∀ z ∈ convexHull ℝ (σ : Set V),
            j z ∈ Q.source ∧ Q (j z) ∈ ball (Q (j x)) a) ∧
          InjOn (step.projection ∘ step.inclusion ∘ j) (convexHull ℝ (σ : Set V)) := by
  classical
  obtain ⟨W, hW, hFW⟩ := exists_open_frontier_mark hF hopen
  have hpoint (x : K₀.space) := step.exists_marked_surface_chart_cube he hW (hjR x.property)
    (fun hx => (hFW.subset (hjF ⟨x, (hproper x).mp hx⟩)).2)
  choose Q B a J hxQ hinj hQ hB htarget hval hmaps hinv ha hJ hJs hJQ
    hsmall hlarge hinside hmark hmodel using hpoint
  let U (x : K₀.space) : Set K₀.space := (fun z : K₀.space => j z) ⁻¹'
    ((Q x).source ∩ (Q x) ⁻¹' ball (Q x (j x)) (a x))
  have hjc : Continuous (fun z : K₀.space => j z) :=
    hj.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property)
  have hU (x : K₀.space) : IsOpen (U x) :=
    ((Q x).isOpen_inter_preimage isOpen_ball).preimage hjc
  have hcover (x : K₀.space) : ∃ y : K₀.space, x ∈ U y :=
    ⟨x, hxQ x, mem_ball_self (ha x)⟩
  obtain ⟨K, A, hK, hKK₀, hA, hAK, hAs, hfull, hfaces⟩ :=
    K₀.exists_finite_marked_face_cover A₀ hK₀ hA₀ hA₀K₀ U hU hcover
  have hKs := hKK₀.space_eq
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, hfull, ?_⟩
  intro σ hσ
  obtain ⟨x, hx⟩ := hfaces σ hσ
  have hσK₀.space : convexHull ℝ (σ : Set V) ⊆ K₀.space :=
    (K.convexHull_subset_space hσ).trans hKs.subset
  have hface : ∀ z ∈ convexHull ℝ (σ : Set V),
      j z ∈ (Q x).source ∧ Q x (j z) ∈ ball (Q x (j x)) (a x) :=
    fun z hz => hx ⟨z, hσK₀.space hz⟩ hz
  refine ⟨x, Q x, B x, a x, J x, hxQ x, hinj x, hQ x, hB x, htarget x,
    hval x, hmaps x, hinv x, ha x, hJ x, hJs x, hJQ x, hsmall x, hlarge x,
    ?_, hmodel x, hface, ?_⟩
  · intro hσA
    apply hmark x
    refine ⟨subset_closure (hjR x.property), ?_⟩
    intro hxint
    obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hσ
    have hzconv : z ∈ convexHull ℝ (σ : Set V) := subset_convexHull ℝ _ hz
    have hzrim : z ∈ A₀.space := hAs.subset (A.convexHull_subset_space hσA hzconv)
    have hzfront := (hproper ⟨z, hσK₀.space hzconv⟩).mpr hzrim
    exact hzfront.2 (hinside x hxint (hface z hzconv).1)
  · intro u hu v hv huv
    have hjuv : j u = j v := (hinj x) (hface u hu).1 (hface v hv).1 huv
    have heq : (⟨u, hσK₀.space hu⟩ : K₀.space) = ⟨v, hσK₀.space hv⟩ := hji.injective hjuv
    exact congrArg Subtype.val heq

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Simplicial.HamiltonSimplexOrder
section
set_option maxHeartbeats 1200000
/-!
# The actual finite face order for Hamilton's handle assembly

Sort the original finite faces by cardinality. Every earlier carrier
is compact, contains the whole current intrinsic frontier and avoids
the current intrinsic interior. See Hamilton 1976, pp. 68--69,
Cairns 1940, pp. 803--805 and M76 derivation 335.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual finite complex has a face order giving exactly the
closed previous carriers required by the relative handle induction.
The order retains all original faces, including their complete
intrinsic frontiers. See Hamilton pp. 68--69 and derivation 335. -/
theorem exists_hamilton_face_order (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) :
    ∃ (n : ℕ) (f : Fin n → Finset E),
      Function.Injective f ∧ range f = K.faces ∧
      Monotone (fun i => (f i).card) ∧
      (⋃ i, convexHull ℝ (f i : Set E)) = K.space ∧
      ∀ i : Fin n,
        IsCompact (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E)) ∧
        intrinsicFrontier ℝ (convexHull ℝ (f i : Set E)) ⊆
          ⋃ j ∈ Iio i, convexHull ℝ (f j : Set E) ∧
        Disjoint (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E))
          (intrinsicInterior ℝ (convexHull ℝ (f i : Set E))) := by
  classical
  let r : Finset E → Finset E → Prop := fun s t => s.card ≤ t.card
  let : Std.Total r := ⟨fun s t => le_total s.card t.card⟩
  let : IsTrans (Finset E) r := ⟨fun _ _ _ hst htu => le_trans hst htu⟩
  let l : List (Finset E) := hK.toFinset.toList.mergeSort (r · ·)
  have hlperm : l.Perm hK.toFinset.toList := List.mergeSort_perm _ _
  have hlnodup : l.Nodup := hlperm.nodup_iff.mpr hK.toFinset.nodup_toList
  have hlsorted : l.Pairwise r := List.pairwise_mergeSort' r _
  have hlmem (s : Finset E) : s ∈ l ↔ s ∈ K.faces := by
    rw [hlperm.mem_iff]
    simp only [Finset.mem_toList, hK.mem_toFinset]
  let f : Fin l.length → Finset E := l.get
  have hinj : Function.Injective f := hlnodup.injective_get
  have hface (i : Fin l.length) : f i ∈ K.faces :=
    (hlmem _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hsurj (s : Finset E) (hs : s ∈ K.faces) : ∃ i, f i = s :=
    List.mem_iff_get.mp ((hlmem s).mpr hs)
  have hmono : Monotone (fun i : Fin l.length => (f i).card) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact hlsorted.rel_get_of_lt hij
  refine ⟨l.length, f, hinj, ?_, hmono, ?_, ?_⟩
  · ext s
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hface i, hsurj s⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact K.convexHull_subset_space (hface i) hi
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨i, rfl⟩ := hsurj s hs
      exact mem_iUnion.mpr ⟨i, hxs⟩
  · intro i
    refine ⟨(Set.finite_univ.subset (subset_univ (Iio i))).isCompact_biUnion
      (fun j _ => (f j).finite_toSet.isCompact_convexHull ℝ), ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hproper, hxs⟩ :=
        K.exists_properFace_of_mem_intrinsicFrontier (hface i) hx
      obtain ⟨j, rfl⟩ := hsurj s hs
      have hji : j < i := by
        by_contra hji
        have hle := hmono (le_of_not_gt hji)
        exact (not_lt_of_ge hle) (Finset.card_lt_card hproper)
      exact mem_iUnion₂.mpr ⟨j, hji, hxs⟩
    · apply disjoint_left.mpr
      intro x hx hxint
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
      have hne : f j ≠ f i := fun heq => (ne_of_lt hji) (hinj heq)
      have hxfront := K.inter_subset_intrinsicFrontier_of_card_le
        (hface i) (hface j) hne (hmono hji.le)
          ⟨hxj, intrinsicInterior_subset hxint⟩
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxfront
      exact hxfront.2 hxint

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteMarkedFaceOrder
section
set_option maxHeartbeats 1200000
/-!
# The actual boundary-first face order for a finite marked complex

Order the full marked subcomplex first, then the remaining faces,
with proper faces preceding each face. The previous carrier contains
the entire attaching frontier and misses the active face interior.
See Hudson1969, Lemma4.6, and Dehn032, sections2 and4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Enumerate every original face once, with the entire marked
subcomplex first and all proper faces before their cofaces. The
closed previous carrier has the exact geometric attachment properties
used in the two-phase induction. See Dehn032, sections2 and4. -/
theorem exists_marked_face_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K) :
    ∃ (n : ℕ) (f : Fin n → Finset E),
      Function.Injective f ∧ range f = K.faces ∧
      (∀ i j, f j ⊂ f i → j < i) ∧
      (∀ i j, j < i → f i ∈ A.faces → f j ∈ A.faces) ∧
      (⋃ i, convexHull ℝ (f i : Set E)) = K.space ∧
      ∀ i : Fin n,
        IsCompact (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E)) ∧
        intrinsicFrontier ℝ (convexHull ℝ (f i : Set E)) ⊆
          ⋃ j ∈ Iio i, convexHull ℝ (f j : Set E) ∧
        Disjoint (⋃ j ∈ Iio i, convexHull ℝ (f j : Set E))
          (intrinsicInterior ℝ (convexHull ℝ (f i : Set E))) := by
  classical
  let N : ℕ := hK.toFinset.sup Finset.card
  have hbound {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ N :=
    Finset.le_sup (hK.mem_toFinset.mpr hs)
  let w (s : Finset E) : ℕ := if s ∈ A.faces then s.card else N + 1 + s.card
  have hproper {s t : Finset E} (hs : s ∈ K.faces)
      (hst : s ⊂ t) : w s < w t := by
    have hcard := Finset.card_lt_card hst
    by_cases htA : t ∈ A.faces
    · have hsA : s ∈ A.faces := A.down_closed htA hst.le (K.nonempty_of_mem_faces hs)
      simpa only [w, if_pos hsA, if_pos htA] using hcard
    · by_cases hsA : s ∈ A.faces
      · have hsbound := hbound hs
        simp only [w, if_pos hsA, if_neg htA]
        omega
      · simpa only [w, if_neg hsA, if_neg htA] using Nat.add_lt_add_left hcard (N + 1)
  let rel : Finset E → Finset E → Prop := fun s t => w s ≤ w t
  let : Std.Total rel := ⟨fun s t => le_total (w s) (w t)⟩
  let : IsTrans (Finset E) rel := ⟨fun _ _ _ hst htu => le_trans hst htu⟩
  let l : List (Finset E) := hK.toFinset.toList.mergeSort (rel · ·)
  have hperm : l.Perm hK.toFinset.toList := List.mergeSort_perm _ _
  have hnodup : l.Nodup := hperm.nodup_iff.mpr hK.toFinset.nodup_toList
  have hsorted : l.Pairwise rel := List.pairwise_mergeSort' rel _
  have hmem (s : Finset E) : s ∈ l ↔ s ∈ K.faces := by
    rw [hperm.mem_iff]
    simp only [Finset.mem_toList, hK.mem_toFinset]
  let f : Fin l.length → Finset E := l.get
  have hinj : Function.Injective f := hnodup.injective_get
  have hface (i : Fin l.length) : f i ∈ K.faces :=
    (hmem _).mp (List.mem_iff_get.mpr ⟨i, rfl⟩)
  have hsurj (s : Finset E) (hs : s ∈ K.faces) : ∃ i, f i = s :=
    List.mem_iff_get.mp ((hmem s).mpr hs)
  have hmono : Monotone (fun i : Fin l.length => w (f i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hij
    · exact le_rfl
    · exact hsorted.rel_get_of_lt hij
  have hbefore (i j : Fin l.length) (hji : f j ⊂ f i) : j < i := by
    by_contra hn
    exact (not_lt_of_ge (hmono (le_of_not_gt hn)))
      (hproper (hface j) hji)
  refine ⟨l.length, f, hinj, ?_, hbefore, ?_, ?_, ?_⟩
  · ext s
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hface i, hsurj s⟩
  · intro i j hji hiA
    by_contra hjA
    have hle := hmono hji.le
    have hibound := hbound (hAK hiA)
    simp only [w, if_pos hiA, if_neg hjA] at hle
    omega
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact K.convexHull_subset_space (hface i) hi
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨i, rfl⟩ := hsurj s hs
      exact mem_iUnion.mpr ⟨i, hxs⟩
  · intro i
    refine ⟨(Set.finite_univ.subset (subset_univ (Iio i))).isCompact_biUnion
      (fun j _ => (f j).finite_toSet.isCompact_convexHull ℝ), ?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hsproper, hxs⟩ :=
        K.exists_properFace_of_mem_intrinsicFrontier (hface i) hx
      obtain ⟨j, rfl⟩ := hsurj s hs
      exact mem_iUnion₂.mpr ⟨j, hbefore i j hsproper, hxs⟩
    · apply disjoint_left.mpr
      intro x hx hxint
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hx
      have hne : f i ≠ f j := fun heq => (ne_of_gt hji) (hinj heq)
      have hnsub : ¬f i ⊆ f j := by
        intro hsub
        exact (not_lt_of_ge hji.le) (hbefore j i
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩))
      have hproper' : f j ∩ f i ⊂ f i :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,
          fun heq => hnsub (heq ▸ Finset.inter_subset_left)⟩
      have hxinter : x ∈ convexHull ℝ ((f j ∩ f i : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using
          (K.inter_subset_convexHull (hface j) (hface i)
            ⟨hxj, intrinsicInterior_subset hxint⟩)
      have hxfront := (K.indep (hface i)).convexHull_subset_intrinsicFrontier
        hproper' hxinter
      rw [← intrinsicClosure_sdiff_intrinsicInterior] at hxfront
      exact hxfront.2 hxint

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.Mathlib.FiniteMarkedFacePrefixes
section
set_option maxHeartbeats 1200000
/-!
# The literal finite subcomplex at every face-induction prefix

Every prefix is constructed from the original face enumeration.
Its successor adds exactly the current complete simplex. During the
boundary phase it lies in the original mark; afterwards it contains
the whole mark. See Hudson1969, Lemma4.6, and Dehn032, section4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- Construct all actual prefix subcomplexes from a boundary-first
face enumeration. The complete successor carrier and both phase
inclusions are literal equalities/inclusions in the original complex.
See Dehn032, section4. -/
theorem exists_finite_marked_face_prefixes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    {n : ℕ} (f : Fin n → Finset E) (hfaces : range f = K.faces)
    (hbefore : ∀ i j, f j ⊂ f i → j < i)
    (hphase : ∀ i j, j < i → f i ∈ A.faces → f j ∈ A.faces) :
    ∃ P : ℕ → SimplicialComplex ℝ E,
      (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
        (P k).faces = {σ | ∃ i : Fin n, i.val < k ∧ f i = σ} ∧
        (P k).space = ⋃ i : Fin n, ⋃ (_ : i.val < k), convexHull ℝ (f i : Set E)) ∧
      (P 0).space = ∅ ∧ (P n).space = K.space ∧
      ∀ i : Fin n,
        (P (i.val + 1)).space = (P i.val).space ∪ convexHull ℝ (f i : Set E) ∧
        (f i ∈ A.faces → P i.val ≤ A) ∧
        (f i ∉ A.faces → A ≤ P i.val) := by
  have hface (i : Fin n) : f i ∈ K.faces := hfaces.subset ⟨i, rfl⟩
  let P (k : ℕ) : SimplicialComplex ℝ E :=
    { faces := {σ | σ ∈ K.faces ∧ ∃ i : Fin n, i.val < k ∧ f i = σ}
      indep := fun hσ => K.indep hσ.1
      isRelLowerSet_faces := by
        intro σ hσ
        refine ⟨K.nonempty_of_mem_faces hσ.1, ?_⟩
        intro τ hτσ hτ
        have hτK : τ ∈ K.faces := K.down_closed hσ.1 hτσ hτ
        refine ⟨hτK, ?_⟩
        obtain ⟨i, hi, rfl⟩ := hσ.2
        by_cases heq : τ = f i
        · exact ⟨i, hi, heq.symm⟩
        · obtain ⟨j, rfl⟩ := hfaces.symm.subset hτK
          have hji : j < i := hbefore i j
            (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, heq⟩)
          exact ⟨j, lt_trans hji hi, rfl⟩
      inter_subset_convexHull := fun hσ hτ => K.inter_subset_convexHull hσ.1 hτ.1 }
  have hPK (k : ℕ) : P k ≤ K := fun _ hσ => hσ.1
  have hPf (k : ℕ) : (P k).faces = {σ | ∃ i : Fin n, i.val < k ∧ f i = σ} := by
    ext σ
    constructor
    · exact fun hσ => hσ.2
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hface i, i, hi, rfl⟩
  have hPs (k : ℕ) :
      (P k).space = ⋃ i : Fin n, ⋃ (_ : i.val < k), convexHull ℝ (f i : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hx
      obtain ⟨i, hi, rfl⟩ := hσ.2
      exact mem_iUnion₂.mpr ⟨i, hi, hxσ⟩
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_space_iff.mpr ⟨f i, ⟨hface i, i, hi, rfl⟩, hxi⟩
  refine ⟨P, fun k => ⟨hK.subset (hPK k), hPK k, hPf k, hPs k⟩, ?_, ?_, ?_⟩
  · simp only [hPs, Nat.not_lt_zero, iUnion_of_empty, iUnion_empty]
  · apply le_antisymm (space_subset_of_le (hPK n))
    intro x hx
    obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.mp hx
    obtain ⟨i, rfl⟩ := hfaces.symm.subset hσ
    exact mem_space_iff.mpr ⟨f i, ⟨hface i, i, i.isLt, rfl⟩, hxσ⟩
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hPs, hPs]
      ext x
      constructor
      · intro hx
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        by_cases hji : j.val < i.val
        · exact Or.inl (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
        · have hji' : j = i := Fin.ext (by omega)
          exact Or.inr (hji' ▸ hxj)
      · rintro (hx | hx)
        · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨j, by omega, hxj⟩
        · exact mem_iUnion₂.mpr ⟨i, Nat.lt_succ_self _, hx⟩
    · intro hiA σ hσ
      obtain ⟨j, hj, rfl⟩ := hσ.2
      exact hphase i j hj hiA
    · intro hiA σ hσ
      obtain ⟨j, rfl⟩ := hfaces.symm.subset (hAK hσ)
      refine ⟨hface j, j, ?_, rfl⟩
      by_contra hj
      rcases lt_or_eq_of_le (le_of_not_gt hj) with hij | hij
      · exact hiA (hphase j i hij hσ)
      · exact hiA ((congrArg f (Fin.ext hij)).symm ▸ hσ)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.FailureArc.Descent.Normalization.Construction
section
set_option maxHeartbeats 1200000
/-!
# Construct the entire finite face history from the original proper finite surface

The original surface supplies the finite full rim pair, all retained paired
charts and boxes, the actual boundary-first order and every finite
prefix. The finite geometric induction then constructs all actual face
motions. Whole processed faces are fixed thereafter, and the final
projection is injective on every original closed face.
See Hudson1969, Lemma4.6, and Dehn032 finite-assembly supplement,
sections2--5. Whole crossing regularity and tower descent remain later.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U V M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- Construct the actual finite motion history from only the original
Step and proper marked PL surface. Source pair, full charts, order, prefixes,
comparison polyhedra and all motions are outputs. Every old face is
literally fixed after its step, and every final original closed face
has injective lower projection. No finite position or motion supplier
is assumed. See Dehn032 finite-assembly supplement, sections2--5. -/
theorem Step.exists_marked_surface_normalization_history
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (K₀ A₀ : SimplicialComplex ℝ V) (hK₀ : K₀.faces.Finite) (hA₀ : A₀.faces.Finite)
    (hA₀K₀ : A₀.space ⊆ K₀.space)
    (he : PoincareMT.M76.PLDomain e R)
    (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {j : V → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K₀.space)
    (hji : IsEmbedding (fun x : K₀.space => j x))
    (hjR : MapsTo j K₀.space (t.projection ⁻¹' R))
    (hproper : ∀ x : K₀.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V) ∈ A₀.space)
    (hjF : ∀ x : A₀.space, t.projection (j x) ∈ Fmark) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V),
      IsOpen W ∧ Fmark = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = K₀.space ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = A₀.space ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
            (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ A₀.space) ∧
              (boundary i = false → A₀.space ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → MarkedSurfaceState t K U R Fmark A₀.space,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : MarkedSurfaceMotionData step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R Fmark (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                (convexHull ℝ (a.val : Set V)) := by
  classical
  obtain ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, hfull, hcharts⟩ :=
    step.exists_marked_surface_face_charts K₀ A₀ hK₀ hA₀ hA₀K₀ he hF hopen hj hji hjR hproper hjF
  choose center Q B radius J hxQ hinj hQ hB htarget hval hmaps hinv ha hJ hJs hJQ
    hsmall hlarge hmark hmodel hface _ using fun a : K.faces => hcharts a a.property
  let U (a : K.faces) : Set t.Carrier :=
    (Q a).source ∩ (Q a) ⁻¹' ball (Q a (j (center a))) (2 * radius a)
  have hU (a : K.faces) : IsOpen (U a) := (Q a).isOpen_inter_preimage isOpen_ball
  have hUbox (a : K.faces) : U a ⊆ (Q a).source ∩ (Q a) ⁻¹' interior (J a).space :=
    fun _ hx => ⟨hx.1, hlarge a (subset_closure hx.2)⟩
  have hretain (a : K.faces) : MapsTo j (convexHull ℝ (a.val : Set V)) (U a) :=
    fun x hx => ⟨(hface a x hx).1, hsmall a (subset_closure (hface a x hx).2)⟩
  have hcv (a : K.faces) : Convex ℝ (J a).space := by
    rw [hJs a]
    exact convex_closedBall _ _
  have hmodel' (a : K.faces) : (B a).source ⊆ interior (s.projection ⁻¹' R) ∨
      ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
        (∀ y ∈ (B a).source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B a y)) ∧
        ∀ y ∈ (B a).source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B a y) = 0 := by
    rcases hmodel a with hinside | ⟨ell, v, hv, _, hhalf, hfront⟩
    · exact Or.inl hinside
    · refine Or.inr ⟨ell, ?_, hhalf, hfront⟩
      intro hell
      have hz : ell.contLinear v = 0 := by
        change ell.toAffineMap.linear v = 0
        rw [hell]
        rfl
      exact zero_ne_one (hz.symm.trans hv)
  obtain ⟨n, faces, hinjective, hrange, hbefore, hphase, _, _⟩ :=
    K.exists_marked_face_order A hK hAK
  have hfaces (i : Fin n) : faces i ∈ K.faces := hrange.subset ⟨i, rfl⟩
  let order (i : Fin n) : K.faces := ⟨faces i, hfaces i⟩
  have horder : Function.Bijective order := by
    constructor
    · intro i k hik
      exact hinjective (congrArg Subtype.val hik)
    · intro a
      obtain ⟨i, hi⟩ := hrange.symm.subset a.property
      exact ⟨i, Subtype.ext hi⟩
  obtain ⟨P, hP, hPzero, hPn, hPsucc⟩ :=
    K.exists_finite_marked_face_prefixes A hK hAK faces hrange hbefore hphase
  have hmon : Monotone P := by
    intro k l hkl a haP
    obtain ⟨i, hi, rfl⟩ := (hP k).2.2.1.subset haP
    exact (hP l).2.2.1.symm.subset ⟨i, hi.trans_le hkl, rfl⟩
  let boundary (i : Fin n) : Bool := decide (faces i ∈ A.faces)
  have hboundary (i : Fin n) : boundary i = true ↔ faces i ∈ A.faces := decide_eq_true_iff
  have hPboundary (i : Fin n) :
      (boundary i = true → (P (i.val + 1)).space ⊆ A₀.space) ∧
      (boundary i = false → A₀.space ⊆ (P i.val).space) := by
    constructor
    · intro hi
      have hiA := (hboundary i).mp hi
      rw [(hPsucc i).1]
      exact union_subset
        ((SimplicialComplex.space_subset_of_le ((hPsucc i).2.1 hiA)).trans hAs.subset)
        ((A.convexHull_subset_space hiA).trans hAs.subset)
    · intro hi
      have hiA : faces i ∉ A.faces := of_decide_eq_false hi
      exact hAs.symm.subset.trans (SimplicialComplex.space_subset_of_le ((hPsucc i).2.2 hiA))
  let initial : MarkedSurfaceState t K U R Fmark A₀.space :=
    { map := j
      original_PL := by rw [hKs]; exact hj
      embedding := hji.comp (IsEmbedding.inclusion hKs.subset)
      region := fun _ hx => hjR (hKs.subset hx)
      proper := fun x hx => hproper ⟨x, hKs.subset hx⟩
      mark := fun x hx => hjF ⟨x, hx⟩
      retained := hretain }
  obtain ⟨states, hstates0, hsteps, hstable⟩ :=
    step.exists_marked_surface_face_history K hK faces hfaces P hmon (fun k _ => (hP k).2.1)
      (fun i => (hPsucc i).1) boundary A₀.space hPboundary hFW
      (fun i => Q (order i)) (fun i => B (order i)) (fun i => J (order i))
      (fun i => hQ (order i)) (fun i => hB (order i)) (fun i => htarget (order i))
      (fun i => hval (order i)) (fun i => hmaps (order i))
      (fun i hi => hmark (order i) ((hboundary i).mp hi))
      (fun i => hJ (order i)) (fun i => hcv (order i)) (fun i => hJQ (order i))
      (fun i => hmodel' (order i)) U hU (fun i => hUbox (order i)) initial
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, hfull,
    n, order, horder, hbefore, hphase, P,
    fun k => ⟨(hP k).1, (hP k).2.1, (hP k).2.2.1⟩,
    hPzero, hPn, hmon, boundary,
    (fun i => Q (order i)), (fun i => B (order i)), (fun i => J (order i)), U,
    hboundary, (fun i => (hPsucc i).1), hPboundary, ?_, hU,
    (fun i => hUbox (order i)), states, ?_, hsteps, hstable, ?_⟩
  · intro i
    exact ⟨hinj (order i), hQ (order i), hB (order i), htarget (order i), hval (order i),
      hmaps (order i), hinv (order i), hJ (order i), hcv (order i), hJQ (order i),
      (fun hi => hmark (order i) ((hboundary i).mp hi)), hmodel' (order i)⟩
  · rw [hstates0]
  · intro a x hx y hy hxy
    have hxQ := ((states n).retained a hx).1
    have hyQ := ((states n).retained a hy).1
    have hmap : (states n).map x = (states n).map y := hinj a hxQ hyQ hxy
    have hsub : (⟨x, K.convexHull_subset_space a.property hx⟩ : K.space) =
        ⟨y, K.convexHull_subset_space a.property hy⟩ := (states n).embedding.injective hmap
    exact congrArg Subtype.val hsub

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalDiskFaceHistory
section
set_option maxHeartbeats 1200000
/-!
# Construct the entire finite face history from the original proper disk

The original disk supplies the finite full rim pair, all retained paired
charts and boxes, the actual boundary-first order and every finite
prefix. The finite geometric induction then constructs all actual face
motions. Whole processed faces are fixed thereafter, and the final
projection is injective on every original closed face.
See Hudson1969, Lemma4.6, and Dehn032 finite-assembly supplement,
sections2--5. Whole crossing regularity and tower descent remain later.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Construct the actual finite motion history from only the original
Step and proper marked PL disk. Source pair, full charts, order, prefixes,
comparison polyhedra and all motions are outputs. Every old face is
literally fixed after its step, and every final original closed face
has injective lower projection. No finite position or motion supplier
is assumed. See Dehn032 finite-assembly supplement, sections2--5. -/
theorem Step.exists_original_disk_face_history
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R)
    (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (t.projection ⁻¹' R))
    (hproper : ∀ x : D, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V2) ∈ Qrim)
    (hjF : ∀ x : Qrim, t.projection (j x) ∈ Fmark) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V2),
      IsOpen W ∧ Fmark = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Qrim ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V2,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
            (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V2)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ Qrim) ∧
              (boundary i = false → Qrim ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → FaceDiskState t K U R Fmark,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : FaceMotionData step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R Fmark (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              ∀ a : K.faces, InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                (convexHull ℝ (a.val : Set V2)) := by
  obtain ⟨K₀, A₀, hK₀, hK₀s, hA₀, hA₀K₀, hA₀s, _, _⟩ :=
    SimplicialComplex.exists_marked_square_face_cover (fun _ : Unit => (univ : Set D))
      (fun _ => isOpen_univ) (fun _ => ⟨(), mem_univ _⟩)
  have history :=
    step.exists_marked_surface_normalization_history K₀ A₀ hK₀ hA₀
      (SimplicialComplex.space_subset_of_le hA₀K₀) he hF hopen
      (by rw [hK₀s]; exact hj) (by rw [hK₀s]; exact hji)
      (by rw [hK₀s]; exact hjR) (by rw [hK₀s, hA₀s]; exact hproper)
      (by rw [hA₀s]; exact hjF)
  rw [hK₀s, hA₀s] at history
  exact history

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteAmbientFamilies
section
set_option maxHeartbeats 1200000
/-!
# Compose the actual finite ambient families in endpoint order

Compose each finite list of homeomorphism families at the same time.
Both joint continuities, zero identity and whole region/mark preimages
survive. The endpoint is proved equal to the literal map history.
No assertion about intermediate retained boxes is needed or made.
See Dehn032 finite-assembly supplement, section5.
-/

set_option autoImplicit false

open Set unitInterval

namespace Homeomorph

/-- The same-time composition of actual finite ambient families has
the literal history endpoint and preserves both whole designated sets.
The only finite history assumption is its exact map transition equation.
See Dehn032 finite-assembly supplement, section5. -/
theorem exists_finite_family_history_composite
    {X V : Type*} [TopologicalSpace X] {n : ℕ}
    (G : Fin n → I → X ≃ₜ X)
    (hG : ∀ i, Continuous (fun z : I × X => G i z.1 z.2))
    (hGi : ∀ i, Continuous (fun z : I × X => (G i z.1).symm z.2))
    (hzero : ∀ i x, G i 0 x = x)
    {R F : Set X}
    (hR : ∀ i a, (G i a) ⁻¹' R = R)
    (hF : ∀ i a, (G i a) ⁻¹' F = F)
    (maps : ℕ → V → X)
    (hstep : ∀ i (hi : i < n), maps (i + 1) = G ⟨i, hi⟩ 1 ∘ maps i) :
    ∃ H : I → X ≃ₜ X,
      Continuous (fun z : I × X => H z.1 z.2) ∧
      Continuous (fun z : I × X => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ a, (H a) ⁻¹' R = R ∧ (H a) ⁻¹' F = F) ∧
      maps n = H 1 ∘ maps 0 := by
  classical
  let A (k : ℕ) (a : I) : X ≃ₜ X :=
    if hk : k < n then G ⟨k, hk⟩ a else Homeomorph.refl X
  have hAc (k : ℕ) : Continuous (fun z : I × X => A k z.1 z.2) := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hG ⟨k, hk⟩
    · simpa only [A, dif_neg hk, Homeomorph.refl_apply, id_eq] using
        (continuous_snd : Continuous (fun z : I × X => z.2))
  have hAci (k : ℕ) : Continuous (fun z : I × X => (A k z.1).symm z.2) := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hGi ⟨k, hk⟩
    · simpa only [A, dif_neg hk, Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq] using
        (continuous_snd : Continuous (fun z : I × X => z.2))
  have hAzero (k : ℕ) (x : X) : A k 0 x = x := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using hzero ⟨k, hk⟩ x
    · simp only [A, dif_neg hk, Homeomorph.refl_apply, id_eq]
  have hAsets (k : ℕ) (a : I) : (A k a) ⁻¹' R = R ∧ (A k a) ⁻¹' F = F := by
    by_cases hk : k < n
    · simpa only [A, dif_pos hk] using And.intro (hR ⟨k, hk⟩ a) (hF ⟨k, hk⟩ a)
    · simp only [A, dif_neg hk, Homeomorph.refl_apply, preimage_id, and_self]
  let H : ℕ → I → X ≃ₜ X := Nat.rec (fun _ => Homeomorph.refl X)
    (fun k prev a => (prev a).trans (A k a))
  have hH (k : ℕ) :
      Continuous (fun z : I × X => H k z.1 z.2) ∧
      Continuous (fun z : I × X => (H k z.1).symm z.2) ∧
      (∀ x, H k 0 x = x) ∧
      ∀ a, (H k a) ⁻¹' R = R ∧ (H k a) ⁻¹' F = F := by
    induction k with
    | zero =>
      exact ⟨continuous_snd, continuous_snd, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      refine ⟨(hAc k).comp (continuous_fst.prodMk ih.1),
        ih.2.1.comp (continuous_fst.prodMk (hAci k)), ?_, ?_⟩
      · intro x
        change A k 0 (H k 0 x) = x
        rw [ih.2.2.1, hAzero]
      · intro a
        change (H k a) ⁻¹' ((A k a) ⁻¹' R) = R ∧
          (H k a) ⁻¹' ((A k a) ⁻¹' F) = F
        rw [(hAsets k a).1, (hAsets k a).2]
        exact ih.2.2.2 a
  have hendpoint : ∀ k ≤ n, maps k = H k 1 ∘ maps 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hkn
      have hk : k < n := (Nat.lt_succ_self k).trans_le hkn
      rw [hstep k hk, ih ((Nat.le_succ k).trans hkn)]
      funext x
      change G ⟨k, hk⟩ 1 (H k 1 (maps 0 x)) = A k 1 (H k 1 (maps 0 x))
      simp only [A, dif_pos hk]
  exact ⟨H n, (hH n).1, (hH n).2.1, (hH n).2.2.1, (hH n).2.2.2,
    hendpoint n le_rfl⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalFaceHistoryHomotopy
section
set_option maxHeartbeats 1200000
/-!
# The literal original marked homotopy of the finite face history

Compose the particular ambient families retained in the actual finite
history. Their endpoint equals the last whole source map. The original
projection of the same family gives a homotopy in the whole mark and
the literal basepoint trace retaining the same excluded class.
See Hatcher pp.45--46 and Dehn032 finite-assembly supplement, section5.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual finite history supplies a jointly continuous ambient
family with its literal final map and full marked rim homotopy.
Appending its actual basepoint trace preserves exclusion from the
unchanged original subgroup. No position or descent conclusion is
inferred here. See Dehn032 finite-assembly supplement, section5. -/
theorem Step.exists_original_face_history_homotopy
    {s t : Stage e S f r C} (step : Step s t)
    {K : SimplicialComplex ℝ V2} (hKD : K.space = D)
    {n : ℕ} {P : ℕ → SimplicialComplex ℝ V2}
    {boundary : Fin n → Bool}
    {Q : Fin n → OpenPartialHomeomorph t.Carrier V3}
    {B : Fin n → OpenPartialHomeomorph s.Carrier V3}
    {support : Fin n → SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R Fmark : Set M}
    (states : ℕ → FaceDiskState t K U R Fmark)
    (hsteps : ∀ i (hi : i < n),
      ∃ motion : FaceMotionData step K (P i) (P (i + 1)) (states i).map
        (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (support ⟨i, hi⟩) U R Fmark (boundary ⟨i, hi⟩),
        (states (i + 1)).map = motion.ambient 1 ∘ (states i).map)
    (rim : C(Qrim, Fmark))
    (hrim : ∀ x : Qrim, t.projection ((states 0).map x) = (rim x : M))
    {base : Fmark} (q : Path base (rim squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (hout : q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J) :
    ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (rim' : C(Qrim, Fmark))
      (eta : rim.Homotopy rim'),
      Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
      Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
        (G a) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
      (states n).map = G 1 ∘ (states 0).map ∧
      (∀ a x, (eta (a, x) : M) = t.projection (G a ((states 0).map x))) ∧
      (∀ x : Qrim, t.projection ((states n).map x) = (rim' x : M)) ∧
      (q.trans (eta.evalAt squareRimBase)).whiskeredLoopClass
        (squareRimLoop.map rim'.continuous) ∉ J := by
  classical
  choose motion htransition using fun i : Fin n => hsteps i.val i.isLt
  obtain ⟨G, hG, hGi, hzero, hsets, hfinal⟩ :=
    Homeomorph.exists_finite_family_history_composite
      (fun i => (motion i).ambient) (fun i => (motion i).continuous_ambient)
      (fun i => (motion i).continuous_inverse) (fun i => (motion i).zero)
      (fun i => (motion i).region) (fun i => (motion i).mark)
      (fun k => (states k).map) (fun i hi => htransition ⟨i, hi⟩)
  have hcontinuous (k : ℕ) : Continuous (fun x : Qrim => (states k).map x) :=
    (states k).original_PL.continuousOn.comp_continuous continuous_subtype_val
      (fun x => hKD.symm.subset (sphere_subset_closedBall x.property))
  have hmark (a : I) (x : Qrim) :
      t.projection (G a ((states 0).map x)) ∈ Fmark := by
    change (states 0).map x ∈ (G a) ⁻¹' (t.projection ⁻¹' Fmark)
    rw [(hsets a).2]
    exact (states 0).mark x.property
  let rim' : C(Qrim, Fmark) :=
    ⟨fun x => ⟨t.projection ((states n).map x), (states n).mark x.property⟩,
      (t.projection.continuous.comp (hcontinuous n)).subtype_mk _⟩
  let eta : rim.Homotopy rim' :=
    { toFun := fun z => ⟨t.projection (G z.1 ((states 0).map z.2)), hmark z.1 z.2⟩
      continuous_toFun := (t.projection.continuous.comp
        (hG.comp (continuous_fst.prodMk ((hcontinuous 0).comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change t.projection (G 0 ((states 0).map x)) = (rim x : M)
        rw [hzero, hrim x]
      map_one_left := by
        intro x
        apply Subtype.ext
        change t.projection (G 1 ((states 0).map x)) = t.projection ((states n).map x)
        rw [hfinal]
        rfl }
  refine ⟨G, rim', eta, hG, hGi, hzero, hsets, hfinal,
    fun _ _ => rfl, fun _ => rfl, ?_⟩
  rw [← eta.whiskeredLoopClass_eq q squareRimLoop]
  exact hout

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Simplicial.OriginalMarkedFaceAssembly
section
set_option maxHeartbeats 1200000
/-!
# Assemble actual original face motions with the entire marked rim

The original proper disk constructs its own full finite source pair,
paired charts, boundary-first order, prefixes, every geometric motion
and the literal finite history. Its actual ambient composition supplies
the original marked rim homotopy and retained excluded class.
See Hudson1969, Lemma4.6, and Dehn032 finite-assembly supplement,
sections2--5. Whole crossings, surgeries and tower descent remain later.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Qrim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Construct every finite face motion, its full history and the
original marked rim homotopy from the unchanged Step and proper PL
disk alone. All exact coordinate carriers, motion witnesses and
whole-prefix identities remain in the output. There is no position,
motion, crossing or descent supplier premise.
See Dehn032 finite-assembly supplement, sections2--5. -/
theorem Step.exists_original_marked_face_assembly
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R)
    (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (t.projection ⁻¹' R))
    (hproper : ∀ x : D, j x ∈ frontier (t.projection ⁻¹' R) ↔ (x : V2) ∈ Qrim)
    (rim : C(Qrim, Fmark))
    (hrim : ∀ x : Qrim, t.projection (j x) = (rim x : M))
    {base : Fmark} (q : Path base (rim squareRimBase))
    (Jgroup : Subgroup (FundamentalGroup Fmark base))
    (hout : q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ Jgroup) :
    ∃ (W : Set M) (K A : SimplicialComplex ℝ V2),
      IsOpen W ∧ Fmark = frontier R ∩ W ∧
      K.faces.Finite ∧ K.space = D ∧ A.faces.Finite ∧ A ≤ K ∧ A.space = Qrim ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ A.vertices) → a ∈ A.faces) ∧
      ∃ (n : ℕ) (order : Fin n → K.faces),
        Function.Bijective order ∧
        (∀ i k, (order k).val ⊂ (order i).val → k < i) ∧
        (∀ i k, k < i → (order i).val ∈ A.faces → (order k).val ∈ A.faces) ∧
        ∃ P : ℕ → SimplicialComplex ℝ V2,
          (∀ k, (P k).faces.Finite ∧ P k ≤ K ∧
            (P k).faces = {a | ∃ i : Fin n, i.val < k ∧ (order i).val = a}) ∧
          (P 0).space = ∅ ∧ (P n).space = K.space ∧ Monotone P ∧
          ∃ (boundary : Fin n → Bool)
            (Q : Fin n → OpenPartialHomeomorph t.Carrier V3)
            (B : Fin n → OpenPartialHomeomorph s.Carrier V3)
            (J : Fin n → SimplicialComplex ℝ V3) (U : K.faces → Set t.Carrier),
            (∀ i, boundary i = true ↔ (order i).val ∈ A.faces) ∧
            (∀ i : Fin n,
              (P (i.val + 1)).space = (P i.val).space ∪
                convexHull ℝ ((order i).val : Set V2)) ∧
            (∀ i : Fin n,
              (boundary i = true → (P (i.val + 1)).space ⊆ Qrim) ∧
              (boundary i = false → Qrim ⊆ (P i.val).space)) ∧
            (∀ i, InjOn (step.projection ∘ step.inclusion) (Q i).source ∧
              (∀ k, (t.charts k).symm.trans (Q i) ∈ piecewiseAffineGroupoid V3) ∧
              (∀ k, (s.charts k).symm.trans (B i) ∈ piecewiseAffineGroupoid V3) ∧
              (Q i).target = (B i).target ∧
              (∀ y, Q i y = B i (step.projection (step.inclusion y))) ∧
              MapsTo (step.projection ∘ step.inclusion) (Q i).source (B i).source ∧
              EqOn ((step.projection ∘ step.inclusion) ∘ (Q i).symm)
                (B i).symm (B i).target ∧
              (J i).faces.Finite ∧ Convex ℝ (J i).space ∧ (J i).space ⊆ (Q i).target ∧
              (boundary i = true → (Q i).source ⊆ t.projection ⁻¹' W) ∧
              ((B i).source ⊆ interior (s.projection ⁻¹' R) ∨
                ∃ ell : V3 →ᴬ[ℝ] ℝ, ell.toAffineMap.linear ≠ 0 ∧
                  (∀ y ∈ (B i).source,
                    y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B i y)) ∧
                  ∀ y ∈ (B i).source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B i y) = 0)) ∧
            (∀ a, IsOpen (U a)) ∧
            (∀ i, U (order i) ⊆ (Q i).source ∩ (Q i) ⁻¹' interior (J i).space) ∧
            ∃ states : ℕ → FaceDiskState t K U R Fmark,
              (states 0).map = j ∧
              (∀ i (hi : i < n),
                ∃ motion : FaceMotionData step K (P i) (P (i + 1)) (states i).map
                  (Q ⟨i, hi⟩) (B ⟨i, hi⟩) (J ⟨i, hi⟩) U R Fmark (boundary ⟨i, hi⟩),
                  (states (i + 1)).map = motion.ambient 1 ∘ (states i).map) ∧
              (∀ i k, i ≤ k → k ≤ n →
                EqOn (states k).map (states i).map (P i).space) ∧
              (∀ a : K.faces,
                InjOn ((step.projection ∘ step.inclusion) ∘ (states n).map)
                  (convexHull ℝ (a.val : Set V2))) ∧
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (rim' : C(Qrim, Fmark))
                (eta : rim.Homotopy rim'),
                Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
                Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
                (∀ x, G 0 x = x) ∧
                (∀ a, (G a) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
                  (G a) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
                (states n).map = G 1 ∘ j ∧
                (∀ a x, (eta (a, x) : M) = t.projection (G a (j x))) ∧
                (∀ x : Qrim, t.projection ((states n).map x) = (rim' x : M)) ∧
                (q.trans (eta.evalAt squareRimBase)).whiskeredLoopClass
                  (squareRimLoop.map rim'.continuous) ∉ Jgroup := by
  have hjF (x : Qrim) : t.projection (j x) ∈ Fmark := by
    rw [hrim x]
    exact (rim x).property
  obtain ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, hfull,
    n, order, horder, hbefore, hphase, P, hP, hPzero, hPn, hmon,
    boundary, Q, B, J, U, hboundary, hPsucc, hPphase, hcharts, hU, hUbox,
    states, hstates0, hsteps, hstable, hface⟩ :=
    step.exists_original_disk_face_history he hF hopen hj hji hjR hproper hjF
  have hrim0 (x : Qrim) : t.projection ((states 0).map x) = (rim x : M) := by
    rw [hstates0, hrim x]
  obtain ⟨G, rim', eta, hG, hGi, hzero, hsets, hfinal, htrace, hrim', hout'⟩ :=
    step.exists_original_face_history_homotopy hKs states hsteps rim hrim0 q Jgroup hout
  refine ⟨W, K, A, hW, hFW, hK, hKs, hA, hAK, hAs, hfull,
    n, order, horder, hbefore, hphase, P, hP, hPzero, hPn, hmon,
    boundary, Q, B, J, U, hboundary, hPsucc, hPphase, hcharts, hU, hUbox,
    states, hstates0, hsteps, hstable, hface,
    G, rim', eta, hG, hGi, hzero, hsets, ?_, ?_, hrim', hout'⟩
  · rw [hstates0] at hfinal
    exact hfinal
  · intro a x
    rw [htrace a x, hstates0]

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.FiniteAffineCoverTransport
section
set_option maxHeartbeats 1200000
/-!
# Transport finite affine dimension covers through actual PL maps

Use the finitely many actual affine formulas of the map on its
stated carrier. The image of each covering affine subspace under
each formula has no larger direction dimension. The covered set
may be neither closed nor a polyhedron. See Dehn032, section7,
and Hudson1969, pp.15--19.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- A finite affine dimension cover transports through a finite
PL map by its actual finite affine formulas. This does not require
the covered subset itself to be closed, convex or polyhedral.
See Dehn032, section7. -/
theorem FinitePiecewiseAffineOn.exists_finite_affine_image_cover
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {S C : Set E} (hf : FinitePiecewiseAffineOn f S) (hCS : C ⊆ S)
    (T : Finset (AffineSubspace ℝ E)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ x ∈ C, ∃ A ∈ T, x ∈ A) :
    ∃ U : Finset (AffineSubspace ℝ F),
      (∀ B ∈ U, Module.finrank ℝ B.direction ≤ d) ∧
      ∀ y ∈ f '' C, ∃ B ∈ U, y ∈ B := by
  classical
  obtain ⟨K, hK, rfl, hfaces⟩ := hf
  let : Finite K.faces := hK.to_subtype
  choose a ha using fun s : K.faces => hfaces s.val s.property
  let cover (p : K.faces × T) : AffineSubspace ℝ F :=
    p.2.val.map (a p.1).toAffineMap
  let U := (finite_range cover).toFinset
  refine ⟨U, ?_, ?_⟩
  · intro B hB
    obtain ⟨p, rfl⟩ := (finite_range cover).mem_toFinset.mp hB
    change Module.finrank ℝ (p.2.val.map (a p.1).toAffineMap).direction ≤ d
    rw [AffineSubspace.map_direction]
    exact (Submodule.finrank_map_le _ _).trans (hd p.2.val p.2.property)
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hCS hx)
    obtain ⟨A, hAT, hxA⟩ := hcover x hx
    let p : K.faces × T := (⟨s, hs⟩, ⟨A, hAT⟩)
    refine ⟨cover p, (finite_range cover).mem_toFinset.mpr ⟨p, rfl⟩, ?_⟩
    change f x ∈ A.map (a ⟨s, hs⟩).toAffineMap
    rw [ha ⟨s, hs⟩ hxs]
    exact mem_image_of_mem (a ⟨s, hs⟩).toAffineMap hxA

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.FiniteChartPairAffineCover
section
set_option maxHeartbeats 1200000
/-!
# Recover whole source pairs from their common chart coordinate

Invert both actual injective maps on their entire clipped chart
images. Their paired finite PL inverse transports a finite affine
dimension cover to the literal source product. Chart membership is
retained for each point, including faces that enter and leave a
chart. See Dehn032, section7, and Hudson1969, pp.15--19.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Actual paired chart inverses transport a finite affine dimension
cover of common coordinates to every original source pair having
those coordinates. The coordinate subset need not be closed, and
both full chart domains remain explicit. See Dehn032, section7. -/
theorem PolyhedralPLInCharts.exists_finite_paired_chart_cover
    {E E' F X Y ι κ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → OpenPartialHomeomorph X F} {e' : κ → OpenPartialHomeomorph Y F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (L : SimplicialComplex ℝ E') (hL : L.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space) (hfi : InjOn f K.space)
    {g : E' → Y} (hg : PolyhedralPLInCharts e' g L.space) (hgi : InjOn g L.space)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (B : OpenPartialHomeomorph Y F)
    (hB : ∀ i, (e' i).symm.trans B ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    {C : Set F} (hCJ : C ⊆ J.space) (T : Finset (AffineSubspace ℝ F)) {d : ℕ}
    (hd : ∀ A ∈ T, Module.finrank ℝ A.direction ≤ d)
    (hcover : ∀ w ∈ C, ∃ A ∈ T, w ∈ A) :
    ∃ U : Finset (AffineSubspace ℝ (E × E')),
      (∀ A ∈ U, Module.finrank ℝ A.direction ≤ d) ∧
      ∀ x ∈ K.space, ∀ y ∈ L.space,
        f x ∈ Q.source → g y ∈ B.source → Q (f x) = B (g y) → Q (f x) ∈ C →
        ∃ A ∈ U, (x, y) ∈ A := by
  obtain ⟨I₁, a, hI₁, hI₁s, ha, _, _, hal⟩ :=
    hf.exists_finite_clipped_chart_inverse K hK hfi Q hQ J hJ hJQ
  obtain ⟨I₂, b, hI₂, hI₂s, hb, _, _, hbl⟩ :=
    hg.exists_finite_clipped_chart_inverse L hL hgi B hB J hJ hJB
  obtain ⟨N, hN, hNs⟩ := I₁.exists_finite_triangulation_inter I₂ hI₁ hI₂
  have haN := ha.restrict N hN (hNs.subset.trans inter_subset_left)
  have hbN := hb.restrict N hN (hNs.subset.trans inter_subset_right)
  obtain ⟨U, hU, hUc⟩ := (haN.prod_mk hbN).exists_finite_affine_image_cover
    (C := C ∩ N.space) inter_subset_right T hd (fun w hw => hcover w hw.1)
  refine ⟨U, hU, ?_⟩
  intro x hx y hy hfx hgy heq hw
  have hwJ : Q (f x) ∈ J.space := hCJ hw
  have hyJ : B (g y) ∈ J.space := heq ▸ hwJ
  have hwN : Q (f x) ∈ N.space := by
    rw [hNs, hI₁s, hI₂s]
    exact ⟨⟨⟨f x, ⟨mem_image_of_mem f hx, hfx⟩, rfl⟩, hwJ⟩,
      ⟨⟨g y, ⟨mem_image_of_mem g hy, hgy⟩, heq.symm⟩, hwJ⟩⟩
  have hpair : (a (Q (f x)), b (Q (f x))) = (x, y) := by
    apply Prod.ext (hal x hx hfx hwJ)
    rw [heq]
    exact hbl y hy hgy hyJ
  exact hUc (x, y) ⟨Q (f x), ⟨hw, hwN⟩, hpair⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.OriginalSourcePairAffineCover
section
set_option maxHeartbeats 1200000
/-!
# A finite rank-one affine cover of actual ordered source pairs

The retained motion gives a finite rank-one cover in its original
coordinate box. Invert the actual final upper face and earlier lower
face on their whole clipped chart images, and transport that cover
to the original source product. No chart preimage is assumed to be
a polyhedron. See Dehn032, section7, and Hudson1969, Lemma4.6.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- All actual ordered source pairs of one retained face comparison
lie in finitely many affine subspaces of dimension at most one in
the original source product. The coordinate cover and both finite
PL inverses are constructed from the same original maps and charts.
See Dehn032, section7. -/
theorem FaceMotionData.exists_finite_original_pair_affine_cover
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (hface : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j jfinal : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : InjOn j K.space) (hjfinal : PolyhedralPLInCharts t.charts jfinal K.space)
    (hfinal : InjOn jfinal K.space)
    {Q : OpenPartialHomeomorph t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : OpenPartialHomeomorph s.Carrier V3}
    (hB : ∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R Fmark : Set M} {boundary : Bool}
    (motion : FaceMotionData step K K₀ K₁ j Q B J U R Fmark boundary)
    (hold : EqOn jfinal j K₀.space)
    (hnext : EqOn jfinal (motion.ambient 1 ∘ j) K₁.space)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ jfinal)
      (convexHull ℝ (old.val : Set V2))) :
    ∃ T : Finset (AffineSubspace ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V2 × V2, z.1 ∈ convexHull ℝ (face : Set V2) → z.1 ∉ K₀.space →
        z.2 ∈ convexHull ℝ (old.val : Set V2) →
        step.projection (step.inclusion (jfinal z.1)) =
          step.projection (step.inclusion (jfinal z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ jfinal
  have hp : PolyhedralPLInCharts s.charts p K.space :=
    hjfinal.project step.chartIndex (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ => congrFun (step.chart_forward k) x)
  let Kface := K.vertexSubcomplex (face : Set V2)
  let Kold := K.vertexSubcomplex (old.val : Set V2)
  have hKface : Kface.faces.Finite := K.vertexSubcomplex_finite (face : Set V2) hK
  have hKold : Kold.faces.Finite := K.vertexSubcomplex_finite (old.val : Set V2) hK
  have hKfaces : Kface.space = convexHull ℝ (face : Set V2) :=
    K.vertexSubcomplex_face_space hface
  have hKolds : Kold.space = convexHull ℝ (old.val : Set V2) :=
    K.vertexSubcomplex_face_space (hK₀ old.property)
  have hKfaceK : Kface.space ⊆ K.space :=
    SimplicialComplex.space_subset_of_le (K.vertexSubcomplex_le (face : Set V2))
  have hKoldK : Kold.space ⊆ K.space :=
    SimplicialComplex.space_subset_of_le (K.vertexSubcomplex_le (old.val : Set V2))
  have hpi : InjOn p Kold.space := hcell.mono hKolds.subset
  let common : Set V3 :=
    (motion.coordinates.map 1 '' motion.source.space \ motion.fixedSource.space) ∩
      (motion.targets old).space
  have hcommon : common ⊆ motion.support.space := by
    intro w hw
    exact ((motion.targets_space old).subset hw.2).2
  obtain ⟨T, hT, hcover⟩ :=
    motion.exists_finite_intersection_cover hK hK₀ hface hsucc hj hQ A hA old hmarked
  obtain ⟨Z, hZ, hZcover⟩ :=
    (hjfinal.restrict_finite Kface hKface hKfaceK).exists_finite_paired_chart_cover
      Kface hKface Kold hKold (hfinal.mono hKfaceK)
      (hp.restrict_finite Kold hKold hKoldK) hpi Q hQ B hB motion.support
      motion.support_finite motion.support_upper motion.support_lower
      hcommon T (fun L hL => (hT L hL).2.1)
      (fun w hw => hcover w hw.1.1 hw.1.2 hw.2)
  refine ⟨Z, hZ, ?_⟩
  intro z hx hxold hy hpair
  obtain ⟨hxQ, hyB, heq, _, hsource, hfree, htarget⟩ :=
    motion.original_pair_chart_coordinates hK₀ hface hsucc hji hjQ hval hmaps
      hold hnext old hx hxold hy hpair
  exact hZcover z.1 (hKfaces.symm.subset hx) z.2 (hKolds.symm.subset hy)
    hxQ hyB heq ⟨⟨hsource, hfree⟩, htarget⟩

end Geometry.OriginalPLTower
end
