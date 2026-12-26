-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL025
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL029
import MyMathProject.TopologyPilot.HKPL030

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.FullMarkedTerminalStars
section
/-!
# Full boundary and source marks on the actual finite region

Triangulate the actual source image, retain the literal graph inverse,
and refine the same carrier in the original region charts. Both marks
are full subcomplexes and every face has a tetrahedral coface.
See Hudson pp. 12--19 and Dehn derivation 010.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U G X ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace X]

/-- Refine an actual graph pair, marking its complete frontier and
the actual finite source image. Original chart coordinates produce
purity on this same carrier. See Dehn derivation 010. -/
theorem exists_full_marked_pair_chart_stars
    {e : ι → OpenPartialHomeomorph X V3} {N : Set X}
    (he : PoincareMT.M76.PLDomain e N)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    {f : U → X} (hf : PolyhedralPLInCharts e f S.space) (v0 : S.space)
    (hfN : MapsTo f S.space N)
    (F : X → G)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (K0 L0 : SimplicialComplex ℝ G) (hK0 : K0.faces.Finite) (hL0K : L0 ≤ K0)
    (hK0s : K0.space = F '' N) (hL0s : L0.space = F '' frontier N)
    (J0 : N ≃ₜ K0.space) (hJF : ∀ x : N, (J0 x : G) = F x)
    (hproj : ∀ x ∈ N, ∃ (i : ι) (V : Set X) (a : G →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ (K : SimplicialComplex ℝ G) (A : Fin 2 → SimplicialComplex ℝ G)
      (J : N ≃ₜ K.space) (g : G → N),
      K.faces.Finite ∧ K.IsSubdivision K0 ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' N ∧ (A 0).space = F '' frontier N ∧
      (A 1).space = F '' (f '' S.space) ∧
      (∀ x : N, (J x : G) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (J.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z => (g z : X)) K.space ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
      ∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 := by
  classical
  obtain ⟨D0, hD0, hD0s⟩ :=
    (hf.finitePiecewiseAffineOn_comp S hS hFPL).exists_finite_triangulation_image
  have hD0s' : D0.space = F '' (f '' S.space) := by
    rw [hD0s, image_image]
    rfl
  let A0 : Fin 2 → SimplicialComplex ℝ G := ![L0, D0]
  have hA0 (a : Fin 2) : (A0 a).faces.Finite := by
    fin_cases a
    · exact hK0.subset hL0K
    · exact hD0
  have hA0K (a : Fin 2) : (A0 a).space ⊆ K0.space := by
    fin_cases a
    · exact SimplicialComplex.space_subset_of_le hL0K
    · change D0.space ⊆ K0.space
      rw [hD0s', hK0s]
      exact image_mono (image_subset_iff.mpr hfN)
  let x0 : N := ⟨f v0, hfN v0.property⟩
  obtain ⟨g, hgc, hgval, hgPL⟩ :=
    PoincareMT.M76.exists_polyhedral_PL_model_inverse e K0 hK0 J0 F
      (subset_refl N) x0 hJF hproj
  choose B hBpoint hBcompat hBkind using
    fun q : K0.space => he.exists_local_region_chart (g q)
  obtain ⟨K, A, hK, hKK0, hA, hstars⟩ :=
    hgPL.exists_full_compatible_chart_stars K0 hK0 B hBcompat hBpoint A0 hA0 hA0K
  let J : N ≃ₜ K.space := J0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  have hJF' (x : N) : (J x : G) = F x := hJF x
  have hgval' (z : K.space) : (g z : X) = (J.symm z : X) :=
    hgval ⟨z, hKK0.space_eq.subset z.property⟩
  have hgc' : ContinuousOn g K.space := hKK0.space_eq.symm ▸ hgc
  have hgPL' : PolyhedralPLInCharts e (fun z => (g z : X)) K.space :=
    hKK0.space_eq.symm ▸ hgPL
  have hstars' (p : G) (hp : p ∈ K.vertices) :
      ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
        (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) := by
    obtain ⟨q, hmap, hface⟩ := hstars p hp
    refine ⟨B q, hmap, hBcompat q, hface, ?_⟩
    rcases hBkind q with hint | ⟨ell, v, hv, _, hhalf⟩
    · exact Or.inl hint
    · exact Or.inr ⟨ell, v, hv, hhalf⟩
  refine ⟨K, A, J, g, hK, hKK0,
    fun a => ⟨(hA a).1, hK.subset (hA a).1, (hA a).2.2⟩,
    hKK0.space_eq.trans hK0s, (hA 0).2.1.trans hL0s,
    (hA 1).2.1.trans hD0s', hJF', hgc', hgval', hgPL', hstars', ?_⟩
  apply PoincareMT.M76.exists_tetrahedral_coface_of_original_chart_stars K hK J g hgval'
  intro p hp
  obtain ⟨B, hsource, _, hface, hregion⟩ := hstars' p hp
  exact ⟨B, hsource, hface, hregion⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalTerminalChartStars
section
/-!
# Actual marked tetrahedral geometry of the original terminal pair

The original finite PL map produces one terminal region, its complete
boundary and source marks, whole original chart stars, tetrahedral
purity, and exact incidence on this same refined carrier. Every actual
rim point remains on the complete frontier. See Dehn derivation 010.
-/

set_option autoImplicit false

universe u w z

open Set Topology Geometry unitInterval
open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U : Type u} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]

/-- Construct the full marked original chart-star model from the
original source, without a supplied stage, neighborhood or manifold
triangulation. Both incidence conclusions concern this same refined
carrier. See Hatcher pp. 45--46 and Dehn derivation 010. -/
theorem exists_original_terminal_chart_stars
    (e : ι → OpenPartialHomeomorph M V3)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : U → M} (hf : PolyhedralPLInCharts e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph M V3),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (C : Set M) (s0 st : Stage e S f r C),
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      (∀ (Y : Type w) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False) ∧
      ∃ (z : st.Carrier → ℝ) (c : ℝ) (N : Set st.Carrier),
        c ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧ Continuous z ∧
        N = {x | st.projection x ∈ R ∧ c ≤ z x} ∧
        IsCompact N ∧ IsCompact {x | c ≤ z x} ∧
        st.sourceMap '' S.space ⊆ interior {x | c ≤ z x} ∧
        st.sourceMap '' S.space ⊆ N ∧
        (∀ x ∈ frontier N,
          ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph st.Carrier V3),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        (∀ x ∈ frontier (st.projection ⁻¹' R), z x = c →
          ∃ (ell eta : V3 →ᴬ[ℝ] ℝ) (u v : V3)
            (B : OpenPartialHomeomorph st.Carrier V3),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (st.projection ⁻¹' R) ∧ c ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = c ∧ st.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0)) ∧
        (∀ u ∈ S.space, f u ∈ frontier R → st.sourceMap u ∈ frontier N) ∧
        ∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (st.sourceMap '' S.space))),
          range a = Subtype.val ⁻¹' (st.sourceMap '' S.space) ∧
          (∀ (tau : I) (x : N), (x : st.Carrier) ∈ frontier (st.projection ⁻¹' R) →
            (H (tau, x) : st.Carrier) ∈ frontier (st.projection ⁻¹' R)) ∧
          ∃ (p : Finset N) (F : st.Carrier → (p → ℝ × V3))
            (K : SimplicialComplex ℝ (p → ℝ × V3))
            (A : Fin 2 → SimplicialComplex ℝ (p → ℝ × V3))
            (J : N ≃ₜ K.space) (g : (p → ℝ × V3) → N),
            Continuous F ∧
            (∀ k, LocallyPiecewiseAffineOn (F ∘ (st.charts k).symm) (st.charts k).target) ∧
            K.faces.Finite ∧
            (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
              ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
            K.space = F '' N ∧ (A 0).space = F '' frontier N ∧
            (A 1).space = F '' (st.sourceMap '' S.space) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) = F x) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) ∈ (A 0).space ↔
              (x : st.Carrier) ∈ frontier N) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) ∈ (A 1).space ↔
              (x : st.Carrier) ∈ st.sourceMap '' S.space) ∧
            (∀ x ∈ N, ∃ (k : st.Index) (V : Set st.Carrier)
              (b : (p → ℝ × V3) →ᴬ[ℝ] V3),
              IsOpen V ∧ x ∈ V ∧ V ⊆ (st.charts k).source ∧
                EqOn (b ∘ F) (st.charts k) V) ∧
            ContinuousOn g K.space ∧
            (∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier)) ∧
            PolyhedralPLInCharts st.charts (fun z => (g z : st.Carrier)) K.space ∧
            (∀ v ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
              MapsTo (fun z => (g z : st.Carrier)) (K.closedStar v).space B.source ∧
              (∀ k, (st.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
              (K.closedStar v).AffineOnFaces (fun z => B (g z)) ∧
              (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
                ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
            (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
            ∀ [Fintype K.vertices],
              let B := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
              LinearMap.ker (edgeCoboundary B) = LinearMap.range (vertexCoboundary B) ∧
                LinearMap.range (edgeCoboundary B).dualMap =
                  LinearMap.ker (vertexCoboundary B).dualMap := by
  classical
  obtain ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, hNeq,
    hN, hP, hDP, hDN, hfront, hcorner, a, H, ha, hHfront,
    p, F, K0, L0, J0, hFc, hFPL, hK0, hL0K, _, hK0s, hL0s,
    hJF, _, hproj, _⟩ :=
    exists_original_terminal_pair e hcompat hcover S hS hf v0 hfR hR hboundary
  have heN : PoincareMT.M76.PLDomain st.charts N :=
    ⟨st.cover, st.compatible, hN.isClosed, hfront⟩
  obtain ⟨K, A, J, g, hK, _, hA, hKs, hA0s, hA1s, hJF', hgc, hgval, hgPL,
    hstars, hpure⟩ :=
    exists_full_marked_pair_chart_stars heN S hS st.sourcePL v0
      (image_subset_iff.mp hDN) F hFPL K0 L0 hK0 hL0K hK0s hL0s J0 hJF hproj
  have hFinj : InjOn F N := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (J.injective
      (Subtype.ext ((hJF' ⟨x, hx⟩).trans (hxy.trans (hJF' ⟨y, hy⟩).symm))))
  have hmarked (D : Set st.Carrier) (hD : D ⊆ N) (x : N) :
      (J x : (p → ℝ × V3)) ∈ F '' D ↔ (x : st.Carrier) ∈ D := by
    rw [hJF']
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact hFinj (hD hy) x.property hyx ▸ hy
    · exact mem_image_of_mem F
  have hNR : N ⊆ st.projection ⁻¹' R := by
    rw [hNeq]
    exact fun _ hx => hx.1
  refine ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, hNeq,
    hN, hP, hDP, hDN, hfront, hcorner,
    fun u hu hfu => st.source_mem_frontier_of_original_rim hN.isClosed hDN hNR hu hfu,
    a, H, ha, hHfront, p, F, K, A, J, g, hFc, hFPL, hK, hA,
    hKs, hA0s, hA1s, hJF', ?_, ?_, hproj, hgc, hgval, hgPL, hstars, hpure, ?_⟩
  · intro x
    rw [hA0s]
    exact hmarked _ hN.isClosed.frontier_subset x
  · intro x
    rw [hA1s]
    exact hmarked _ hDN x
  · intro instK
    have hend (x : st.Carrier) : st.endpoint x ∈ st.sourceMap '' S.space := by
      rw [← st.endpoint_range]
      exact mem_range_self x
    have haend (x : N) : (a x : st.Carrier) ∈ st.sourceMap '' S.space :=
      ha.subset (mem_range_self x)
    let B := K.finiteBarycentricHomeomorph.trans J.symm
    exact ⟨ker_edgeCoboundary_eq_range_vertexCoboundary
      K.vertexAbstractComplex.toPreAbstractSimplicialComplex
      K.vertexAbstractComplex.singleton_mem hDN st.deformation hend H haend B hterm,
      range_boundary2_eq_ker_boundary1 K.vertexAbstractComplex.toPreAbstractSimplicialComplex
        K.vertexAbstractComplex.singleton_mem hDN st.deformation hend H haend B hterm⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalTerminalProperDisk
section
/-!
# Construct the terminal proper disk from the original marked PL square

The actual original atlas and complete PL square produce the finite
source, original finite tower and whole terminal marked geometry.
Its sphere, selected loop, boundary disk and inward push then give
one actual proper embedded disk at the terminal stage. The retained
finite chain is still the subject of the subsequent descent proof.
See complete Dehn022, sections3--8, and Dehn025--026.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- The original marked PL square constructs the finite tower and
its actual terminal proper embedded disk. No stage, compact model,
sphere, cycle, disk, chart ball or collar is an input supplier.
The same full mark and original subgroup exclusion survive.
Finite descent to the first stage remains separate. See Dehn022. -/
theorem exists_original_terminal_proper_disk
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    {e : ι → OpenPartialHomeomorph M V3} {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hFmark : Fmark ⊆ frontier R)
    {f : V2 → M} (hf : PolyhedralPLInCharts e f D) (hfR : MapsTo f D R)
    (gamma : C(Q, Fmark)) (hpair : ∀ x : Q, f x.val = (gamma x : M))
    {base : Fmark} (p : Path base (gamma squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (houtside : p.whiskeredLoopClass (squareRimLoop.map gamma.continuous) ∉ J) :
    ∃ (S : SimplicialComplex ℝ V2) (r : M → ℝ) (C : Set M)
      (s0 st : Stage e S f r C), S.space = D ∧
      Topology.IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      ∃ (j : V2 → st.Carrier) (rim : C(Q, Fmark)) (q : Path base (rim squareRimBase)),
        PolyhedralPLInCharts st.charts j D ∧
        Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (st.projection ⁻¹' R) ∧
        (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
        (∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
        q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J := by
  classical
  let := ChartedSpace.ofChartCover e he.cover
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V3 M
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨S, hS, hSD, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_unit_cube (ι := Fin 2)
  have hcv : Convex ℝ S.space := hSD.symm ▸ convex_closedBall (0 : V2) 1
  let v0 : S.space := ⟨0, hSD.symm.subset (mem_closedBall_self zero_le_one)⟩
  let : ContractibleSpace S.space := hcv.contractibleSpace ⟨v0, v0.property⟩
  let : LocallyPathConnectedSpace S.space := hcv.locallyPathConnectedSpace
  obtain ⟨r, C, s0, st, hs0, hreach, hterminal, z, c, N, _, _, hNeq, hN, _, _, hDN,
    hfront, _, _, a, H, ha, _, s, F, K, A, Jmodel, g, _, hFPL, hK, hA,
    _, hAs, _, hJF, _, _, _, _, hg, hgPL, hstars, _, _⟩ :=
    exists_original_terminal_chart_stars e he.compatible he.cover S hS
      (hSD.symm ▸ hf) v0 (hSD.symm ▸ hfR) he.closed he.halfspace
  have heN : PoincareMT.M76.PLDomain st.charts N :=
    ⟨st.cover, st.compatible, hN.isClosed, hfront⟩
  have hNR : N ⊆ st.projection ⁻¹' R := by
    rw [hNeq]
    exact fun _ hx => hx.1
  have hstars' : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) := by
    intro p hp
    obtain ⟨B, hmap, _, hPL, hcase⟩ := hstars p hp
    exact ⟨B, hmap, hPL, hcase⟩
  obtain ⟨j, rim, q, hj, hji, hjR, hrim, hproper, hout⟩ :=
    st.exists_marked_terminal_proper_disk hSD hN heN hDN hNR Fmark hFmark gamma hpair
      a H ha F hFPL K (A 0) hK (hA 0).1 (hA 0).2.2 Jmodel g hJF hg hgPL hAs
      hstars' hterminal p J houtside
  exact ⟨S, r, C, s0, st, hSD, hs0, hreach, j, rim, q, hj, hji, hjR, hrim,
    hproper, hout⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.OldWordNormalSubgroup
section
/-!
# Normal-subgroup word identities for finite crossing surgery

These are the two pure group consequences used by the double-arc
resolutions in Dehn derivation 022, section 11.  They are the exact
normal-subgroup step described in the 2026-09-24 monitor round-36 note
and in Hatcher's double-arc surgery argument.  No disk, crossing or
surgery construction is supplied here.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

/-- In the first double-arc resolution, membership of both new rim words
`α * γ` and `α * β⁻¹ * γ * δ⁻¹` in a normal subgroup forces membership of
the old word `α * β * γ * δ`.  See Dehn derivation 022, section 11,
case (a), and the monitor round-36 note. -/
theorem old_word_mem_of_case_a {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {α β γ δ : G} (h₁ : α * γ ∈ N) (h₂ : α * β⁻¹ * γ * δ⁻¹ ∈ N) :
    α * β * γ * δ ∈ N := by
  have h₃ : γ⁻¹ * β⁻¹ * γ * δ⁻¹ ∈ N := by
    have h := N.mul_mem (N.inv_mem h₁) h₂
    simpa [mul_assoc, mul_inv_rev] using h
  have h₄ : δ * (γ⁻¹ * β * γ) ∈ N := by
    have h := N.inv_mem h₃
    simpa [mul_assoc, mul_inv_rev] using h
  have h₅ : γ⁻¹ * β * γ * δ ∈ N := by
    have h := Subgroup.Normal.conj_mem' ‹N.Normal› _ h₄ δ
    simpa [mul_assoc] using h
  have hfactor : α * β * γ * δ =
      (α * γ) * (γ⁻¹ * β * γ * δ) := by
    group
  rw [hfactor]
  exact N.mul_mem h₁ h₅

/-- In the second double-arc resolution, membership of the new rim words
`α * γ⁻¹` and `α * δ * γ * β` in a normal subgroup forces membership of
the old word `α * β * γ * δ`.  See Dehn derivation 022, section 11,
case (b), and the monitor round-36 note. -/
theorem old_word_mem_of_case_b {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {α β γ δ : G} (h₁ : α * γ⁻¹ ∈ N) (h₂ : α * δ * γ * β ∈ N) :
    α * β * γ * δ ∈ N := by
  have h₃ : γ * δ * γ * β ∈ N := by
    have h := N.mul_mem (N.inv_mem h₁) h₂
    simpa [mul_assoc, mul_inv_rev] using h
  have h₄ : γ * β * γ * δ ∈ N := by
    have h := Subgroup.Normal.conj_mem' ‹N.Normal› _ h₃ (γ * δ)
    simpa [mul_assoc, mul_inv_rev] using h
  have hfactor : α * β * γ * δ =
      (α * γ⁻¹) * (γ * β * γ * δ) := by
    group
  rw [hfactor]
  exact N.mul_mem h₁ h₄

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.Mathlib.FiniteDoubleArcSurgery
section
/-!
# Selection in one finite double-arc surgery

The local chart construction supplies two normalized resolution candidates
for one proper double arc.  This file keeps their concrete source/rim,
properness, mark, homotopy, and finite-decrease fields together and proves
the exact normal-subgroup selection used by the tower descent.  It does not
construct a crossing decomposition or a disk surgery supplier.  See Dehn
derivations 034 and 036.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

open Set

namespace PoincareMT.M76.Dehn

universe u v w

/-- The common finite data retained by the two local resolution candidates.
The `normality` field is the actual normal-subgroup hypothesis for the
marked stage, while the sets and counts expose the whole-source and finite
decrease obligations read by the later descent. -/
structure DoubleArcContext (X : Type u) (Y : Type v) (G : Type w)
    [Group G] where
  normal : Subgroup G
  normality : normal.Normal
  source : Set X
  boundary : Set X
  region : Set Y
  frontier : Set Y
  mark : Set Y
  oldArcCount : Nat
  oldCircleCount : Nat
  oldWord : G
  alpha : G
  beta : G
  gamma : G
  delta : G
  old_outside : oldWord ∉ normal
  old_word : oldWord = alpha * beta * gamma * delta

/-- One normalized local resolution produced by the cut-and-glue chart
construction.  The map and rim are concrete functions; all relative
properness, marking, endpoint-trace, and finite-decrease facts are retained
as fields instead of being hidden in a named Dehn predicate. -/
structure DoubleArcCandidate {X : Type u} {Y : Type v} {G : Type w}
    [Group G] (C : DoubleArcContext X Y G) where
  map : X → Y
  rim : X → Y
  word : G
  image_mem : ∀ x, x ∈ C.source → map x ∈ C.region
  proper : ∀ x, x ∈ C.source → (map x ∈ C.frontier ↔ x ∈ C.boundary)
  rim_eq : ∀ x, x ∈ C.boundary → map x = rim x
  rim_mark : ∀ x, x ∈ C.boundary → rim x ∈ C.mark
  endpoint_homotopy : Prop
  marked_path_update : Prop
  arcCount : Nat
  circleCount : Nat
  arcs_decrease : arcCount < C.oldArcCount
  circles_no_increase : circleCount ≤ C.oldCircleCount
  no_new_triples : Prop
  unchanged_off_tube : Prop

/-- The first section-11 pairing family, including the exact two converted
rim words from one endpoint preimage. -/
structure CaseAResolutionFamily {X : Type u} {Y : Type v} {G : Type w}
    [Group G] (C : DoubleArcContext X Y G) where
  first : DoubleArcCandidate C
  second : DoubleArcCandidate C
  first_word : first.word = C.alpha * C.gamma
  second_word : second.word = C.alpha * C.beta⁻¹ * C.gamma * C.delta⁻¹

/-- The second section-11 pairing family, including the exact two converted
rim words from one endpoint preimage. -/
structure CaseBResolutionFamily {X : Type u} {Y : Type v} {G : Type w}
    [Group G] (C : DoubleArcContext X Y G) where
  first : DoubleArcCandidate C
  second : DoubleArcCandidate C
  first_word : first.word = C.alpha * C.gamma⁻¹
  second_word : second.word = C.alpha * C.delta * C.gamma * C.beta

/-- Select the case-(a) resolution whose marked rim stays outside the stage
normal subgroup.  The selected value is literally one of the two supplied
candidate records, so all source/rim, properness, homotopy, and decrease
fields are preserved by projection. -/
theorem exists_selected_case_a_resolution
    {X : Type u} {Y : Type v} {G : Type w} [Group G]
    (C : DoubleArcContext X Y G) (F : CaseAResolutionFamily C) :
    ∃ c : DoubleArcCandidate C,
      (c = F.first ∨ c = F.second) ∧ c.word ∉ C.normal := by
  letI : C.normal.Normal := C.normality
  have hold : C.alpha * C.beta * C.gamma * C.delta ∉ C.normal := by
    intro h
    apply C.old_outside
    rw [C.old_word]
    exact h
  by_cases hfirst : F.first.word ∈ C.normal
  · have hsecond : F.second.word ∉ C.normal := by
      intro hsecond
      apply hold
      apply old_word_mem_of_case_a C.normal
      · exact F.first_word ▸ hfirst
      · exact F.second_word ▸ hsecond
    exact ⟨F.second, Or.inr rfl, hsecond⟩
  · exact ⟨F.first, Or.inl rfl, hfirst⟩

/-- Select the case-(b) resolution whose marked rim stays outside the stage
normal subgroup.  As in case (a), the output is one of the supplied concrete
candidate records and carries every local geometric field unchanged. -/
theorem exists_selected_case_b_resolution
    {X : Type u} {Y : Type v} {G : Type w} [Group G]
    (C : DoubleArcContext X Y G) (F : CaseBResolutionFamily C) :
    ∃ c : DoubleArcCandidate C,
      (c = F.first ∨ c = F.second) ∧ c.word ∉ C.normal := by
  letI : C.normal.Normal := C.normality
  have hold : C.alpha * C.beta * C.gamma * C.delta ∉ C.normal := by
    intro h
    apply C.old_outside
    rw [C.old_word]
    exact h
  by_cases hfirst : F.first.word ∈ C.normal
  · have hsecond : F.second.word ∉ C.normal := by
      intro hsecond
      apply hold
      apply old_word_mem_of_case_b C.normal
      · exact F.first_word ▸ hfirst
      · exact F.second_word ▸ hsecond
    exact ⟨F.second, Or.inr rfl, hsecond⟩
  · exact ⟨F.first, Or.inl rfl, hfirst⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteTowerDescent
section
/-!
# Backward folding of one marked disk through a finite PL tower

This file supplies the conditional section-12 bookkeeping and a conversion
from a selected section-11 candidate to a typed stage disk. The conversion
uses the exact inverse-class convention of derivation 022, section 2.
Candidate geometry and the one-step descent remain unproved; in particular,
there is no asserted homotopy between the old and the selected new rim.
See corrected derivation 037.
-/

set_option autoImplicit false

universe u

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- An embedded disk at an actual tower stage, with a typed marked rim and
an actual path from the fixed basepoint. The region, mark and subgroup are
fixed in `M`; the map, rim and path can all change under surgery. -/
structure StageMarkedDisk
    (st : Stage e S f r C) (R Fmark : Set M) (base : Fmark)
    (J : Subgroup (FundamentalGroup Fmark base)) where
  map : V2 → st.Carrier
  rim : C(Q, Fmark)
  piecewiseAffine : PolyhedralPLInCharts st.charts map D
  embedding : Topology.IsEmbedding (fun x : D => map x.val)
  inside : MapsTo map D (st.projection ⁻¹' R)
  boundary_values : ∀ x : Q, st.projection (map x.val) = (rim x : M)
  whole_boundary_iff : ∀ x : D,
    map x.val ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q
  basepath : Path base (rim squareRimBase)
  outside : basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J

/-- Convert a selected candidate with proved geometry to a stage disk.
The context sets, subgroup and inverse word are identified explicitly.
This derives the outside-subgroup conclusion from the selector, without
assuming it again or imposing a homotopy with the pre-surgery rim.
See derivation 037, sections 3 and 5. -/
def stageMarkedDiskOfCandidate
    {st : Stage e S f r C} {R Fmark : Set M} {base : Fmark}
    {J : Subgroup (FundamentalGroup Fmark base)}
    (ctx : DoubleArcContext V2 st.Carrier (FundamentalGroup Fmark base))
    (candidate : DoubleArcCandidate ctx)
    (hsource : ctx.source = D) (hboundary : ctx.boundary = Q)
    (hregion : ctx.region = st.projection ⁻¹' R)
    (hfrontier : ctx.frontier = frontier (st.projection ⁻¹' R))
    (hnormal : ctx.normal = J)
    (hpl : PolyhedralPLInCharts st.charts candidate.map D)
    (hembedding : Topology.IsEmbedding (fun x : D => candidate.map x.val))
    (rim : C(Q, Fmark))
    (hrim : ∀ x : Q, st.projection (candidate.rim x.val) = (rim x : M))
    (basepath : Path base (rim squareRimBase))
    (hword : candidate.word =
      (basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous))⁻¹)
    (houtside : candidate.word ∉ ctx.normal) : StageMarkedDisk st R Fmark base J where
  map := candidate.map
  rim := rim
  piecewiseAffine := hpl
  embedding := hembedding
  inside := by
    intro x hx
    simpa only [hregion] using candidate.image_mem x (hsource.symm ▸ hx)
  boundary_values := by
    intro x
    rw [candidate.rim_eq x.val (hboundary.symm ▸ x.property)]
    exact hrim x
  whole_boundary_iff := by
    intro x
    simpa only [hfrontier, hboundary] using
      candidate.proper x.val (hsource.symm ▸ x.property)
  basepath := basepath
  outside := by
    intro h
    apply houtside
    rw [hnormal, hword]
    exact J.inv_mem h

/-- Backward induction over the finite reflexive-transitive tower relation.
The predecessor operation is the exact one-step geometric obligation; the
induction itself introduces no additional geometric premise. -/
theorem backward_fold_reaches
    {α : Type u} {rel : α → α → Prop} {P : α → Prop}
    (back : ∀ {a b}, rel a b → P b → P a)
    {a b : α} (h : Relation.ReflTransGen rel a b) (hb : P b) : P a := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hb
  | head hab htail ih => exact back hab ih

/-- Conditional finite-chain induction on actual tower steps. The premise
`one_step` is the still-open geometric descent, not a theorem provided here.
Its output permits unchanged disks and circle-only histories as well as
arc surgery. See derivation 037, section 5. -/
theorem nonempty_stage_marked_disk_of_reaches
    {s0 st : Stage e S f r C} {R Fmark : Set M} {base : Fmark}
    {J : Subgroup (FundamentalGroup Fmark base)}
    (hreach : Reaches s0 st)
    (terminal : Nonempty (StageMarkedDisk st R Fmark base J))
    (one_step : ∀ {s t : Stage e S f r C}, Nonempty (Step s t) →
      StageMarkedDisk t R Fmark base J → Nonempty (StageMarkedDisk s R Fmark base J)) :
    Nonempty (StageMarkedDisk s0 R Fmark base J) := by
  refine backward_fold_reaches (P := fun s =>
    Nonempty (StageMarkedDisk s R Fmark base J))
    (rel := fun a b => Nonempty (Step a b)) ?_ hreach terminal
  intro s t hstep hstate
  rcases hstate with ⟨upper⟩
  exact one_step hstep upper

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.ContinuousTerminalMarkedDisk
section
/-!
# Construct the terminal marked disk from a continuous filling

The original continuous pair constructs its finite PL approximation,
actual finite tower, and terminal embedded disk. The approximation's
whole-rim homotopy supplies the path into the original marked group.
See Dehn derivation 022, sections 3--8 and 12.
-/

set_option autoImplicit false
open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Approximation, terminal sphere recognition and collar pushing are
all applied to the given continuous pair and its original marked class. -/
theorem exists_continuous_terminal_marked_disk
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    {e : ι → OpenPartialHomeomorph M V3} {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    (f : C(D2, R)) (gamma : C(Q2, Fmark))
    (hpair : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : M) = (gamma x : M))
    (J : Subgroup (FundamentalGroup Fmark (gamma squareRimBase)))
    (houtside : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ∉ J) :
    ∃ (g : V2 → M) (S : SimplicialComplex ℝ V2) (r : M → ℝ) (C : Set M)
      (s0 st : Stage e S g r C), S.space = D2 ∧
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      Nonempty (StageMarkedDisk st R Fmark (gamma squareRimBase) J) := by
  obtain ⟨g, rim, hg, hgR, hgr, eta, hout⟩ :=
    exists_marked_PL_square_pair he Fmark hF hopen f gamma hpair J houtside
  obtain ⟨S, r, C, s0, st, hS, hs0, hreach, j, rim', q, hj, hji, hjR, hjrim,
    hjfront, hjout⟩ := exists_original_terminal_proper_disk he hF hg hgR rim hgr
      (eta.evalAt squareRimBase) J hout
  exact ⟨g, S, r, C, s0, st, hS, hs0, hreach,
    ⟨{ map := j
       rim := rim'
       piecewiseAffine := hj
       embedding := hji
       inside := hjR
       boundary_values := hjrim
       whole_boundary_iff := hjfront
       basepath := q
       outside := hjout }⟩⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Disks.CutDiskProjection
section
/-!
# Original-coordinate projection of an actual proper cut disk

Every finite source patch retains the same chart formula under the
literal open-subtype inclusion. Its complete boundary copy is
homeomorphic to the whole original frontier, with unchanged values.
See Hatcher Corollary3.3, p48, and Wall derivation004, section5.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- Projection through exact chart identities preserves each original
finite source patch, including its relative boundary neighborhoods.
See Wall004, section5. -/
theorem PolyhedralPLInCharts.project
    {V E X Y ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph X E}
    {d : κ → OpenPartialHomeomorph Y E} (index : κ → ι)
    {p : Y → X} (hp : Continuous p)
    (hsource : ∀ k, MapsTo p (d k).source (e (index k)).source)
    (hval : ∀ k, EqOn (d k) ((e (index k)) ∘ p) (d k).source)
    {j : V → Y} {S : Set V} (hj : PolyhedralPLInCharts d j S) :
    PolyhedralPLInCharts e (p ∘ j) S := by
  refine ⟨hp.comp_continuousOn hj.continuousOn, ?_⟩
  intro x
  obtain ⟨k, J, W, hJ, hJS, hW, hxW, hWJ, hjJ, hcoords⟩ := hj.coordinates x
  refine ⟨index k, J, W, hJ, hJS, hW, hxW, hWJ,
    fun y hy => hsource k (hjJ hy), ?_⟩
  apply hcoords.congr
  intro y hy
  exact hval k (hjJ hy)

end Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- Project a supplied actual proper cut map through the unchanged
inclusion. The full frontier iff, closed-source embedding, every rim
value and every avoidance value are retained. This is the projection
adapter, not the producer of a compression disk. See Wall004, section5. -/
theorem exists_projected_proper_cut_map
    {V X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] {Y F : Set X}
    {e : ι → OpenPartialHomeomorph X V3}
    {d : ι × Y → OpenPartialHomeomorph Y V3}
    (hFY : F ⊆ Y)
    (hsource : ∀ k, MapsTo (Subtype.val : Y → X) (d k).source (e k.1).source)
    (hval : ∀ k, (d k : Y → V3) = (e k.1) ∘ Subtype.val)
    {P : Set Y} (hfront : frontier P = (Subtype.val : Y → X) ⁻¹' F)
    {S T : Set V} {j : V → Y} (hj : PolyhedralPLInCharts d j S)
    (hemb : Topology.IsEmbedding (fun x : S => j x.val))
    (gamma : C(T, ↥((Subtype.val : Y → X) ⁻¹' F)))
    (hrim : ∀ x : T, j x.val = (gamma x : Y))
    (hproper : ∀ x : S, j x.val ∈ frontier P ↔ x.val ∈ T) :
    ∃ H : ((Subtype.val : Y → X) ⁻¹' F) ≃ₜ F,
      (∀ x, (H x : X) = ((x : Y) : X)) ∧
      PolyhedralPLInCharts e ((Subtype.val : Y → X) ∘ j) S ∧
      Topology.IsEmbedding (fun x : S => (j x.val : X)) ∧
      MapsTo ((Subtype.val : Y → X) ∘ j) S Y ∧
      (∀ x : T, (j x.val : X) = (H (gamma x) : X)) ∧
      ∀ x : S, (j x.val : X) ∈ F ↔ x.val ∈ T := by
  have hrange : F ⊆ range (Subtype.val : Y → X) := by
    simpa only [Subtype.range_coe] using hFY
  let H := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange hrange
  refine ⟨H, fun _ => rfl,
    hj.project Prod.fst continuous_subtype_val hsource
      (fun k y _ => congrFun (hval k) y),
    Topology.IsEmbedding.subtypeVal.comp hemb,
    fun x _ => (j x).property, ?_, ?_⟩
  · intro x
    change (j x.val : X) = ((gamma x : Y) : X)
    exact congrArg (Subtype.val : Y → X) (hrim x)
  · intro x
    change j x.val ∈ (Subtype.val : Y → X) ⁻¹' F ↔ x.val ∈ T
    rw [← hfront]
    exact hproper x

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalMarkedProjection
section
/-!
# Project the folded marked disk to the original manifold

At the initial stage the projection is an open embedding. Its retained
original chart identities and whole frontier pullback carry the same
disk, rim and excluded word to the original PL domain.
See Dehn derivation 022, section 12.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

/-- Project one actually folded disk through the initial-stage embedding.
The whole original chart and boundary formulas are retained pointwise. -/
def StageMarkedDisk.project
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {st : Stage e S f r C} {R Fmark : Set M}
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)}
    (disk : StageMarkedDisk st R Fmark base J)
    (hprojection : IsOpenEmbedding st.projection) :
    MarkedBoundaryPLLoopDisk e R Fmark base J where
  map := st.projection ∘ disk.map
  rim := disk.rim
  piecewiseAffine := disk.piecewiseAffine.project st.chartIndex st.projection.continuous
    st.chart_source (fun k x _ ↦ congrFun (st.chart_forward k) x)
  embedding := hprojection.isEmbedding.comp disk.embedding
  inside := disk.inside
  boundary_values := disk.boundary_values
  whole_boundary_iff := by
    intro x
    have h := disk.whole_boundary_iff x
    rwa [st.frontier_region R] at h
  basepath := disk.basepath
  outside := disk.outside

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.StageProjectionWords
section
/-!
# Marked loop classes under a stage projection

A continuous projection and the original basepoint path give a genuine
homomorphism on fundamental groups. Its subgroup preimage lets surgeries
in the pulled-back mark retain exclusion in the original marked space.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Project loops and return to the original basepoint using its actual
path to the image of the source basepoint. -/
noncomputable def markedProjectionHom (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) : FundamentalGroup X x →* FundamentalGroup Y b :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath q.symm).toMonoidHom.comp
    (FundamentalGroup.map f x)

/-- The homomorphism uses the literal projected path and the original
basepoint path, with Mathlib's fundamental-group multiplication order. -/
theorem markedProjectionHom_loop (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) (l : Path x x) :
    markedProjectionHom f q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      q.whiskeredLoopClass (l.map f.continuous) := by
  change FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk q.symm.symm).trans
      ((Path.Homotopic.Quotient.mk (l.map f.continuous)).trans
        (Path.Homotopic.Quotient.mk q.symm))) = _
  simp only [Path.symm_symm, Path.whiskeredLoopClass,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Projecting an arbitrary whiskered loop appends the projected whisker
to the original basepoint path. -/
theorem markedProjectionHom_whiskered (f : C(X, Y)) {x z : X} {b : Y}
    (q : Path b (f x)) (p : Path x z) (l : Path z z) :
    markedProjectionHom f q (p.whiskeredLoopClass l) =
      (q.trans (p.map f.continuous)).whiskeredLoopClass (l.map f.continuous) := by
  rw [Path.whiskeredLoopClass, markedProjectionHom_loop]
  simp only [Path.map_trans, ← Path.map_symm, Path.whiskeredLoopClass,
    Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- At the literal rim basepoint the initial lower whisker is constant. -/
theorem markedProjectionHom_refl_whiskered (f : C(X, Y)) {x : X} {b : Y}
    (q : Path b (f x)) (l : Path x x) :
    markedProjectionHom f q ((Path.refl x).whiskeredLoopClass l) =
      q.whiskeredLoopClass (l.map f.continuous) := by
  have heq : (Path.refl x).whiskeredLoopClass l =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) := by
    change FundamentalGroup.fromPath (((Path.Homotopic.Quotient.refl x).trans (Path.Homotopic.Quotient.mk l)).trans
      (Path.Homotopic.Quotient.refl x)) = _
    rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  rw [heq, markedProjectionHom_loop]

/-- Changing only the written endpoint of the rim and its whisker does
not change the actual based loop class. -/
theorem whiskeredLoopClass_cast_rim {b x y : Y} (h : x = y)
    (q : Path b y) (l : Path y y) :
    (q.cast rfl h).whiskeredLoopClass (l.cast h h) = q.whiskeredLoopClass l := by
  cases h
  rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.BranchDiskChangeSupport
section
/-!
# Compact support for changes to a branch of a disk

The ambient motion can have a larger support. Its restriction to the old
disk is fixed outside the inverse image of the actual closed inner ball.
The protected collar and the literal clipped-sheet equation prove this
for the same motion, without another choice of disk or isotopy.
-/

set_option autoImplicit false

open Set Metric Topology

namespace Geometry

local notation "V3" => (Fin 3 → ℝ)

/-- Extract compact disk-change support from the actual protected collar. -/
theorem branch_disk_change_support
    {X ι : Type*} [TopologicalSpace X]
    (T : OpenPartialHomeomorph X V3) (A : Set X) (J K P : Set V3)
    (ρ : ℝ) (hclosed : closedBall (0 : V3) ρ ⊆ interior J)
    (hJT : J ⊆ T.target)
    (hK : K = T '' (A ∩ T.source) ∩ J)
    (hP : P = K \ ball (0 : V3) ρ)
    (G : ι → X → X)
    (hout : ∀ u, EqOn (G u) id (T.symm '' J)ᶜ)
    (hprotected : ∀ u, EqOn (G u) id (T.symm '' P)) :
    IsCompact (T.symm '' closedBall (0 : V3) ρ) ∧
      T.symm '' closedBall (0 : V3) ρ ⊆ T.symm '' interior J ∧
      ∀ u, EqOn (G u) id (A \ T.symm '' closedBall (0 : V3) ρ) := by
  have hballTarget : closedBall (0 : V3) ρ ⊆ T.target :=
    hclosed.trans (interior_subset.trans hJT)
  refine ⟨(isCompact_closedBall (0 : V3) ρ).image_of_continuousOn
    (T.continuousOn_symm.mono hballTarget), image_mono hclosed, ?_⟩
  intro u x hx
  by_cases hxJ : x ∈ T.symm '' J
  · obtain ⟨z, hzJ, rfl⟩ := hxJ
    have hzT := hJT hzJ
    have hzK : z ∈ K := hK.symm.subset
      ⟨⟨T.symm z, ⟨hx.1, T.map_target hzT⟩, T.right_inv hzT⟩, hzJ⟩
    have hzOutside : z ∉ ball (0 : V3) ρ :=
      fun hz ↦ hx.2 ⟨z, ball_subset_closedBall hz, rfl⟩
    exact hprotected u ⟨z, hP.symm.subset ⟨hzK, hzOutside⟩, rfl⟩
  · exact hout u hxJ

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.PLCarrierMotion
section
/-!
# Compose actual small PL motions of one fixed carrier

Finite vertex induction composes the constructed ambient families.
Whole protected points, carrier, finite PL restrictions and uniform
displacement bounds remain explicit. The family is jointly continuous;
no PL assertion about the time variable is made.
See Hudson1969, Lemma4.5, and Dehn029, section3.
-/

set_option autoImplicit false

open Set unitInterval

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual ambient homeomorphisms of a fixed finite carrier with
pointwise protection and a uniform displacement bound. The finite
vertex construction builds this data; it is not an assumed
general-position or disk producer. See Dehn029, section3. -/
structure PLCarrierMotion (C P : Set E) (ε : ℝ) where
  map : I → E ≃ₜ E
  continuous_map : Continuous (fun p : I × E => map p.1 p.2)
  continuous_symm : Continuous (fun p : I × E => (map p.1).symm p.2)
  zero : ∀ x, map 0 x = x
  outside : ∀ t x, x ∉ interior C → map t x = x
  fixed_protected : ∀ t x, x ∈ P → map t x = x
  carrier : ∀ t, map t '' C = C
  finitePL : ∀ t, ∃ e : C ≃ₜ C, e.IsFinitePL ∧ ∀ x : C, (e x : E) = map t x
  small : ∀ t x, dist (map t x) x < ε

namespace PLCarrierMotion

/-- The identity family is an actual finite PL carrier motion,
including when there are no vertices to move. See Dehn029, section3. -/
noncomputable def refl (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (P : Set E) {ε : ℝ} (hε : 0 < ε) : PLCarrierMotion J.space P ε where
  map _ := Homeomorph.refl E
  continuous_map := continuous_snd
  continuous_symm := continuous_snd
  zero _ := rfl
  outside _ _ _ := rfl
  fixed_protected _ _ _ := rfl
  carrier _ := by simp
  finitePL _ := by
    refine ⟨Homeomorph.refl J.space, ?_, fun _ => rfl⟩
    exact ⟨id, ⟨J, hJ, rfl, J.affineOnFaces_affine (ContinuousAffineMap.id ℝ E)⟩,
      fun _ => rfl⟩
  small _ x := by
    change dist x x < ε
    simpa only [dist_self] using hε

/-- Compose two actual motions on the same complete carrier,
first F and then G. Their strict uniform displacement bounds add,
and all protected and exterior identities hold for every time.
See Dehn029, section3. -/
noncomputable def trans [FiniteDimensional ℝ E]
    {C P : Set E} {ε δ : ℝ}
    (F : PLCarrierMotion C P ε) (G : PLCarrierMotion C P δ) :
    PLCarrierMotion C P (ε + δ) where
  map t := (F.map t).trans (G.map t)
  continuous_map := G.continuous_map.comp
    (continuous_fst.prodMk F.continuous_map)
  continuous_symm := F.continuous_symm.comp
    (continuous_fst.prodMk G.continuous_symm)
  zero x := by
    change G.map 0 (F.map 0 x) = x
    rw [F.zero, G.zero]
  outside t x hx := by
    change G.map t (F.map t x) = x
    rw [F.outside t x hx, G.outside t x hx]
  fixed_protected t x hx := by
    change G.map t (F.map t x) = x
    rw [F.fixed_protected t x hx, G.fixed_protected t x hx]
  carrier t := by
    change (G.map t ∘ F.map t) '' C = C
    calc
      (G.map t ∘ F.map t) '' C = G.map t '' (F.map t '' C) :=
        (image_image (G.map t) (F.map t) C).symm
      _ = C := by rw [F.carrier, G.carrier]
  finitePL t := by
    obtain ⟨e, he, hval⟩ := F.finitePL t
    obtain ⟨d, hd, hdval⟩ := G.finitePL t
    refine ⟨e.trans d, he.trans hd, ?_⟩
    intro x
    change (d (e x) : E) = G.map t (F.map t x)
    rw [hdval, hval]
  small t x := by
    change dist (G.map t (F.map t x)) x < ε + δ
    calc
      dist (G.map t (F.map t x)) x ≤
          dist (G.map t (F.map t x)) (F.map t x) + dist (F.map t x) x :=
        dist_triangle _ _ _
      _ < δ + ε := add_lt_add (G.small t (F.map t x)) (F.small t x)
      _ = ε + δ := add_comm _ _

end PLCarrierMotion

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.BranchInnerSupport
section
/-!
# Both endpoint supports remain inside a branch carrier

The coordinate motion preserves the carrier interior. Thus the old compact
disk-change support and its endpoint image both stay in the region where
the repaired whole crossing charts have been constructed.
-/

set_option autoImplicit false

open Set Metric Topology unitInterval

namespace Geometry

local notation "V3" => (Fin 3 → ℝ)

theorem branch_motion_preserves_inner_carrier
    {X : Type*} [TopologicalSpace X]
    (T : OpenPartialHomeomorph X V3) (J P : Set V3) {ε : ℝ}
    (H : PLCarrierMotion J P ε) (G : I → X ≃ₜ X)
    (hJT : J ⊆ T.target)
    (hformula : ∀ u, EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source) :
    ∀ u, MapsTo (G u) (T.symm '' interior J) (T.symm '' interior J) := by
  intro u x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzT := hJT (interior_subset hz)
  have hm : H.map u z ∈ interior J := by
    have h := ((H.map u).image_interior J).trans (congrArg interior (H.carrier u))
    exact h.subset (mem_image_of_mem (H.map u) hz)
  refine ⟨H.map u z, hm, ?_⟩
  rw [hformula u (T.map_target hzT)]
  change T.symm (H.map u z) = T.symm (H.map u (T (T.symm z)))
  rw [T.right_inv hzT]

theorem branch_disk_change_support_with_endpoint
    {X : Type*} [TopologicalSpace X]
    (T : OpenPartialHomeomorph X V3) (A : Set X) (J K P : Set V3)
    (ρ : ℝ) (hclosed : closedBall (0 : V3) ρ ⊆ interior J)
    (hJT : J ⊆ T.target)
    (hK : K = T '' (A ∩ T.source) ∩ J)
    (hP : P = K \ ball (0 : V3) ρ)
    {ε : ℝ} (H : PLCarrierMotion J P ε) (G : I → X ≃ₜ X)
    (hformula : ∀ u, EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source)
    (hout : ∀ u, EqOn (G u) id (T.symm '' J)ᶜ)
    (hprotected : ∀ u, EqOn (G u) id (T.symm '' P)) :
    let S := T.symm '' closedBall (0 : V3) ρ
    IsCompact S ∧ IsCompact (S ∪ G 1 '' S) ∧
      S ∪ G 1 '' S ⊆ T.symm '' interior J ∧
      ∀ u, EqOn (G u) id (A \ S) := by
  dsimp only
  obtain ⟨hS, hSJ, hfix⟩ := branch_disk_change_support T A J K P ρ
    hclosed hJT hK hP (fun u => G u) hout hprotected
  refine ⟨hS, hS.union (hS.image (G 1).continuous), ?_, hfix⟩
  apply union_subset hSJ
  rintro x ⟨y, hy, rfl⟩
  exact branch_motion_preserves_inner_carrier T J P H G hJT hformula 1 (hSJ hy)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Maps.Mathlib.ProjectedEmbedding
section
/-!
# Actual local embeddings and finite fibers after projection

A local homeomorphism takes an embedded source to a locally
embedded map on explicit open neighborhoods. Injecting each source
fiber into the actual projection fiber retains both finiteness and
its cardinal bound. See Dehn027, sections3--4, and Hatcher p.46.
-/

set_option autoImplicit false

open Set Topology

/-- A projected embedding has an actual embedding on a relatively
open neighborhood of every source point. This also applies at the
rim of the whole closed disk. See Dehn027, section3. -/
theorem IsLocalHomeomorph.exists_embedding_restrict
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {p : Y → Z} (hp : IsLocalHomeomorph p) {j : X → Y}
    (hj : IsEmbedding j) (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      IsEmbedding (fun z : W => p (j z)) := by
  obtain ⟨B, hx, he⟩ := hp (j x)
  let W : Set X := j ⁻¹' B.source
  have hmap : MapsTo j W B.source := fun _ hz => hz
  have hbranch : IsEmbedding hmap.restrict := hj.restrict hmap
  refine ⟨W, B.open_source.preimage hj.continuous, hx, ?_⟩
  rw [he]
  exact B.isOpenEmbedding_restrict.isEmbedding.comp hbranch

/-- An actual injection into a finite projection fiber proves
finiteness and the cardinal bound for the composed map's fiber.
Neither conclusion is inferred from an infinite set's ncard.
See Dehn027, section4. -/
theorem Function.Injective.finite_fiber_comp_ncard_le
    {X Y Z : Type*} {j : X → Y} (hj : Function.Injective j)
    {p : Y → Z} {y : Z} (hy : (p ⁻¹' {y}).Finite) :
    ((p ∘ j) ⁻¹' {y}).Finite ∧
      ((p ∘ j) ⁻¹' {y}).ncard ≤ (p ⁻¹' {y}).ncard := by
  have hmap : MapsTo j ((p ∘ j) ⁻¹' {y}) (p ⁻¹' {y}) := fun _ hx => hx
  exact ⟨Set.Finite.of_injOn hmap hj.injOn hy,
    ncard_le_ncard_of_injOn j hmap hj.injOn hy⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalBranchCoordinates
section
/-!
# Original coordinates on actual tower branches

Every branch of the literal projection and open inclusion has PL
coordinates on the whole transition source. Its inverse regularity
follows from the actual PL inverse criterion. The same original
projection retains the complete region and frontier equations.
See Dehn028, section3, and Hatcher pp.45--46.
-/

set_option autoImplicit false

open Set Topology Geometry

namespace Geometry.OriginalPLTower

variable {U E M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}

/-- The actual projection composed with the actual open inclusion
is a local homeomorphism. See Dehn028, section2. -/
theorem Step.projectionInclusion_local (step : Step s t) :
    IsLocalHomeomorph (step.projection ∘ step.inclusion) :=
  step.covering.isLocalHomeomorph.comp step.openEmbedding.isLocalHomeomorph

/-- Each complete fiber of the actual step is finite of cardinality
at most two, even when the open inclusion omits one or both sheets.
See Dehn028, section2. -/
theorem Step.projectionInclusion_fiber (step : Step s t) (y : s.Carrier) :
    ((step.projection ∘ step.inclusion) ⁻¹' {y}).Finite ∧
      ((step.projection ∘ step.inclusion) ⁻¹' {y}).ncard ≤ 2 := by
  have hf : (step.projection ⁻¹' {y}).Finite :=
    finite_of_ncard_pos (by rw [step.two y]; norm_num)
  have h := step.openEmbedding.injective.finite_fiber_comp_ncard_le hf
  exact ⟨h.1, h.2.trans_eq (step.two y)⟩

/-- A branch's complete original coordinate transition is PL.
The forward formula restricts the actual lower-stage transition;
the proved inverse criterion supplies the inverse as well.
See Dehn028, section3. -/
theorem Step.branch_chart_PL (step : Step s t)
    (B : OpenPartialHomeomorph t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (k : t.Index) (l : s.Index) :
    (t.charts k).symm.trans (B.trans (s.charts l)) ∈ piecewiseAffineGroupoid E := by
  let T := (t.charts k).symm.trans (B.trans (s.charts l))
  let A := (s.charts (step.chartIndex k)).symm.trans (s.charts l)
  have heq : EqOn T A T.source := by
    intro z hz
    change s.charts l (B ((t.charts k).symm z)) =
      s.charts l ((s.charts (step.chartIndex k)).symm z)
    exact congrArg (s.charts l)
      ((hB hz.2.1).trans (step.chart_inverse k hz.1))
  have hsub : T.source ⊆ A.source := by
    intro z hz
    refine ⟨step.chart_target k hz.1, ?_⟩
    have hi : B ((t.charts k).symm z) =
        (s.charts (step.chartIndex k)).symm z :=
      (hB hz.2.1).trans (step.chart_inverse k hz.1)
    change (s.charts (step.chartIndex k)).symm z ∈ (s.charts l).source
    rw [← hi]
    exact hz.2.2
  apply (mem_piecewiseAffineGroupoid_iff_forward T).mpr
  exact (((mem_piecewiseAffineGroupoid_iff_forward A).mp
    (s.compatible (step.chartIndex k) l)).mono T.open_source hsub).congr heq.symm

/-- The same original region pulls back on every point of the
actual step, before any branch restriction. See Dehn028, section3. -/
theorem Step.region_preimage (step : Step s t) (R : Set M) :
    t.projection ⁻¹' R =
      (step.projection ∘ step.inclusion) ⁻¹' (s.projection ⁻¹' R) := by
  ext x
  change t.projection x ∈ R ↔ s.projection (step.projection (step.inclusion x)) ∈ R
  rw [step.original_eq]

/-- The complete frontier obeys the literal original projection
equation, on the whole stage and hence on both branch windows.
See Dehn028, section3. -/
theorem Step.frontier_preimage (step : Step s t) (R : Set M) :
    frontier (t.projection ⁻¹' R) =
      (step.projection ∘ step.inclusion) ⁻¹' frontier (s.projection ⁻¹' R) := by
  rw [t.frontier_region, s.frontier_region]
  exact step.region_preimage (frontier R)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.InjectiveRegionCharts
section
/-!
# Original region charts inside actual injective branches

Restrict the original compatible interior or halfspace chart inside
the supplied open neighborhood and an actual injectivity neighborhood.
The complete region and frontier formulas survive that restriction.
See Hudson1969, Lemma4.6, and Dehn032, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

/-- Every original region point has a compatible region chart in
the requested open set on which the actual locally injective map
is injective. At boundary points the whole original frontier is
exactly the affine zero plane. See Dehn032, section3. -/
theorem PLDomain.exists_injective_region_chart
    {X Y ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X}
    (he : PLDomain e R) {p : X → Y} (hp : IsLocallyInjective p)
    {x : X} (hxR : x ∈ R) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Q : OpenPartialHomeomorph X V3,
      x ∈ Q.source ∧ Q.source ⊆ U ∧ InjOn p Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (Q.source ⊆ interior R ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)) ∧
          ∀ y ∈ Q.source, y ∈ frontier R ↔ ell (Q y) = 0) := by
  obtain ⟨V, hV, hxV, hpV⟩ := hp x
  have hrestrict (B : OpenPartialHomeomorph X V3)
      (hB : ∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid V3)
      (W : Set X) (hW : IsOpen W) :
      ∀ i, (e i).symm.trans (B.restrOpen W hW) ∈ piecewiseAffineGroupoid V3 := by
    intro i
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (hB i)).mono
      ((e i).symm.trans (B.restrOpen W hW)).open_source
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  by_cases hxint : x ∈ interior R
  · obtain ⟨i, hxi⟩ := he.cover x
    let W := U ∩ V ∩ interior R
    have hW : IsOpen W := (hU.inter hV).inter isOpen_interior
    let Q := (e i).restrOpen W hW
    refine ⟨Q, ⟨hxi, ⟨hxU, hxV⟩, hxint⟩,
      (fun y hy => hy.2.1.1), hpV.mono (fun y hy => hy.2.1.2),
      hrestrict (e i) (fun k => he.compatible k i) W hW,
      Or.inl (fun y hy => hy.2.2)⟩
  · have hxfront : x ∈ frontier R := ⟨subset_closure hxR, hxint⟩
    obtain ⟨ell, v, B, hv, hxB, hzero, hB, hhalf⟩ := he.halfspace x hxfront
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    have hfront := B.isImage_frontier_of_affine_nonneg ell hell hhalf
    let W := U ∩ V
    have hW : IsOpen W := hU.inter hV
    let Q := B.restrOpen W hW
    refine ⟨Q, ⟨hxB, hxU, hxV⟩, (fun y hy => hy.2.1),
      hpV.mono (fun y hy => hy.2.2), hrestrict B hB W hW,
      Or.inr ⟨ell, v, hv, hzero, ?_, ?_⟩⟩
    · exact fun y hy => hhalf y hy.1
    · exact fun y hy => (hfront.apply_mem_iff hy.1).symm

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalRegionBranchCharts
section
/-!
# Actual original region charts in a tower branch

The original PL domain pulls back through the unchanged Stage
projection. Its genuine charts can then be restricted inside an
injective branch of the same Step and any specified open set.
See Hatcher pp.45--46 and Dehn032, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U M ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The whole original region is a PL domain in the actual Stage
atlas. Its closedness and complete halfspace boundary are pulled
back through the same original projection. See Dehn032, section3. -/
theorem Stage.plDomain_region (s : Stage e S f r C) {R : Set M}
    (he : PoincareMT.M76.PLDomain e R) :
    PoincareMT.M76.PLDomain s.charts (s.projection ⁻¹' R) :=
  ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
    s.halfspace_boundary he.halfspace⟩

/-- Construct the actual compatible upper region chart inside an
injective branch of the unchanged Step. The whole affine halfspace
and zero-plane frontier equations are retained. See Dehn032, section3. -/
theorem Step.exists_original_region_branch_chart
    {s t : Stage e S f r C} (step : Step s t) {R : Set M}
    (he : PoincareMT.M76.PLDomain e R)
    {x : t.Carrier} (hxR : x ∈ t.projection ⁻¹' R)
    {W : Set t.Carrier} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ Q : OpenPartialHomeomorph t.Carrier V3,
      x ∈ Q.source ∧ Q.source ⊆ W ∧
      InjOn (step.projection ∘ step.inclusion) Q.source ∧
      (∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (Q.source ⊆ interior (t.projection ⁻¹' R) ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ Q.source, y ∈ t.projection ⁻¹' R ↔ 0 ≤ ell (Q y)) ∧
          ∀ y ∈ Q.source, y ∈ frontier (t.projection ⁻¹' R) ↔ ell (Q y) = 0) :=
  (t.plDomain_region he).exists_injective_region_chart
    step.projectionInclusion_local.isLocallyInjective hxR hW hxW

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.OriginalPairedRegionCharts
section
/-!
# The same actual coordinates above and below a tower branch

Choose a lower original region chart inside the image of an actual
branch, then pull it back through that branch. The complete coordinate
targets agree and both original atlases retain their full transitions.
See Hudson1969, Lemmas4.6--4.7, and Dehn032, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.OriginalPLTower

variable {U E M ι : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}

/-- A compatible lower chart pulls back through an actual Step
branch with PL transitions on each whole original upper transition
source. See Dehn032, section3. -/
theorem Step.compatible_branch_chart (step : Step s t)
    (B : OpenPartialHomeomorph t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (Q : OpenPartialHomeomorph s.Carrier E)
    (hQ : ∀ l, (s.charts l).symm.trans Q ∈ piecewiseAffineGroupoid E) :
    ∀ k, (t.charts k).symm.trans (B.trans Q) ∈ piecewiseAffineGroupoid E := by
  intro k
  let T := (t.charts k).symm.trans (B.trans Q)
  let A := (s.charts (step.chartIndex k)).symm.trans Q
  have heq : EqOn T A T.source := by
    intro z hz
    change Q (B ((t.charts k).symm z)) = Q ((s.charts (step.chartIndex k)).symm z)
    exact congrArg Q ((hB hz.2.1).trans (step.chart_inverse k hz.1))
  have hsub : T.source ⊆ A.source := by
    intro z hz
    refine ⟨step.chart_target k hz.1, ?_⟩
    have hi : B ((t.charts k).symm z) = (s.charts (step.chartIndex k)).symm z :=
      (hB hz.2.1).trans (step.chart_inverse k hz.1)
    change (s.charts (step.chartIndex k)).symm z ∈ Q.source
    rw [← hi]
    exact hz.2.2
  apply (mem_piecewiseAffineGroupoid_iff_forward T).mpr
  exact (((mem_piecewiseAffineGroupoid_iff_forward A).mp
    (hQ (step.chartIndex k))).mono T.open_source hsub).congr heq.symm

local notation "V3" => (Fin 3 → ℝ)

/-- Produce upper and lower region charts in the same actual branch.
Their entire coordinate targets agree, the projection is the literal
coordinate identity, and the original full boundary model is retained
downstairs. The region/frontier pullback formulas give the same model
upstairs. See Dehn032, section3. -/
theorem Step.exists_paired_original_region_charts
    {e : ι → OpenPartialHomeomorph M V3}
    {s t : Stage e S f r C} (step : Step s t) {R : Set M}
    (he : PoincareMT.M76.PLDomain e R)
    {x : t.Carrier} (hxR : x ∈ t.projection ⁻¹' R)
    {W : Set t.Carrier} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (Q : OpenPartialHomeomorph t.Carrier V3)
      (B : OpenPartialHomeomorph s.Carrier V3),
      x ∈ Q.source ∧ Q.source ⊆ W ∧
      InjOn (step.projection ∘ step.inclusion) Q.source ∧
      (∀ k, (t.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ l, (s.charts l).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      Q.target = B.target ∧
      (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
      MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
      EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
      (B.source ⊆ interior (s.projection ⁻¹' R) ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
          ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) := by
  let p := step.projection ∘ step.inclusion
  obtain ⟨L, hxL, hpL⟩ := step.projectionInclusion_local x
  have hLp : (L : t.Carrier → s.Carrier) = p := hpL.symm
  let O := L.target ∩ L.symm ⁻¹' W
  have hO : IsOpen O := L.isOpen_inter_preimage_symm hW
  have hxO : p x ∈ O := by
    rw [← hLp]
    refine ⟨L.map_source hxL, ?_⟩
    change L.symm (L x) ∈ W
    rw [L.left_inv hxL]
    exact hxW
  have hxRs : p x ∈ s.projection ⁻¹' R := (step.region_preimage R).subset hxR
  have hid : IsLocallyInjective (id : s.Carrier → s.Carrier) :=
    Function.injective_id.IsLocallyInjective
  obtain ⟨B, hxB, hBO, _, hB, hmodel⟩ :=
    (s.plDomain_region he).exists_injective_region_chart hid hxRs hO hxO
  let Q := L.trans B
  have hval (y : t.Carrier) : Q y = B (p y) := congrArg B (congrFun hLp y)
  have hmaps : MapsTo p Q.source B.source := by
    intro y hy
    have hyB : L y ∈ B.source := hy.2
    exact (congrFun hLp y) ▸ hyB
  have hsource : Q.source ⊆ W := by
    intro y hy
    have hyW := (hBO hy.2).2
    change L.symm (L y) ∈ W at hyW
    rwa [L.left_inv hy.1] at hyW
  have hinj : InjOn p Q.source := by
    intro y hy z hz hyz
    apply L.injOn hy.1 hz.1
    exact (congrFun hLp y).trans (hyz.trans (congrFun hLp z).symm)
  have htarget : Q.target = B.target := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz, (hBO (B.map_target hz)).1⟩
  have hinv : EqOn (p ∘ Q.symm) B.symm B.target := by
    intro z hz
    change p (L.symm (B.symm z)) = B.symm z
    rw [← hLp]
    exact L.right_inv (hBO (B.map_target hz)).1
  refine ⟨Q, B, ⟨hxL, ?_⟩, hsource, hinj,
    step.compatible_branch_chart L (fun y _ => congrFun hLp y) B hB,
    hB, htarget, hval, hmaps, hinv, ?_⟩
  · change L x ∈ B.source
    rw [hLp]
    exact hxB
  · rcases hmodel with hinside | ⟨ell, v, hv, hzero, hhalf, hfront⟩
    · exact Or.inl hinside
    · exact Or.inr ⟨ell, v, hv, by simpa only [hval] using hzero, hhalf, hfront⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.TwoBranchWindows
section
/-!
# Actual two-branch windows with whole-fiber control

Two distinct points in a fiber of size at most two determine a
common open target with two disjoint actual inverse branches.
Their sources exhaust its full inverse image. See Dehn028,
section2, preparing the one-step descent in Hatcher p.46.
-/

set_option autoImplicit false

open Set Topology

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two actual partial homeomorphisms over one common open target,
with the entire inverse image accounted for. These windows are
constructed from the original map below. See Dehn028, section2. -/
structure TwoBranchWindow (r : X → Y) where
  left : OpenPartialHomeomorph X Y
  right : OpenPartialHomeomorph X Y
  target : Set Y
  open_target : IsOpen target
  left_target : left.target = target
  right_target : right.target = target
  left_eq : (left : X → Y) = r
  right_eq : (right : X → Y) = r
  disjoint : Disjoint left.source right.source
  whole_preimage : r ⁻¹' target = left.source ∪ right.source

end Topology

/-- At an actual double point, the local homeomorphism produces
two disjoint branches over the same open target. The separately
retained finite fiber bound proves the full inverse-image equality.
See Dehn028, section2. -/
theorem IsLocalHomeomorph.exists_twoBranchWindow
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {r : X → Y} (hr : IsLocalHomeomorph r)
    (hf : ∀ y, (r ⁻¹' {y}).Finite) (hn : ∀ y, (r ⁻¹' {y}).ncard ≤ 2)
    {a b : X} (hab : r a = r b) (hne : a ≠ b) :
    ∃ w : TwoBranchWindow r, a ∈ w.left.source ∧ b ∈ w.right.source := by
  obtain ⟨A, haA, hA⟩ := hr a
  obtain ⟨B, hbB, hB⟩ := hr b
  obtain ⟨V, W, hV, hW, haV, hbW, hVW⟩ := t2_separation hne
  let c₁ := A.restrOpen V hV
  let c₂ := B.restrOpen W hW
  have hc₁ : (c₁ : X → Y) = r := hA.symm
  have hc₂ : (c₂ : X → Y) = r := hB.symm
  have ha : a ∈ c₁.source := ⟨haA, haV⟩
  have hb : b ∈ c₂.source := ⟨hbB, hbW⟩
  have hy₁ : r a ∈ c₁.target := by simpa only [hc₁] using c₁.map_source ha
  have hy₂ : r a ∈ c₂.target := by
    rw [hab]
    simpa only [hc₂] using c₂.map_source hb
  let U := c₁.target ∩ c₂.target
  have hU : IsOpen U := c₁.open_target.inter c₂.open_target
  let e₁ := (c₁.symm.restrOpen U hU).symm
  let e₂ := (c₂.symm.restrOpen U hU).symm
  have he₁ : (e₁ : X → Y) = r := hc₁
  have he₂ : (e₂ : X → Y) = r := hc₂
  have ht₁ : e₁.target = U := by
    change c₁.target ∩ U = U
    exact inter_eq_right.mpr inter_subset_left
  have ht₂ : e₂.target = U := by
    change c₂.target ∩ U = U
    exact inter_eq_right.mpr inter_subset_right
  have hs₁ : e₁.source = c₁.source ∩ r ⁻¹' U := by
    change c₁.source ∩ c₁ ⁻¹' U = c₁.source ∩ r ⁻¹' U
    rw [hc₁]
  have hs₂ : e₂.source = c₂.source ∩ r ⁻¹' U := by
    change c₂.source ∩ c₂ ⁻¹' U = c₂.source ∩ r ⁻¹' U
    rw [hc₂]
  have hdis : Disjoint e₁.source e₂.source := by
    apply hVW.mono
    · intro x hx
      rw [hs₁] at hx
      exact hx.1.2
    · intro x hx
      rw [hs₂] at hx
      exact hx.1.2
  have hwhole : r ⁻¹' U = e₁.source ∪ e₂.source := by
    apply Subset.antisymm
    · intro x hx
      have hx₁ : r x ∈ e₁.target := by rw [ht₁]; exact hx
      have hx₂ : r x ∈ e₂.target := by rw [ht₂]; exact hx
      let u := e₁.symm (r x)
      let v := e₂.symm (r x)
      have hu : u ∈ e₁.source := e₁.map_target hx₁
      have hv : v ∈ e₂.source := e₂.map_target hx₂
      have huv : u ≠ v := hdis.ne_of_mem hu hv
      have hru : r u = r x := (congrFun he₁ u).symm.trans (e₁.right_inv hx₁)
      have hrv : r v = r x := (congrFun he₂ v).symm.trans (e₂.right_inv hx₂)
      have hpair : ({u, v} : Set X) ⊆ r ⁻¹' {r x} := by
        intro z hz
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hru
        · exact hrv
      have heq : ({u, v} : Set X) = r ⁻¹' {r x} :=
        eq_of_subset_of_ncard_le hpair (by rw [ncard_pair huv]; exact hn (r x)) (hf (r x))
      have hxuv : x ∈ ({u, v} : Set X) := heq.superset rfl
      simp only [mem_insert_iff, mem_singleton_iff] at hxuv
      rcases hxuv with hxu | hxv
      · rw [hxu]
        exact Or.inl hu
      · rw [hxv]
        exact Or.inr hv
    · intro x hx
      rcases hx with hx | hx
      · rw [hs₁] at hx
        exact hx.2
      · rw [hs₂] at hx
        exact hx.2
  refine ⟨⟨e₁, e₂, U, hU, ht₁, ht₂, he₁, he₂, hdis, hwhole⟩, ?_, ?_⟩
  · rw [hs₁]
    exact ⟨ha, hy₁, hy₂⟩
  · rw [hs₂]
    refine ⟨hb, ?_⟩
    change r b ∈ U
    rw [← hab]
    exact ⟨hy₁, hy₂⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.RelativeCompactPolyhedralNeighborhood
section
/-!
# Actual finite neighborhoods of compact relative subsets

Finite closed patches from the original source carrier cover the
given compact subset. Their exact finite union stays in the prescribed
relative open set, including at source boundary points.
See Hudson1969, pp.12--19, and Dehn032, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- A compact subset of a finite carrier has an actual finite
polyhedral neighborhood inside any prescribed relative open set.
The new carrier stays inside the entire original carrier.
See Dehn032, section3. -/
theorem exists_relative_compact_polyhedral_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {A O : Set K.space} (hA : IsCompact A) (hO : IsOpen O) (hAO : A ⊆ O) :
    ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ J.space ⊆ K.space ∧ IsOpen V ∧ A ⊆ V ∧
      Subtype.val '' V ⊆ J.space ∧
      (Subtype.val : K.space → E) ⁻¹' J.space ⊆ O := by
  classical
  choose L W hL hLK hW hxW hWL hLO using fun x : A =>
    K.exists_relative_polyhedral_neighborhood hK x.val hO (hAO x.property)
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover W hW
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  obtain ⟨J, hJ, hJs, _⟩ := exists_finite_triangulation_iUnion
    (fun x : t => L x) (fun x => hL x)
  let V : Set K.space := ⋃ x : t, W x
  refine ⟨J, V, hJ, ?_, isOpen_iUnion (fun x => hW x), ?_, ?_, ?_⟩
  · intro y hy
    rw [hJs] at hy
    obtain ⟨x, hx⟩ := mem_iUnion.mp hy
    exact hLK x hx
  · intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion.mpr ⟨⟨y, hyt⟩, hxy⟩
  · rintro y ⟨x, hx, rfl⟩
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    rw [hJs]
    exact mem_iUnion.mpr ⟨a, hWL a (mem_image_of_mem Subtype.val hxa)⟩
  · intro y hy
    change (y : E) ∈ J.space at hy
    rw [hJs] at hy
    obtain ⟨a, hya⟩ := mem_iUnion.mp hy
    exact hLO a hya

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.PolyhedralPLCompatibleChart
section
/-!
# Complete finite coordinates in one compatible chart

The requested chart need not be a member of the original atlas.
Its actual transition formulas compose on complete closed source
patches, including the boundary of the original finite carrier.
See Hudson1969, pp.12--19, and Dehn032, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- A compatible chart containing the whole original image gives
one finite PL coordinate formula on that complete finite source.
Every transition is used only on its actual source.
See Dehn032, section3. -/
theorem PolyhedralPLInCharts.finitePiecewiseAffineOn_compatible_chart_finite_source
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (himage : MapsTo f K.space Q.source) :
    FinitePiecewiseAffineOn (Q ∘ f) K.space := by
  apply K.finitePiecewiseAffineOn_of_relative_local hK
  intro x
  obtain ⟨i, N, V, _, hNK, hV, hxV, hVN, hfi, hcoords⟩ := hf.coordinates x
  have hchange := ((mem_piecewiseAffineGroupoid_iff F _).mp (hQ i)).1
  have hresult := hchange.comp_finitePiecewiseAffineOn hcoords (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ Q.source
    refine ⟨(e i).mapsTo (hfi hy), ?_⟩
    rw [(e i).left_inv (hfi hy)]
    exact himage (hNK hy))
  have hfixed : FinitePiecewiseAffineOn (Q ∘ f) N.space := hresult.congr (by
    intro y hy
    change Q ((e i).symm (e i (f y))) = Q (f y)
    rw [(e i).left_inv (hfi hy)])
  obtain ⟨J, hJ, hJN, hJF⟩ := hfixed
  exact ⟨J, V, hJ, hV, hxV, fun y hy => hJN.symm.subset (hVN hy), hJF⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.FiniteChartImageIntersection
section
/-!
# Exact finite original chart images inside closed coordinate carriers

The actual inverse image of the compact coordinate carrier has a
finite relative neighborhood inside the valid chart source. Its
finite coordinate image, intersected with that carrier, is exactly
the original chart image there. No open preimage is assumed polyhedral.
See Hudson1969, pp.12--19, and Dehn032, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Intersect the actual valid-chart image of a chartwise PL map
with any finite coordinate carrier contained in the chart target.
The result has an exact finite triangulation even when the original
map is not injective. See Dehn032, section3. -/
theorem PolyhedralPLInCharts.exists_finite_chart_image_intersection
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) :
    ∃ L : SimplicialComplex ℝ F, L.faces.Finite ∧
      L.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space := by
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (K.isCompact_space_of_finite hK)
  let A : Set K.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set K.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : IsCompact (Q.symm '' J.space) :=
    (J.isCompact_space_of_finite hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : IsCompact A :=
    (hcompact.isClosed.preimage hf.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hf.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, hNK, _, hAV, hVN, hNO⟩ :=
    K.exists_relative_compact_polyhedral_neighborhood hK hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, hNK hx⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hfN := hf.restrict_finite N hN hNK
  have hcoords := hfN.finitePiecewiseAffineOn_compatible_chart_finite_source N hN Q hQ hNQ
  obtain ⟨B, hB, hBs⟩ := hcoords.exists_finite_triangulation_image
  obtain ⟨L, hL, hLs⟩ := B.exists_finite_triangulation_inter J hB hJ
  refine ⟨L, hL, hLs.trans ?_⟩
  rw [hBs]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    exact ⟨⟨f x, ⟨mem_image_of_mem f (hNK hx), hNQ hx⟩, rfl⟩, hz⟩
  · rintro ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hz⟩
    have hxA : (⟨x, hx⟩ : K.space) ∈ A :=
      ⟨Q (f x), hz, Q.left_inv hfx⟩
    have hxN : x ∈ N.space :=
      hVN (mem_image_of_mem Subtype.val (hAV hxA))
    exact ⟨⟨x, hxN, rfl⟩, hz⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.FiniteClippedChartInverse
section
/-!
# Actual finite PL inverses on clipped chart images

The full preimage of a compact coordinate carrier has a finite
relative polyhedral neighborhood inside the valid chart source.
Invert the injective coordinate map on that actual closed patch,
then restrict to the exact clipped image. No open chart preimage
is assumed polyhedral. See Dehn032, sections3 and7, and
Hudson1969, pp.15--19.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- An injective chartwise PL map has an actual finite PL inverse
on its entire valid-chart image clipped by a finite coordinate
carrier. The full source, target and both inverse identities are
retained, including empty images. See Dehn032, sections3 and7. -/
theorem PolyhedralPLInCharts.exists_finite_clipped_chart_inverse
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X F}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space) (hinj : InjOn f K.space)
    (Q : OpenPartialHomeomorph X F)
    (hQ : ∀ i, (e i).symm.trans Q ∈ piecewiseAffineGroupoid F)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite) (hJQ : J.space ⊆ Q.target) :
    ∃ (L : SimplicialComplex ℝ F) (g : F → E), L.faces.Finite ∧
      L.space = Q '' (f '' K.space ∩ Q.source) ∩ J.space ∧
      FinitePiecewiseAffineOn g L.space ∧ MapsTo g L.space K.space ∧
      (∀ w ∈ L.space, f (g w) ∈ Q.source ∧ Q (f (g w)) = w) ∧
      ∀ x ∈ K.space, f x ∈ Q.source → Q (f x) ∈ J.space → g (Q (f x)) = x := by
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hK)
  let A : Set K.space := (fun x => f x) ⁻¹' (Q.symm '' J.space)
  let O : Set K.space := (fun x => f x) ⁻¹' Q.source
  have hcompact : IsCompact (Q.symm '' J.space) :=
    (J.isCompact_space_of_finite hJ).image_of_continuousOn
      (Q.symm.continuousOn.mono hJQ)
  have hA : IsCompact A :=
    (hcompact.isClosed.preimage hf.continuousOn.domRestrict).isCompact
  have hO : IsOpen O := Q.open_source.preimage hf.continuousOn.domRestrict
  have hAO : A ⊆ O := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hx
    change Q.symm y = f x at heq
    change f x ∈ Q.source
    rw [← heq]
    exact Q.map_target (hJQ hy)
  obtain ⟨N, V, hN, hNK, _, hAV, hVN, hNO⟩ :=
    K.exists_relative_compact_polyhedral_neighborhood hK hA hO hAO
  have hNQ : MapsTo f N.space Q.source := by
    intro x hx
    exact hNO (show (⟨x, hNK hx⟩ : K.space) ∈ Subtype.val ⁻¹' N.space from hx)
  have hsource {x : E} (hx : x ∈ K.space) (hfx : f x ∈ Q.source)
      (hcoord : Q (f x) ∈ J.space) : x ∈ N.space := by
    have hxA : (⟨x, hx⟩ : K.space) ∈ A := ⟨Q (f x), hcoord, Q.left_inv hfx⟩
    exact hVN (mem_image_of_mem Subtype.val (hAV hxA))
  have hfN := hf.restrict_finite N hN hNK
  have hcoords := hfN.finitePiecewiseAffineOn_compatible_chart_finite_source N hN Q hQ hNQ
  have hcoordsinj : InjOn (Q ∘ f) N.space := by
    intro x hx y hy heq
    exact hinj (hNK hx) (hNK hy) (Q.injOn (hNQ hx) (hNQ hy) heq)
  obtain ⟨H, hH, hHval⟩ := hcoords.exists_homeomorph_image hcoordsinj
  obtain ⟨g, hg, hgval⟩ := hH.symm
  have hleft {x : E} (hx : x ∈ N.space) : g (Q (f x)) = x := by
    have h := hgval (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    change x = g ((H ⟨x, hx⟩ : F)) at h
    rw [hHval] at h
    exact h.symm
  obtain ⟨L, hL, hLs⟩ := hf.exists_finite_chart_image_intersection K hK Q hQ J hJ hJQ
  have hsub : L.space ⊆ (Q ∘ f) '' N.space := by
    intro w hw
    rw [hLs] at hw
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, hfx⟩, rfl⟩, hcoord⟩ := hw
    exact ⟨x, hsource hx hfx hcoord, rfl⟩
  refine ⟨L, g, hL, hLs, hg.restrict L hL hsub, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := hsub hw
    change g (Q (f x)) ∈ K.space
    rw [hleft hx]
    exact hNK hx
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := hsub hw
    change f (g (Q (f x))) ∈ Q.source ∧ Q (f (g (Q (f x)))) = Q (f x)
    rw [hleft hx]
    exact ⟨hNQ hx, rfl⟩
  · intro x hx hfx hcoord
    exact hleft (hsource hx hfx hcoord)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.Mathlib.EmbeddedPatchImage
section
/-!
# Exact local images of an embedded source patch

The embedding turns a relative open source patch into a relative
open image. An actual ambient chart then excludes every remote
part of the same full source. See rigidity derivation012, section2.
-/

set_option autoImplicit false

open Set

namespace Topology.IsEmbedding

variable {E X V : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace V] {S N : Set E} {f : E → X}

/-- An embedded source and a complete chart-valued patch give
an ambient open chart neighborhood on which the full original
image equals that patch image. See rigidity derivation012. -/
theorem exists_open_chart_image_eq_of_patch
    (hf : IsEmbedding (fun z : S => f z))
    (G : OpenPartialHomeomorph X V) (hNS : N ⊆ S)
    (hNG : MapsTo f N G.source)
    (z : S) (W : Set S) (hW : IsOpen W) (hzW : z ∈ W)
    (hWN : Subtype.val '' W ⊆ N) :
    ∃ O : Set V, IsOpen O ∧ G (f z) ∈ O ∧ O ⊆ G.target ∧
      (G '' (f '' S ∩ G.source)) ∩ O = ((G ∘ f) '' N) ∩ O := by
  obtain ⟨U, hU, hWU⟩ := hf.isInducing.image_eq_isOpen_inter_range hW
  let O := G '' (U ∩ G.source)
  have hO : IsOpen O := G.isOpen_image_of_subset_source
    (hU.inter G.open_source) inter_subset_right
  have hfzU : f z ∈ U := (hWU.subset ⟨z, hzW, rfl⟩).1
  have hfzG : f z ∈ G.source := hNG (hWN ⟨z, hzW, rfl⟩)
  refine ⟨O, hO, ⟨f z, ⟨hfzU, hfzG⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact G.map_source hx.2
  · ext y
    constructor
    · rintro ⟨⟨x, ⟨⟨u, hu, hux⟩, hxG⟩, hxy⟩, hyO⟩
      obtain ⟨x', ⟨hx'U, hx'G⟩, hx'y⟩ := hyO
      have hx'x : x' = x := G.injOn hx'G hxG (hx'y.trans hxy.symm)
      have hxU : x ∈ U := hx'x ▸ hx'U
      have hxrange : x ∈ range (fun v : S => f v) := ⟨⟨u, hu⟩, hux⟩
      obtain ⟨w, hw, hwx⟩ := hWU.symm.subset ⟨hxU, hxrange⟩
      refine ⟨⟨w, hWN ⟨w, hw, rfl⟩, ?_⟩, ⟨x', ⟨hx'U, hx'G⟩, hx'y⟩⟩
      exact (congrArg G hwx).trans hxy
    · rintro ⟨⟨u, hu, rfl⟩, hyO⟩
      exact ⟨⟨f u, ⟨mem_image_of_mem f (hNS hu), hNG hu⟩, rfl⟩, hyO⟩

end Topology.IsEmbedding
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.Mathlib.FinitePlanePatchChart
section
/-!
# Ambient PL charts from complete finite plane patches

The actual planar source star supplies its entire polygon link.
The embedded image and checked convex-sphere cut then straighten
the complete local image in a prescribed open neighborhood.
See Hudson pp.58--63 and rigidity derivation012, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

/-- A finite embedded plane patch gives an actual ambient PL
pair chart for every set with the same complete local image.
The original source has ambient interior at the selected point;
no global proper disk or Euclidean domain is assumed.
See rigidity derivation012, section1. -/
theorem exists_pair_chart_of_finitePL_plane_patch {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set (ℝ × ℝ)} {S V : Set E} {f : (ℝ × ℝ) → E}
    (hf : FinitePiecewiseAffineOn f Q) (hinj : InjOn f Q)
    (hf0 : f 0 = 0) (h0Q : (0 : ℝ × ℝ) ∈ interior Q)
    (hV : IsOpen V) (h0V : (0 : E) ∈ V)
    (hfull : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      (0 : E) ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (CoordinateHalfBoxes.box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H 0 = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  classical
  obtain ⟨K, hK, hKQ, hfK⟩ := hf
  obtain ⟨L, hL, hLK, h0L⟩ := K.exists_finite_subdivision_with_vertices hK {0}
    (by simpa only [Finset.coe_singleton, singleton_subset_iff, hKQ]
        using interior_subset h0Q)
  have hLQ : L.space = Q := hLK.space_eq.trans hKQ
  have h0L' : (0 : ℝ × ℝ) ∈ L.vertices := h0L (by simp)
  have hfL : L.AffineOnFaces f := hLK.affineOnFaces hfK
  have hinjL : InjOn f L.space := hinj.mono hLQ.subset
  have hsource := L.isFinitePLBallPair_closedStar_of_interior hL h0L'
    (hLQ.symm ▸ h0Q) (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hPe, hPb⟩ := hsource.exists_polygon_boundary
  have hlinksub : (L.link 0).space ⊆ L.space :=
    SimplicialComplex.space_subset_of_le (fun _ hs => hs.1)
  have hPQ : P.boundary ℝ ⊆ Q := hPb.subset.trans (hlinksub.trans hLQ.subset)
  obtain ⟨m, P0, hP0i, hP0e, hP0b⟩ :=
    P.exists_polygon_finitePL_image hPe hPi
      ⟨L, hL, hLQ, hfL⟩ hPQ (hinj.mono hPQ)
  let M := hfL.embeddedImage hinjL
  have hM : M.faces.Finite := hfL.embeddedImage_finite hinjL hL
  have hMs : M.space = f '' Q := by rw [hfL.embeddedImage_space, hLQ]
  have h0M : (0 : E) ∈ M.vertices := by
    rw [hfL.embeddedImage_vertices]
    exact ⟨0, h0L', hf0⟩
  have hMlink : (M.link 0).space = f '' (L.link 0).space := by
    simpa only [hf0] using hfL.embeddedImage_link_space hinjL h0L'
  have hP0M : P0.boundary ℝ = (M.link 0).space := by
    rw [hP0b, hPb, ← hMlink]
  let coords : E ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  obtain ⟨C, forms, J, hC, hcv, h0C, hCV, hdisj, hstar,
    hforms, hrep, hJ, hJC⟩ :=
    M.exists_small_closedStar_halfspace_neighborhood hM h0M hV h0V coords
  obtain ⟨k, P1, hP1i, hP1e, hP1b⟩ :=
    M.exists_polygon_closedStar_convex_frontier hM P0 hP0e hP0i hP0M
      hC hcv h0C hdisj forms hforms hrep
  have hP1ne : ((M.closedStar 0).space ∩ frontier C).Nonempty := by
    rw [← hP1b]
    exact ⟨P1 0, P1.vertex_mem_boundary 0⟩
  have hSC : S ∩ C = M.space ∩ C := by
    ext x
    constructor
    · rintro ⟨hxS, hxC⟩
      exact ⟨hMs.symm.subset (hfull.subset ⟨hxS, hCV hxC⟩).1, hxC⟩
    · rintro ⟨hxM, hxC⟩
      exact ⟨(hfull.symm.subset ⟨hMs.subset hxM, hCV hxC⟩).1, hxC⟩
  have hcone : S ∩ C = convexJoin ℝ {0} (P1.boundary ℝ) := by
    rw [hSC, hP1b,
      M.convexJoin_closedStar_frontier_eq_inter hC hcv h0C hdisj hP1ne]
    exact hstar
  have hMint : interior M.space = ∅ := by
    apply M.interior_space_eq_empty_of_card_le hM
    intro s hs
    rw [hfL.embeddedImage_faces hinjL] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have htcard := (L.indep ht).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    have ht3 : t.card ≤ 3 := by simpa [Module.finrank_prod] using htcard
    rw [hdim]
    exact Finset.card_image_le.trans ht3
  obtain ⟨q, hq⟩ := M.exists_frontier_notMem_closedStar hMint
    (M.vertices_subset_space h0M) hC hcv h0C
  have hP1C : P1.boundary ℝ ⊆ frontier C := hP1b.subset.trans inter_subset_right
  have hqP : (q : E) ∉ P1.boundary ℝ := fun hx => hq (hP1b.subset hx).1
  obtain ⟨d0, d1, hd0, hd1, hcover, hinter, _⟩ :=
    J.exists_convex_sphere_polygon_cut hJ hC hcv ⟨0, h0C⟩ hJC hdim
      P1 hP1e hP1i hP1C q hqP
  obtain ⟨H, hHs, hHt, hH, hHi, hH0, hHS⟩ :=
    exists_conical_surface_chart hdim hC hcv h0C hd0 hd1 hcover hinter hcone
  exact ⟨H, hHs.symm.subset h0C,
    fun _ hx => hCV (interior_subset (hHs.subset hx)), hHt, hH, hHi, hH0, hHS⟩

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.Mathlib.FinitePlanePatchAt
section
/-!
# Plane-patch charts at the original parameter point

Translate the actual source and target coordinates, use the finite
plane-patch construction, and return the chart on the same original
surface set. See rigidity derivation012, sections1 and3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "V2" => (Fin 2 → ℝ)

/-- The actual finite plane patch is straightened at its original
parameter and image point, inside the prescribed open neighborhood.
See rigidity derivation012, section3. -/
theorem exists_pair_chart_of_finitePL_plane_patch_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3)
    {Q : Set V2} {S V : Set E} {f : V2 → E} {z : V2}
    (hf : FinitePiecewiseAffineOn f Q) (hinj : InjOn f Q)
    (hzQ : z ∈ interior Q) (hV : IsOpen V) (hfzV : f z ∈ V)
    (hfull : S ∩ V = (f '' Q) ∩ V) :
    ∃ H : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      f z ∈ H.source ∧ H.source ⊆ V ∧
      H.target = interior (CoordinateHalfBoxes.box 1) ∧
      LocallyPiecewiseAffineOn H H.source ∧
      LocallyPiecewiseAffineOn H.symm H.target ∧ H (f z) = 0 ∧
      ∀ x ∈ H.source, x ∈ S ↔ (H x).2 = 0 := by
  let a : V2 ≃ᴬ[ℝ] (ℝ × ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ V2 (-z)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousAffineEquiv
  have haz : a z = 0 := by
    change (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (-z + z) = 0
    rw [neg_add_cancel, map_zero]
  have hai0 : a.symm 0 = z := by rw [← haz, a.symm_apply_apply]
  let τ : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-f z)
  have hτz : τ (f z) = 0 := by change -f z + f z = 0; exact neg_add_cancel _
  let Q' := a '' Q
  let g : (ℝ × ℝ) → E := τ ∘ (f ∘ a.symm)
  have hg : FinitePiecewiseAffineOn g Q' :=
    (hf.precomp_affineEquiv a.symm).postcomp τ.toContinuousAffineMap
  have hginj : InjOn g Q' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxy' : τ (f x) = τ (f y) := by
      simpa only [g, Function.comp_apply, a.symm_apply_apply] using hxy
    exact congrArg a (hinj hx hy (τ.injective hxy'))
  have hg0 : g 0 = 0 := by
    change τ (f (a.symm 0)) = 0
    rw [hai0, hτz]
  have h0Q : (0 : ℝ × ℝ) ∈ interior Q' := by
    change (0 : ℝ × ℝ) ∈ interior (a.toHomeomorph '' Q)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨z, hzQ, haz⟩
  have hgimage : g '' Q' = τ '' (f '' Q) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨f y, mem_image_of_mem f hy, ?_⟩
      change τ (f y) = τ (f (a.symm (a y)))
      rw [a.symm_apply_apply]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨a y, mem_image_of_mem a hy, ?_⟩
      change τ (f (a.symm (a y))) = τ (f y)
      rw [a.symm_apply_apply]
  have hfull' : (τ '' S) ∩ (τ '' V) = (g '' Q') ∩ (τ '' V) := by
    rw [hgimage, ← Set.image_inter τ.injective, ← Set.image_inter τ.injective, hfull]
  obtain ⟨C, h0C, hCV, hCt, hC, hCi, hC0, hCS⟩ :=
    exists_pair_chart_of_finitePL_plane_patch hdim hg hginj hg0 h0Q
      (τ.toHomeomorph.isOpenMap V hV) ⟨f z, hfzV, hτz⟩ hfull'
  let H := τ.toHomeomorph.toOpenPartialHomeomorph.trans C
  have hHt : H.target = C.target := by
    change C.target ∩ C.symm ⁻¹' (univ : Set E) = C.target
    rw [preimage_univ, inter_univ]
  have hH : LocallyPiecewiseAffineOn H H.source :=
    hC.comp (locallyPiecewiseAffineOn_affine τ.toContinuousAffineMap isOpen_univ)
  have hHi : LocallyPiecewiseAffineOn H.symm H.target :=
    (locallyPiecewiseAffineOn_affine τ.symm.toContinuousAffineMap isOpen_univ).comp hCi
  have hpH : f z ∈ H.source := by
    change f z ∈ (univ : Set E) ∧ τ (f z) ∈ C.source
    exact ⟨mem_univ _, by rw [hτz]; exact h0C⟩
  refine ⟨H, hpH, ?_, hHt.trans hCt, hH, hHi, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := hCV hx.2
    exact τ.injective hyx ▸ hy
  · change C (τ (f z)) = 0
    rw [hτz, hC0]
  · intro x hx
    have hmem : τ x ∈ τ '' S ↔ x ∈ S :=
      ⟨fun ⟨y, hy, hyx⟩ => τ.injective hyx ▸ hy, fun hy => mem_image_of_mem τ hy⟩
    exact hmem.symm.trans (hCS (τ x) hx.2)

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.SourceInteriorPairChart
section
/-!
# Actual interior disk pair charts in the original source space

Complete finite coordinates and the original embedding give the
exact local surface image. The finite plane chart is then composed
with the same original compatible chart. See rigidity012, sections2--3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- An interior point of the actual embedded polyhedral disk has
a complete original-atlas pair chart inside any prescribed open
neighborhood. Every original disk point in that chart satisfies
the plane equation in both directions. See rigidity012. -/
theorem exists_original_interior_disk_pair_chart
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3}
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {f : V2 → X} (hf : PolyhedralPLInCharts e f K.space)
    (hemb : Topology.IsEmbedding (fun z : K.space => f z))
    (G : OpenPartialHomeomorph X V3)
    (hcompat : ∀ i, (e i).symm.trans G ∈ piecewiseAffineGroupoid V3)
    (z : K.space) (hzint : (z : V2) ∈ interior K.space)
    (hzG : f z ∈ G.source) {U : Set X} (hU : IsOpen U) (hfzU : f z ∈ U) :
    ∃ H : OpenPartialHomeomorph X C3,
      f z ∈ H.source ∧ H.source ⊆ U ∩ G.source ∧
      H.target = interior (CoordinateHalfBoxes.box 1) ∧ H (f z) = 0 ∧
      (∀ x ∈ H.source, x ∈ f '' K.space ↔ (H x).2 = 0) ∧
      ∀ i,
        LocallyPiecewiseAffineOn ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        LocallyPiecewiseAffineOn (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
  obtain ⟨N, W, hN, hNK, hW, hzW, hWN, hNG, hcoords⟩ :=
    hf.exists_finite_compatible_chart_patch K hK G hcompat z hzG
  have hzNint : (z : V2) ∈ interior N.space := by
    obtain ⟨A, hA, hAW⟩ := isOpen_induced_iff.mp hW
    have hzA : (z : V2) ∈ A := by
      change z ∈ (Subtype.val : K.space → V2) ⁻¹' A
      rwa [hAW]
    have hAN : A ∩ interior K.space ⊆ N.space := by
      intro x hx
      have hxW : (⟨x, interior_subset hx.2⟩ : K.space) ∈ W := by
        rw [← hAW]
        exact hx.1
      exact hWN ⟨⟨x, interior_subset hx.2⟩, hxW, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((hA.inter isOpen_interior).mem_nhds ⟨hzA, hzint⟩) hAN)
  have hinj : InjOn (G ∘ f) N.space := by
    intro x hx y hy hxy
    have hfxy : f x = f y := G.injOn (hNG hx) (hNG hy) hxy
    have hxy' : (⟨x, hNK hx⟩ : K.space) = ⟨y, hNK hy⟩ := hemb.injective hfxy
    exact congrArg Subtype.val hxy'
  obtain ⟨O, hO, hzO, hOt, hfull⟩ :=
    hemb.exists_open_chart_image_eq_of_patch G hNK hNG z W hW hzW hWN
  let V := O ∩ G '' (U ∩ G.source)
  let S := G '' (f '' K.space ∩ G.source)
  have hV : IsOpen V := hO.inter
    (G.isOpen_image_of_subset_source (hU.inter G.open_source) inter_subset_right)
  have hzV : G (f z) ∈ V := ⟨hzO, ⟨f z, ⟨hfzU, hzG⟩, rfl⟩⟩
  have hVt : V ⊆ G.target := fun x hx => hOt hx.1
  have hfullV : S ∩ V = ((G ∘ f) '' N.space) ∩ V := by
    ext x
    exact ⟨fun hx => ⟨(hfull.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩,
      fun hx => ⟨(hfull.symm.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩⟩
  obtain ⟨C, hzC, hCV, hCt, hC, hCi, hCz, hCS⟩ :=
    HamiltonIndexOne.exists_pair_chart_of_finitePL_plane_patch_at (by simp)
      hcoords hinj hzNint hV hzV hfullV
  let H := G.trans C
  have hHt : H.target = C.target := by
    apply inter_eq_left.mpr
    intro x hx
    exact hVt (hCV (C.map_target hx))
  have hHU : H.source ⊆ U ∩ G.source := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hCV hx.2).2
    exact ⟨G.injOn hy.2 hx.1 hyx ▸ hy.1, hx.1⟩
  refine ⟨H, ⟨hzG, hzC⟩, hHU, hHt.trans hCt, hCz, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ f '' K.space ↔ G x ∈ S := by
      constructor
      · intro hxS
        exact ⟨x, ⟨hxS, hx.1⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hyG⟩, hyx⟩
        exact G.injOn hyG hx.1 hyx ▸ hyS
    exact hmem.trans (hCS (G x) hx.2)
  · intro i
    have hc := (mem_piecewiseAffineGroupoid_iff V3 _).mp (hcompat i)
    have hforward : LocallyPiecewiseAffineOn (((e i).symm.trans G).trans C)
        (((e i).symm.trans G).trans C).source := hC.comp hc.1
    have hinverse : LocallyPiecewiseAffineOn (C.symm.trans (G.symm.trans (e i)))
        (C.symm.trans (G.symm.trans (e i))).source := hc.2.comp hCi
    constructor
    · simpa only [H, OpenPartialHomeomorph.trans_assoc] using hforward
    · simpa only [H, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using hinverse

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLIntervalBoundary
section
/-!
# The exact two-point boundary of a finite PL interval

The real convex model is a nondegenerate closed interval.
Its chart identifies the prescribed boundary with the two
model endpoints. A disjoint family of interval carriers with
only two total boundary points therefore has one member.
See Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The prescribed boundary of a finite PL interval consists
of exactly two distinct points, even when the carrier is not
a straight segment. See Alexander pp. 6--7 and derivation 248. -/
theorem IsFinitePLBallPair.exists_boundary_eq_pair {d b : Set X}
    (hd : IsFinitePLBallPair ℝ d b) :
    ∃ x y : X, x ≠ y ∧ b = {x, y} := by
  obtain ⟨hb, C, hC, hcv, hne, e, _, heb⟩ := hd
  have hCI : C = Icc (sInf C) (sSup C) :=
    eq_Icc_of_connected_compact (hcv.isConnected (hne.mono interior_subset)) hC
  have hlt : sInf C < sSup C := by
    rw [hCI, interior_Icc] at hne
    exact nonempty_Ioo.mp hne
  have hfront : frontier C = {sInf C, sSup C} :=
    (congrArg frontier hCI).trans (frontier_Icc hlt.le)
  let a : C := ⟨sInf C, hCI.symm.subset ⟨le_rfl, hlt.le⟩⟩
  let z : C := ⟨sSup C, hCI.symm.subset ⟨hlt.le, le_rfl⟩⟩
  let x := e.symm a
  let y := e.symm z
  have hxy : (x : X) ≠ (y : X) := by
    intro h
    have h' : x = y := Subtype.ext h
    have h'' := congrArg (fun w : d => (e w : ℝ)) h'
    change (e (e.symm a) : ℝ) = (e (e.symm z) : ℝ) at h''
    rw [e.apply_symm_apply, e.apply_symm_apply] at h''
    exact hlt.ne h''
  refine ⟨x, y, hxy, ?_⟩
  ext w
  constructor
  · intro hw
    have hwf := (heb ⟨w, hb hw⟩).mp hw
    rw [hfront] at hwf
    rcases hwf with hwf | hwf
    · have hew : e ⟨w, hb hw⟩ = a := Subtype.ext hwf
      have h := congrArg (fun u : C => (e.symm u : X)) hew
      exact Or.inl (by simpa only [e.symm_apply_apply] using h)
    · have hew : e ⟨w, hb hw⟩ = z := Subtype.ext hwf
      have h := congrArg (fun u : C => (e.symm u : X)) hew
      refine Or.inr ?_
      change w = (e.symm z : X)
      simpa only [e.symm_apply_apply] using h
  · rintro (rfl | rfl)
    · apply (heb x).mpr
      change (e (e.symm a) : ℝ) ∈ frontier C
      rw [e.apply_symm_apply, hfront]
      exact Or.inl rfl
    · apply (heb y).mpr
      change (e (e.symm z) : ℝ) ∈ frontier C
      rw [e.apply_symm_apply, hfront]
      exact Or.inr rfl

/-- The boundary cardinality of a finite PL interval is two.
See Alexander pp. 6--7 and M76 derivation 248. -/
theorem IsFinitePLBallPair.ncard_boundary_eq_two {d b : Set X}
    (hd : IsFinitePLBallPair ℝ d b) : b.ncard = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := hd.exists_boundary_eq_pair
  exact ncard_pair hxy

/-- A pairwise disjoint interval family with exactly two
points in its whole boundary union has one member. Neither
finite indexing nor a straight ambient carrier is assumed.
See Alexander pp. 6--7 and M76 derivation 248. -/
theorem exists_single_interval_of_ncard_boundary_iUnion_eq_two {ι : Type*}
    (D B : ι → Set X) (hball : ∀ i, IsFinitePLBallPair ℝ (D i) (B i))
    (hdisj : Pairwise (fun i j => Disjoint (D i) (D j)))
    (htwo : (⋃ i, B i).ncard = 2) :
    ∃ i, (∀ j, j = i) ∧ (⋃ j, D j) = D i ∧ (⋃ j, B j) = B i := by
  classical
  obtain ⟨a, b, _, hpair⟩ := ncard_eq_two.mp htwo
  have hfinite : (⋃ i, B i).Finite := hpair.symm ▸ (finite_singleton b).insert a
  have ha : a ∈ ⋃ i, B i := hpair.symm ▸ (show a ∈ ({a, b} : Set X) from Or.inl rfl)
  obtain ⟨i, hai⟩ := mem_iUnion.mp ha
  have hfull (j : ι) : B j = ⋃ k, B k :=
    eq_of_subset_of_ncard_le (subset_iUnion B j)
      (by rw [htwo, (hball j).ncard_boundary_eq_two]) hfinite
  have huniq (j : ι) : j = i := by
    by_contra hji
    exact disjoint_left.mp (hdisj hji)
      ((hball j).1 ((hfull j).symm ▸ ha)) ((hball i).1 hai)
  refine ⟨i, huniq, ?_, (hfull i).symm⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact huniq j ▸ hxj
  · exact subset_iUnion D i

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.FinitePLAttachedDiskExtension
section
/-!
# Extending a prescribed map of an actual attached subdisk

Construct the two literal complementary disks, extend the given
inner-arc map over the complement, and paste while retaining the
whole prescribed disk. The original outer rims are identified
exactly. See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19
and M76 derivation 288.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- A finite PL map of a boundary-attached subdisk extends over
the containing disk, provided its outer and inner arcs are
identified as marked sets. The complementary disks are constructed
internally, and both original outer rims are retained exactly.
See Alexander pp. 6--8 and M76 derivation 288. -/
theorem IsFinitePLBallPair.exists_extension_of_attached_disk
    {s q d u w : Set X} {t r D U W : Set Y} {a b : X} {A B : Y}
    (hs : IsFinitePLBallPair (ℝ × ℝ) s q)
    (ht : IsFinitePLBallPair (ℝ × ℝ) t r)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (u ∪ w)) (hds : d ⊆ s)
    (hD : IsFinitePLBallPair (ℝ × ℝ) D (U ∪ W)) (hDt : D ⊆ t)
    (hu : IsFinitePLBallPair ℝ u {a, b}) (huq : u ⊆ q)
    (hw : IsFinitePLBallPair ℝ w {a, b}) (hab : a ≠ b)
    (hproper : w \ {a, b} ⊆ s \ q)
    (hU : IsFinitePLBallPair ℝ U {A, B}) (hUr : U ⊆ r)
    (hW : IsFinitePLBallPair ℝ W {A, B}) (hAB : A ≠ B)
    (hProper : W \ {A, B} ⊆ t \ r)
    (e : d ≃ₜ D) (he : e.IsFinitePL)
    (hmemu : ∀ x : d, (x : X) ∈ u ↔ (e x : Y) ∈ U)
    (hmemw : ∀ x : d, (x : X) ∈ w ↔ (e x : Y) ∈ W) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ x : d, H ⟨x, hds x.property⟩ = ⟨e x, hDt (e x).property⟩) ∧
      (∀ x : s, (x : X) ∈ d ↔ (H x : Y) ∈ D) ∧
      (∀ x : s, (x : X) ∈ s \ (d \ w) ↔ (H x : Y) ∈ t \ (D \ W)) ∧
      ∀ x : s, (x : X) ∈ q ↔ (H x : Y) ∈ r := by
  obtain ⟨v, hv, hq, huv, hc, hunion, hinter, houter, hcouter⟩ :=
    hs.exists_boundary_attached_disk_complement hd hds hu huq hw hab hproper
  obtain ⟨V, hV, hr, hUV, hC, hUnion, hInter, hOuter, hCouter⟩ :=
    ht.exists_boundary_attached_disk_complement hD hDt hU hUr hW hAB hProper
  let c := s \ (d \ w)
  let C := t \ (D \ W)
  have hvq : v ⊆ q := subset_union_right.trans hq.subset
  have hVr : V ⊆ r := subset_union_right.trans hr.subset
  have hcontact (z : Set X) (hz : {a, b} ⊆ z) (hzq : z ⊆ q) :
      z ∩ w = {a, b} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxp
      exact (hproper ⟨hx.2, hxp⟩).2 (hzq hx.1)
    · intro x hx
      exact ⟨hz hx, hw.1 hx⟩
  have hContact (Z : Set Y) (hZ : {A, B} ⊆ Z) (hZr : Z ⊆ r) :
      Z ∩ W = {A, B} := by
    apply Subset.antisymm
    · intro x hx
      by_contra hxp
      exact (hProper ⟨hx.2, hxp⟩).2 (hZr hx.1)
    · intro x hx
      exact ⟨hZ hx, hW.1 hx⟩
  have huw := hcontact u hu.1 huq
  have hvw := hcontact v hv.1 hvq
  have hUW := hContact U hU.1 hUr
  have hVW := hContact V hV.1 hVr
  have hwd : w ⊆ d := subset_union_right.trans hd.1
  have hWD : W ⊆ D := subset_union_right.trans hD.1
  let ew := e.restrictSubsets hwd hWD hmemw
  have hwcopy := hw
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKw, _⟩, _⟩, _⟩ := hwcopy
  have hew : ew.IsFinitePL := he.restrictSubsets hwd hWD hmemw K hK hKw
  have hends (x : w) : (x : X) ∈ ({a, b} : Set X) ↔
      (ew x : Y) ∈ ({A, B} : Set Y) := by
    have hx : (x : X) ∈ ({a, b} : Set X) ↔ (x : X) ∈ u := by
      rw [← huw]
      simp only [mem_inter_iff, x.property, and_true]
    have hy : (ew x : Y) ∈ U ↔ (ew x : Y) ∈ ({A, B} : Set Y) := by
      rw [← hUW]
      simp only [mem_inter_iff, (ew x).property, and_true]
    exact hx.trans ((hmemu ⟨x, hwd x.property⟩).trans hy)
  have hcvw : IsFinitePLBallPair (ℝ × ℝ) c (v ∪ w) := by
    simpa only [union_comm] using hc
  have hCVW : IsFinitePLBallPair (ℝ × ℝ) C (V ∪ W) := by
    simpa only [union_comm] using hC
  obtain ⟨ec, hec, hecw, hecv, hecwmem⟩ :=
    hcvw.exists_extension_of_boundary_piece hCVW hv hV hvw hVW ew hew hends
  have hoverlap (x : d) : (x : X) ∈ c ↔ (e x : Y) ∈ C := by
    have hx : (x : X) ∈ c ↔ (x : X) ∈ w := by
      rw [← hinter]
      simp only [c, mem_inter_iff, x.property, true_and]
    have hy : (e x : Y) ∈ W ↔ (e x : Y) ∈ C := by
      rw [← hInter]
      simp only [C, mem_inter_iff, (e x).property, true_and]
    exact hx.trans ((hmemw x).trans hy)
  have hagree (x : X) (hxd : x ∈ d) (hxc : x ∈ c) :
      (e ⟨x, hxd⟩ : Y) = (ec ⟨x, hxc⟩ : Y) := by
    have hxw : x ∈ w := hinter ▸ And.intro hxd hxc
    exact (congrArg (fun y : C => (y : Y)) (hecw ⟨x, hxw⟩)).symm
  obtain ⟨H₀, hH₀, hH₀d, hH₀c⟩ :=
    Homeomorph.exists_union_finitePL e ec he hec hoverlap hagree
  let H : s ≃ₜ t := (Homeomorph.setCongr hunion.symm).trans
    (H₀.trans (Homeomorph.setCongr hUnion))
  have hH : H.IsFinitePL := by
    obtain ⟨f, hf, hHf⟩ := hH₀
    rw [hunion] at hf
    exact ⟨f, hf, fun x => hHf ⟨x, hunion.symm ▸ x.property⟩⟩
  have hkeep (x : d) : H ⟨x, hds x.property⟩ = ⟨e x, hDt (e x).property⟩ :=
    Subtype.ext (hH₀d x)
  have hcs : c ⊆ s := subset_union_right.trans hunion.subset
  have hCt : C ⊆ t := subset_union_right.trans hUnion.subset
  have hkeepc (x : c) : H ⟨x, hcs x.property⟩ =
      ⟨ec x, hCt (ec x).property⟩ := Subtype.ext (hH₀c x)
  refine ⟨H, hH, hkeep, H.mem_subset_iff_of_extension e hds hDt hkeep,
    H.mem_subset_iff_of_extension ec hcs hCt hkeepc, ?_⟩
  intro x
  rcases hunion.symm.subset x.property with hxd | hxc
  · have hx : (x : X) ∈ q ↔ (x : X) ∈ u := by
      rw [← houter]
      simp only [mem_inter_iff, hxd, true_and]
    have hy : (e ⟨x, hxd⟩ : Y) ∈ U ↔ (e ⟨x, hxd⟩ : Y) ∈ r := by
      rw [← hOuter]
      simp only [mem_inter_iff, (e ⟨x, hxd⟩).property, true_and]
    rw [congrArg (fun y : t => (y : Y)) (hkeep ⟨x, hxd⟩)]
    exact hx.trans ((hmemu ⟨x, hxd⟩).trans hy)
  · have hx : (x : X) ∈ q ↔ (x : X) ∈ v := by
      rw [← hcouter]
      simp only [mem_inter_iff, hxc, true_and]
    have hy : (ec ⟨x, hxc⟩ : Y) ∈ V ↔ (ec ⟨x, hxc⟩ : Y) ∈ r := by
      rw [← hCouter]
      exact and_iff_right (ec ⟨x, hxc⟩).property
    rw [congrArg (fun y : t => (y : Y)) (hkeepc ⟨x, hxc⟩)]
    exact hx.trans ((hecv ⟨x, hxc⟩).trans hy)

end Set
end
