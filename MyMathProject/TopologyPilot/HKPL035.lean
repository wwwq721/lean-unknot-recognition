-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.SeparatedMap
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL034

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.FiniteDoublePairPatches
section
set_option maxHeartbeats 1200000
/-!
# Actual finite closed patches of the distinct-point relation

Disjoint relative source neighborhoods are replaced by finite
closed polyhedral neighborhoods inside one valid target chart.
The full equality locus in their product is an actual finite
polyhedron, entirely off the diagonal. See Hudson1969, pp.12--19,
and Dehn032, section7.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- At each actual double pair, a finite closed equality locus
contains a relative open neighborhood in the double relation.
Every point of that locus remains in the original source and
has distinct coordinates with equal actual image. All target
chart inverses are used on their valid domains. See Dehn032,
section7. -/
theorem PolyhedralPLInCharts.exists_finite_double_pair_patch
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (x y : K.space) (hxy : f x = f y) (hne : x ≠ y) :
    ∃ (L : SimplicialComplex ℝ (E × E)) (W : Set (K.space × K.space)),
      L.faces.Finite ∧ IsOpen W ∧ (x, y) ∈ W ∧
      L.space ⊆ {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        f z.1 = f z.2 ∧ z.1 ≠ z.2} ∧
      ∀ z ∈ W, f z.1 = f z.2 → ((z.1 : E), (z.2 : E)) ∈ L.space := by
  obtain ⟨i, N, V, _, _, _, hxV, hVN, hNi, _⟩ := hf.coordinates x
  have hxi : f x ∈ (e i).source := hNi (hVN (mem_image_of_mem Subtype.val hxV))
  have hyi : f y ∈ (e i).source := hxy ▸ hxi
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
    t2_separation (show (x : E) ≠ (y : E) from fun h => hne (Subtype.ext h))
  let O : Set K.space := (fun z => f z) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hf.continuousOn.domRestrict
  obtain ⟨P, W₁, hP, hPK, hW₁, hxW₁, hW₁P, hPO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x
      ((hU.preimage continuous_subtype_val).inter hO) ⟨hxU, hxi⟩
  obtain ⟨Q, W₂, hQ, hQK, hW₂, hyW₂, hW₂Q, hQO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK y
      ((hV.preimage continuous_subtype_val).inter hO) ⟨hyV, hyi⟩
  have hPsource {z : E} (hz : z ∈ P.space) : z ∈ U ∧ f z ∈ (e i).source :=
    hPO (show (⟨z, hPK hz⟩ : K.space) ∈ Subtype.val ⁻¹' P.space from hz)
  have hQsource {z : E} (hz : z ∈ Q.space) : z ∈ V ∧ f z ∈ (e i).source :=
    hQO (show (⟨z, hQK hz⟩ : K.space) ∈ Subtype.val ⁻¹' Q.space from hz)
  have hfPbase := hf.restrict_finite P hP hPK
  have hfP := hfPbase.finitePiecewiseAffineOn_compatible_chart_finite_source P hP (e i)
      (fun k => he k i) (fun z hz => (hPsource hz).2)
  have hfQbase := hf.restrict_finite Q hQ hQK
  have hfQ := hfQbase.finitePiecewiseAffineOn_compatible_chart_finite_source Q hQ (e i)
      (fun k => he k i) (fun z hz => (hQsource hz).2)
  obtain ⟨L, hL, hLs⟩ := hfP.exists_finite_product_equalizer hfQ
  refine ⟨L, W₁ ×ˢ W₂, hL, hW₁.prod hW₂, ⟨hxW₁, hyW₂⟩, ?_, ?_⟩
  · intro z hz
    rw [hLs] at hz
    refine ⟨hPK hz.1, hQK hz.2.1,
      (e i).injOn (hPsource hz.1).2 (hQsource hz.2.1).2 hz.2.2, ?_⟩
    intro heq
    exact Set.disjoint_left.mp hUV (hPsource hz.1).1
      (heq.symm ▸ (hQsource hz.2.1).1)
  · intro z hz heq
    rw [hLs]
    exact ⟨hW₁P (mem_image_of_mem Subtype.val hz.1),
      hW₂Q (mem_image_of_mem Subtype.val hz.2), congrArg (e i) heq⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.CompactDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# Compactness of the actual distinct-point fiber relation

For a continuous locally injective map from a compact source, the
diagonal is open inside the compact fiber product. Its complement
therefore gives the compact set of distinct source pairs with the
same image. See Dehn028, section1, preparing Hatcher p.46.
-/

set_option autoImplicit false

open Set

/-- Local injectivity makes the distinct-point relation compact
inside the actual fiber product. This does not use closedness of
the complement of the diagonal in the whole product.
See Dehn028, section1. -/
theorem IsLocallyInjective.isCompact_doubleRelation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : IsLocallyInjective f) (hc : Continuous f) :
    IsCompact {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  have hT : IsCompact {z : X × X | f z.1 = f z.2} :=
    (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isCompact
  let : CompactSpace (f.Pullback f) := isCompact_iff_compactSpace.mp hT
  have hD : IsCompact (f.pullbackDiagonal)ᶜ :=
    (isLocallyInjective_iff_isOpen_diagonal.mp hf).isClosed_compl.isCompact
  have himage : (Subtype.val : f.Pullback f → X × X) '' (f.pullbackDiagonal)ᶜ =
      {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, hp⟩
    · rintro ⟨heq, hne⟩
      exact ⟨⟨z, heq⟩, hne, rfl⟩
  rw [← himage]
  exact hD.image continuous_subtype_val
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.FiniteDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# The whole distinct-point relation as an actual finite polyhedron

The diagonal is relatively open in the compact fiber product.
Finitely many actual disjoint source-patch equality loci cover
its compact complement. Their exact finite union is the whole
double relation, including when it is empty. See Dehn032,
section7, and Hudson1969, pp.12--19.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- The complete distinct-point relation of a locally injective
chartwise PL map from a finite carrier has an exact finite
triangulation in the original source product. Local injectivity
is used only to prove compactness of the actual off-diagonal
relation. No dimension or crossing model is concluded.
See Dehn032, section7. -/
theorem PolyhedralPLInCharts.exists_finite_double_relation_complex
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X F}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (hlocal : IsLocallyInjective (fun x : K.space => f x)) :
    ∃ L : SimplicialComplex ℝ (E × E), L.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  classical
  let : CompactSpace K.space :=
    isCompact_iff_compactSpace.mp (K.isCompact_space_of_finite hK)
  let B : Set (K.space × K.space) := {z | f z.1 = f z.2 ∧ z.1 ≠ z.2}
  have hB : IsCompact B := hlocal.isCompact_doubleRelation hf.continuousOn.domRestrict
  choose L W hL hW hzW hLB hWL using fun z : B =>
    hf.exists_finite_double_pair_patch he K hK z.val.1 z.val.2
      z.property.1 z.property.2
  obtain ⟨T, hT⟩ := hB.elim_finite_subcover W hW
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩)
  obtain ⟨J, hJ, hJs, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion
    (fun z : T => L z) (fun z => hL z)
  refine ⟨J, hJ, hJs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := mem_iUnion.mp hz
    exact hLB a ha
  · intro hz
    let pair : K.space × K.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    have hpair : pair ∈ B :=
      ⟨hz.2.2.1, fun h => hz.2.2.2 (congrArg Subtype.val h)⟩
    obtain ⟨a, haT, hpa⟩ := mem_iUnion₂.mp (hT hpair)
    exact mem_iUnion.mpr ⟨⟨a, haT⟩, hWL a pair hpa hz.2.2.1⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OriginalDoubleRelation
section
set_option maxHeartbeats 1200000
/-!
# The whole actual projected-disk double relation

The same upper embedding and original Step give a locally
injective chartwise PL projection. Its complete distinct-point
relation has an exact finite triangulation in the literal source
product. This constructs the polyhedron, before proving the
general-position dimension and local crossing models.
See Dehn032, section7, and Hatcher pp.45--46.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Construct the exact whole double-relation polyhedron for
the actual upper embedded finite source under the unchanged
tower projection. All points of the finite carrier are original
ordered source pairs; local injectivity is derived from Step.
See Dehn032, section7. -/
theorem Step.exists_finite_projected_double_complex
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x)) :
    ∃ L : SimplicialComplex ℝ (V2 × V2), L.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion (j z.1)) =
          step.projection (step.inclusion (j z.2)) ∧ z.1 ≠ z.2} := by
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ j
  have hp : PolyhedralPLInCharts s.charts p K.space :=
    hj.project step.chartIndex (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ => congrFun (step.chart_forward k) x)
  have hlocal : IsLocallyInjective (fun x : K.space => p x) :=
    step.projectionInclusion_local.isLocallyInjective.comp_right hji.continuous hji.injective
  exact hp.exists_finite_double_relation_complex s.compatible K hK hlocal

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.DoubleRelationProjection
section
set_option maxHeartbeats 1200000
/-!
# Injective coordinate projection of a two-point-fiber relation

Two distinct points exhaust their actual finite fiber when its
cardinality is at most two. Consequently the first coordinate
determines the whole distinct-point pair. This is the source
projection used in Dehn032, section7, without any ambient deck
transformation or global two-sheet assertion.
-/

set_option autoImplicit false

open Set

/-- Finite fibers of cardinality at most two make the first
projection injective on the actual distinct-point relation.
Finiteness is retained separately because ncard alone does not
exclude infinite fibers. See Dehn032, section7. -/
theorem Function.injOn_fst_double_relation
    {X Y : Type*} {f : X → Y}
    (hf : ∀ y, (f ⁻¹' {y}).Finite) (hn : ∀ y, (f ⁻¹' {y}).ncard ≤ 2) :
    InjOn Prod.fst {z : X × X | f z.1 = f z.2 ∧ z.1 ≠ z.2} := by
  intro z hz w hw hfirst
  have hpair : ({z.1, z.2} : Set X) ⊆ f ⁻¹' {f z.1} := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · rfl
    · rw [mem_singleton_iff] at hx
      subst x
      exact hz.1.symm
  have hwhole : ({z.1, z.2} : Set X) = f ⁻¹' {f z.1} :=
    eq_of_subset_of_ncard_le hpair (by rw [ncard_pair hz.2]; exact hn (f z.1)) (hf _)
  have hwsecond : w.2 ∈ ({z.1, z.2} : Set X) :=
    hwhole.superset (hw.1.symm.trans (congrArg f hfirst.symm))
  rcases mem_insert_iff.mp hwsecond with heq | heq
  · exact False.elim (hw.2 (hfirst.symm.trans heq.symm))
  · exact Prod.ext hfirst (mem_singleton_iff.mp heq).symm
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.OriginalDoubleSourcePolyhedron
section
set_option maxHeartbeats 1200000
/-!
# The exact finite source double-point polyhedron

The unchanged Step supplies finite fibers of cardinality at most
two for the projected upper embedding. First projection therefore
embeds the complete finite double relation into the original source.
Its image and inverse are finite PL on their whole carriers.
The dimension and ordinary crossing models remain separate.
See Dehn032, section7, and Hatcher pp.45--46.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The whole original double relation projects by a finite PL
homeomorphism onto the exact source double-point set. Both finite
carriers and the inverse are constructed from the original upper
embedding and Step, with no dimension or crossing hypothesis.
See Dehn032, section7. -/
theorem Step.exists_finite_double_source_polyhedron
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {j : V2 → t.Carrier} (hj : PolyhedralPLInCharts t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x)) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion (j z.1)) =
          step.projection (step.inclusion (j z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y))} ∧
      H.IsFinitePL ∧ H.symm.IsFinitePL ∧ ∀ z : L.space, (H z : V2) = z.val.1 := by
  obtain ⟨L, hL, hLs⟩ := step.exists_finite_projected_double_complex K hK hj hji
  let p : K.space → s.Carrier := fun x => step.projection (step.inclusion (j x))
  have hupper : Function.Injective (fun x : K.space => step.inclusion (j x)) :=
    step.openEmbedding.isEmbedding.injective.comp hji.injective
  have hfiber (y : s.Carrier) : (p ⁻¹' {y}).Finite ∧ (p ⁻¹' {y}).ncard ≤ 2 := by
    have hfinite : (step.projection ⁻¹' {y}).Finite :=
      finite_of_ncard_pos (by rw [step.two y]; norm_num)
    have hbound := hupper.finite_fiber_comp_ncard_le hfinite
    exact ⟨hbound.1, hbound.2.trans_eq (step.two y)⟩
  have hfirst : InjOn Prod.fst L.space := by
    intro z hz w hw heq
    rw [hLs] at hz hw
    let z' : K.space × K.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    let w' : K.space × K.space := (⟨w.1, hw.1⟩, ⟨w.2, hw.2.1⟩)
    have hzw : z' = w' := Function.injOn_fst_double_relation (f := p)
      (fun y => (hfiber y).1) (fun y => (hfiber y).2)
      ⟨hz.2.2.1, fun h => hz.2.2.2 (congrArg Subtype.val h)⟩
      ⟨hw.2.2.1, fun h => hw.2.2.2 (congrArg Subtype.val h)⟩
      (Subtype.ext heq)
    exact Prod.ext heq (congrArg (fun q : K.space × K.space => (q.2 : V2)) hzw)
  let first : V2 × V2 →ᴬ[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 V2).toContinuousAffineMap
  have hfaces := L.affineOnFaces_affine first
  let G := hfaces.embeddedImage hfirst
  have hG : G.faces.Finite := hfaces.embeddedImage_finite hfirst hL
  have hGs : G.space = Prod.fst '' L.space := hfaces.embeddedImage_space hfirst
  have hPL := hfaces.finitePiecewiseAffineOn hL
  obtain ⟨H₀, hH₀, hH₀val⟩ := hPL.exists_homeomorph_image hfirst
  let H : L.space ≃ₜ G.space := H₀.trans (Homeomorph.setCongr hGs.symm)
  have hH : H.IsFinitePL := hH₀.trans (Homeomorph.isFinitePL_setCongr hGs.symm G hG hGs)
  refine ⟨L, G, H, hL, hG, hLs, ?_, hH, hH.symm, hH₀val⟩
  rw [hGs, hLs]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, z.2, hz.2.1, hz.2.2.2, hz.2.2.1⟩
  · rintro ⟨hx, y, hy, hne, heq⟩
    exact ⟨(x, y), ⟨hx, hy, heq, hne⟩, rfl⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.PolyhedralPLChartHomeomorph
section
set_option maxHeartbeats 1200000
/-!
# Compose an original chartwise PL map with a PL ambient homeomorphism

The actual source refinement lies in both the retained input patch
and the selected original output chart. Complete transition formulas
therefore compose on the same closed source. See Hudson1969, Lemma4.6,
pp.97--99, and Dehn031, section3.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- A homeomorphism whose original chart transitions are PL preserves
chartwise PL maps on an entire finite source. Every closed patch is
constructed in the relative topology of that original source.
See Dehn031, section3. -/
theorem PolyhedralPLInCharts.comp_chart_homeomorph {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F} {f : E → X}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : PolyhedralPLInCharts e f K.space) (G : X ≃ₜ X)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (hG : ∀ i j, (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j)) ∈
      piecewiseAffineGroupoid F) :
    PolyhedralPLInCharts e (G ∘ f) K.space := by
  have hcont : ContinuousOn (G ∘ f) K.space := G.continuous.comp_continuousOn hf.continuousOn
  refine ⟨hcont, ?_⟩
  intro x
  obtain ⟨i, J, V, _, _, hV, hxV, hVJ, hfJ, hcoords⟩ := hf.coordinates x
  obtain ⟨j, hxj⟩ := hcover (G (f x))
  let O : Set K.space := V ∩ (fun y => G (f y)) ⁻¹' (e j).source
  have hO : IsOpen O := hV.inter ((e j).open_source.preimage
    (hcont.comp_continuous continuous_subtype_val (fun y => y.property)))
  obtain ⟨L, W, hL, hLK, hW, hxW, hWL, hLO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO ⟨hxV, hxj⟩
  have hLV (y : E) (hy : y ∈ L.space) : (⟨y, hLK hy⟩ : K.space) ∈ V :=
    (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).1
  have hLj (y : E) (hy : y ∈ L.space) : G (f y) ∈ (e j).source :=
    (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).2
  have hLJ : L.space ⊆ J.space := by
    intro y hy
    exact hVJ ⟨⟨y, hLK hy⟩, hLV y hy, rfl⟩
  let T := (e i).symm.trans (G.toOpenPartialHomeomorph.trans (e j))
  have hTPL : LocallyPiecewiseAffineOn T T.source :=
    ((mem_piecewiseAffineGroupoid_iff F T).mp (hG i j)).1
  have hmaps : MapsTo ((e i) ∘ f) L.space T.source := by
    intro y hy
    have hfi : f y ∈ (e i).source := hfJ (hLJ hy)
    refine ⟨(e i).map_source hfi, mem_univ _, ?_⟩
    change G ((e i).symm ((e i) (f y))) ∈ (e j).source
    rw [(e i).left_inv hfi]
    exact hLj y hy
  refine ⟨j, L, W, hL, hLK, hW, hxW, hWL, fun y hy => hLj y hy, ?_⟩
  apply (hTPL.comp_finitePiecewiseAffineOn (hcoords.restrict L hL hLJ) hmaps).congr
  intro y hy
  change (e j) (G ((e i).symm ((e i) (f y)))) = (e j) (G (f y))
  rw [(e i).left_inv (hfJ (hLJ hy))]

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.WhiskeredHomotopyClass
section
set_option maxHeartbeats 1200000
/-!
# Retain the original whisker under an actual marked rim homotopy

Append the literal basepoint trace to the original path. The resulting
based class is exactly the original class, in path-concatenation order.
See Hatcher pp.45--48 and Dehn031, section5.
-/

set_option autoImplicit false

namespace ContinuousMap.Homotopy

/-- The original based loop class is unchanged after appending the
actual homotopy trace to its retained whisker. This equality therefore
retains exclusion from the very same original subgroup.
See Dehn031, section5. -/
theorem whiskeredLoopClass_eq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (H : f.Homotopy g) {x : X} {b : Y}
    (p : Path b (f x)) (rho : Path x x) :
    p.whiskeredLoopClass (rho.map f.continuous) =
      (p.trans (H.evalAt x)).whiskeredLoopClass (rho.map g.continuous) := by
  simp only [Path.whiskeredLoopClass, Path.trans_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [H.loop_quotient_eq_whisker rho]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

end ContinuousMap.Homotopy
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalStageDiskMotion
section
set_option maxHeartbeats 1200000
/-!
# Move the actual stage disk with its full original marked rim

Compose the embedded disk with an actual region-preserving ambient
family. The whole original projection defines a rim homotopy in the
same mark, whose literal trace extends the original basepoint path.
See Hatcher pp.45--46 and Dehn031, section5.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- The actual moved disk remains embedded and proper against the
whole original pulled-back frontier. Its original marked rim homotopy
supplies the exact added whisker, preserving the original excluded
class. No double-curve or descent conclusion is asserted.
See Dehn031, section5. -/
theorem Stage.exists_moved_marked_disk (st : Stage e S f r C)
    (G : I → st.Carrier ≃ₜ st.Carrier)
    (hG : Continuous (fun z : I × st.Carrier => G z.1 z.2))
    (hzero : ∀ x, G 0 x = x)
    (hGPL : ∀ i j, (st.charts i).symm.trans
      ((G 1).toOpenPartialHomeomorph.trans (st.charts j)) ∈ piecewiseAffineGroupoid V3)
    {R Fmark : Set M}
    (hR : ∀ t, (G t) ⁻¹' (st.projection ⁻¹' R) = st.projection ⁻¹' R)
    (hF : ∀ t, (G t) ⁻¹' (st.projection ⁻¹' Fmark) = st.projection ⁻¹' Fmark)
    {j : V2 → st.Carrier} (hj : PolyhedralPLInCharts st.charts j D)
    (hji : IsEmbedding (fun x : D => j x))
    (hjR : MapsTo j D (st.projection ⁻¹' R))
    (hproper : ∀ x : D, j x ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q)
    (rim : C(Q, Fmark)) (hrim : ∀ x : Q, st.projection (j x) = (rim x : M))
    {base : Fmark} (q : Path base (rim squareRimBase))
    (J : Subgroup (FundamentalGroup Fmark base))
    (hout : q.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ J) :
    ∃ (rim' : C(Q, Fmark)) (eta : rim.Homotopy rim'),
      PolyhedralPLInCharts st.charts ((G 1) ∘ j) D ∧
      IsEmbedding (fun x : D => G 1 (j x)) ∧
      MapsTo ((G 1) ∘ j) D (st.projection ⁻¹' R) ∧
      (∀ x : D, G 1 (j x) ∈ frontier (st.projection ⁻¹' R) ↔ (x : V2) ∈ Q) ∧
      (∀ x : Q, st.projection (G 1 (j x)) = (rim' x : M)) ∧
      (q.trans (eta.evalAt squareRimBase)).whiskeredLoopClass
        (squareRimLoop.map rim'.continuous) ∉ J := by
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hmodel
  have hjK : PolyhedralPLInCharts st.charts j K.space := by
    rw [hKD]
    exact hj
  have hPL : PolyhedralPLInCharts st.charts ((G 1) ∘ j) D := by
    rw [← hKD]
    exact hjK.comp_chart_homeomorph K hK (G 1) st.cover hGPL
  have hjQ : Continuous (fun x : Q => j x) :=
    hj.continuousOn.comp_continuous continuous_subtype_val
      (fun x => sphere_subset_closedBall x.property)
  have hmark (t : I) (x : Q) : st.projection (G t (j x)) ∈ Fmark := by
    change j x ∈ (G t) ⁻¹' (st.projection ⁻¹' Fmark)
    rw [hF t]
    change st.projection (j x) ∈ Fmark
    rw [hrim x]
    exact (rim x).property
  let rim' : C(Q, Fmark) :=
    ⟨fun x => ⟨st.projection (G 1 (j x)), hmark 1 x⟩,
      (st.projection.continuous.comp ((G 1).continuous.comp hjQ)).subtype_mk _⟩
  let eta : rim.Homotopy rim' :=
    { toFun := fun z => ⟨st.projection (G z.1 (j z.2)), hmark z.1 z.2⟩
      continuous_toFun := (st.projection.continuous.comp
        (hG.comp (continuous_fst.prodMk (hjQ.comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change st.projection (G 0 (j x)) = (rim x : M)
        rw [hzero, hrim x]
      map_one_left := fun _ => rfl }
  refine ⟨rim', eta, hPL, (G 1).isEmbedding.comp hji, ?_, ?_, fun _ => rfl, ?_⟩
  · intro x hx
    change j x ∈ (G 1) ⁻¹' (st.projection ⁻¹' R)
    rw [hR 1]
    exact hjR hx
  · intro x
    have hfront : (G 1) ⁻¹' frontier (st.projection ⁻¹' R) =
        frontier (st.projection ⁻¹' R) := by
      rw [(G 1).preimage_frontier, hR 1]
    have heq := Set.ext_iff.mp hfront (j x)
    exact heq.trans (hproper x)
  · rw [← eta.whiskeredLoopClass_eq q squareRimLoop]
    exact hout

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.PLAnnularStripCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Exact finite PL coordinates for an annular strip

Positive parts give a rectangle-to-trapezoid coordinate whose
middle region is the identity and whose ends are the two miter
lines. Strict monotonicity identifies its exact range. This
constructs a band used in Hatcher's punctured-torus picture,
p. 7, for Hamilton 1976, p. 66. See M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The finite PL correction at one strip end. Its support
stays within twice the transverse distance from that end.
See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def cornerCorrection (s t : ℝ) : ℝ :=
  max 0 (t - s / 2) - max 0 (-t - s / 2)

/-- The actual longitudinal coordinate, with opposite end
corrections and an exactly fixed middle interval. See
Hatcher p. 7 and M76 derivation 270. -/
noncomputable def coordinate (L s t : ℝ) : ℝ :=
  s + cornerCorrection s t - cornerCorrection (L - s) t

/-- The actual planar strip map retains the transverse
coordinate. See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def stripMap (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (coordinate L p.1 p.2, p.2)

/-- The end correction is continuous through its two break
lines. See M76 derivation 270. -/
theorem continuous_cornerCorrection :
    Continuous (fun p : ℝ × ℝ => cornerCorrection p.1 p.2) := by
  unfold cornerCorrection
  fun_prop

/-- Both strip coordinates are jointly continuous, including
the miter edges. See M76 derivation 270. -/
theorem continuous_stripMap (L : ℝ) : Continuous (stripMap L) := by
  unfold stripMap coordinate cornerCorrection
  fun_prop

/-- At the end itself the correction is the exact transverse
coordinate. See M76 derivation 270. -/
theorem cornerCorrection_zero (t : ℝ) : cornerCorrection 0 t = t := by
  dsimp [cornerCorrection]
  rcases le_total 0 t with ht | ht
  · rw [zero_div, sub_zero, sub_zero, max_eq_right ht, max_eq_left (by linarith)]
    ring
  · rw [zero_div, sub_zero, sub_zero, max_eq_left ht, max_eq_right (by linarith)]
    ring

/-- Outside its exact corner support the correction vanishes.
See M76 derivation 270. -/
theorem cornerCorrection_eq_zero {s t : ℝ} (h : 2 * |t| ≤ s) :
    cornerCorrection s t = 0 := by
  have h₁ : t - s / 2 ≤ 0 := by linarith [le_abs_self t]
  have h₂ : -t - s / 2 ≤ 0 := by linarith [neg_le_abs t]
  simp only [cornerCorrection, max_eq_left h₁, max_eq_left h₂, sub_self]

private theorem cornerCorrection_of_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cornerCorrection s t = max 0 (t - s / 2) := by
  rw [cornerCorrection, max_eq_left (show -t - s / 2 ≤ 0 by linarith), sub_zero]

private theorem cornerCorrection_of_nonpos {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0) :
    cornerCorrection s t = -max 0 (-t - s / 2) := by
  rw [cornerCorrection, max_eq_left (show t - s / 2 ≤ 0 by linarith), zero_sub]

/-- The two end values are exactly the required miter lines.
The strict width bound keeps them ordered. See M76 derivation 270. -/
theorem coordinate_endpoints {L t : ℝ} (ht : 4 * |t| < L) :
    coordinate L 0 t = t ∧ coordinate L L t = L - t := by
  have hbig : cornerCorrection L t = 0 :=
    cornerCorrection_eq_zero (by linarith [abs_nonneg t])
  simp [coordinate, cornerCorrection_zero, hbig]

/-- Every transverse fiber retains its literal middle interval.
See Hatcher p. 7 and M76 derivation 270. -/
theorem coordinate_eq_self {L s t : ℝ}
    (hleft : 2 * |t| ≤ s) (hright : 2 * |t| ≤ L - s) :
    coordinate L s t = s := by
  rw [coordinate, cornerCorrection_eq_zero hleft, cornerCorrection_eq_zero hright]
  ring

/-- A uniform lower slope bound proves that no strip fiber
folds at either break line. See M76 derivation 270. -/
theorem coordinate_lower_slope {L t a b : ℝ} (ht : 4 * |t| < L)
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) (hab : a ≤ b) :
    b - a ≤ 2 * (coordinate L b t - coordinate L a t) := by
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg ht0] at ht
    simp only [coordinate,
      cornerCorrection_of_nonneg ha.1 ht0,
      cornerCorrection_of_nonneg hb.1 ht0,
      cornerCorrection_of_nonneg (sub_nonneg.mpr ha.2) ht0,
      cornerCorrection_of_nonneg (sub_nonneg.mpr hb.2) ht0]
    simp only [max_def]
    split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [abs_of_nonpos ht0] at ht
    simp only [coordinate,
      cornerCorrection_of_nonpos ha.1 ht0,
      cornerCorrection_of_nonpos hb.1 ht0,
      cornerCorrection_of_nonpos (sub_nonneg.mpr ha.2) ht0,
      cornerCorrection_of_nonpos (sub_nonneg.mpr hb.2) ht0]
    simp only [max_def]
    split_ifs <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- The actual longitudinal coordinate is strictly increasing
on every admissible closed strip fiber. See M76 derivation 270. -/
theorem strictMonoOn_coordinate {L t : ℝ} (ht : 4 * |t| < L) :
    StrictMonoOn (fun s => coordinate L s t) (Icc 0 L) := by
  intro a ha b hb hab
  have h := coordinate_lower_slope ht ha hb hab.le
  linarith

/-- The image of each whole longitudinal interval is exactly
the interval between its two miter endpoints. See M76 derivation 270. -/
theorem coordinate_image_Icc {L t : ℝ} (ht : 4 * |t| < L) :
    (fun s => coordinate L s t) '' Icc 0 L = Icc t (L - t) := by
  have hc : Continuous (fun s => coordinate L s t) :=
    (continuous_fst.comp (continuous_stripMap L)).comp
      (continuous_id.prodMk continuous_const)
  rw [hc.continuousOn.image_Icc_of_monotoneOn
    (show 0 ≤ L by linarith [abs_nonneg t]) (strictMonoOn_coordinate ht).monotoneOn,
    (coordinate_endpoints ht).1, (coordinate_endpoints ht).2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The corner correction has actual finite PL formulas on
any given finite carrier, with affine source coordinates.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_cornerCorrection
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (s t : E →ᴬ[ℝ] ℝ) :
    FinitePiecewiseAffineOn (fun x => cornerCorrection (s x) (t x)) K.space := by
  have h₁ := (K.affineOnFaces_affine (t - (1 / 2 : ℝ) • s)).finitePiecewiseAffineOn hK
  have h₂ := (K.affineOnFaces_affine (-t - (1 / 2 : ℝ) • s)).finitePiecewiseAffineOn hK
  convert h₁.positivePart.sub h₂.positivePart using 1
  ext x
  simp [cornerCorrection, div_eq_mul_inv, mul_comm]

/-- The planar strip map is finite PL on every actual finite
carrier. Its four positive parts share one finite refinement.
See Hudson pp. 12--19 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_stripMap
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) (L : ℝ) :
    FinitePiecewiseAffineOn (stripMap L) K.space := by
  let a : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let c : (ℝ × ℝ) →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ (ℝ × ℝ) L - a
  have ha := (K.affineOnFaces_affine a).finitePiecewiseAffineOn hK
  have hb := (K.affineOnFaces_affine b).finitePiecewiseAffineOn hK
  exact ((ha.add (finitePiecewiseAffineOn_cornerCorrection K hK a b)).sub
    (finitePiecewiseAffineOn_cornerCorrection K hK c b)).prod_mk hb

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PositiveSlopeBend
section
set_option maxHeartbeats 1200000
/-!
# A two-slope increasing linear bend

Positive slopes give an explicit piecewise-linear homeomorphism
of the line. This supplies the two-triangle strip interpolation
for Alexander 1924, pp. 6--8; see M76 derivation 159.
-/

set_option autoImplicit false

namespace PLStrip

/-- A linear bend at zero with left slope `a` and right slope
`b`. See the strip construction in M76 derivation 159. -/
def bend (a b x : ℝ) : ℝ := a * min x 0 + b * max x 0

/-- On the nonpositive side the bend has its first slope.
See M76 derivation 159. -/
theorem bend_of_nonpos (a b : ℝ) {x : ℝ} (hx : x ≤ 0) : bend a b x = a * x := by
  simp [bend, min_eq_left hx, max_eq_right hx]

/-- On the nonnegative side the bend has its second slope.
See M76 derivation 159. -/
theorem bend_of_nonneg (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) : bend a b x = b * x := by
  simp [bend, min_eq_right hx, max_eq_left hx]

/-- The two formulas agree at zero and define a continuous
map on the whole line. See M76 derivation 159. -/
theorem continuous_bend (a b : ℝ) : Continuous (bend a b) :=
  (continuous_const.mul (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.max continuous_const))

/-- Positive slopes make the bend strictly increasing, including
comparisons across zero. See M76 derivation 159. -/
theorem strictMono_bend {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (bend a b) := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · rw [bend_of_nonpos a b (hxy.le.trans hy), bend_of_nonpos a b hy]
    exact mul_lt_mul_of_pos_left hxy ha
  · by_cases hx : 0 ≤ x
    · rw [bend_of_nonneg a b hx, bend_of_nonneg a b (hx.trans hxy.le)]
      exact mul_lt_mul_of_pos_left hxy hb
    · rw [bend_of_nonpos a b (le_of_not_ge hx), bend_of_nonneg a b (le_of_not_ge hy)]
      exact lt_trans (mul_neg_of_pos_of_neg ha (lt_of_not_ge hx))
        (mul_pos hb (lt_of_not_ge hy))

/-- Reciprocal slopes undo the bend. Positivity excludes all
zero denominators. See M76 derivation 159. -/
theorem bend_inv_bend {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    bend a⁻¹ b⁻¹ (bend a b x) = x := by
  by_cases hx : x ≤ 0
  · rw [bend_of_nonpos a b hx,
      bend_of_nonpos a⁻¹ b⁻¹ (mul_nonpos_of_nonneg_of_nonpos ha.le hx)]
    simp [ha.ne']
  · have hx' : 0 ≤ x := le_of_not_ge hx
    rw [bend_of_nonneg a b hx', bend_of_nonneg a⁻¹ b⁻¹ (mul_nonneg hb.le hx')]
    simp [hb.ne']

/-- The ambient homeomorphism defined by the positive-slope
bend, with an explicit piecewise-linear inverse.
See M76 derivation 159. -/
noncomputable def bendHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ℝ ≃ₜ ℝ where
  toFun := bend a b
  invFun := bend a⁻¹ b⁻¹
  left_inv := bend_inv_bend ha hb
  right_inv x := by
    simpa only [inv_inv] using bend_inv_bend (inv_pos.mpr ha) (inv_pos.mpr hb) x
  continuous_toFun := continuous_bend a b
  continuous_invFun := continuous_bend a⁻¹ b⁻¹

end PLStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.HeightPreservingPLStrip
section
set_option maxHeartbeats 1200000
/-!
# Height-preserving piecewise-linear strip coordinates

An ambient plane homeomorphism sends the unit square to a
trapezoid while retaining every horizontal level. Its formulas
are affine on the two sides of the diagonal. See Alexander 1924,
pp. 6--8, Hudson 1969, pp. 12--19 and M76 derivation 159.
-/

set_option autoImplicit false

open Set Geometry

namespace PLStrip

/-- Diagonal interpolation between bottom width `b` and top
width `a`, retaining the height coordinate. See derivation 159. -/
def stripMap (a b : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (a * q.2 + bend a b (q.1 - q.2), q.2)

/-- Positive endpoint widths give an ambient homeomorphism.
The inverse first subtracts the left-slope height contribution,
then applies reciprocal slopes. See M76 derivation 159. -/
noncomputable def stripHomeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := stripMap a b
  invFun q := (q.2 + bend a⁻¹ b⁻¹ (q.1 - a * q.2), q.2)
  left_inv q := by
    refine Prod.ext ?_ (by rfl)
    change q.2 + bend a⁻¹ b⁻¹ (a * q.2 + bend a b (q.1 - q.2) - a * q.2) = q.1
    rw [add_sub_cancel_left, bend_inv_bend ha hb]
    ring
  right_inv q := by
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + bend a b (q.2 + bend a⁻¹ b⁻¹ (q.1 - a * q.2) - q.2) = q.1
    rw [add_sub_cancel_left]
    have h := bend_inv_bend (inv_pos.mpr ha) (inv_pos.mpr hb) (q.1 - a * q.2)
    simp only [inv_inv] at h
    rw [h]
    ring
  continuous_toFun :=
    ((continuous_const.mul continuous_snd).add
      ((continuous_bend a b).comp (continuous_fst.sub continuous_snd))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_snd.add ((continuous_bend a⁻¹ b⁻¹).comp
      (continuous_fst.sub (continuous_const.mul continuous_snd)))).prodMk continuous_snd

/-- Each horizontal coordinate map is strictly increasing.
See the exact strip incidence check in M76 derivation 159. -/
theorem strictMono_stripMap_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    StrictMono (fun s => (stripMap a b (s, t)).1) := by
  intro x y hxy
  change a * t + bend a b (x - t) < a * t + bend a b (y - t)
  linarith [strictMono_bend ha hb (sub_lt_sub_right hxy t)]

/-- The strip's left boundary is fixed for nonnegative heights.
See M76 derivation 159. -/
theorem stripMap_left (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    stripMap a b (0, t) = (0, t) := by
  refine Prod.ext ?_ (by rfl)
  change a * t + bend a b (0 - t) = 0
  rw [bend_of_nonpos a b (sub_nonpos.mpr ht)]
  ring

/-- The right boundary follows the affine interpolation of
the endpoint widths. See M76 derivation 159. -/
theorem stripMap_right (a b : ℝ) {t : ℝ} (ht : t ≤ 1) :
    stripMap a b (1, t) = (a * t + b * (1 - t), t) := by
  refine Prod.ext ?_ (by rfl)
  change a * t + bend a b (1 - t) = a * t + b * (1 - t)
  rw [bend_of_nonneg a b (sub_nonneg.mpr ht)]

/-- The bottom edge is scaled by its prescribed width.
See M76 derivation 159. -/
theorem stripMap_bottom (a b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    stripMap a b (s, 0) = (b * s, 0) := by
  refine Prod.ext ?_ (by rfl)
  change a * 0 + bend a b (s - 0) = b * s
  rw [mul_zero, zero_add, sub_zero, bend_of_nonneg a b hs]

/-- The top edge is scaled by its prescribed width.
See M76 derivation 159. -/
theorem stripMap_top (a b : ℝ) {s : ℝ} (hs : s ≤ 1) :
    stripMap a b (s, 1) = (a * s, 1) := by
  refine Prod.ext ?_ (by rfl)
  change a * 1 + bend a b (s - 1) = a * s
  rw [bend_of_nonpos a b (sub_nonpos.mpr hs)]
  ring

/-- Aligning the diagonal makes the strip map affine on each
simplex of a finite subdivision. No positivity is needed for
this regularity statement. See Hudson pp. 12--17 and derivation 159. -/
theorem finitePiecewiseAffineOn_stripMap (a b : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    FinitePiecewiseAffineOn (stripMap a b) K.space := by
  classical
  let X : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let Y : (ℝ × ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let A := (X - Y).toAffineMap
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset (ℝ × ℝ)) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLA⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hK hN {A}
  refine ⟨L, hL, hLK.space_eq, fun s hs => ?_⟩
  rcases hLA A (Finset.mem_singleton_self A) s hs with hlo | hhi
  · refine ⟨(a • X).prod Y, fun q hq => ?_⟩
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + bend a b (q.1 - q.2) = a * q.1
    have hqA : q.1 - q.2 ≤ 0 := hlo q hq
    rw [bend_of_nonpos a b hqA]
    ring
  · refine ⟨(a • Y + b • (X - Y)).prod Y, fun q hq => ?_⟩
    refine Prod.ext ?_ (by rfl)
    change a * q.2 + bend a b (q.1 - q.2) = a * q.2 + b * (q.1 - q.2)
    have hqA : 0 ≤ q.1 - q.2 := hhi q hq
    rw [bend_of_nonneg a b hqA]

/-- The square maps onto the exact trapezoid, retaining its
height interval and the order along every horizontal fiber.
See Alexander pp. 6--8 and M76 derivation 159. -/
theorem stripMap_image_square {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    stripMap a b '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      {q : ℝ × ℝ | q.2 ∈ Icc 0 1 ∧ 0 ≤ q.1 ∧ q.1 ≤ a * q.2 + b * (1 - q.2)} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hmono := (strictMono_stripMap_fst ha hb p.2).monotone
    have hlo := hmono hp.1.1
    have hhi := hmono hp.1.2
    dsimp only at hlo hhi
    rw [stripMap_left a b hp.2.1] at hlo
    rw [stripMap_right a b hp.2.2] at hhi
    exact ⟨hp.2, hlo, hhi⟩
  · rintro ⟨hqt, hqx, hqwidth⟩
    let p := (stripHomeomorph ha hb).symm q
    have hpq : stripMap a b p = q := (stripHomeomorph ha hb).apply_symm_apply q
    have hpt : p.2 = q.2 := rfl
    have hmono := strictMono_stripMap_fst ha hb p.2
    have hleft : (stripMap a b (0, p.2)).1 ≤ (stripMap a b (p.1, p.2)).1 := by
      rw [stripMap_left a b (hpt ▸ hqt.1), Prod.mk.eta, hpq]
      exact hqx
    have hright : (stripMap a b (p.1, p.2)).1 ≤ (stripMap a b (1, p.2)).1 := by
      rw [stripMap_right a b (hpt ▸ hqt.2), Prod.mk.eta, hpq, hpt]
      exact hqwidth
    exact ⟨p, ⟨⟨hmono.le_iff_le.mp hleft, hmono.le_iff_le.mp hright⟩, hpt ▸ hqt⟩, hpq⟩

end PLStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLStripEmbedding
section
set_option maxHeartbeats 1200000
/-!
# Finite PL embeddings of regular strips

The square has an exact finite triangulation. Positive-width
strip coordinates followed by an affine embedding therefore
give a finite PL homeomorphism onto the geometric strip image.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 12--19 and M76
derivation 159.
-/

set_option autoImplicit false

open Set Geometry

namespace PLStrip

/-- The closed parameter square for a regular surface strip.
See M76 derivation 159. -/
def square : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The parameter square has a finite triangulation of its
exact carrier. See Hudson pp. 12--14 and derivation 159. -/
theorem exists_finite_triangulation_square :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = square := by
  classical
  let X : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let Y : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let C : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ) 1
  apply (isCompact_Icc.prod isCompact_Icc).exists_finite_triangulation_of_halfspaces
    {-X, X - C, -Y, Y - C}
  ext q
  simp only [mem_prod, mem_Icc, mem_ofPred_eq, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  change (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) ↔
    -q.1 ≤ 0 ∧ q.1 - 1 ≤ 0 ∧ -q.2 ≤ 0 ∧ q.2 - 1 ≤ 0
  simp only [neg_nonpos, sub_nonpos]
  tauto

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every horizontal width of the regular strip is positive,
including both endpoint levels. See M76 derivation 159. -/
theorem strip_width_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < a * t + b * (1 - t) := by
  by_cases ht0 : t = 0
  · simpa [ht0] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
      (mul_nonneg hb.le (sub_nonneg.mpr ht.2))

/-- The exact affine strip image is the union of its horizontal
segments. This retains their ordered affine endpoints.
See Alexander pp. 6--8 and M76 derivation 159. -/
theorem affine_strip_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Q : (ℝ × ℝ) →ᴬ[ℝ] E) :
    (Q ∘ stripMap a b) '' square =
      {x | ∃ t ∈ Icc (0 : ℝ) 1,
        x ∈ segment ℝ (Q (0, t)) (Q (a * t + b * (1 - t), t))} := by
  have hseg (t : ℝ) (ht : t ∈ Icc 0 1) :
      segment ℝ (0, t) (a * t + b * (1 - t), t) =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ a * t + b * (1 - t) ∧ q.2 = t} := by
    ext q
    rw [PlanarSegment.mem_segment_iff (strip_width_pos ha hb ht).ne]
    simp [uIcc_of_le (strip_width_pos ha hb ht).le, PlanarSegment.height, and_assoc]
  have him (t : ℝ) :
      Q '' segment ℝ (0, t) (a * t + b * (1 - t), t) =
        segment ℝ (Q (0, t)) (Q (a * t + b * (1 - t), t)) :=
    image_segment ℝ Q.toAffineMap _ _
  change (fun x => Q (stripMap a b x)) '' square = _
  rw [← image_image Q (stripMap a b), square, stripMap_image_square ha hb]
  ext x
  constructor
  · rintro ⟨q, ⟨hqt, hqx, hqw⟩, rfl⟩
    refine ⟨q.2, hqt, ?_⟩
    rw [← him]
    exact ⟨q, (hseg q.2 hqt).symm ▸ And.intro hqx (And.intro hqw rfl), rfl⟩
  · rintro ⟨t, ht, hx⟩
    rw [← him] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [hseg t ht] at hq
    exact ⟨q, ⟨hq.2.2.symm ▸ ht, hq.1, hq.2.2.symm ▸ hq.2.1⟩, rfl⟩

/-- Affine embeddings of the trapezoid yield finite PL strip
homeomorphisms with the displayed formula on the whole square.
See Alexander pp. 6--8 and M76 derivation 159. -/
theorem exists_affine_strip_homeomorph {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Q : (ℝ × ℝ) →ᴬ[ℝ] E) (hQ : Function.Injective Q) :
    ∃ e : square ≃ₜ (Q ∘ stripMap a b) '' square, e.IsFinitePL ∧
      ∀ p : square, (e p : E) = Q (stripMap a b p) := by
  obtain ⟨K, hK, hspace⟩ := exists_finite_triangulation_square
  have hPL : FinitePiecewiseAffineOn (stripMap a b) square :=
    hspace ▸ finitePiecewiseAffineOn_stripMap a b K hK
  exact (hPL.postcomp Q).exists_homeomorph_image
    (hQ.comp (stripHomeomorph ha hb).injective).injOn

end PLStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.SegmentStripProduct
section
set_option maxHeartbeats 1200000
/-!
# Affine source coordinates for a segment times a height interval

The square identifies with the actual slice segment times its
closed height interval by an injective affine map. This supplies
the source of the regular triangle collar. See Alexander 1924,
pp. 6--8, Hudson 1969, pp. 15--19 and M76 derivation 161.
-/

set_option autoImplicit false

open Set Geometry AffineMap

namespace PLStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The affine square coordinates on an actual segment product.
See M76 derivation 161. -/
noncomputable def segmentProductCoordinates (l r : E) (α β : ℝ) :
    (ℝ × ℝ) →ᴬ[ℝ] (E × ℝ) :=
  (ContinuousAffineMap.lineMap l r).prodMap (ContinuousAffineMap.lineMap α β)

/-- The coordinate values retain both affine parameters.
See M76 derivation 161. -/
theorem segmentProductCoordinates_apply (l r : E) (α β : ℝ) (p : ℝ × ℝ) :
    segmentProductCoordinates l r α β p =
      (lineMap l r p.1, α + (β - α) * p.2) := by
  refine Prod.ext rfl ?_
  change lineMap α β p.2 = α + (β - α) * p.2
  rw [lineMap_apply_ring']
  ring

/-- Distinct segment and height endpoints make the affine
source coordinates injective. See M76 derivation 161. -/
theorem segmentProductCoordinates_injective {l r : E} (hlr : l ≠ r)
    {α β : ℝ} (hαβ : α ≠ β) :
    Function.Injective (segmentProductCoordinates l r α β) := by
  intro p q hpq
  exact Prod.ext ((lineMap_injective ℝ hlr) (congrArg Prod.fst hpq))
    ((lineMap_injective ℝ hαβ) (congrArg Prod.snd hpq))

/-- The square's affine image is the exact segment product,
including both boundary levels. See M76 derivation 161. -/
theorem segmentProductCoordinates_image {l r : E} {α β : ℝ} (hαβ : α ≤ β) :
    segmentProductCoordinates l r α β '' square = segment ℝ l r ×ˢ Icc α β := by
  change Prod.map (lineMap l r) (lineMap α β) ''
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
  rw [prodMap_image_prod, ← segment_eq_image_lineMap, ← segment_eq_image_lineMap,
    segment_eq_Icc hαβ]

/-- An affine finite PL square parametrization of the actual
segment times height interval, with its formula retained.
See Hudson pp. 15--19 and M76 derivation 161. -/
theorem exists_segmentProduct_homeomorph {l r : E} (hlr : l ≠ r)
    {α β : ℝ} (hαβ : α < β) :
    ∃ e : square ≃ₜ (segment ℝ l r ×ˢ Icc α β : Set (E × ℝ)),
      e.IsFinitePL ∧ ∀ p : square,
        (e p : E × ℝ) = (lineMap l r (p : ℝ × ℝ).1,
          α + (β - α) * (p : ℝ × ℝ).2) := by
  obtain ⟨K, hK, hspace⟩ := exists_finite_triangulation_square
  have hPL : FinitePiecewiseAffineOn (segmentProductCoordinates l r α β) square :=
    ⟨K, hK, hspace, K.affineOnFaces_affine _⟩
  have hex := hPL.exists_homeomorph_image (segmentProductCoordinates_injective hlr hαβ.ne).injOn
  rw [segmentProductCoordinates_image hαβ.le] at hex
  obtain ⟨e, he, heval⟩ := hex
  exact ⟨e, he, fun p => (heval p).trans (segmentProductCoordinates_apply l r α β p)⟩

end PLStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.PLAnnularStrip
section
set_option maxHeartbeats 1200000
/-!
# A finite PL rectangle-to-annular-strip homeomorphism

The actual positive-part formula maps each full longitudinal
interval bijectively onto its mitered interval. Its finite PL
image therefore supplies both directions of the strip chart.
This is a band in Hatcher's punctured-torus picture, p. 7,
for Hamilton 1976, p. 66. See M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The source rectangle of a finite annular strip. See
Hatcher p. 7 and M76 derivation 270. -/
def rectangle (L d : ℝ) : Set (ℝ × ℝ) := Icc 0 L ×ˢ Icc (-d) d

/-- The exact mitered strip, including its four boundary
edges. See Hatcher p. 7 and M76 derivation 270. -/
def trapezoid (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Icc (-d) d ∧ p.1 ∈ Icc p.2 (L - p.2)}

/-- The actual strip formula is injective on its entire
rectangle, including both miter edges. See M76 derivation 270. -/
theorem stripMap_injOn {L d : ℝ} (hwidth : 4 * d < L) :
    InjOn (stripMap L) (rectangle L d) := by
  intro p hp q hq hpq
  have ht : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
  have h₂ : p.2 = q.2 := by
    simpa only [stripMap] using congrArg (fun z : ℝ × ℝ => z.2) hpq
  have h₁ : coordinate L p.1 p.2 = coordinate L q.1 q.2 := congrArg Prod.fst hpq
  rw [← h₂] at h₁
  exact Prod.ext ((strictMonoOn_coordinate ht).injOn hp.1 hq.1 h₁) h₂

/-- The whole image is the literal trapezoid, with no
surjectivity assumption. See M76 derivation 270. -/
theorem stripMap_image {L d : ℝ} (hwidth : 4 * d < L) :
    stripMap L '' rectangle L d = trapezoid L d := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have ht : 4 * |q.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) (by norm_num)) hwidth
    refine ⟨hq.2, ?_⟩
    change coordinate L q.1 q.2 ∈ Icc q.2 (L - q.2)
    rw [← coordinate_image_Icc ht]
    exact mem_image_of_mem _ hq.1
  · rintro ⟨ht, hx⟩
    have hlt : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by norm_num)) hwidth
    rw [← coordinate_image_Icc hlt] at hx
    obtain ⟨s, hs, he⟩ := hx
    exact ⟨(s, p.2), ⟨hs, ht⟩, Prod.ext he rfl⟩

/-- The actual positive-part strip formula gives a finite PL
homeomorphism from its rectangle onto its exact trapezoid.
In particular its end restrictions and central identity are
the previously proved coordinate formulas. See Hatcher p. 7,
Hudson pp. 15--19 and M76 derivation 270. -/
theorem exists_finitePL_strip_homeomorph {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ e : rectangle L d ≃ₜ trapezoid L d,
      e.IsFinitePL ∧ ∀ p : rectangle L d, (e p : ℝ × ℝ) = stripMap L p := by
  have hL : 0 < L := by linarith
  have hex := PLStrip.exists_segmentProduct_homeomorph
    (show (0 : ℝ) ≠ L by linarith) (show -d < d by linarith)
  rw [segment_eq_Icc hL.le] at hex
  obtain ⟨e₀, he₀, _⟩ := hex
  obtain ⟨_, ⟨K, hK, hKS, _⟩, _⟩ := he₀.symm
  have hPL : FinitePiecewiseAffineOn (stripMap L) (rectangle L d) := by
    change FinitePiecewiseAffineOn (stripMap L) (Icc 0 L ×ˢ Icc (-d) d)
    rw [← hKS]
    exact finitePiecewiseAffineOn_stripMap K hK L
  have himage := hPL.exists_homeomorph_image (stripMap_injOn hwidth)
  rw [stripMap_image hwidth] at himage
  exact himage

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.SquareAnnularStrips
section
set_option maxHeartbeats 1200000
/-!
# Exact incidence of the four square-annulus strips

Adjacent mitered strips meet in exactly one prescribed segment;
opposite strips are disjoint. Their union is the literal closed
square annulus. These are the incidence checks for Hatcher's
annular bands, p. 7, used in Hamilton 1976, p. 66. See
M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The right quarter-turn image of the basic trapezoid.
See Hatcher p. 7 and M76 derivation 270. -/
def rightStrip (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | L - p.1 ∈ Icc (-d) d ∧ p.2 ∈ Icc (L - p.1) p.1}

/-- The opposite image of the basic trapezoid. See Hatcher
p. 7 and M76 derivation 270. -/
def topStrip (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | L - p.2 ∈ Icc (-d) d ∧ p.1 ∈ Icc (L - p.2) p.2}

/-- The left quarter-turn image of the basic trapezoid.
See Hatcher p. 7 and M76 derivation 270. -/
def leftStrip (L d : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-d) d ∧ p.2 ∈ Icc p.1 (L - p.1)}

/-- The closed square annulus retains both boundary squares.
See Hatcher p. 7 and M76 derivation 270. -/
def squareAnnulus (L d : ℝ) : Set (ℝ × ℝ) :=
  (Icc (-d) (L + d) ×ˢ Icc (-d) (L + d)) \ (Ioo d (L - d) ×ˢ Ioo d (L - d))

/-- The bottom and right strips meet at their actual common
miter edge. See M76 derivation 270. -/
theorem trapezoid_inter_rightStrip {L d : ℝ} (hwidth : 2 * d < L) :
    trapezoid L d ∩ rightStrip L d =
      (fun t : ℝ => (L - t, t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨p.2, ht, Prod.ext ?_ rfl⟩
    linarith [hx.2, hy.1]
  · rintro ⟨t, ht, rfl⟩
    change (t ∈ Icc (-d) d ∧ L - t ∈ Icc t (L - t)) ∧
      (L - (L - t) ∈ Icc (-d) d ∧ t ∈ Icc (L - (L - t)) (L - t))
    constructor
    · exact ⟨ht, by constructor <;> linarith [ht.2]⟩
    · constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]

/-- The top and right strips meet at their actual common
miter edge. See M76 derivation 270. -/
theorem topStrip_inter_rightStrip {L d : ℝ} (hwidth : 2 * d < L) :
    topStrip L d ∩ rightStrip L d =
      (fun t : ℝ => (L - t, L - t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨L - p.2, ht, Prod.ext ?_ ?_⟩ <;> linarith [hx.2, hy.2]
  · rintro ⟨t, ht, rfl⟩
    change (L - (L - t) ∈ Icc (-d) d ∧ L - t ∈ Icc (L - (L - t)) (L - t)) ∧
      (L - (L - t) ∈ Icc (-d) d ∧ L - t ∈ Icc (L - (L - t)) (L - t))
    have h : L - (L - t) ∈ Icc (-d) d ∧
        L - t ∈ Icc (L - (L - t)) (L - t) := by
      constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]
    exact ⟨h, h⟩

/-- The top and left strips meet at their actual common
miter edge. See M76 derivation 270. -/
theorem topStrip_inter_leftStrip {L d : ℝ} (hwidth : 2 * d < L) :
    topStrip L d ∩ leftStrip L d =
      (fun t : ℝ => (t, L - t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨_, hx⟩, ⟨ht, hy⟩⟩
    refine ⟨p.1, ht, Prod.ext rfl ?_⟩
    linarith [hx.1, hy.2]
  · rintro ⟨t, ht, rfl⟩
    change (L - (L - t) ∈ Icc (-d) d ∧ t ∈ Icc (L - (L - t)) (L - t)) ∧
      (t ∈ Icc (-d) d ∧ L - t ∈ Icc t (L - t))
    constructor
    · constructor
      · simpa only [sub_sub_cancel] using ht
      · constructor <;> linarith [ht.2]
    · exact ⟨ht, by constructor <;> linarith [ht.2]⟩

/-- The bottom and left strips meet at their actual common
miter edge. See M76 derivation 270. -/
theorem trapezoid_inter_leftStrip {L d : ℝ} (hwidth : 2 * d < L) :
    trapezoid L d ∩ leftStrip L d =
      (fun t : ℝ => (t, t)) '' Icc (-d) d := by
  ext p
  constructor
  · rintro ⟨⟨ht, hx⟩, ⟨_, hy⟩⟩
    refine ⟨p.2, ht, Prod.ext ?_ rfl⟩
    linarith [hx.1, hy.1]
  · rintro ⟨t, ht, rfl⟩
    change (t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t)) ∧
      (t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t))
    have h : t ∈ Icc (-d) d ∧ t ∈ Icc t (L - t) :=
      ⟨ht, by constructor <;> linarith [ht.2]⟩
    exact ⟨h, h⟩

/-- Opposite horizontal strips are disjoint at the prescribed
width. See M76 derivation 270. -/
theorem disjoint_trapezoid_topStrip {L d : ℝ} (hwidth : 2 * d < L) :
    Disjoint (trapezoid L d) (topStrip L d) := by
  apply disjoint_left.mpr
  intro p hp hq
  linarith [hp.1.2, hq.1.2]

/-- Opposite vertical strips are disjoint at the prescribed
width. See M76 derivation 270. -/
theorem disjoint_rightStrip_leftStrip {L d : ℝ} (hwidth : 2 * d < L) :
    Disjoint (rightStrip L d) (leftStrip L d) := by
  apply disjoint_left.mpr
  intro p hp hq
  linarith [hp.1.2, hq.1.2]

/-- The four whole strips cover exactly the closed square
annulus. The covering strip is selected by a minimal signed
boundary coordinate. See M76 derivation 270. -/
theorem union_four_strips {L d : ℝ} (hd : 0 ≤ d) (hwidth : 2 * d < L) :
    ((trapezoid L d ∪ rightStrip L d) ∪ topStrip L d) ∪ leftStrip L d =
      squareAnnulus L d := by
  classical
  have hL : 0 < L := by linarith
  ext p
  constructor
  · rintro (((hp | hp) | hp) | hp)
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · intro h
        linarith [hp.1.2, h.2.1]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · intro h
        linarith [hp.1.2, h.1.2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · intro h
        linarith [hp.1.2, h.2.2]
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      · intro h
        linarith [hp.1.2, h.1.1]
  · intro hp
    let a : Fin 4 → ℝ := ![p.2, L - p.1, L - p.2, p.1]
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
    have h₀ : a i ≤ p.2 := hi 0 (Finset.mem_univ _)
    have h₁ : a i ≤ L - p.1 := hi 1 (Finset.mem_univ _)
    have h₂ : a i ≤ L - p.2 := hi 2 (Finset.mem_univ _)
    have h₃ : a i ≤ p.1 := hi 3 (Finset.mem_univ _)
    have hlow : -d ≤ a i := by
      fin_cases i <;> dsimp [a] <;>
        linarith [hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2]
    have hupp : a i ≤ d := by
      by_contra h
      have hlt : d < a i := lt_of_not_ge h
      apply hp.2
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    fin_cases i <;> dsimp [a] at hlow hupp h₀ h₁ h₂ h₃
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hlow, hupp⟩, ⟨h₃, by linarith⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨hlow, hupp⟩, ⟨h₀, by linarith⟩⟩))
    · exact Or.inl (Or.inr ⟨⟨hlow, hupp⟩, ⟨h₃, by linarith⟩⟩)
    · exact Or.inr ⟨⟨hlow, hupp⟩, ⟨h₀, by linarith⟩⟩

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.SquareAnnularStripCharts
section
set_option maxHeartbeats 1200000
/-!
# Actual rotated charts of the square annulus

The four mitered bands are affine quarter-turn images of the
same constructed finite PL strip. Each chart retains its
literal formula for the later cyclic endpoint gluing. See
Hatcher's punctured-torus picture, p. 7, Hamilton 1976, p. 66,
and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The four exact quarter-turn affine maps about the square
center. See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def stripRotation (L : ℝ) : Fin 4 → (ℝ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let c := ContinuousAffineMap.const ℝ (ℝ × ℝ) L
  ![x.prod y, (c - y).prod x, (c - x).prod (c - y), y.prod (c - x)]

/-- The actual target of each quarter-turn strip chart. See
Hatcher p. 7 and M76 derivation 270. -/
def stripRegion (L d : ℝ) : Fin 4 → Set (ℝ × ℝ) :=
  ![trapezoid L d, rightStrip L d, topStrip L d, leftStrip L d]

/-- Every quarter-turn map is injective on the entire plane.
See M76 derivation 270. -/
theorem stripRotation_injective (L : ℝ) (i : Fin 4) :
    Function.Injective (stripRotation L i) := by
  fin_cases i <;> intro p q hpq
  all_goals
    have h₁ := congrArg Prod.fst hpq
    have h₂ := congrArg Prod.snd hpq
    dsimp [stripRotation] at h₁ h₂
    exact Prod.ext (by linarith) (by linarith)

/-- Rotating the whole basic trapezoid gives exactly its
declared annulus strip, including its miter edges. See
M76 derivation 270. -/
theorem stripRotation_image (L d : ℝ) (i : Fin 4) :
    stripRotation L i '' trapezoid L d = stripRegion L d i := by
  fin_cases i
  · change (fun p : ℝ × ℝ => (p.1, p.2)) '' trapezoid L d = trapezoid L d
    exact image_id _
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (L - q.2, q.1)) '' trapezoid L d ↔
      p ∈ rightStrip L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change L - (L - q.2) ∈ Icc (-d) d ∧ q.1 ∈ Icc (L - (L - q.2)) (L - q.2)
      simpa only [sub_sub_cancel] using And.intro ht hx
    · rintro ⟨ht, hx⟩
      refine ⟨(p.2, L - p.1), ⟨ht, ?_⟩, Prod.ext ?_ rfl⟩
      · change p.2 ∈ Icc (L - p.1) (L - (L - p.1))
        simpa only [sub_sub_cancel] using hx
      · ring
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (L - q.1, L - q.2)) '' trapezoid L d ↔
      p ∈ topStrip L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change L - (L - q.2) ∈ Icc (-d) d ∧
        L - q.1 ∈ Icc (L - (L - q.2)) (L - q.2)
      refine ⟨by simpa only [sub_sub_cancel] using ht, ?_⟩
      constructor <;> linarith [hx.1, hx.2]
    · rintro ⟨ht, hx⟩
      refine ⟨(L - p.1, L - p.2), ⟨ht, ?_⟩, Prod.ext ?_ ?_⟩
      · change L - p.1 ∈ Icc (L - p.2) (L - (L - p.2))
        constructor <;> linarith [hx.1, hx.2]
      · ring
      · ring
  · ext p
    change p ∈ (fun q : ℝ × ℝ => (q.2, L - q.1)) '' trapezoid L d ↔
      p ∈ leftStrip L d
    constructor
    · rintro ⟨q, ⟨ht, hx⟩, rfl⟩
      change q.2 ∈ Icc (-d) d ∧ L - q.1 ∈ Icc q.2 (L - q.2)
      exact ⟨ht, by constructor <;> linarith [hx.1, hx.2]⟩
    · rintro ⟨ht, hx⟩
      refine ⟨(L - p.2, p.1), ⟨ht, ?_⟩, Prod.ext rfl ?_⟩
      · change L - p.2 ∈ Icc p.1 (L - p.1)
        constructor <;> linarith [hx.1, hx.2]
      · ring

/-- All four annular bands have actual finite PL rectangle
charts with their exact rotated coordinate maps retained.
No quotient or global injectivity is assumed. See Hatcher
p. 7, Hamilton p. 66 and M76 derivation 270. -/
theorem exists_rotated_strip_charts {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    ∀ i : Fin 4, ∃ e : rectangle L d ≃ₜ stripRegion L d i,
      e.IsFinitePL ∧ ∀ p : rectangle L d,
        (e p : ℝ × ℝ) = stripRotation L i (stripMap L p) := by
  obtain ⟨e₀, he₀, he₀val⟩ := exists_finitePL_strip_homeomorph hd hwidth
  obtain ⟨f, hf, hfval⟩ := he₀
  have hPL : FinitePiecewiseAffineOn (stripMap L) (rectangle L d) :=
    hf.congr fun p hp => (hfval ⟨p, hp⟩).symm.trans (he₀val ⟨p, hp⟩)
  intro i
  have hrot := hPL.postcomp (stripRotation L i)
  have hinj : InjOn ((stripRotation L i) ∘ stripMap L) (rectangle L d) := by
    intro p hp q hq he
    exact stripMap_injOn hwidth hp hq ((stripRotation_injective L i) he)
  have himage : ((stripRotation L i) ∘ stripMap L) '' rectangle L d = stripRegion L d i := by
    rw [image_comp, stripMap_image hwidth, stripRotation_image]
  have he := hrot.exists_homeomorph_image hinj
  rw [himage] at he
  exact he

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.AddCircleParametricLift
section
set_option maxHeartbeats 1200000
/-!
# Joint continuity of endpoint-matched circle families

The actual closed-interval map to the additive circle is a
compact quotient. Its product with a locally compact parameter
therefore tests joint continuity of the actual lifted family.
This is the circle gluing in Hatcher's annular band, p. 7,
used in Hamilton 1976, p. 66. See M76 derivation 270.
-/

set_option autoImplicit false

open Set Topology

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- An endpoint-matched interval function has the same actual
lift value at every point of the closed interval, including
the identified upper endpoint. See M76 derivation 270. -/
theorem liftIco_zero_coe_apply_Icc {Z : Type*} {f : ℝ → Z}
    (hf : f 0 = f p) {x : ℝ} (hx : x ∈ Icc 0 p) :
    liftIco p 0 f (x : AddCircle p) = f x := by
  by_cases hxp : x < p
  · exact liftIco_zero_coe_apply ⟨hx.1, hxp⟩
  · have hxeq : x = p := le_antisymm hx.2 (not_lt.mp hxp)
    rw [hxeq, coe_period]
    have hzero := liftIco_zero_coe_apply (f := f)
      (show (0 : ℝ) ∈ Ico 0 p from ⟨le_rfl, Fact.out⟩)
    have hz : liftIco p 0 f (0 : AddCircle p) = f 0 := by
      simpa only [coe_zero] using hzero
    exact hz.trans hf

/-- The actual quotient inclusion of the entire closed
period interval is a quotient map. See the circle gluing
in Hatcher p. 7 and M76 derivation 270. -/
theorem isQuotientMap_coe_Icc :
    IsQuotientMap (fun x : Icc (0 : ℝ) p => ((x : ℝ) : AddCircle p)) := by
  let q : Icc (0 : ℝ) p → AddCircle p := fun x => ((x : ℝ) : AddCircle p)
  have hc : Continuous q := (AddCircle.continuous_mk' p).comp continuous_subtype_val
  have hs : Function.Surjective q := by
    intro z
    have hcover : ((↑) : ℝ → AddCircle p) '' Icc 0 p = univ := by
      simpa only [zero_add] using coe_image_Icc_eq p 0
    have hz : z ∈ ((↑) : ℝ → AddCircle p) '' Icc 0 p := by
      rw [hcover]
      exact mem_univ z
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨⟨x, hx⟩, he⟩
  exact hc.isClosedMap.isQuotientMap hc hs

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyCompactSpace Y]

/-- A jointly continuous family with the exact endpoint
identity descends jointly continuously through the actual
circle quotient. The locally compact parameter may be a
closed interval. See Hatcher p. 7 and M76 derivation 270. -/
theorem continuous_parametric_liftIco (f : ℝ × Y → Z)
    (hf : Continuous (fun q : Icc (0 : ℝ) p × Y => f (q.1, q.2)))
    (hend : ∀ y, f (0, y) = f (p, y)) :
    Continuous (fun q : AddCircle p × Y => liftIco p 0 (fun s => f (s, q.2)) q.1) := by
  apply isQuotientMap_coe_Icc.continuous_lift_prod_left
  apply hf.congr
  intro q
  exact (liftIco_zero_coe_apply_Icc (f := fun s => f (s, q.2))
    (hend q.2) q.1.property).symm

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusParametrization
section
set_option maxHeartbeats 1200000
/-!
# The actual continuous square-annulus parametrization

Four rotated strip formulas agree on their full shared edges
and at the two cyclic endpoints. Their actual additive-circle
lift is jointly continuous in the transverse parameter and
retains the middle bottom rectangle exactly. See Hatcher p. 7,
Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The four literal band formulas on one period interval.
Outside that interval only continuity on transverse strips
will be used. See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def wrappedStripMap (L : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 ≤ L then (coordinate L p.1 p.2, p.2)
  else if p.1 ≤ 2 * L then (L - p.2, coordinate L (p.1 - L) p.2)
  else if p.1 ≤ 3 * L then (L - coordinate L (p.1 - 2 * L) p.2, L - p.2)
  else (p.2, L - coordinate L (p.1 - 3 * L) p.2)

/-- The raw four-band family is jointly continuous through
all three internal miter edges, on the full prescribed
transverse interval. See M76 derivation 270. -/
theorem continuous_wrappedStripMap {L d : ℝ} (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    Continuous (fun p : ℝ × Icc (-d) d => wrappedStripMap L (p.1, p.2)) := by
  have hL : 0 < L := by linarith
  have ht (p : ℝ × Icc (-d) d) : 4 * |(p.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) hwidth
  let f₀ : ℝ × Icc (-d) d → ℝ × ℝ := fun p => (coordinate L p.1 p.2, p.2)
  let f₁ : ℝ × Icc (-d) d → ℝ × ℝ := fun p => (L - p.2, coordinate L (p.1 - L) p.2)
  let f₂ : ℝ × Icc (-d) d → ℝ × ℝ :=
    fun p => (L - coordinate L (p.1 - 2 * L) p.2, L - p.2)
  let f₃ : ℝ × Icc (-d) d → ℝ × ℝ :=
    fun p => (p.2, L - coordinate L (p.1 - 3 * L) p.2)
  have hc₀ : Continuous f₀ := by unfold f₀ coordinate cornerCorrection; fun_prop
  have hc₁ : Continuous f₁ := by unfold f₁ coordinate cornerCorrection; fun_prop
  have hc₂ : Continuous f₂ := by unfold f₂ coordinate cornerCorrection; fun_prop
  have hc₃ : Continuous f₃ := by unfold f₃ coordinate cornerCorrection; fun_prop
  have hc₂₃ : Continuous (fun p : ℝ × Icc (-d) d => if p.1 ≤ 3 * L then f₂ p else f₃ p) := by
    apply hc₂.if_le hc₃ continuous_fst continuous_const
    intro p hp
    have h₁ : p.1 - 2 * L = L := by linarith
    have h₂ : p.1 - 3 * L = 0 := by linarith
    simp only [f₂, f₃, h₁, h₂, (coordinate_endpoints (ht p)).1,
      (coordinate_endpoints (ht p)).2, sub_sub_cancel]
  have hc₁₂₃ : Continuous (fun p : ℝ × Icc (-d) d => if p.1 ≤ 2 * L then f₁ p
      else if p.1 ≤ 3 * L then f₂ p else f₃ p) := by
    apply hc₁.if_le hc₂₃ continuous_fst continuous_const
    intro p hp
    rw [if_pos (show p.1 ≤ 3 * L by linarith)]
    have h₁ : p.1 - L = L := by linarith
    have h₂ : p.1 - 2 * L = 0 := by linarith
    simp only [f₁, f₂, h₁, h₂, (coordinate_endpoints (ht p)).1,
      (coordinate_endpoints (ht p)).2]
  apply hc₀.if_le hc₁₂₃ continuous_fst continuous_const
  intro p hp
  rw [if_pos (show p.1 ≤ 2 * L by linarith)]
  simp only [f₀, f₁, hp, sub_self, (coordinate_endpoints (ht p)).1,
    (coordinate_endpoints (ht p)).2]

/-- The two raw period endpoints have the same entire miter
edge value. See Hatcher p. 7 and M76 derivation 270. -/
theorem wrappedStripMap_endpoints {L t : ℝ} (ht : 4 * |t| < L) :
    wrappedStripMap L (0, t) = wrappedStripMap L (4 * L, t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₀ : (0 : ℝ) ≤ L := hL.le
  have h₁ : ¬ 4 * L ≤ L := by linarith
  have h₂ : ¬ 4 * L ≤ 2 * L := by linarith
  have h₃ : ¬ 4 * L ≤ 3 * L := by linarith
  have hsub : 4 * L - 3 * L = L := by ring
  simp only [wrappedStripMap, h₀, h₁, h₂, h₃, if_true, if_false,
    hsub, (coordinate_endpoints ht).1, (coordinate_endpoints ht).2, sub_sub_cancel]

/-- The actual circle lift of the four strip formulas.
Its transverse values outside the specified width are not
claimed to parametrize the annulus. See M76 derivation 270. -/
noncomputable def annulusMap (L : ℝ) (hL : 0 < L)
    (p : AddCircle (4 * L) × ℝ) : ℝ × ℝ :=
  letI : Fact (0 < 4 * L) := ⟨by linarith⟩
  AddCircle.liftIco (4 * L) 0 (fun s => wrappedStripMap L (s, p.2)) p.1

/-- Every point of the closed period interval has its actual
raw four-strip value under the lift, including both cyclic
endpoints. See M76 derivation 270. -/
theorem annulusMap_coe {L t s : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (hs : s ∈ Icc 0 (4 * L)) :
    annulusMap L hL ((s : AddCircle (4 * L)), t) = wrappedStripMap L (s, t) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  exact AddCircle.liftIco_zero_coe_apply_Icc (f := fun u => wrappedStripMap L (u, t))
    (wrappedStripMap_endpoints ht) hs

/-- The constructed circle band map is jointly continuous on
the entire compact transverse interval. See Hatcher p. 7 and
M76 derivation 270. -/
theorem continuous_annulusMap {L d : ℝ} (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    Continuous (fun p : AddCircle (4 * L) × Icc (-d) d =>
      annulusMap L (by linarith) (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  apply AddCircle.continuous_parametric_liftIco (fun p : ℝ × Icc (-d) d =>
    wrappedStripMap L (p.1, p.2))
  · exact (continuous_wrappedStripMap hd hwidth).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t
    exact wrappedStripMap_endpoints
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by norm_num)) hwidth)

/-- The constructed circle band retains its literal middle
bottom rectangle. See Hatcher p. 7 and M76 derivation 270. -/
theorem annulusMap_middle {L s t : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (hleft : 2 * |t| ≤ s) (hright : 2 * |t| ≤ L - s) :
    annulusMap L hL ((s : AddCircle (4 * L)), t) = (s, t) := by
  have hs : s ∈ Icc 0 L := by constructor <;> linarith [abs_nonneg t]
  rw [annulusMap_coe hL ht ⟨hs.1, by linarith [hs.2]⟩]
  simp only [wrappedStripMap, hs.2, if_true, coordinate_eq_self hleft hright]

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusBlocks
section
set_option maxHeartbeats 1200000
/-!
# Exact four-block values of the annulus parametrization

Every closed block of one period has its actual rotated strip
formula, including both shared endpoints. Four translated
intervals cover the entire period. These identities connect
the raw circle lift to the established geometric strip cover.
See Hatcher p. 7, Hamilton p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

private theorem wrappedStripMap_bottom {L s t : ℝ} (hs : s ∈ Icc 0 L) :
    wrappedStripMap L (s, t) = (coordinate L s t, t) := by
  simp only [wrappedStripMap, hs.2, if_true]

private theorem wrappedStripMap_right {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    wrappedStripMap L (s + L, t) = (L - t, coordinate L s t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  by_cases hs0 : s = 0
  · subst s
    simp only [zero_add, wrappedStripMap, le_refl, if_true,
      (coordinate_endpoints ht).1, (coordinate_endpoints ht).2]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₁ : ¬ s + L ≤ L := by linarith
    have h₂ : s + L ≤ 2 * L := by linarith [hs.2]
    simp only [wrappedStripMap, h₁, h₂, if_false, if_true, add_sub_cancel_right]

private theorem wrappedStripMap_top {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    wrappedStripMap L (s + 2 * L, t) = (L - coordinate L s t, L - t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₁ : ¬ s + 2 * L ≤ L := by linarith [hs.1]
  by_cases hs0 : s = 0
  · subst s
    have h₂ : (0 : ℝ) + 2 * L ≤ 2 * L := by linarith
    have hsub : (0 : ℝ) + 2 * L - L = L := by ring
    simp only [wrappedStripMap, h₁, h₂, if_false, if_true, hsub,
      (coordinate_endpoints ht).1, (coordinate_endpoints ht).2]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₂ : ¬ s + 2 * L ≤ 2 * L := by linarith
    have h₃ : s + 2 * L ≤ 3 * L := by linarith [hs.2]
    simp only [wrappedStripMap, h₁, h₂, h₃, if_false, if_true, add_sub_cancel_right]

private theorem wrappedStripMap_left {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    wrappedStripMap L (s + 3 * L, t) = (t, L - coordinate L s t) := by
  have hL : 0 < L := by linarith [abs_nonneg t]
  have h₁ : ¬ s + 3 * L ≤ L := by linarith [hs.1]
  have h₂ : ¬ s + 3 * L ≤ 2 * L := by linarith [hs.1]
  by_cases hs0 : s = 0
  · subst s
    have h₃ : (0 : ℝ) + 3 * L ≤ 3 * L := by linarith
    have hsub : (0 : ℝ) + 3 * L - 2 * L = L := by ring
    simp only [wrappedStripMap, h₁, h₂, h₃, if_false, if_true, hsub,
      (coordinate_endpoints ht).1, (coordinate_endpoints ht).2, sub_sub_cancel]
  · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have h₃ : ¬ s + 3 * L ≤ 3 * L := by linarith
    simp only [wrappedStripMap, h₁, h₂, h₃, if_false, add_sub_cancel_right]

/-- Every entire translated block has the same actual rotated
strip formula, even at both shared miter edges. See Hatcher
p. 7 and M76 derivation 270. -/
theorem wrappedStripMap_block {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) (i : Fin 4) :
    wrappedStripMap L (s + (i.val : ℝ) * L, t) =
      stripRotation L i (stripMap L (s, t)) := by
  fin_cases i
  · simpa [stripRotation, stripMap] using wrappedStripMap_bottom (t := t) hs
  · simpa [stripRotation, stripMap] using wrappedStripMap_right ht hs
  · simpa [stripRotation, stripMap] using wrappedStripMap_top ht hs
  · simpa [stripRotation, stripMap] using wrappedStripMap_left ht hs

/-- The four translated closed intervals cover one full
period, including its two identified endpoints. See
M76 derivation 270. -/
theorem exists_period_block {L s : ℝ} (hs : s ∈ Icc 0 (4 * L)) :
    ∃ i : Fin 4, ∃ r ∈ Icc 0 L, s = r + (i.val : ℝ) * L := by
  by_cases h₁ : s ≤ L
  · exact ⟨0, s, ⟨hs.1, h₁⟩, by simp⟩
  by_cases h₂ : s ≤ 2 * L
  · refine ⟨1, s - L, ⟨by linarith, by linarith⟩, ?_⟩
    norm_num
  by_cases h₃ : s ≤ 3 * L
  · refine ⟨2, s - 2 * L, ⟨by linarith, by linarith⟩, ?_⟩
    norm_num
  · refine ⟨3, s - 3 * L, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
    norm_num

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusImage
section
set_option maxHeartbeats 1200000
/-!
# The exact image of the constructed annular parametrization

Each of the four closed period blocks maps onto its complete
rotated trapezoid. The established four-strip cover identifies
the exact raw image and then the range of the actual circle
lift. See Hatcher p. 7, Hamilton 1976, p. 66 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The raw four-strip map covers precisely the literal
square annulus, including both boundary components. See
Hatcher p. 7 and M76 derivation 270. -/
theorem wrappedStripMap_image {L d : ℝ} (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    wrappedStripMap L '' rectangle (4 * L) d = squareAnnulus L d := by
  rw [← union_four_strips hd (show 2 * d < L by linarith)]
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, s, hs, he⟩ := exists_period_block hp.1
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
    have hbase : stripMap L (s, p.2) ∈ trapezoid L d := by
      rw [← stripMap_image hwidth]
      exact mem_image_of_mem _ (show (s, p.2) ∈ rectangle L d from ⟨hs, hp.2⟩)
    have hmem : stripRotation L i (stripMap L (s, p.2)) ∈ stripRegion L d i := by
      rw [← stripRotation_image]
      exact mem_image_of_mem _ hbase
    have hval : wrappedStripMap L p = stripRotation L i (stripMap L (s, p.2)) := by
      calc
        wrappedStripMap L p = wrappedStripMap L (p.1, p.2) := rfl
        _ = wrappedStripMap L (s + (i.val : ℝ) * L, p.2) := by rw [he]
        _ = _ := wrappedStripMap_block ht hs i
    rw [hval]
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl hmem))
    · exact Or.inl (Or.inl (Or.inr hmem))
    · exact Or.inl (Or.inr hmem)
    · exact Or.inr hmem
  · intro hx
    have hi : ∃ i : Fin 4, x ∈ stripRegion L d i := by
      rcases hx with (((hx | hx) | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
      · exact ⟨3, hx⟩
    obtain ⟨i, hi⟩ := hi
    have hpre : x ∈ (stripRotation L i ∘ stripMap L) '' rectangle L d := by
      rw [image_comp, stripMap_image hwidth, stripRotation_image]
      exact hi
    obtain ⟨p, hp, hval⟩ := hpre
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
    refine ⟨(p.1 + (i.val : ℝ) * L, p.2), ⟨?_, hp.2⟩,
      (wrappedStripMap_block ht hp.1 i).trans hval⟩
    have hlo : 0 ≤ p.1 := hp.1.1
    have hhi : p.1 ≤ L := hp.1.2
    fin_cases i <;> dsimp <;> norm_num <;> constructor <;> linarith

/-- The range of the actual additive-circle family is the
whole prescribed closed square annulus. This is a range
assertion; injectivity and PL quotient charts are separate.
See Hatcher p. 7 and M76 derivation 270. -/
theorem range_annulusMap {L d : ℝ} (hL : 0 < L) (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    range (fun p : AddCircle (4 * L) × Icc (-d) d => annulusMap L hL (p.1, p.2)) =
      squareAnnulus L d := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, rfl⟩
    let s : ℝ := AddCircle.equivIco (4 * L) 0 z
    have hs : s ∈ Icc 0 (4 * L) := by
      have h := (AddCircle.equivIco (4 * L) 0 z).property
      exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩
    have hcoe : (s : AddCircle (4 * L)) = z := AddCircle.coe_equivIco
    have ht : 4 * |(t : ℝ)| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property) (by norm_num)) hwidth
    change annulusMap L hL (z, t) ∈ squareAnnulus L d
    rw [← hcoe, annulusMap_coe hL ht hs, ← wrappedStripMap_image hd hwidth]
    exact mem_image_of_mem _ (show (s, (t : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, t.property⟩)
  · intro hx
    rw [← wrappedStripMap_image hd hwidth] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
    exact ⟨((p.1 : AddCircle (4 * L)), ⟨p.2, hp.2⟩), annulusMap_coe hL ht hp.1⟩

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.SquareAnnulusFiber
section
set_option maxHeartbeats 1200000
/-!
# Recovering the transverse annulus coordinate

The same actual point in any two rotated trapezoids has the
same transverse strip coordinate. Finite side comparisons
also exclude opposite strips. This is the first injectivity
step for the actual circle band. See Hatcher p. 7, Hamilton
1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The scalar strip coordinate remains between its exact
endpoint values. See M76 derivation 270. -/
theorem coordinate_mem_Icc {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t ∈ Icc t (L - t) := by
  rw [← coordinate_image_Icc ht]
  exact mem_image_of_mem _ hs

/-- Equal points of any two actual rotated strips have the
same transverse coordinate. The finite inequality proof
includes their common miter edges. See M76 derivation 270. -/
theorem stripRotation_transverse_injective {L d : ℝ} (hwidth : 4 * d < L)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle L d) (hq : q ∈ rectangle L d)
    (i j : Fin 4) (he : stripRotation L i (stripMap L p) =
      stripRotation L j (stripMap L q)) : p.2 = q.2 := by
  have htp : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
  have htq : 4 * |q.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hq.2) (by norm_num)) hwidth
  have hu := coordinate_mem_Icc htp hp.1
  have hv := coordinate_mem_Icc htq hq.1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> dsimp [stripRotation, stripMap] at h₁ h₂ <;>
    linarith [hu.1, hu.2, hv.1, hv.2, hp.2.1, hp.2.2, hq.2.1, hq.2.2]

/-- The initial endpoint value determines the original strip
parameter, including zero transverse width. See M76 derivation 270. -/
theorem coordinate_eq_initial_iff {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t = t ↔ s = 0 := by
  have hL : 0 ≤ L := by linarith [abs_nonneg t]
  constructor
  · intro h
    apply (strictMonoOn_coordinate ht).injOn hs ⟨le_rfl, hL⟩
    change coordinate L s t = coordinate L 0 t
    rw [(coordinate_endpoints ht).1]
    exact h
  · rintro rfl
    exact (coordinate_endpoints ht).1

/-- The terminal endpoint value determines the original strip
parameter, including zero transverse width. See M76 derivation 270. -/
theorem coordinate_eq_terminal_iff {L s t : ℝ}
    (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    coordinate L s t = L - t ↔ s = L := by
  have hL : 0 ≤ L := by linarith [abs_nonneg t]
  constructor
  · intro h
    apply (strictMonoOn_coordinate ht).injOn hs ⟨hL, le_rfl⟩
    change coordinate L s t = coordinate L L t
    rw [(coordinate_endpoints ht).2]
    exact h
  · rintro rfl
    exact (coordinate_endpoints ht).2

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusDepth
section
set_option maxHeartbeats 1200000
/-!
# The signed transverse coordinate of the square annulus

The minimum of the four signed boundary coordinates is the
literal transverse input of the actual annulus map. Its closed
and open level bands identify the annulus and its open interior.
See Hatcher p. 7, Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The signed distance in coordinate units from the four
square sides. Negative values lie outside the central square.
See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def depth (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  min (min p.1 p.2) (min (L - p.1) (L - p.2))

/-- The signed square depth is continuous on the whole plane.
See M76 derivation 270. -/
theorem continuous_depth (L : ℝ) : Continuous (depth L) := by
  unfold depth
  fun_prop

/-- The closed square annulus is exactly its closed signed
depth band, including both boundary components. See
Hatcher p. 7 and M76 derivation 270. -/
theorem mem_squareAnnulus_iff_depth {L d : ℝ} {p : ℝ × ℝ} :
    p ∈ squareAnnulus L d ↔ depth L p ∈ Icc (-d) d := by
  constructor
  · intro hp
    rcases hp with ⟨⟨hx, hy⟩, hinner⟩
    refine ⟨le_min (le_min hx.1 hy.1)
      (le_min (by linarith [hx.2]) (by linarith [hy.2])), ?_⟩
    by_contra hn
    have h : d < depth L p := lt_of_not_ge hn
    have hcoords := lt_min_iff.mp h
    have hxy := lt_min_iff.mp hcoords.1
    have hxy' := lt_min_iff.mp hcoords.2
    exact hinner ⟨⟨hxy.1, by linarith [hxy'.1]⟩,
      ⟨hxy.2, by linarith [hxy'.2]⟩⟩
  · rintro ⟨hlow, hupp⟩
    have hcoords := le_min_iff.mp hlow
    have hxy := le_min_iff.mp hcoords.1
    have hxy' := le_min_iff.mp hcoords.2
    refine ⟨⟨⟨hxy.1, by linarith [hxy'.1]⟩,
      ⟨hxy.2, by linarith [hxy'.2]⟩⟩, ?_⟩
    intro hinner
    have h : d < depth L p := lt_min
      (lt_min hinner.1.1 hinner.2.1)
      (lt_min (by linarith [hinner.1.2]) (by linarith [hinner.2.2]))
    exact (not_lt_of_ge hupp) h

/-- Each actual quarter turn preserves signed square depth.
See M76 derivation 270. -/
theorem depth_stripRotation (L : ℝ) (i : Fin 4) (p : ℝ × ℝ) :
    depth L (stripRotation L i p) = depth L p := by
  fin_cases i <;>
    simp [depth, stripRotation, sub_sub_cancel, min_comm, min_left_comm]

/-- On the bottom strip the signed square depth is exactly
the original transverse coordinate. See M76 derivation 270. -/
theorem depth_stripMap {L s t : ℝ} (ht : 4 * |t| < L) (hs : s ∈ Icc 0 L) :
    depth L (stripMap L (s, t)) = t := by
  have hu := coordinate_mem_Icc ht hs
  have htd : t ≤ L - t := by linarith [le_abs_self t, abs_nonneg t]
  change min (min (coordinate L s t) t)
    (min (L - coordinate L s t) (L - t)) = t
  rw [min_eq_right hu.1]
  exact min_eq_left (le_min (by linarith [hu.2]) htd)

/-- The actual circle map retains its transverse input as
signed square depth, for every circle point including seams.
See Hatcher p. 7 and M76 derivation 270. -/
theorem depth_annulusMap {L t : ℝ} (hL : 0 < L) (ht : 4 * |t| < L)
    (z : AddCircle (4 * L)) : depth L (annulusMap L hL (z, t)) = t := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  let r : ℝ := AddCircle.equivIco (4 * L) 0 z
  have hr : r ∈ Icc 0 (4 * L) := by
    have h := (AddCircle.equivIco (4 * L) 0 z).property
    exact ⟨h.1, by simpa only [zero_add] using h.2.le⟩
  have hrcoe : (r : AddCircle (4 * L)) = z := AddCircle.coe_equivIco
  obtain ⟨i, s, hs, he⟩ := exists_period_block hr
  rw [← hrcoe, annulusMap_coe hL ht hr, he, wrappedStripMap_block ht hs i,
    depth_stripRotation]
  exact depth_stripMap ht hs

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusInjectivity
section
set_option maxHeartbeats 1200000
/-!
# Injectivity of the actual circle-band parametrization

Within one strip, the longitudinal coordinate is injective.
Across adjacent strips only their common endpoints can agree;
the first-last endpoints differ by exactly the actual circle
period. Opposite strips cannot meet. See Hatcher p. 7,
Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- Equal image points of rotated strips have the same
actual additive-circle longitudinal coordinate. Both
representatives of the cyclic miter are retained. See
Hatcher p. 7 and M76 derivation 270. -/
theorem stripRotation_circle_coordinate {L d : ℝ} (hwidth : 4 * d < L)
    {p q : ℝ × ℝ} (hp : p ∈ rectangle L d) (hq : q ∈ rectangle L d)
    (i j : Fin 4) (he : stripRotation L i (stripMap L p) =
      stripRotation L j (stripMap L q)) :
    ((p.1 + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)) =
      ((q.1 + (j.val : ℝ) * L : ℝ) : AddCircle (4 * L)) := by
  have ht := stripRotation_transverse_injective hwidth hp hq i j he
  have htp : 4 * |p.2| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
  have hp₀ := (coordinate_eq_initial_iff htp hp.1).mp
  have hpL := (coordinate_eq_terminal_iff htp hp.1).mp
  have hq₀ := (coordinate_eq_initial_iff htp hq.1).mp
  have hqL := (coordinate_eq_terminal_iff htp hq.1).mp
  have hsame : coordinate L p.1 p.2 = coordinate L q.1 p.2 → p.1 = q.1 :=
    (strictMonoOn_coordinate htp).injOn hp.1 hq.1
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  fin_cases i <;> fin_cases j <;> dsimp [stripRotation, stripMap] at h₁ h₂ <;>
    rw [← ht] at h₁ h₂
  · congr 1
    simpa using hsame h₁
  · have hp' := hpL h₁
    have hq' := hq₀ h₂.symm
    congr 1
    norm_num [hp', hq']
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ h₁
    have hq' := hqL (by linarith)
    simpa [hp', hq', show L + 3 * L = 4 * L by ring, AddCircle.coe_zero] using
      (AddCircle.coe_period (4 * L)).symm
  · have hp' := hp₀ h₂
    have hq' := hqL h₁.symm
    congr 1
    norm_num [hp', hq']
  · congr 1
    have h := hsame h₂
    norm_num [h]
  · have hp' := hpL h₂
    have hq' := hq₀ (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ (by linarith)
    have hq' := hqL h₂.symm
    congr 1
    norm_num [hp', hq']; ring
  · congr 1
    have h := hsame (by linarith)
    norm_num [h]
  · have hp' := hpL (by linarith)
    have hq' := hq₀ (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · have hp' := hpL (by linarith)
    have hq' := hq₀ h₁.symm
    simp [hp', hq', show L + 3 * L = 4 * L by ring]
  · exfalso
    linarith [le_abs_self p.2, abs_nonneg p.2]
  · have hp' := hp₀ (by linarith)
    have hq' := hqL (by linarith)
    congr 1
    norm_num [hp', hq']; ring
  · congr 1
    have h := hsame (by linarith)
    norm_num [h]

/-- The actual constructed annulus map is injective on the
whole circle times the prescribed closed transverse interval.
The identified interval endpoints give one source point,
not an additional image collision. See M76 derivation 270. -/
theorem injective_annulusMap {L d : ℝ} (hL : 0 < L) (hwidth : 4 * d < L) :
    Function.Injective (fun p : AddCircle (4 * L) × Icc (-d) d =>
      annulusMap L hL (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hrep (z : AddCircle (4 * L)) :
      ∃ s ∈ Icc (0 : ℝ) (4 * L), (s : AddCircle (4 * L)) = z := by
    let s := AddCircle.equivIco (4 * L) 0 z
    exact ⟨s, ⟨s.property.1, by simpa only [zero_add] using s.property.2.le⟩,
      AddCircle.coe_equivIco⟩
  intro p q he
  obtain ⟨s, hs, hsp⟩ := hrep p.1
  obtain ⟨t, ht, htq⟩ := hrep q.1
  have htp : 4 * |(p.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) hwidth
  have htq' : 4 * |(q.2 : ℝ)| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (by norm_num)) hwidth
  have hraw : wrappedStripMap L (s, p.2) = wrappedStripMap L (t, q.2) := by
    rw [← annulusMap_coe hL htp hs, ← annulusMap_coe hL htq' ht, hsp, htq]
    exact he
  obtain ⟨i, a, ha, hsval⟩ := exists_period_block hs
  obtain ⟨j, b, hb, htval⟩ := exists_period_block ht
  have hp' : (a, (p.2 : ℝ)) ∈ rectangle L d := ⟨ha, p.2.property⟩
  have hq' : (b, (q.2 : ℝ)) ∈ rectangle L d := ⟨hb, q.2.property⟩
  have hrot : stripRotation L i (stripMap L (a, p.2)) =
      stripRotation L j (stripMap L (b, q.2)) := by
    rw [← wrappedStripMap_block htp ha i, ← wrappedStripMap_block htq' hb j,
      ← hsval, ← htval]
    exact hraw
  have hcircle := stripRotation_circle_coordinate hwidth hp' hq' i j hrot
  change ((a + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)) =
    ((b + (j.val : ℝ) * L : ℝ) : AddCircle (4 * L)) at hcircle
  rw [← hsval, ← htval, hsp, htq] at hcircle
  exact Prod.ext hcircle (Subtype.ext
    (stripRotation_transverse_injective hwidth hp' hq' i j hrot))

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.SquareAnnulusHomeomorph
section
set_option maxHeartbeats 1200000
/-!
# The actual square-annulus homeomorphism

The continuous circle-band parametrization is injective and
has the exact square-annulus range. Compactness supplies its
continuous inverse, with the actual map and its fixed middle
rectangle retained. See Hatcher p. 7, Hamilton 1976, p. 66 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set Topology

namespace PLAnnularStrip

/-- The explicit four-strip circle map gives a homeomorphism
onto the literal square annulus. Zero width is allowed here;
later two-dimensional charts require positive width. See
Hatcher p. 7 and M76 derivation 270. -/
theorem exists_annulus_homeomorph {L d : ℝ}
    (hL : 0 < L) (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    ∃ e : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d,
      ∀ p, (e p : ℝ × ℝ) = annulusMap L hL (p.1, p.2) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have he := (continuous_annulusMap hd hwidth).isClosedEmbedding
    (injective_annulusMap hL hwidth)
  exact ⟨he.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_annulusMap hL hd hwidth)), fun _ => rfl⟩

/-- The actual annulus homeomorphism retains every point of
the middle rectangle where both corner corrections vanish.
This is the fixed overlap used for two crossing bands. See
Hatcher p. 7 and M76 derivation 270. -/
theorem exists_core_fixed_annulus_homeomorph {L d : ℝ}
    (hd : 0 ≤ d) (hwidth : 4 * d < L) :
    ∃ e : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d,
      (∀ p, (e p : ℝ × ℝ) = annulusMap L (by linarith) (p.1, p.2)) ∧
      ∀ (s : ℝ) (t : Icc (-d) d), 2 * |(t : ℝ)| ≤ s →
        2 * |(t : ℝ)| ≤ L - s →
        (e ((s : AddCircle (4 * L)), t) : ℝ × ℝ) = (s, (t : ℝ)) := by
  obtain ⟨e, he⟩ := exists_annulus_homeomorph (by linarith) hd hwidth
  refine ⟨e, he, ?_⟩
  intro s t hleft hright
  rw [he]
  exact annulusMap_middle (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property)
      (by norm_num)) hwidth) hleft hright

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SquareAnnulusFinitePL
section
set_option maxHeartbeats 1200000
/-!
# Finite PL formulas on a complete annular period

The four actual finite strip formulas are transported to
their closed period blocks. Their exact block identities
give a finite PL map on the entire raw period rectangle.
See Hatcher p. 7, Hudson pp. 15--19, Hamilton 1976, p. 66
and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The actual raw annular map is finite PL on one complete
period rectangle. Its two cyclic endpoints remain distinct
in this source, so no injectivity is asserted here. See
Hatcher p. 7 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_wrappedStripMap {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    FinitePiecewiseAffineOn (wrappedStripMap L) (rectangle (4 * L) d) := by
  obtain ⟨e, ⟨f, hf, he⟩, heval⟩ := exists_finitePL_strip_homeomorph hd hwidth
  have hstrip : FinitePiecewiseAffineOn (stripMap L) (rectangle L d) :=
    hf.congr fun p hp => (he ⟨p, hp⟩).symm.trans (heval ⟨p, hp⟩)
  let a (i : Fin 4) : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) ((i.val : ℝ) * L, 0)
  have hi (i : Fin 4) :
      FinitePiecewiseAffineOn (wrappedStripMap L) (a i '' rectangle L d) := by
    have h := (hstrip.postcomp (stripRotation L i)).precomp_affineEquiv (a i).symm
    rw [ContinuousAffineEquiv.symm_symm] at h
    apply h.congr
    rintro _ ⟨p, hp, rfl⟩
    simp only [Function.comp_apply, ContinuousAffineEquiv.symm_apply_apply]
    have ht : 4 * |p.2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
    change stripRotation L i (stripMap L p) =
      wrappedStripMap L ((i.val : ℝ) * L + p.1, 0 + p.2)
    simpa only [zero_add, add_zero, add_comm] using (wrappedStripMap_block ht hp.1 i).symm
  have hcover : (⋃ i, a i '' rectangle L d) = rectangle (4 * L) d := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp hp
      change ((i.val : ℝ) * L + q.1 ∈ Icc 0 (4 * L)) ∧
        0 + q.2 ∈ Icc (-d) d
      refine ⟨?_, by simpa only [zero_add] using hq.2⟩
      fin_cases i <;> norm_num <;> constructor <;> linarith [hq.1.1, hq.1.2]
    · intro hp
      obtain ⟨i, s, hs, he⟩ := exists_period_block hp.1
      apply mem_iUnion.mpr
      refine ⟨i, (s, p.2), ⟨hs, hp.2⟩, ?_⟩
      change ((i.val : ℝ) * L + s, 0 + p.2) = p
      exact Prod.ext (by linarith) (zero_add _)
  rw [← hcover]
  exact FinitePiecewiseAffineOn.iUnion hi

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.SquareAnnulusPLLift
section
set_option maxHeartbeats 1200000
/-!
# Local PL formulas for the actual annulus lift

Two consecutive finite period rectangles give an ambient
neighborhood through every cyclic seam. Translating by an
actual period covers every real representative, proving local
PL regularity of the quotient-coordinate map. See Hatcher p. 7,
Hamilton 1976, p. 66, Hudson pp. 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- Every translated full period on which the translation is
zero in the actual circle has finite PL lift formulas. See
Hatcher p. 7 and M76 derivation 270. -/
theorem finitePiecewiseAffineOn_annulusMap_period {L d c : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L)
    (hc : (c : AddCircle (4 * L)) = 0) :
    FinitePiecewiseAffineOn
      (fun p : ℝ × ℝ => annulusMap L hL ((p.1 : AddCircle (4 * L)), p.2))
      (Icc c (c + 4 * L) ×ˢ Icc (-d) d) := by
  let a : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (c, 0)
  have h := (finitePiecewiseAffineOn_wrappedStripMap hd hwidth).precomp_affineEquiv a.symm
  rw [ContinuousAffineEquiv.symm_symm] at h
  have himage : a '' rectangle (4 * L) d = Icc c (c + 4 * L) ×ˢ Icc (-d) d := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change c + q.1 ∈ Icc c (c + 4 * L) ∧ 0 + q.2 ∈ Icc (-d) d
      exact ⟨by constructor <;> linarith [hq.1.1, hq.1.2], by simpa using hq.2⟩
    · intro hp
      refine ⟨(p.1 - c, p.2), ⟨?_, hp.2⟩, ?_⟩
      · constructor <;> linarith [hp.1.1, hp.1.2]
      · change (c + (p.1 - c), 0 + p.2) = p
        exact Prod.ext (by ring) (zero_add _)
  rw [← himage]
  apply h.congr
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp_apply, ContinuousAffineEquiv.symm_apply_apply]
  change wrappedStripMap L p =
    annulusMap L hL ((((c + p.1 : ℝ) : AddCircle (4 * L))), 0 + p.2)
  rw [AddCircle.coe_add, hc, zero_add, zero_add]
  exact (annulusMap_coe hL
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2)
      (by norm_num)) hwidth) hp.1).symm

/-- Two full neighboring periods supply a finite PL formula
through their common cyclic seam. The midpoint translation
is required to be an actual circle period. See M76 derivation 270. -/
theorem finitePiecewiseAffineOn_annulusMap_twoPeriods {L d c : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L)
    (hc : (c : AddCircle (4 * L)) = 0) :
    FinitePiecewiseAffineOn
      (fun p : ℝ × ℝ => annulusMap L hL ((p.1 : AddCircle (4 * L)), p.2))
      (Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d) := by
  have hc' : ((c - 4 * L : ℝ) : AddCircle (4 * L)) = 0 := by
    rw [AddCircle.coe_sub, hc, AddCircle.coe_period, sub_zero]
  have hleft := finitePiecewiseAffineOn_annulusMap_period hL hd hwidth hc'
  rw [sub_add_cancel] at hleft
  have hright := finitePiecewiseAffineOn_annulusMap_period hL hd hwidth hc
  have h := finitePiecewiseAffineOn_union hleft hright
  rw [← union_prod, Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at h
  exact h

/-- The actual annulus map in real quotient coordinates is
locally piecewise affine throughout the entire open strip,
including every cyclic seam. See Hatcher p. 7, Hamilton p. 66
and M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_annulusMap_lift {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    LocallyPiecewiseAffineOn
      (fun p : ℝ × ℝ => annulusMap L hL ((p.1 : AddCircle (4 * L)), p.2))
      (univ ×ˢ Ioo (-d) d) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  apply LocallyPiecewiseAffineOn.locality
  intro p hp
  let r : ℝ := AddCircle.equivIco (4 * L) 0 (p.1 : AddCircle (4 * L))
  have hr : r ∈ Ico 0 (4 * L) := by
    simpa only [zero_add] using
      (AddCircle.equivIco (4 * L) 0 (p.1 : AddCircle (4 * L))).property
  have hrcoe : (r : AddCircle (4 * L)) = (p.1 : AddCircle (4 * L)) :=
    AddCircle.coe_equivIco
  let c := p.1 - r
  have hc : (c : AddCircle (4 * L)) = 0 := by
    change ((p.1 - r : ℝ) : AddCircle (4 * L)) = 0
    rw [AddCircle.coe_sub, hrcoe, sub_self]
  let S := Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d
  have hpS : p ∈ interior S := by
    change p ∈ interior (Icc (c - 4 * L) (c + 4 * L) ×ˢ Icc (-d) d)
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨by dsimp [c]; linarith [hr.1], by dsimp [c]; linarith [hr.2]⟩, hp.2⟩
  refine ⟨interior S, hpS, ?_⟩
  have hPL := finitePiecewiseAffineOn_annulusMap_twoPeriods hL hd hwidth hc
  exact hPL.locallyPiecewiseAffineOn_of_subset_interior
    ((isOpen_univ.prod isOpen_Ioo).inter isOpen_interior) inter_subset_right

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.SquareAnnulusOpenChart
section
set_option maxHeartbeats 1200000
/-!
# Actual open PL charts of the annular band

Signed depth identifies the open band image as an ambient
open subset of the plane. Restricting the compact annulus
embedding therefore gives an open embedding. Its actual
quotient-coordinate expressions are PL in both directions.
See Hatcher p. 7, Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Topology Geometry

namespace PLAnnularStrip

/-- The image of the open circle band is exactly the open
signed-depth band in the plane. See M76 derivation 270. -/
theorem range_annulusMap_open {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    range (fun p : AddCircle (4 * L) × Ioo (-d) d =>
      annulusMap L hL (p.1, p.2)) = depth L ⁻¹' Ioo (-d) d := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, rfl⟩
    change depth L (annulusMap L hL (z, t)) ∈ Ioo (-d) d
    rw [depth_annulusMap hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨t.property.1.le, t.property.2.le⟩) (by norm_num)) hwidth)]
    exact t.property
  · intro hx
    have hxs : x ∈ squareAnnulus L d :=
      mem_squareAnnulus_iff_depth.mpr ⟨hx.1.le, hx.2.le⟩
    rw [← range_annulusMap hL hd.le hwidth] at hxs
    obtain ⟨⟨z, t⟩, he⟩ := hxs
    have htval : depth L x = (t : ℝ) := by
      rw [← he]
      exact depth_annulusMap hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property)
          (by norm_num)) hwidth) z
    have htopen : (t : ℝ) ∈ Ioo (-d) d := by
      rw [← htval]
      exact hx
    exact ⟨(z, ⟨t, htopen⟩), he⟩

/-- The actual circle map restricted to the open transverse
interval is an open embedding into the plane. Miter points
are included. See Hatcher p. 7 and M76 derivation 270. -/
theorem isOpenEmbedding_annulusMap_open {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    IsOpenEmbedding (fun p : AddCircle (4 * L) × Ioo (-d) d =>
      annulusMap L hL (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have he := (continuous_annulusMap hd.le hwidth).isClosedEmbedding
    (injective_annulusMap hL hwidth)
  refine ⟨he.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)), ?_⟩
  rw [range_annulusMap_open hL hd hwidth]
  exact isOpen_Ioo.preimage (continuous_depth L)

/-- The literal annulus function supplies an open partial
homeomorphism on the full open circle band. Its actual
function is retained for chart composition. See M76 derivation 270. -/
theorem exists_annulus_openPartialHomeomorph {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = annulusMap L hL := by
  let U : Set (AddCircle (4 * L) × ℝ) := univ ×ˢ Ioo (-d) d
  let D : U ≃ₜ AddCircle (4 * L) × Ioo (-d) d :=
    (Homeomorph.Set.prod univ (Ioo (-d) d)).trans
      ((Homeomorph.Set.univ (AddCircle (4 * L))).prodCongr (Homeomorph.refl _))
  have he : IsOpenEmbedding (U.domRestrict (annulusMap L hL)) :=
    (isOpenEmbedding_annulusMap_open hL hd hwidth).comp D.isOpenEmbedding
  have hi : InjOn (annulusMap L hL) U := injOn_iff_injective.mpr he.injective
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    (continuousOn_iff_continuous_domRestrict.mpr he.continuous)
    he.isOpenMap (isOpen_univ.prod isOpen_Ioo), rfl, rfl⟩

/-- The actual annulus chart is PL in both directions in
every standard additive-circle quotient chart. The inverse
certificate comes from the checked local PL inverse theorem.
See Hatcher p. 7, Hamilton p. 66 and M76 derivation 270. -/
theorem exists_annulus_PL_openPartialHomeomorph {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = annulusMap L hL ∧
      ∀ a : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (OpenPartialHomeomorph.refl ℝ)).trans e ∈ piecewiseAffineGroupoid (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨e, heS, heval⟩ := exists_annulus_openPartialHomeomorph hL hd hwidth
  refine ⟨e, heS, heval, ?_⟩
  intro a
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  apply (mem_piecewiseAffineGroupoid_iff_forward (Q.trans e)).mpr
  have hPL := (locallyPiecewiseAffineOn_annulusMap_lift hL hd hwidth).mono
    (Q.trans e).open_source (fun p hp => by
      have h := hp.2
      rw [heS] at h
      exact ⟨mem_univ _, h.2⟩)
  apply hPL.congr
  intro p _
  change annulusMap L hL ((p.1 : AddCircle (4 * L)), p.2) = e (Q p)
  rw [heval]
  rfl

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.CenteredAnnulusMap
section
set_option maxHeartbeats 1200000
/-!
# Centering the actual fixed annulus core

A half-side translation in the circle parameter and its
matching planar translation move the fixed middle rectangle
to the origin. The centered annulus agrees exactly with the
coordinate identity on the entire prescribed central square.
See Hatcher p. 7, Hamilton 1976, p. 66 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace PLAnnularStrip

/-- The actual annulus map centered at its fixed middle
rectangle. See Hatcher p. 7 and M76 derivation 270. -/
noncomputable def centeredAnnulusMap (L : ℝ) (hL : 0 < L)
    (p : AddCircle (4 * L) × ℝ) : ℝ × ℝ :=
  let q := annulusMap L hL ((((L / 2 : ℝ) : AddCircle (4 * L)) + p.1), p.2)
  (q.1 - L / 2, q.2)

/-- The centered annular band fixes its whole central square
in actual quotient coordinates. The stronger width inequality
is used precisely to keep that square in the middle strip.
See Hatcher p. 7 and M76 derivation 270. -/
theorem centeredAnnulusMap_core {L d s t : ℝ}
    (hL : 0 < L) (hwidth : 4 * d < L) (hcore : 6 * d ≤ L)
    (hs : |s| ≤ d) (ht : |t| ≤ d) :
    centeredAnnulusMap L hL ((s : AddCircle (4 * L)), t) = (s, t) := by
  have hsmall : 4 * |t| < L :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by norm_num)) hwidth
  have hleft : 2 * |t| ≤ L / 2 + s := by
    linarith [(abs_le.mp hs).1]
  have hright : 2 * |t| ≤ L - (L / 2 + s) := by
    linarith [(abs_le.mp hs).2]
  unfold centeredAnnulusMap
  rw [← AddCircle.coe_add, annulusMap_middle hL hsmall hleft hright]
  exact Prod.ext (by dsimp; ring) rfl

/-- Centering retains local PL formulas in all real quotient
coordinates. Both translations are actual affine coordinate
changes. See M76 derivation 270. -/
theorem locallyPiecewiseAffineOn_centeredAnnulusMap_lift {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hwidth : 4 * d < L) :
    LocallyPiecewiseAffineOn
      (fun p : ℝ × ℝ => centeredAnnulusMap L hL ((p.1 : AddCircle (4 * L)), p.2))
      (univ ×ˢ Ioo (-d) d) := by
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioo (-d) d
  let A : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (L / 2, 0)
  let B : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
    ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-(L / 2), 0)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hA := locallyPiecewiseAffineOn_affine A.toContinuousAffineMap hU
  have hcomp := (locallyPiecewiseAffineOn_annulusMap_lift hL hd hwidth).comp hA
  have hsource : U ⊆ U ∩ A ⁻¹' U := by
    intro p hp
    refine ⟨hp, mem_univ _, ?_⟩
    change 0 + p.2 ∈ Ioo (-d) d
    simpa only [zero_add] using hp.2
  have hcomp' := hcomp.mono hU hsource
  have hB := locallyPiecewiseAffineOn_affine B.toContinuousAffineMap isOpen_univ
  have hfinal := (hB.comp hcomp').mono hU (fun p hp => ⟨hp, mem_univ _⟩)
  apply hfinal.congr
  intro p _
  change (-(L / 2) +
      (annulusMap L hL ((((L / 2 + p.1 : ℝ) : AddCircle (4 * L))), 0 + p.2)).1,
      0 + (annulusMap L hL ((((L / 2 + p.1 : ℝ) : AddCircle (4 * L))), 0 + p.2)).2) = _
  simp only [AddCircle.coe_add, zero_add, add_zero, centeredAnnulusMap,
    sub_eq_add_neg, add_comm]

end PLAnnularStrip
end
