-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.WellFounded
import Mathlib.Tactic
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Hausdorff
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL016
import MyMathProject.TopologyPilot.HKPL017
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL029

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalPLSuccessor
section
/-!
# Actual relative covering steps over the original manifold

Lift the whole original source through the actual covering map, choose
its actual open deformation neighborhood, and compose the retained
projection with that cover and open inclusion. Full inverse coordinate
identities keep the original region and whole boundary available.
See Hatcher's 3-manifold notes, pp. 45--46, and Dehn derivation 009.
-/

set_option autoImplicit false

universe u v w z a

open Set Topology Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- An actual double-cover step retains the original projection and
complete source, target and inverse coordinate domains. These are
constructed by the theorem below. See Dehn derivation 009. -/
structure Step (s t : Stage e S f r C) where
  Cover : Type w
  [topology : TopologicalSpace Cover]
  [t2 : T2Space Cover]
  [connected : ConnectedSpace Cover]
  projection : C(Cover, s.Carrier)
  covering : IsCoveringMap projection
  two : ∀ x, (projection ⁻¹' {x}).ncard = 2
  inclusion : C(t.Carrier, Cover)
  openEmbedding : IsOpenEmbedding inclusion
  source_eq : ∀ x ∈ S.space,
    projection (inclusion (t.sourceMap x)) = s.sourceMap x
  original_eq : ∀ x, t.projection x = s.projection (projection (inclusion x))
  chartIndex : t.Index → s.Index
  chart_target : ∀ k, (t.charts k).target ⊆ (s.charts (chartIndex k)).target
  chart_forward : ∀ k, (t.charts k : t.Carrier → E) =
    (s.charts (chartIndex k)) ∘ projection ∘ inclusion
  chart_inverse : ∀ k, EqOn
    ((projection ∘ inclusion) ∘ (t.charts k).symm)
    (s.charts (chartIndex k)).symm (t.charts k).target

attribute [instance] Step.topology Step.t2 Step.connected

/-- The actual inverse coordinates include the complete source
condition on each step. See Dehn derivations 008--009. -/
theorem Step.chart_source {s t : Stage e S f r C} (step : Step s t) (k : t.Index) :
    MapsTo (step.projection ∘ step.inclusion) (t.charts k).source
      (s.charts (step.chartIndex k)).source := by
  intro x hx
  have hz := (t.charts k).map_source hx
  have hi := step.chart_inverse k hz
  have he := (s.charts (step.chartIndex k)).map_target (step.chart_target k hz)
  change step.projection (step.inclusion ((t.charts k).symm (t.charts k x))) =
    (s.charts (step.chartIndex k)).symm (t.charts k x) at hi
  rw [(t.charts k).left_inv hx] at hi
  change step.projection (step.inclusion x) ∈ (s.charts (step.chartIndex k)).source
  exact hi.symm ▸ he

/-- A finite chain keeps every actual covering and open-inclusion map.
See Hatcher pp. 45--48 and Dehn derivation 009. -/
def Reaches (s t : Stage e S f r C) : Prop :=
  Relation.ReflTransGen (fun a b => Nonempty (Step a b)) s t

/-- Every actual connected Hausdorff double cover constructs the next
relative stage with the same original projection and boundary data.
The only normalization uses the transported covering topology.
See Hatcher pp. 45--46 and Dehn derivation 009. -/
theorem exists_step_of_two_sheet_cover [FiniteDimensional ℝ U]
    (s : Stage e S f r C) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    (v0 : S.space) (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target)
    {Y : Type a} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
    {p : Y → s.Carrier} (hp : IsCoveringMap p)
    (htwo : ∀ x, (p ⁻¹' {x}).ncard = 2) :
    ∃ t : Stage e S f r C, Nonempty (Step s t) := by
  obtain ⟨top, _, _, hT2, hconn, hcover, htwo'⟩ := hp.exists_two_sheet_model htwo
  let : TopologicalSpace (s.Carrier × Fin 2) := top
  let : T2Space (s.Carrier × Fin 2) := hT2
  let : ConnectedSpace (s.Carrier × Fin 2) := hconn
  let p' : s.Carrier × Fin 2 → s.Carrier := Prod.fst
  let P : C(s.Carrier × Fin 2, s.Carrier) := ⟨p', hcover.continuous⟩
  let Q : C(s.Carrier × Fin 2, M) := s.projection.comp P
  obtain ⟨c, hccover, hccenter, _, hctarget, hcval, hcinv, hccompat⟩ :=
    hcover.isLocalHomeomorph.exists_piecewiseAffine_coordinate_cover_over
      s.charts s.cover s.compatible
  let := ChartedSpace.ofChartCover c hccover
  let : LocallyCompactSpace (s.Carrier × Fin 2) :=
    ChartedSpace.locallyCompactSpace E (s.Carrier × Fin 2)
  obtain ⟨g, _, hpg, hg⟩ := hcover.exists_polyhedralPL_lift c
    (fun i x => (hccenter i x).mpr)
    (fun k x _ => congrFun (hcval k) x) S hS s.sourcePL
    v0 (s.sourceMap v0, 0) rfl
  have hrUp : ∀ k, LocallyPiecewiseAffineOn ((r ∘ Q) ∘ (c k).symm) (c k).target := by
    intro k
    apply ((s.cutPL hrPL k.1).mono (c k).open_target (hctarget k)).congr
    intro y hy
    exact congrArg (r ∘ s.projection) (hcinv k hy).symm
  obtain ⟨z, _, _, _, _, _, _, _, hlevel⟩ :=
    OpenPartialHomeomorph.exists_polyhedral_image_open_cut_deformation c hccompat hccover
      S hS hg isOpen_univ (fun _ _ => mem_univ _) (hr.comp Q.continuous) hrUp
  obtain ⟨_, hO, hAO, _, _, a, H, ha, hpos, hzero, _⟩ :=
    hlevel (1 / 2) (by norm_num) (by norm_num)
  let O : Set (s.Carrier × Fin 2) := {x | (1 : ℝ) / 2 < z x}
  have hA : IsPathConnected (g '' S.space) := by
    simpa only [range_domRestrict] using isPathConnected_range hg.continuousOn.domRestrict
  have hpath : PathConnectedSpace O := by
    apply H.toHomotopy.pathConnectedSpace_of_range
    rw [ha]
    exact hA.preimage_coe hAO
  let : LocallyCompactSpace O := hO.locallyCompactSpace
  let : PathConnectedSpace O := hpath
  obtain ⟨d, g', hdcover, hdcompat, hdtarget, hdval, hdinv, hg', hgf, himage⟩ :=
    hg.exists_open_restriction hccover hccompat S hS v0 hO
      (fun x hx => hAO (mem_image_of_mem g hx))
  let j : C(O, s.Carrier × Fin 2) := ⟨Subtype.val, continuous_subtype_val⟩
  let q : C(O, M) := Q.comp j
  have hinv (k) : EqOn ((P ∘ j) ∘ (d k).symm)
      (s.charts k.1.1).symm (d k).target := by
    intro y hy
    exact (congrArg p' (hdinv k hy)).trans (hcinv k.1 (hdtarget k hy))
  have htarget (k) : (d k).target ⊆ (s.charts k.1.1).target :=
    (hdtarget k).trans (hctarget k.1)
  let H' : (ContinuousMap.id O).HomotopyRel a (g' '' S.space) :=
    { H.toHomotopy with prop' := fun t _ hx => H.eq_fst t (himage.subset hx) }
  let t : Stage e S f r C :=
    { Carrier := O
      Index := (s.Index × (s.Carrier × Fin 2)) × O
      charts := d
      cover := hdcover
      compatible := hdcompat
      projection := q
      projectionLocal := s.projectionLocal.comp
        (hcover.isLocalHomeomorph.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      projection_mem := fun x => s.projection_mem (p' x)
      chartIndex := fun k => s.chartIndex k.1.1
      chart_target := fun k => (htarget k).trans (s.chart_target k.1.1)
      chart_forward := by
        intro k
        rw [hdval k, hcval k.1, s.chart_forward k.1.1]
        rfl
      chart_inverse := by
        intro k y hy
        exact (congrArg s.projection (hinv k hy)).trans
          (s.chart_inverse k.1.1 (htarget k hy))
      sourceMap := g'
      sourcePL := hg'
      source_eq := fun x hx =>
        (congrArg s.projection ((congrArg p' (hgf hx)).trans (hpg hx))).trans
          (s.source_eq x hx)
      endpoint := a
      deformation := H'
      endpoint_range := ha.trans himage.symm
      nonneg_preserved := hpos
      zero_preserved := hzero }
  refine ⟨t, ⟨{
    Cover := s.Carrier × Fin 2
    projection := P
    covering := hcover
    two := htwo'
    inclusion := j
    openEmbedding := hO.isOpenEmbedding_subtypeVal
    source_eq := fun _ hx => (congrArg p' (hgf hx)).trans (hpg hx)
    original_eq := fun _ => rfl
    chartIndex := fun k => k.1.1
    chart_target := htarget
    chart_forward := ?_
    chart_inverse := hinv }⟩⟩
  intro k
  rw [hdval k, hcval k.1]
  rfl

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.InitialOriginalPLTower
section
/-!
# Initialize the relative tower from the original PL map

The original halfspace charts construct the cut. The original compact
image constructs the fixed graph coordinates and their injective compact
model. Its actual first open stage is then constructed inside that model.
See Hatcher's 3-manifold notes, pp. 45--46, Hudson pp. 12--17, and
Dehn derivation 009. No stage or finite marking is an input.
-/

set_option autoImplicit false

open Set Topology Geometry

namespace Geometry.OriginalPLTower

variable {U E M ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M]

/-- The complete original finite PL image constructs its defining cut,
fixed finite graph coordinates and actual initial stage. All coordinate
and region data remain the original ones. See Dehn derivation 009. -/
theorem exists_original_graph_stage
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [PathConnectedSpace S.space]
    {f : U → M} (hf : PolyhedralPLInCharts e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M) (s : Finset (f '' S.space))
      (q : M → (s → ℝ × E)) (C : Set M) (t : Stage e S f r C),
      IsOpen W ∧ IsCompact C ∧ f '' S.space ⊆ interior C ∧ C ⊆ W ∧
      Continuous r ∧
      (∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) ∧
      Continuous q ∧
      (∀ i, LocallyPiecewiseAffineOn (q ∘ (e i).symm) (e i).target) ∧
      InjOn q C ∧ FinitePiecewiseAffineOn (q ∘ f) S.space ∧
      IsOpenEmbedding t.projection ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  have hA : IsCompact (f '' S.space) :=
    (S.isCompact_space_of_finite hS).image_of_continuousOn hf.continuousOn
  have hAR : f '' S.space ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfR hx
  obtain ⟨r, W, hW, hAW, hr, hrPL, hcut⟩ :=
    OpenPartialHomeomorph.exists_PL_defining_cut_near_compact e hcompat hcover hA hAR
      hboundary
  obtain ⟨s, q, C, _, H, hC, hAC, hCW, _, hq, hqPL, hHq, _⟩ :=
    OpenPartialHomeomorph.exists_compact_PL_neighborhood_model e hcompat hcover hA hW hAW
  have hqinj : InjOn q C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHq ⟨x, hx⟩).trans (hxy.trans (hHq ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  have hF : FinitePiecewiseAffineOn (q ∘ f) S.space :=
    hf.finitePiecewiseAffineOn_comp S hS hqPL
  obtain ⟨t, ht⟩ := exists_initial_stage hcompat hcover hS hf v0 hAC hr hrPL
  exact ⟨r, W, s, q, C, t, hW, hC, hAC, hCW, hr, hrPL,
    hq, hqPL, hqinj, hF, ht, hcut⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.LocallyInjectiveFiberDescent
section
/-!

# Original fiber values under locally injective projections

Locally injective projections compose, and a continuous lift
descends through a quotient map with preconnected fibers.
This retains original source values after restricting covering
stages to new neighborhoods. See Hatcher, Theorem 3.1, p. 45
and the fixed finite marking argument in M76 derivation 270.
-/

set_option autoImplicit false

open Set Topology

namespace IsLocallyInjective

/-- Locally injective maps compose when the inner map is
continuous. This retains local injectivity of the projection
to the original tower coordinates. See Hatcher Theorem 3.1,
p. 45 and M76 derivation 270. -/
theorem comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {p : B → C} {q : A → B} (hp : IsLocallyInjective p) (hq : IsLocallyInjective q)
    (hcont : Continuous q) : IsLocallyInjective (p ∘ q) := by
  intro x
  obtain ⟨U, hU, hxU, hinjU⟩ := hp (q x)
  obtain ⟨W, hW, hxW, hinjW⟩ := hq x
  refine ⟨W ∩ q ⁻¹' U, hW.inter (hU.preimage hcont), ⟨hxW, hxU⟩, ?_⟩
  intro a ha b hb heq
  exact hinjW ha.1 hb.1 (hinjU ha.2 hb.2 heq)

/-- A continuous map descends through a quotient with
preconnected fibers if its locally injective projection does.
Hausdorffness makes the equality locus closed, and local
injectivity makes it open. The factor retains every original
value and exact range. See Hatcher Theorem 3.1, p. 45 and
M76 derivation 270. -/
theorem exists_factorization_of_preconnected_fibers
    {A B E X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [T2Space E]
    {p : E → X} (hp : IsLocallyInjective p)
    (a : C(A, B)) (ha : IsQuotientMap a)
    (hfiber : ∀ b, IsPreconnected (a ⁻¹' {b}))
    (q : B → X) (g : C(A, E)) (hg : ∀ u, p (g u) = q (a u)) :
    ∃ k : C(B, E), (∀ v, p (k v) = q v) ∧
      (∀ u, k (a u) = g u) ∧ range k = range g := by
  classical
  choose r hr using ha.surjective
  have hconst {u v : A} (huv : a u = a v) : g u = g v := by
    apply (T2Space.isSeparatedMap p).constOn_of_comp hp (hfiber (a u))
      g.continuous.continuousOn _ (show u ∈ a ⁻¹' {a u} from rfl)
      (show v ∈ a ⁻¹' {a u} from huv.symm)
    intro x hx y hy
    change a x = a u at hx
    change a y = a u at hy
    exact (hg x).trans ((congrArg q (hx.trans hy.symm)).trans (hg y).symm)
  let kfun : B → E := fun b => g (r b)
  have hkg (u : A) : kfun (a u) = g u := hconst (hr (a u))
  have hkcont : Continuous kfun := ha.continuous_iff.mpr
    (g.continuous.congr (fun u => (hkg u).symm))
  let k : C(B, E) := ⟨kfun, hkcont⟩
  refine ⟨k, fun v => (hg (r v)).trans (congrArg q (hr v)), hkg, ?_⟩
  ext e
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := ha.surjective v
    exact ⟨u, (hkg u).symm.trans (congrArg k hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨a u, hkg u⟩

end IsLocallyInjective
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.CompactAffineImageLiftFactorization
section
/-!

# Factoring original compact affine cell lifts

Every lift of a compact convex affine cell through a locally
injective Hausdorff projection factors through the exact
original affine image. Original source values and the whole
range are retained, including collapsed and empty cells.
See Hatcher, Theorem 3.1, p. 45 and the fixed finite marking
argument in M76 derivation 270.
-/

set_option autoImplicit false

open Set Topology

namespace IsLocallyInjective

/-- A continuous lift of an actual compact convex affine cell
factors through its unchanged affine image. Convex fibers give
constancy and the compact image quotient gives continuity.
The projection need only be locally injective. See Hatcher
Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_compact_affine_image_factorization
    {U V E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace E] [T2Space E]
    {p : E → V} (hp : IsLocallyInjective p)
    {s : Set U} (hs : IsCompact s) (hsconv : Convex ℝ s)
    (F : U →ᴬ[ℝ] V) (g : C(s, E)) (hg : ∀ u, p (g u) = F u) :
    ∃ k : C(F '' s, E), (∀ v, p (k v) = (v : V)) ∧
      (∀ u : s, k ⟨F u, ⟨u, u.property, rfl⟩⟩ = g u) ∧ range k = range g := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let a : C(s, F '' s) :=
    ⟨fun u => ⟨F u, ⟨u, u.property, rfl⟩⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hasurj : Function.Surjective a := by
    rintro ⟨v, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hquot : IsQuotientMap a := .of_surjective_continuous hasurj a.continuous
  have hfiber (v : F '' s) : IsPreconnected (a ⁻¹' {v}) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have heq : ((↑) : s → U) '' (a ⁻¹' {v}) = s ∩ F ⁻¹' {(v : V)} := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.property, congrArg Subtype.val (show a z = v from hz)⟩
      · rintro ⟨hu, hFu⟩
        exact ⟨⟨u, hu⟩, Subtype.ext hFu, rfl⟩
    rw [heq]
    exact (hsconv.inter ((convex_singleton (v : V)).affine_preimage F.toAffineMap)).isPreconnected
  exact hp.exists_factorization_of_preconnected_fibers a hquot hfiber
    (fun v : F '' s => (v : V)) g hg

end IsLocallyInjective
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.LocallyInjectiveConvexOverlap
section
/-!

# Unchanged convex intersections under locally injective projections

Two convex-cell lifts through a Hausdorff locally injective
projection agree on their full original intersection as soon
as they meet. This applies to restricted covering towers,
whose composite projection need no longer be a covering.
See Hatcher, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace IsLocallyInjective

/-- Meeting convex-cell lifts through a locally injective
Hausdorff projection agree on all original common coordinates.
Their exact image intersection is the range of this common
restriction. See Hatcher Theorem 3.1, p. 45 and derivation 270. -/
theorem convex_cell_overlap
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace E] [T2Space E]
    {p : E → V} (hp : IsLocallyInjective p)
    {s t : Set V} (hs : Convex ℝ s) (ht : Convex ℝ t)
    (f : C(s, E)) (g : C(t, E))
    (hf : ∀ a, p (f a) = (a : V)) (hg : ∀ a, p (g a) = (a : V))
    (hmeet : (range f ∩ range g).Nonempty) :
    (∀ a : (s ∩ t : Set V), f ⟨a, a.property.1⟩ = g ⟨a, a.property.2⟩) ∧
      range f ∩ range g = range (fun a : (s ∩ t : Set V) => f ⟨a, a.property.1⟩) := by
  let fs : (s ∩ t : Set V) → E := fun a => f ⟨a, a.property.1⟩
  let gt : (s ∩ t : Set V) → E := fun a => g ⟨a, a.property.2⟩
  have hfs : Continuous fs := f.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hgt : Continuous gt := g.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hcoord (a : s) (b : t) (hab : f a = g b) : (a : V) = b :=
    (hf a).symm.trans ((congrArg p hab).trans (hg b))
  obtain ⟨y, ⟨a, hay⟩, ⟨b, hby⟩⟩ := hmeet
  have hab : f a = g b := hay.trans hby.symm
  have he := hcoord a b hab
  let a0 : (s ∩ t : Set V) := ⟨a, a.property, he.symm ▸ b.property⟩
  have hbase : fs a0 = gt a0 := by
    have hb : (⟨(a : V), he.symm ▸ b.property⟩ : t) = b := Subtype.ext he
    change f a = g ⟨(a : V), he.symm ▸ b.property⟩
    rw [hb]
    exact hab
  let : PreconnectedSpace (s ∩ t : Set V) :=
    isPreconnected_iff_preconnectedSpace.mp (hs.inter ht).isPreconnected
  have hproj : p ∘ fs = p ∘ gt := by
    funext x
    exact (hf ⟨x, x.property.1⟩).trans (hg ⟨x, x.property.2⟩).symm
  have heq : fs = gt :=
    (T2Space.isSeparatedMap p).eq_of_comp_eq hp hfs hgt hproj a0 hbase
  refine ⟨fun x => congrFun heq x, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨u, huz⟩, ⟨v, hvz⟩⟩
    have huv := hcoord u v (huz.trans hvz.symm)
    exact ⟨⟨u, u.property, huv.symm ▸ v.property⟩, huz⟩
  · rintro ⟨x, hxz⟩
    refine ⟨⟨⟨x, x.property.1⟩, hxz⟩, ⟨⟨x, x.property.2⟩, ?_⟩⟩
    exact (congrFun heq x).symm.trans hxz

end IsLocallyInjective
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineCellLiftMarks
section
/-!

# One original finite marking for all affine-cell lifts

Choose a source preimage on each side of every nonempty
pairwise intersection of the initial affine cell images.
The resulting finite source set is chosen before every
later Hausdorff locally injective lift. Every deck-image
collision then occurs on these same original marks.
See Hatcher, Theorem 3.1, p. 45 and the reviewed fixed
finite marking refinement in M76 derivation 270.
-/

set_option autoImplicit false

universe w

open Set Topology

namespace Geometry

/-- A finite compact convex affine cell cover admits one
finite set of original source marks detecting deck-image
collisions for every later locally injective Hausdorff lift.
The marks are chosen before the lift space, projection,
lift and deck map. See Hatcher Theorem 3.1, p. 45 and
the fixed finite marking refinement in M76 derivation 270. -/
theorem exists_finite_marks_for_affine_cell_lifts
    {U V ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    (D : Set U) (C : ι → Set U) (hcompact : ∀ i, IsCompact (C i))
    (hconvex : ∀ i, Convex ℝ (C i)) (hcover : D = ⋃ i, C i)
    (F : U → V) (A : ι → U →ᴬ[ℝ] V) (hF : ∀ i, EqOn F (A i) (C i)) :
    ∃ S : Set D, S.Finite ∧
      ∀ (E : Type w) [TopologicalSpace E] [T2Space E]
        (p : E → V), IsLocallyInjective p →
        ∀ (g : C(D, E)), (∀ u, p (g u) = F u) →
        ∀ (T : E ≃ₜ E), (∀ e, p (T e) = p e) → (∀ e, T e ≠ e) →
        (range g ∩ T '' range g).Nonempty →
        ∃ a ∈ S, ∃ b ∈ S, g a = T (g b) ∧ g a ≠ g b := by
  classical
  have hCD (i : ι) : C i ⊆ D := by
    intro x hx
    rw [hcover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  let J := {ij : ι × ι // (A ij.1 '' C ij.1 ∩ A ij.2 '' C ij.2).Nonempty}
  have hchoose (j : J) : ∃ u v : D,
      (u : U) ∈ C j.val.1 ∧ (v : U) ∈ C j.val.2 ∧ A j.val.1 u = A j.val.2 v := by
    obtain ⟨x, ⟨u, hu, hux⟩, v, hv, hvx⟩ := j.property
    exact ⟨⟨u, hCD _ hu⟩, ⟨v, hCD _ hv⟩, hu, hv, hux.trans hvx.symm⟩
  choose sampleA sampleB hsample using hchoose
  let S : Set D := range sampleA ∪ range sampleB
  refine ⟨S, (finite_range sampleA).union (finite_range sampleB), ?_⟩
  intro E instE instT2 p hp g hg T hTp hTne hmeet
  let gi (i : ι) : C(C i, E) :=
    ⟨fun u => g ⟨u, hCD i u.property⟩,
      g.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hfactor (i : ι) : ∃ k : C(A i '' C i, E),
      (∀ v, p (k v) = (v : V)) ∧
      (∀ u : C i, k ⟨A i u, ⟨u, u.property, rfl⟩⟩ = gi i u) ∧ range k = range (gi i) :=
    hp.exists_compact_affine_image_factorization (hcompact i) (hconvex i) (A i) (gi i)
      (fun u => (hg ⟨u, hCD i u.property⟩).trans (hF i u.property))
  choose k hk using hfactor
  have hkvalue (i : ι) (u : D) (hu : (u : U) ∈ C i) :
      k i ⟨A i u, ⟨u, hu, rfl⟩⟩ = g u := (hk i).2.1 ⟨u, hu⟩
  obtain ⟨z, ⟨x, hxz⟩, y, ⟨y0, hy0⟩, hyz⟩ := hmeet
  have hxy : g x = T (g y0) := hxz.trans (hyz.symm.trans (congrArg T hy0).symm)
  have hxD : (x : U) ∈ ⋃ i, C i := hcover.subset x.property
  have hyD : (y0 : U) ∈ ⋃ i, C i := hcover.subset y0.property
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
  let xi : A i '' C i := ⟨A i x, ⟨x, hxi, rfl⟩⟩
  let yj : A j '' C j := ⟨A j y0, ⟨y0, hyj, rfl⟩⟩
  have hkxi : k i xi = g x := hkvalue i x hxi
  have hkyj : k j yj = g y0 := hkvalue j y0 hyj
  let Tkj : C(A j '' C j, E) :=
    ⟨fun v => T (k j v), T.continuous.comp (k j).continuous⟩
  have hkmeet : (range (k i) ∩ range Tkj).Nonempty :=
    ⟨g x, ⟨xi, hkxi⟩, ⟨yj, (congrArg T hkyj).trans hxy.symm⟩⟩
  obtain ⟨hagree, hrange⟩ := hp.convex_cell_overlap
    (Convex.affine_image (A i).toAffineMap (hconvex i))
    (Convex.affine_image (A j).toAffineMap (hconvex j))
    (k i) Tkj (hk i).1 (fun v => (hTp (k j v)).trans ((hk j).1 v)) hkmeet
  obtain ⟨e, he⟩ := hkmeet
  rw [hrange] at he
  obtain ⟨common, _⟩ := he
  let pair : J := ⟨(i, j), ⟨common, common.property⟩⟩
  let a : D := sampleA pair
  let b : D := sampleB pair
  have ha : (a : U) ∈ C i := (hsample pair).1
  have hb : (b : U) ∈ C j := (hsample pair).2.1
  have habcoord : A i a = A j b := (hsample pair).2.2
  let av : A i '' C i := ⟨A i a, ⟨a, ha, rfl⟩⟩
  let bv : A j '' C j := ⟨A j b, ⟨b, hb, rfl⟩⟩
  have havj : A i a ∈ A j '' C j := ⟨b, hb, habcoord.symm⟩
  let c : (A i '' C i ∩ A j '' C j : Set V) := ⟨A i a, av.property, havj⟩
  have hcommon := hagree c
  change k i av = T (k j ⟨A i a, havj⟩) at hcommon
  have heqv : (⟨A i a, havj⟩ : A j '' C j) = bv := Subtype.ext habcoord
  rw [heqv] at hcommon
  have hab : g a = T (g b) := (hkvalue i a ha).symm.trans
    (hcommon.trans (congrArg T (hkvalue j b hb)))
  refine ⟨a, Or.inl ⟨pair, rfl⟩, b, Or.inr ⟨pair, rfl⟩, hab, ?_⟩
  exact fun heq => hTne (g b) (hab.symm.trans heq)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.TwoSheetCoverInvolution
section
/-!

# The actual involution of a two-sheet covering

The unique other point of every literal two-point fiber
defines a fixed-point-free involution. Each original evenly
covered neighborhood makes that same map a continuous fiber
permutation, so it is an actual global deck homeomorphism.
See Hatcher, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace IsCoveringMap

/-- Every actual covering with two-point fibers has a
fixed-point-free involutive homeomorphism preserving its
projection. The map is constructed from the unique other
point of each fiber. No connectedness or covering existence
is inferred. See Hatcher Theorem 3.1, p. 45 and derivation 270. -/
theorem exists_two_sheet_involution
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p)
    (hcard : ∀ x : X, (p ⁻¹' {x}).ncard = 2) :
    ∃ T : E ≃ₜ E, (∀ e, p (T e) = p e) ∧
      (∀ e, T (T e) = e) ∧ ∀ e, T e ≠ e := by
  classical
  have hother (e : E) : ∃! d : E, p d = p e ∧ d ≠ e := by
    obtain ⟨a, b, hab, hfiber⟩ := ncard_eq_two.mp (hcard (p e))
    have ha : p a = p e := by
      have h : a ∈ p ⁻¹' {p e} := hfiber.symm ▸ (by simp)
      exact h
    have hb : p b = p e := by
      have h : b ∈ p ⁻¹' {p e} := hfiber.symm ▸ (by simp)
      exact h
    have he : e = a ∨ e = b := by
      have h : e ∈ ({a, b} : Set E) := hfiber ▸ (show e ∈ p ⁻¹' {p e} from rfl)
      simpa only [mem_insert_iff, mem_singleton_iff] using h
    have hmem (d : E) (hd : p d = p e) : d = a ∨ d = b := by
      have h : d ∈ ({a, b} : Set E) := hfiber ▸ (show d ∈ p ⁻¹' {p e} from hd)
      simpa only [mem_insert_iff, mem_singleton_iff] using h
    rcases he with he | he
    · refine ⟨b, ⟨hb, fun h => hab ((h.trans he).symm)⟩, ?_⟩
      intro d hd
      rcases hmem d hd.1 with hda | hdb
      · exact (hd.2 (hda.trans he.symm)).elim
      · exact hdb
    · refine ⟨a, ⟨ha, fun h => hab (h.trans he)⟩, ?_⟩
      intro d hd
      rcases hmem d hd.1 with hda | hdb
      · exact hda
      · exact (hd.2 (hdb.trans he.symm)).elim
  choose tau hspec huniq using hother
  have hinv (e : E) : tau (tau e) = e :=
    (huniq (tau e) e ⟨(hspec e).1.symm, (hspec e).2.symm⟩).symm
  have hcont : Continuous tau := by
    apply continuous_iff_continuousAt.mpr
    intro e
    obtain ⟨hdisc, U, heU, _, hpU, H, hH⟩ := hp (p e)
    let B := p ⁻¹' {p e}
    let : DiscreteTopology B := hdisc
    let tauB : B → B := fun b => ⟨tau b, (hspec (b : E)).1.trans b.property⟩
    have hBcont : Continuous tauB := continuous_of_discreteTopology
    let F : p ⁻¹' U → p ⁻¹' U := fun y => H.symm ((H y).1, tauB (H y).2)
    have hFcont : Continuous (fun y : p ⁻¹' U => (F y : E)) :=
      continuous_subtype_val.comp (H.symm.continuous.comp
        ((continuous_fst.prodMk (hBcont.comp continuous_snd)).comp H.continuous))
    have hHF (y : p ⁻¹' U) : H (F y) = ((H y).1, tauB (H y).2) :=
      H.apply_symm_apply _
    have hFp (y : p ⁻¹' U) : p (F y) = p y := by
      calc
        p (F y) = (H (F y)).1.1 := (hH (F y)).symm
        _ = (H y).1.1 := congrArg (fun z => z.1.1) (hHF y)
        _ = p y := hH y
    have hFne (y : p ⁻¹' U) : (F y : E) ≠ y := by
      intro heq
      have hy : F y = y := Subtype.ext heq
      have htag : tauB (H y).2 = (H y).2 := by
        simpa only [hHF y] using congrArg (fun z => (H z).2) hy
      exact (hspec ((H y).2 : E)).2 (congrArg Subtype.val htag)
    have hFtau (y : p ⁻¹' U) : (F y : E) = tau y :=
      huniq (y : E) (F y) ⟨hFp y, hFne y⟩
    have hlocal : Continuous (fun y : p ⁻¹' U => tau (y : E)) := hFcont.congr hFtau
    have hOn : ContinuousOn tau (p ⁻¹' U) :=
      continuousOn_iff_continuous_domRestrict.mpr hlocal
    exact hOn.continuousAt (hpU.mem_nhds heU)
  let T : E ≃ₜ E :=
    { toFun := tau
      invFun := tau
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }
  exact ⟨T, fun e => (hspec e).1, hinv, fun e => (hspec e).2⟩

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.TwoSheetLiftImageCollision
section
/-!

# Actual collisions in a connected two-sheet lifted image

The full inverse image of a compact strong deformation
retract is the union of one lifted image and its actual
deck translate. Connectedness forces these compact closed
sets to meet, giving distinct lifted points with the same
original projection. No vertex or simplex collision is
inferred here. See Hatcher, Theorem 3.1, p. 45 and M76
derivation 270.
-/

set_option autoImplicit false

open Set

namespace IsCoveringMap

/-- A compact nonempty lifted image in a connected two-sheet
cover meets its actual deck translate whenever the original
image is a strong deformation retract. The exact full-preimage
union and an actual pair of distinct lifted points are retained.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_two_sheet_lift_image_collision
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [CompactSpace A] [Nonempty A] [T2Space E] [ConnectedSpace E]
    {p : E → X} (hp : IsCoveringMap p)
    (hcard : ∀ x : X, (p ⁻¹' {x}).ncard = 2)
    (f : C(A, X)) (g : C(A, E)) (hg : ∀ a, p (g a) = f a)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r (range f))
    (hr : ∀ x, r x ∈ range f) :
    ∃ T : E ≃ₜ E, (∀ e, p (T e) = p e) ∧
      (∀ e, T (T e) = e) ∧ (∀ e, T e ≠ e) ∧
      p ⁻¹' range f = range g ∪ T '' range g ∧
      ∃ a b : A, g a = T (g b) ∧ g a ≠ g b ∧ f a = f b := by
  classical
  obtain ⟨T, hTp, hTT, hTne⟩ := hp.exists_two_sheet_involution hcard
  have hfiber (e : E) : p ⁻¹' {p e} = {e, T e} := by
    have hsub : ({e, T e} : Set E) ⊆ p ⁻¹' {p e} := by
      intro y hy
      rcases mem_insert_iff.mp hy with hye | hyT
      · exact congrArg p hye
      · exact (congrArg p (mem_singleton_iff.mp hyT)).trans (hTp e)
    have hfinite : (p ⁻¹' {p e}).Finite := finite_of_ncard_pos (by rw [hcard]; norm_num)
    have hle : (p ⁻¹' {p e}).ncard ≤ ({e, T e} : Set E).ncard := by
      rw [hcard, ncard_pair (hTne e).symm]
    exact (eq_of_subset_of_ncard_le hsub hle hfinite).symm
  have hfull : p ⁻¹' range f = range g ∪ T '' range g := by
    ext e
    constructor
    · rintro ⟨a, ha⟩
      have he : e ∈ p ⁻¹' {p (g a)} := ha.symm.trans (hg a).symm
      rw [hfiber] at he
      rcases mem_insert_iff.mp he with he | he
      · exact Or.inl ⟨a, he.symm⟩
      · exact Or.inr ⟨g a, mem_range_self a, (mem_singleton_iff.mp he).symm⟩
    · rintro (⟨a, rfl⟩ | ⟨y, ⟨a, rfl⟩, rfl⟩)
      · exact ⟨a, (hg a).symm⟩
      · exact ⟨a, ((hTp (g a)).trans (hg a)).symm⟩
  have hconn := hp.isConnected_preimage_of_deformation H hr
  have hclosed : IsClosed (range g) := (isCompact_range g.continuous).isClosed
  have hclosedT : IsClosed (T '' range g) :=
    ((isCompact_range g.continuous).image T.continuous).isClosed
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hleft : (p ⁻¹' range f ∩ range g).Nonempty :=
    ⟨g a0, ⟨a0, (hg a0).symm⟩, mem_range_self a0⟩
  have hright : (p ⁻¹' range f ∩ T '' range g).Nonempty :=
    ⟨T (g a0), ⟨a0, ((hTp (g a0)).trans (hg a0)).symm⟩,
      ⟨g a0, mem_range_self a0, rfl⟩⟩
  obtain ⟨e, _, ⟨a, hae⟩, y, ⟨b, hby⟩, hye⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected (range g) (T '' range g)
      hclosed hclosedT hfull.subset hleft hright
  have hab : g a = T (g b) := hae.trans (hye.symm.trans (congrArg T hby).symm)
  have hne : g a ≠ g b := fun heq => hTne (g b) (hab.symm.trans heq)
  have hproj : f a = f b := (hg a).symm.trans
    ((congrArg p hab).trans ((hTp (g b)).trans (hg b)))
  exact ⟨T, hTp, hTT, hTne, hfull, a, b, hab, hne, hproj⟩

end IsCoveringMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FixedSourceLiftVertexCount
section
/-!

# Strict image count from unchanged finite source vertices

An actual projected collision of distinct lifted values makes
the lifted image of one fixed finite source set strictly larger.
Its complement count in that same source bound therefore
decreases. See Hatcher, Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

namespace Set

/-- A collision among actual lifted values of the same finite
source set strictly increases its image cardinality upstairs.
The original source cardinality bounds both images, so its
remaining count strictly decreases. See Hatcher Theorem 3.1,
p. 45 and M76 derivation 270. -/
theorem ncard_image_lt_of_fixed_source_lift_collision
    {A E X : Type*} {s : Set A} (hs : s.Finite)
    {p : E → X} {f : A → X} {g : A → E}
    (hproj : ∀ a ∈ s, p (g a) = f a)
    {a b : A} (ha : a ∈ s) (hb : b ∈ s) (hne : g a ≠ g b) (heq : f a = f b) :
    (f '' s).ncard < (g '' s).ncard ∧ (g '' s).ncard ≤ s.ncard ∧
      s.ncard - (g '' s).ncard < s.ncard - (f '' s).ncard := by
  have himage : p '' (g '' s) = f '' s := by
    ext x
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (hproj u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨g u, ⟨u, hu, rfl⟩, hproj u hu⟩
  have hle : (f '' s).ncard ≤ (g '' s).ncard := by
    rw [← himage]
    exact ncard_image_le (hs.image g)
  have hnecard : (f '' s).ncard ≠ (g '' s).ncard := by
    intro h
    have hcard : (p '' (g '' s)).ncard = (g '' s).ncard := by rw [himage, h]
    have hinj : InjOn p (g '' s) := injOn_of_ncard_image_eq hcard (hs.image g)
    exact hne (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      ((hproj a ha).trans (heq.trans (hproj b hb).symm)))
  have hlt : (f '' s).ncard < (g '' s).ncard := lt_of_le_of_ne hle hnecard
  have hbound : (g '' s).ncard ≤ s.ncard := ncard_image_le hs
  refine ⟨hlt, hbound, ?_⟩
  omega

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FinitePLCoverStepCount
section
/-!

# A fixed finite count for actual two-sheet cover steps

One initial finite affine cell cover supplies original source
marks before any later covering space is chosen. Every actual
connected two-sheet lift of a strong deformation image strictly
increases their image count, within the same finite source bound.
The finite-PL consumer supplies its cells internally. See Hatcher,
Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

universe w z

open Set Topology

namespace Geometry

/-- One finite original marking strictly increases its image
count in every actual connected two-sheet deformation-image
lift. It is fixed before either stage space or any covering
data. See Hatcher Theorem 3.1, pp. 45--46 and derivation 270. -/
theorem exists_finite_marks_strict_two_sheet_count
    {U V ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    (D : Set U) (hD : D.Nonempty) (C : ι → Set U)
    (hcompact : ∀ i, IsCompact (C i)) (hconvex : ∀ i, Convex ℝ (C i))
    (hcover : D = ⋃ i, C i)
    (F : U → V) (A : ι → U →ᴬ[ℝ] V) (hF : ∀ i, EqOn F (A i) (C i)) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [TopologicalSpace X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
          ∀ (g : C(D, E)), (∀ u, p (g u) = f u) →
          ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
            (∀ x, r x ∈ range f) →
            (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
              S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  obtain ⟨S, hS, hmarks⟩ :=
    exists_finite_marks_for_affine_cell_lifts D C hcompact hconvex hcover F A hF
  have hcompactD : IsCompact D := by
    rw [hcover]
    exact isCompact_iUnion hcompact
  let : CompactSpace D := isCompact_iff_compactSpace.mp hcompactD
  let : Nonempty D := hD.to_subtype
  refine ⟨S, hS, ?_⟩
  intro X instX q hq E instE instT2 instConn p hp hcard f hqf g hpg r H hr
  obtain ⟨T, hTp, _, hTne, _, a0, b0, hab0, _, _⟩ :=
    hp.exists_two_sheet_lift_image_collision hcard f g hpg H hr
  have hmeet : (range g ∩ T '' range g).Nonempty :=
    ⟨g a0, mem_range_self a0, ⟨g b0, mem_range_self b0, hab0.symm⟩⟩
  have hqp : IsLocallyInjective (q ∘ p) :=
    hq.comp hp.isLocalHomeomorph.isLocallyInjective hp.continuous
  obtain ⟨a, ha, b, hb, hab, hne⟩ := hmarks E (q ∘ p) hqp g
    (fun u => (congrArg q (hpg u)).trans (hqf u)) T
    (fun e => congrArg q (hTp e)) hTne hmeet
  have heq : f a = f b := (hpg a).symm.trans
    ((congrArg p hab).trans ((hTp (g b)).trans (hpg b)))
  exact Set.ncard_image_lt_of_fixed_source_lift_collision hS
    (fun u _ => hpg u) ha hb hne heq

/-- An actual finite PL map supplies the original compact convex
cells internally, then chooses one finite source marking bounding
and strictly measuring all later connected two-sheet steps. No
new source triangulation or mark set is chosen upstairs. See
Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.exists_strict_two_sheet_count
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : U → V} {D : Set U} (hF : FinitePiecewiseAffineOn F D) (hD : D.Nonempty) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [TopologicalSpace X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
          ∀ (g : C(D, E)), (∀ u, p (g u) = f u) →
          ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
            (∀ x, r x ∈ range f) →
            (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
              S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  classical
  obtain ⟨K, hK, hKD, hFK⟩ := hF
  let : Finite K.faces := hK.to_subtype
  choose A hA using fun s : K.faces => hFK s.val s.property
  have hcover : D = ⋃ s : K.faces, convexHull ℝ (s.val : Set U) := by
    rw [← hKD]
    ext x
    simp only [SimplicialComplex.mem_space_iff, mem_iUnion, Subtype.exists, exists_prop]
  exact exists_finite_marks_strict_two_sheet_count D hD
    (fun s : K.faces => convexHull ℝ (s.val : Set U))
    (fun s => s.val.finite_toSet.isCompact_convexHull ℝ)
    (fun s => convex_convexHull ℝ (s.val : Set U)) hcover F A hA

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FinitePLCoverTowerCount
section
/-!

# Fixed source counts through actual covering neighborhoods

A continuous injective inclusion of the next neighborhood
preserves the same marked-image count and the local injectivity
of its original-coordinate projection. Consequently an infinite
tower of actual connected two-sheet deformation-image steps is
impossible. See Hatcher, Theorem 3.1, pp. 45--46 and the fixed
finite marking refinement in M76 derivation 270.
-/

set_option autoImplicit false

universe w z v

open Set Topology

namespace Geometry

/-- Restricting the actual lifted source map to an injectively
included next neighborhood retains the fixed finite marking,
strict image-count growth and local injectivity of the original
projection. No covering property is required of the restricted
projection. See Hatcher Theorem 3.1, pp. 45--46 and derivation 270. -/
theorem FinitePiecewiseAffineOn.exists_strict_two_sheet_neighborhood_count
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : U → V} {D : Set U} (hF : FinitePiecewiseAffineOn F D) (hD : D.Nonempty) :
    ∃ S : Set D, S.Finite ∧
      ∀ (X : Type z) [TopologicalSpace X] (q : X → V), IsLocallyInjective q →
        ∀ (E : Type w) [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
          (p : E → X), IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
          ∀ (Y : Type v) [TopologicalSpace Y] (j : C(Y, E)), Function.Injective j →
            ∀ (f : C(D, X)), (∀ u, q (f u) = F u) →
            ∀ (g : C(D, Y)), (∀ u, p (j (g u)) = f u) →
            ∀ (r : C(X, X)), (ContinuousMap.id X).HomotopyRel r (range f) →
              (∀ x, r x ∈ range f) →
              IsLocallyInjective (q ∘ p ∘ j) ∧
                (f '' S).ncard < (g '' S).ncard ∧ (g '' S).ncard ≤ S.ncard ∧
                  S.ncard - (g '' S).ncard < S.ncard - (f '' S).ncard := by
  obtain ⟨S, hS, hcount⟩ := hF.exists_strict_two_sheet_count hD
  refine ⟨S, hS, ?_⟩
  intro X instX q hq E instE instT2 instConn p hp htwo Y instY j hj
    f hqf g hpg r H hr
  have hjlocal : IsLocallyInjective (j : Y → E) :=
    fun y => ⟨univ, isOpen_univ, mem_univ y, hj.injOn⟩
  have hlocal : IsLocallyInjective (q ∘ p ∘ j) :=
    (hq.comp hp.isLocalHomeomorph.isLocallyInjective hp.continuous).comp
      hjlocal j.continuous
  have himage : ((j.comp g) '' S).ncard = (g '' S).ncard := by
    change ((fun u => j (g u)) '' S).ncard = (g '' S).ncard
    rw [← image_image]
    exact ncard_image_of_injective _ hj
  have hstrict := hcount X q hq E p hp htwo f hqf (j.comp g) hpg r H hr
  rw [himage] at hstrict
  exact ⟨hlocal, hstrict⟩

/-- There is no infinite sequence of actual connected two-sheet
covering steps with strong deformation onto the unchanged
original source images and locally injective original-coordinate
projections. Each new source map lies in a continuously and
injectively included neighborhood. This only bounds supplied
tower data; it does not construct its geometric successors or
terminal manifold. See Hatcher Theorem 3.1, pp. 45--46 and
M76 derivation 270. -/
theorem FinitePiecewiseAffineOn.not_infinite_two_sheet_tower
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : U → V} {D : Set U} (hF : FinitePiecewiseAffineOn F D) (hD : D.Nonempty)
    (X E : ℕ → Type w) [∀ n, TopologicalSpace (X n)]
    [∀ n, TopologicalSpace (E n)] [∀ n, T2Space (E n)] [∀ n, ConnectedSpace (E n)]
    (q : ∀ n, X n → V) (hq : ∀ n, IsLocallyInjective (q n))
    (p : ∀ n, E n → X n) (hp : ∀ n, IsCoveringMap (p n))
    (htwo : ∀ n x, (p n ⁻¹' {x}).ncard = 2)
    (j : ∀ n, C(X (n + 1), E n)) (hj : ∀ n, Function.Injective (j n))
    (f : ∀ n, C(D, X n)) (hqf : ∀ n u, q n (f n u) = F u)
    (hpf : ∀ n u, p n (j n (f (n + 1) u)) = f n u)
    (r : ∀ n, C(X n, X n))
    (H : ∀ n, (ContinuousMap.id (X n)).HomotopyRel (r n) (range (f n)))
    (hr : ∀ n x, r n x ∈ range (f n)) : False := by
  obtain ⟨S, hS, hcount⟩ := hF.exists_strict_two_sheet_neighborhood_count hD
  let c : ℕ → ℕ := fun n => (f n '' S).ncard
  have hstep (n : ℕ) : c n < c (n + 1) :=
    (hcount (X n) (q n) (hq n) (E n) (p n) (hp n) (htwo n)
      (X (n + 1)) (j n) (hj n) (f n) (hqf n) (f (n + 1)) (hpf n)
      (r n) (H n) (hr n)).2.1
  have hlower (n : ℕ) : n ≤ c n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep n))
  have hupper (n : ℕ) : c n ≤ S.ncard := ncard_image_le hS
  exact Nat.not_succ_le_self S.ncard
    ((hlower (S.ncard + 1)).trans (hupper (S.ncard + 1)))

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalFinitePLTower
section
/-!
# The actual finite relative tower of the original map

The original map constructs its graph and first stage. One fixed source
marking decreases strictly through every actual successor. Minimization
over the actual reachable stages gives a terminal stage with its finite
chain, original projection and full original boundary coordinates.
See Hatcher's 3-manifold notes, pp. 45--46, and Dehn derivation 009.
-/

set_option autoImplicit false

universe u v w z a b

open Set Topology Geometry

namespace Geometry.OriginalPLTower

variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- The actual fixed graph marking terminates the constructed relative
successors and retains a finite chain from the given original stage.
All covering universes are normalized with their transported topology.
See Dehn derivation 009. -/
theorem exists_terminal_reachable
    {G : Type b} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : M → G) (hq : InjOn q C) (hF : FinitePiecewiseAffineOn (q ∘ f) S.space)
    (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    (v0 : S.space) (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target)
    (s0 : Stage e S f r C) :
    ∃ t : Stage e S f r C, Reaches s0 t ∧
      ∀ (Y : Type a) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → t.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False := by
  classical
  obtain ⟨T, _, hcount⟩ :=
    hF.exists_strict_two_sheet_neighborhood_count ⟨v0, v0.property⟩
  let m : Stage e S f r C → ℕ := fun s => T.ncard - (s.source '' T).ncard
  have hdecrease {s t : Stage e S f r C} (step : Step s t) : m t < m s := by
    let H : (ContinuousMap.id s.Carrier).HomotopyRel s.endpoint (range s.source) :=
      { s.deformation.toHomotopy with
        prop' := fun tau x hx => s.deformation.eq_fst tau (s.range_source.subset hx) }
    have hend (x : s.Carrier) : s.endpoint x ∈ range s.source := by
      rw [s.range_source, ← s.endpoint_range]
      exact mem_range_self x
    have h := hcount s.Carrier (q ∘ s.projection) (s.graph_local q hq)
      step.Cover step.projection step.covering step.two t.Carrier
      step.inclusion step.openEmbedding.injective s.source
      (fun x => congrArg q (s.source_eq x x.property)) t.source
      (fun x => step.source_eq x x.property) s.endpoint H hend
    exact h.2.2.2
  let A : Set (Stage e S f r C) := {t | Reaches s0 t}
  have hA : A.Nonempty := ⟨s0, Relation.ReflTransGen.refl⟩
  let t := Function.argminOn m A hA
  have ht : t ∈ A := Function.argminOn_mem m A hA
  refine ⟨t, ht, ?_⟩
  intro Y instTop instT2 instConn p hp htwo
  obtain ⟨n, ⟨step⟩⟩ := exists_step_of_two_sheet_cover t hS v0 hr hrPL hp htwo
  have hn : n ∈ A := ht.tail ⟨step⟩
  exact Function.not_lt_argminOn m A hn (hdecrease step)

/-- Starting only from the original PL source and original halfspace
charts, construct the actual initial and terminal stages and a finite
chain between them. No stage, successor or terminal-space supplier
is a premise. See Hatcher pp. 45--46 and Dehn derivation 009. -/
theorem exists_original_terminal_stage [T2Space M] [LocallyCompactSpace M]
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    (hf : PolyhedralPLInCharts e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M) (s : Finset (f '' S.space))
      (q : M → (s → ℝ × E)) (C : Set M) (s0 t : Stage e S f r C),
      IsOpen W ∧ IsCompact C ∧ f '' S.space ⊆ interior C ∧ C ⊆ W ∧
      Continuous r ∧
      (∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) ∧
      Continuous q ∧
      (∀ i, LocallyPiecewiseAffineOn (q ∘ (e i).symm) (e i).target) ∧
      InjOn q C ∧ FinitePiecewiseAffineOn (q ∘ f) S.space ∧
      IsOpenEmbedding s0.projection ∧ Reaches s0 t ∧
      (∀ (Y : Type a) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → t.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False) ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  obtain ⟨r, W, s, q, C, s0, hW, hC, hAC, hCW, hr, hrPL, hq, hqPL,
    hqinj, hF, hs0, hcut⟩ :=
    exists_original_graph_stage e hcompat hcover S hS hf v0 hfR hboundary
  obtain ⟨t, hreach, hterm⟩ := exists_terminal_reachable q hqinj hF hS v0 hr hrPL s0
  exact ⟨r, W, s, q, C, s0, t, hW, hC, hAC, hCW, hr, hrPL,
    hq, hqPL, hqinj, hF, hs0, hreach, hterm, hcut⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.IntrinsicImageDeformation
section
/-!
# Corestrict the actual relative image deformation

The given continuous deformation stays in the original subset. Its
literal corestriction is a strong deformation with exactly the same
fixed image and endpoint range. See Hatcher's 3-manifold notes, p. 46,
and Dehn derivation 009.
-/

set_option autoImplicit false

open Set unitInterval

namespace ContinuousMap

/-- Corestrict the actual deformation, retaining its pointwise formula
at every time and its exact original endpoint range.
See Dehn derivation 009. -/
theorem exists_intrinsic_image_homotopy
    {X : Type*} [TopologicalSpace X] {N A : Set X}
    (T : C(I × N, X)) (hTN : ∀ p, T p ∈ N)
    (hT0 : ∀ x : N, T (0, x) = (x : X))
    (hT1 : ∀ x : N, T (1, x) ∈ A)
    (hfix : ∀ (tau : I) (x : N), (x : X) ∈ A → T (tau, x) = (x : X)) :
    ∃ (a : C(N, N)) (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' A)),
      (∀ p, (H p : X) = T p) ∧ range a = Subtype.val ⁻¹' A := by
  let a : C(N, N) := ⟨fun x => ⟨T (1, x), hTN (1, x)⟩,
    (T.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' A) :=
    { toFun := fun p => ⟨T p, hTN p⟩
      continuous_toFun := T.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (hT0 x)
      map_one_left := fun _ => rfl
      prop' := fun tau x hx => Subtype.ext (hfix tau x hx) }
  refine ⟨a, H, fun _ => rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hT1 y
  · intro hx
    exact ⟨x, Subtype.ext (hfix 1 x hx)⟩

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.FinitePLBoundaryChartCover
section
/-!

# A finite original-boundary cover before selecting a level

Actual compatible halfspace charts carry local finite scalar
triangulations aligned with the same boundary hyperplane.
Compactness selects finitely many such original charts before
the scalar level is chosen. See Hatcher, Theorem 3.1,
pp. 45--46, Hudson 1969, pp. 12--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- A compact part of an actual PL boundary has a finite
cover by original halfspace charts with finite scalar
triangulations respecting their exact zero hyperplanes.
All full original-region membership equivalences survive,
and no eventual scalar level has yet been selected.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_finite_PL_boundary_chart_cover
    {M E ι : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {f : M → ℝ}
    (hf : ∀ i, LocallyPiecewiseAffineOn (f ∘ (e i).symm) (e i).target)
    {R S : Set M} (hS : IsCompact S) (hSR : S ⊆ frontier R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear u = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (s : Finset S) (B : s → OpenPartialHomeomorph M E)
      (psi : s → E →ᴬ[ℝ] ℝ) (u : s → E) (K : s → SimplicialComplex ℝ E),
      (∀ i, (psi i).contLinear (u i) = 1) ∧
      (∀ i, (K i).faces.Finite) ∧
      (∀ i, (K i).space ⊆ (B i).target) ∧
      (∀ i, (K i).AffineOnFaces (f ∘ (B i).symm)) ∧
      (∀ i, (K i).RespectsAffineHyperplane (psi i).toAffineMap) ∧
      (∀ i j, (e j).symm.trans (B i) ∈ piecewiseAffineGroupoid E) ∧
      (∀ i y, y ∈ (B i).source → (y ∈ R ↔ 0 ≤ psi i (B i y))) ∧
      ∀ x ∈ S, ∃ i, x ∈ (B i).source ∧ B i x ∈ interior (K i).space := by
  classical
  have hchoose (x : S) :
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : OpenPartialHomeomorph M E)
        (K : SimplicialComplex ℝ E),
        psi.contLinear u = 1 ∧ (x : M) ∈ B.source ∧ B x ∈ interior K.space ∧
        K.faces.Finite ∧ K.space ⊆ B.target ∧ K.AffineOnFaces (f ∘ B.symm) ∧
        K.RespectsAffineHyperplane psi.toAffineMap ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y) := by
    obtain ⟨psi, u, B, hnorm, hxB, _, hBPL, hBR⟩ := hboundary x (hSR x.property)
    obtain ⟨K, hK, hxK, hKt, hfK⟩ :=
      locallyPiecewiseAffineOn_compatible_chart e hcover hf B hBPL
        (B x) (B.mapsTo hxB)
    let N := hK.toFinset.sup Finset.card
    have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
      (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
    obtain ⟨L, hL, hLK, _, hLpsi⟩ :=
      K.exists_subdivision_respectsAffineHyperplanes hK hN {psi.toAffineMap}
    refine ⟨psi, u, B, L, hnorm, hxB, ?_, hL, ?_, hLK.affineOnFaces hfK,
      hLpsi psi.toAffineMap (Finset.mem_singleton_self _), hBPL, hBR⟩
    · rwa [hLK.space_eq]
    · rw [hLK.space_eq]
      exact hKt
  choose psi u B K hnorm hxB hxK hK hKt hfK hKpsi hBPL hBR using hchoose
  let V : S → Set M := fun x => (B x).source ∩ (B x) ⁻¹' interior (K x).space
  have hV (x : S) : IsOpen (V x) :=
    (B x).continuousOn_toFun.isOpen_inter_preimage (B x).open_source isOpen_interior
  have hxV (x : S) : (x : M) ∈ V x := ⟨hxB x, hxK x⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  refine ⟨s, (fun i => B i.val), (fun i => psi i.val), (fun i => u i.val),
    (fun i => K i.val), (fun i => hnorm i.val), (fun i => hK i.val),
    (fun i => hKt i.val), (fun i => hfK i.val), (fun i => hKpsi i.val),
    (fun i => hBPL i.val), (fun i => hBR i.val), ?_⟩
  intro x hx
  obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨⟨q, hqs⟩, hxq⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineCornerStraightening
section
/-!

# Straightening an actual transverse affine corner

An explicit global PL homeomorphism sends two transverse
closed halfspaces to one halfspace. It retains the complete
original and new boundary faces as the two labelled halves
of the resulting boundary and fixes their entire intersection.
This is the elementary corner chart for the relative
neighborhood in Hatcher, Theorem 3.1, pp. 45--46, reconstructed
in M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace ContinuousAffineMap

/-- Two affine coordinates with prescribed dual directions
allow an actual global PL corner chart. The whole quadrant
and both of its labelled faces have their exact images,
and the intersection is fixed pointwise. The affine maps
need not vanish at the ambient origin.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_corner_straightening
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a b : E →ᴬ[ℝ] ℝ) (v w : E)
    (hav : a.contLinear v = 1) (hbv : b.contLinear v = 0)
    (haw : a.contLinear w = 0) (hbw : b.contLinear w = 1) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ piecewiseAffineGroupoid E ∧
      (∀ y, a (H y) = min (a y) (b y)) ∧
      (∀ y, b (H y) = b y - a y) ∧
      (∀ y, a y = 0 → b y = 0 → H y = y) ∧
      (∀ y, (0 ≤ a y ∧ 0 ≤ b y) ↔ 0 ≤ a (H y)) ∧
      (∀ y, (a y = 0 ∧ 0 ≤ b y) ↔ (a (H y) = 0 ∧ 0 ≤ b (H y))) ∧
      ∀ y, (b y = 0 ∧ 0 ≤ a y) ↔ (a (H y) = 0 ∧ b (H y) ≤ 0) := by
  let q : E → ℝ := fun y => max 0 (a y - b y)
  let r : E → ℝ := fun y => max 0 (-b y)
  let F : E → E := fun y => (-q y) • v + ((-a y) • w + y)
  let G : E → E := fun y => r y • v + ((a y + r y) • w + y)
  have haF (y : E) : a (F y) = a y - q y := by
    change a ((-q y) • v +ᵥ ((-a y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hav, haw]
    change (-q y) * 1 + ((-a y) * 0 + a y) = a y - q y
    ring
  have hbF (y : E) : b (F y) = b y - a y := by
    change b ((-q y) • v +ᵥ ((-a y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hbv, hbw]
    change (-q y) * 0 + ((-a y) * 1 + b y) = b y - a y
    ring
  have haG (y : E) : a (G y) = a y + r y := by
    change a (r y • v +ᵥ ((a y + r y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hav, haw]
    change r y * 1 + ((a y + r y) * 0 + a y) = a y + r y
    ring
  have hbG (y : E) : b (G y) = b y + a y + r y := by
    change b (r y • v +ᵥ ((a y + r y) • w +ᵥ y)) = _
    rw [map_vadd, map_vadd, map_smul, map_smul, hbv, hbw]
    change r y * 0 + ((a y + r y) * 1 + b y) = b y + a y + r y
    ring
  have hrF (y : E) : r (F y) = q y := by
    change max 0 (-b (F y)) = max 0 (a y - b y)
    rw [hbF]
    congr 1
    ring
  have hqG (y : E) : q (G y) = r y := by
    change max 0 (a (G y) - b (G y)) = max 0 (-b y)
    rw [haG, hbG]
    congr 1
    ring
  have hleft : Function.LeftInverse G F := by
    intro y
    change r (F y) • v + ((a (F y) + r (F y)) • w + F y) = y
    rw [hrF, haF, sub_add_cancel]
    dsimp only [F]
    simp only [neg_smul]
    abel
  have hright : Function.RightInverse G F := by
    intro y
    change (-q (G y)) • v + ((-a (G y)) • w + G y) = y
    rw [hqG, haG]
    dsimp only [G]
    simp only [neg_smul]
    abel
  have hqc : Continuous q := continuous_const.max (a.continuous.sub b.continuous)
  have hrc : Continuous r := continuous_const.max b.continuous.neg
  let H : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := hleft
      right_inv := hright
      continuous_toFun := (hqc.neg.smul continuous_const).add
        ((a.continuous.neg.smul continuous_const).add continuous_id)
      continuous_invFun := (hrc.smul continuous_const).add
        (((a.continuous.add hrc).smul continuous_const).add continuous_id) }
  let V := ((ContinuousLinearMap.id ℝ ℝ).smulRight v).toContinuousAffineMap
  let W := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap
  have hqPL : LocallyPiecewiseAffineOn q univ :=
    (locallyPiecewiseAffineOn_affine (0 : E →ᴬ[ℝ] ℝ) isOpen_univ).max
      (locallyPiecewiseAffineOn_affine (a - b) isOpen_univ)
  have hrPL : LocallyPiecewiseAffineOn r univ :=
    (locallyPiecewiseAffineOn_affine (0 : E →ᴬ[ℝ] ℝ) isOpen_univ).max
      (locallyPiecewiseAffineOn_affine (-b) isOpen_univ)
  have hFPL : LocallyPiecewiseAffineOn F univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hqK⟩ := hqPL x hx
    refine ⟨K, hK, hxK, hKU, ?_⟩
    intro s hs
    obtain ⟨d, hd⟩ := hqK s hs
    refine ⟨-(V.comp d) + (-(W.comp a) + ContinuousAffineMap.id ℝ E), ?_⟩
    intro y hy
    change (-q y) • v + ((-a y) • w + y) = -(d y • v) + (-(a y • w) + y)
    rw [hd hy, neg_smul, neg_smul]
  have hGPL : LocallyPiecewiseAffineOn G univ := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU, hrK⟩ := hrPL x hx
    refine ⟨K, hK, hxK, hKU, ?_⟩
    intro s hs
    obtain ⟨d, hd⟩ := hrK s hs
    refine ⟨V.comp d + (W.comp (a + d) + ContinuousAffineMap.id ℝ E), ?_⟩
    intro y hy
    change r y • v + ((a y + r y) • w + y) = d y • v + ((a y + d y) • w + y)
    rw [hd hy]
  have hmin (y : E) : a (H y) = min (a y) (b y) := by
    change a (F y) = _
    rw [haF]
    dsimp only [q]
    by_cases hab : a y ≤ b y
    · rw [max_eq_left (sub_nonpos.mpr hab), min_eq_left hab, sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hab)),
        min_eq_right (le_of_not_ge hab)]
      ring
  have hbH (y : E) : b (H y) = b y - a y := hbF y
  refine ⟨H, ⟨hFPL, hGPL⟩, hmin, hbH, ?_, ?_, ?_, ?_⟩
  · intro y hay hby
    change F y = y
    simp only [F, q, hay, hby, sub_self, max_self, neg_zero, zero_smul, zero_add]
  · intro y
    rw [hmin]
    exact le_min_iff.symm
  · intro y
    rw [hmin, hbH]
    constructor
    · rintro ⟨hay, hby⟩
      rw [hay, min_eq_left hby, sub_zero]
      exact ⟨rfl, hby⟩
    · rintro ⟨hzero, hdiff⟩
      have hab : a y ≤ b y := sub_nonneg.mp hdiff
      rw [min_eq_left hab] at hzero
      exact ⟨hzero, by linarith⟩
  · intro y
    rw [hmin, hbH]
    constructor
    · rintro ⟨hby, hay⟩
      rw [hby, min_eq_right hay, zero_sub]
      exact ⟨rfl, neg_nonpos.mpr hay⟩
    · rintro ⟨hzero, hdiff⟩
      have hba : b y ≤ a y := sub_nonpos.mp hdiff
      rw [min_eq_right hba] at hzero
      exact ⟨hzero, by linarith⟩

end ContinuousAffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineSlope
section
/-!
# Exact common slopes of finite affine selections

A continuous function selected pointwise from finitely many
affine formulas with one common directional slope has that
same slope along every segment in a convex domain. The
corrected values have finite connected image. This is the
regular PL level prerequisite in Hamilton 1976, Lemma 2,
pp. 64--66; see Hudson 1969, pp. 15--19 and derivation 270.
-/

set_option autoImplicit false

open Set

namespace ContinuousOn

/-- Common slope one in every affine formula gives exact
translation by the parameter along each full parallel
segment retained in the convex domain. The finite selected
formula may change arbitrarily along that segment.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem add_smul_eq_of_finite_affine_selection
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {f : E → ℝ} {B : Set E} (hf : ContinuousOn f B) (hB : Convex ℝ B)
    (A : ι → E →ᴬ[ℝ] ℝ) (w : E)
    (hA : ∀ i, (A i).contLinear w = 1)
    (hselect : ∀ y ∈ B, ∃ i, f y = A i y)
    {x : E} {t : ℝ} (hx : x ∈ B) (hxt : t • w + x ∈ B) :
    f (t • w + x) = f x + t := by
  let q : ℝ → E := fun u => (u * t) • w + x
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hqB : MapsTo q (Icc 0 1) B := by
    intro u hu
    have h := hB.lineMap_mem hx hxt hu
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul]
      using h
  let g : ℝ → ℝ := fun u => f (q u) - u * t
  have hgc : ContinuousOn g (Icc 0 1) :=
    (hf.comp hq.continuousOn hqB).sub (continuous_id.mul continuous_const).continuousOn
  have hfinite : (g '' Icc 0 1).Finite := by
    apply (finite_range (fun i => A i x)).subset
    rintro z ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := hselect (q u) (hqB hu)
    refine ⟨i, ?_⟩
    dsimp [g]
    rw [hi]
    change A i x = A i ((u * t) • w +ᵥ x) - u * t
    rw [ContinuousAffineMap.map_vadd, map_smul, hA i]
    change A i x = (u * t) * 1 + A i x - u * t
    ring
  have hpre := isPreconnected_Icc.image g hgc
  have hzero : g 0 ∈ g '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hone : g 1 ∈ g '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have heq : g 1 = g 0 := by
    by_contra hne
    exact hpre.infinite_of_nontrivial ⟨g 1, hone, g 0, hzero, hne⟩ hfinite
  have hdiff : f (t • w + x) - t = f x := by
    simpa only [g, q, one_mul, zero_mul, zero_smul, zero_add, sub_zero] using heq
  exact sub_eq_iff_eq_add.mp hdiff

end ContinuousOn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineHeightShear
section
/-!
# Explicit local PL height shears

One common affine slope gives mutually inverse local
shears on their exact retained source and target. The
resulting PL coordinate map identifies the original height
with one affine functional. No invariance-of-domain theorem
or boundary regularity is assumed. See Hamilton 1976,
Lemma 2, pp. 64--66, Hudson 1969, pp. 15--19 and derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

/-- A scalar PL height gives a PL displacement by that
height minus a fixed affine coordinate, along one fixed
direction. The parameter is constant over the source.
See Hudson pp. 15--19 and M76 derivation 270. -/
theorem LocallyPiecewiseAffineOn.height_shear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (hf : LocallyPiecewiseAffineOn f U)
    (ell : E →ᴬ[ℝ] ℝ) (w : E) (c : ℝ) :
    LocallyPiecewiseAffineOn (fun y => (c * (f y - ell y)) • w + y) U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  refine ⟨K, hK, hxK, hKU, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := hfK s hs
  let L := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).toContinuousAffineMap
  refine ⟨L.comp (c • (a - ell)) + ContinuousAffineMap.id ℝ E, ?_⟩
  intro y hy
  change (c * (f y - ell y)) • w + y = (c * (a y - ell y)) • w + y
  rw [ha hy]

end Geometry

namespace OpenPartialHomeomorph

/-- Finite local affine formulas with one common slope
supply an actual PL height coordinate near each point.
Both inverse identities hold on the exact open source and
target, which are restricted before either identity is used.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem exists_finite_affine_height_shear
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    {f : E → ℝ} {B : Set E} (hf : LocallyPiecewiseAffineOn f B)
    (hB : Convex ℝ B) (A : ι → E →ᴬ[ℝ] ℝ) (w : E)
    (hA : ∀ i, (A i).contLinear w = 1)
    (hselect : ∀ y ∈ B, ∃ i, f y = A i y)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.contLinear w = 1)
    {x : E} (hx : x ∈ B) (hxheight : f x = ell x) :
    ∃ H : OpenPartialHomeomorph E E,
      x ∈ H.source ∧ H x = x ∧ H.source ⊆ B ∧ H.target ⊆ B ∧
      H ∈ piecewiseAffineGroupoid E ∧
      ((H : E → E) = fun y => (f y - ell y) • w + y) ∧
      ((H.symm : E → E) = fun y => -(f y - ell y) • w + y) ∧
      ∀ y ∈ H.source, ell (H y) = f y := by
  let F : E → E := fun y => (f y - ell y) • w + y
  let G : E → E := fun y => -(f y - ell y) • w + y
  have hFPL : LocallyPiecewiseAffineOn F B := by
    simpa only [one_mul] using hf.height_shear ell w 1
  have hGPL : LocallyPiecewiseAffineOn G B := by
    simpa only [neg_one_mul] using hf.height_shear ell w (-1)
  let U : Set E := B ∩ F ⁻¹' B
  let V : Set E := B ∩ G ⁻¹' B
  have hU : IsOpen U := hFPL.continuousOn.isOpen_inter_preimage hf.isOpen hf.isOpen
  have hV : IsOpen V := hGPL.continuousOn.isOpen_inter_preimage hf.isOpen hf.isOpen
  have hdiff {y : E} {t : ℝ} (hy : y ∈ B) (hyt : t • w + y ∈ B) :
      f (t • w + y) - ell (t • w + y) = f y - ell y := by
    rw [hf.continuousOn.add_smul_eq_of_finite_affine_selection hB A w hA hselect hy hyt]
    change f y + t - ell (t • w +ᵥ y) = f y - ell y
    rw [ContinuousAffineMap.map_vadd, map_smul, hell]
    change f y + t - (t * 1 + ell y) = f y - ell y
    ring
  have hleft : LeftInvOn G F U := by
    intro y hy
    have hd := hdiff hy.1 hy.2
    change -(f (F y) - ell (F y)) • w + F y = y
    rw [hd]
    change -(f y - ell y) • w + ((f y - ell y) • w + y) = y
    rw [neg_smul, neg_add_cancel_left]
  have hright : LeftInvOn F G V := by
    intro y hy
    have hd := hdiff hy.1 hy.2
    change (f (G y) - ell (G y)) • w + G y = y
    rw [hd]
    change (f y - ell y) • w + (-(f y - ell y) • w + y) = y
    rw [neg_smul, add_neg_cancel_left]
  have hmap : MapsTo F U V := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    change G (F y) ∈ B
    rw [hleft hy]
    exact hy.1
  have hinvmap : MapsTo G V U := by
    intro y hy
    refine ⟨hy.2, ?_⟩
    change F (G y) ∈ B
    rw [hright hy]
    exact hy.1
  let H : OpenPartialHomeomorph E E :=
    { toFun := F
      invFun := G
      source := U
      target := V
      map_source' := hmap
      map_target' := hinvmap
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := hFPL.continuousOn.mono inter_subset_left
      continuousOn_invFun := hGPL.continuousOn.mono inter_subset_left
      open_source := hU
      open_target := hV }
  have hFx : F x = x := by simp [F, hxheight]
  have hxU : x ∈ U := by
    refine ⟨hx, ?_⟩
    change F x ∈ B
    rw [hFx]
    exact hx
  refine ⟨H, hxU, hFx, inter_subset_left, inter_subset_left,
    ?_, rfl, rfl, ?_⟩
  · exact (mem_piecewiseAffineGroupoid_iff_forward H).mpr (hFPL.mono hU inter_subset_left)
  · intro y _
    change ell ((f y - ell y) • w +ᵥ y) = f y
    rw [ContinuousAffineMap.map_vadd, map_smul, hell]
    change (f y - ell y) * 1 + ell y = f y
    ring

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLNonvertexHeightChart
section
/-!
# Actual PL charts at nonvertex height levels

A minimal containing face supplies crossing vertices. All
coface formulas then have the same normalized edge slope,
so the actual local shear identifies the complete height
with one nonconstant affine functional. The point must be
in the ambient carrier interior. See Hamilton 1976,
Lemma 2, pp. 64--66, Hudson 1969, pp. 15--19 and derivation 270.
-/

set_option autoImplicit false

open Set Geometry Metric

namespace Geometry.SimplicialComplex

/-- At a level avoiding every vertex value, an actual local
PL height chart preserves any affine coordinate constant on
a prescribed subcomplex through the point. Both domains stay
inside the same carrier interior. The total chart functions
preserve that coordinate in both directions.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem exists_nonvertex_height_chart_preserving_affine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.AffineOnFaces f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : E →ᴬ[ℝ] ℝ) (hpsi : ∀ y ∈ B.space, psi y = psi x) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (w : E) (H : OpenPartialHomeomorph E E),
      ell.contLinear w = 1 ∧ psi.contLinear w = 0 ∧ x ∈ H.source ∧ H x = x ∧
      H.source ⊆ interior K.space ∧ H.target ⊆ interior K.space ∧
      H ∈ piecewiseAffineGroupoid E ∧
      (∀ y ∈ H.source, ell (H y) = f y) ∧
      (∀ y, psi (H y) = psi y) ∧ ∀ y, psi (H.symm y) = psi y := by
  classical
  obtain ⟨s, hsK, hxs, hsmin, V, hV, hxV, hVstar⟩ :=
    K.exists_minimal_faceStar_neighborhood_of_finite hK ⟨x, interior_subset hx⟩
  obtain ⟨sB, hsB, hxsB⟩ := mem_space_iff.mp hxB
  have hsBsub : s ⊆ sB := hsmin sB (hBK hsB) hxsB
  have hspsi (y : E) (hy : y ∈ s) : psi y = psi x :=
    hpsi y (B.convexHull_subset_space hsB (subset_convexHull ℝ _ (hsBsub hy)))
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have hxO : x ∈ O := by
    have hx' := hxV
    rw [← hOV] at hx'
    exact hx'
  have hOstar : interior K.space ∩ O ⊆ (K.closedFaceStar s).space := by
    intro y hy
    apply hVstar
    refine ⟨⟨y, interior_subset hy.1⟩, ?_, rfl⟩
    rw [← hOV]
    exact hy.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter hO) x ⟨hx, hxO⟩
  obtain ⟨ell, hell⟩ := hf s hsK
  have hsreg (v : E) (hv : v ∈ s) : f v ≠ f x :=
    hreg v (K.down_closed hsK (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  have hlow : ∃ v ∈ s, f v < f x := by
    by_contra h
    push_neg at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Ioi (f x) := by
      intro v hv
      change f x < ell v
      rw [← hell (subset_convexHull ℝ _ hv)]
      exact lt_of_le_of_ne (h v hv) (hsreg v hv).symm
    have hbad : f x < ell x := convexHull_min hgen
      ((convex_Ioi (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  have hhigh : ∃ u ∈ s, f x < f u := by
    by_contra h
    push_neg at h
    have hgen : (s : Set E) ⊆ ell ⁻¹' Iio (f x) := by
      intro u hu
      change ell u < f x
      rw [← hell (subset_convexHull ℝ _ hu)]
      exact lt_of_le_of_ne (h u hu) (hsreg u hu)
    have hbad : ell x < f x := convexHull_min hgen
      ((convex_Iio (f x)).affine_preimage ell.toAffineMap) hxs
    rw [← hell hxs] at hbad
    exact (lt_irrefl (f x)) hbad
  obtain ⟨v, hvs, hv⟩ := hlow
  obtain ⟨u, hus, hu⟩ := hhigh
  have hgap : f u - f v ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hv.trans hu))
  let w : E := (f u - f v)⁻¹ • (u - v)
  have hpsiw : psi.contLinear w = 0 := by
    have hlin : psi.contLinear (u - v) = psi u - psi v := by
      simpa only [vsub_eq_sub] using psi.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, hspsi u hus, hspsi v hvs, sub_self, smul_zero]
  have hslope (a : E →ᴬ[ℝ] ℝ) (hau : a u = f u) (hav : a v = f v) :
      a.contLinear w = 1 := by
    have hlin : a.contLinear (u - v) = a u - a v := by
      simpa only [vsub_eq_sub] using a.contLinear_map_vsub u v
    dsimp only [w]
    rw [map_smul, hlin, hau, hav]
    change (f u - f v)⁻¹ * (f u - f v) = 1
    exact inv_mul_cancel₀ hgap
  let I := {t : Finset E | t ∈ K.faces ∧ s ⊆ t}
  have hI : {t : Finset E | t ∈ K.faces ∧ s ⊆ t}.Finite := hK.subset fun _ ht => ht.1
  let : Fintype I := hI.fintype
  choose A hA using fun t : I => hf t.val t.property.1
  have hcommon (t : I) : (A t).contLinear w = 1 := hslope (A t)
    (hA t (subset_convexHull ℝ _ (t.property.2 hus))).symm
    (hA t (subset_convexHull ℝ _ (t.property.2 hvs))).symm
  have hselect : ∀ y ∈ ball x r, ∃ t : I, f y = A t y := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp (hOstar (hball hy))
    let T : I := ⟨s ∪ t, ht.2, Finset.subset_union_left⟩
    exact ⟨T, hA T (convexHull_mono
      (show (t : Set E) ⊆ (s ∪ t : Finset E) from Finset.subset_union_right) hyt)⟩
  have hPL : LocallyPiecewiseAffineOn f (ball x r) := by
    let : Fintype K.faces := hK.fintype
    have hlocal := hf.locallyPiecewiseAffineOn_of_locallyFinite
      (locallyFinite_of_finite (fun t : K.faces => convexHull ℝ (t.val : Set E)))
    exact hlocal.mono isOpen_ball (hball.trans inter_subset_left)
  have hellw : ell.contLinear w = 1 := hslope ell
    (hell (subset_convexHull ℝ _ hus)).symm
    (hell (subset_convexHull ℝ _ hvs)).symm
  obtain ⟨H, hxH, hHx, hHB, hHtB, hHPL, hHform, hHinv, hheight⟩ :=
    OpenPartialHomeomorph.exists_finite_affine_height_shear hPL (convex_ball x r)
      A w hcommon hselect ell hellw (mem_ball_self hr) (hell hxs)
  refine ⟨ell, w, H, hellw, hpsiw, hxH, hHx,
    hHB.trans (hball.trans inter_subset_left), hHtB.trans (hball.trans inter_subset_left),
    hHPL, hheight, ?_, ?_⟩
  · intro y
    rw [hHform]
    change psi ((f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, hpsiw, smul_zero, zero_vadd]
  · intro y
    rw [hHinv]
    change psi (-(f y - ell y) • w +ᵥ y) = psi y
    simp only [ContinuousAffineMap.map_vadd, map_smul, hpsiw, smul_zero, zero_vadd]

/-- At a level avoiding every vertex value, a face-affine
map on a finite ambient neighborhood has an actual local PL
height chart. Both chart domains remain in the same carrier
interior, and the affine target height has a direction of
slope one. See Hamilton Lemma 2 and derivation 270. -/
theorem exists_nonvertex_height_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.AffineOnFaces f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    ∃ (ell : E →ᴬ[ℝ] ℝ) (w : E) (H : OpenPartialHomeomorph E E),
      ell.contLinear w = 1 ∧ x ∈ H.source ∧ H x = x ∧
      H.source ⊆ interior K.space ∧ H.target ⊆ interior K.space ∧
      H ∈ piecewiseAffineGroupoid E ∧
      ∀ y ∈ H.source, ell (H y) = f y := by
  obtain ⟨ell, w, H, hellw, _, hxH, hHx, hHs, hHt, hHPL, hheight, _, _⟩ :=
    K.exists_nonvertex_height_chart_preserving_affine hK hf hx hreg K le_rfl
      (interior_subset hx) 0 (fun _ _ => rfl)
  exact ⟨ell, w, H, hellw, hxH, hHx, hHs, hHt, hHPL, hheight⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.FinitePLRelativeCornerChart
section
/-!

# Actual relative corner charts at nonvertex PL levels

A boundary-preserving height shear and an actual global
corner homeomorphism give one local chart of the original
intersection. Both complete labelled boundary faces are
identified in the same chart. See Hatcher, Theorem 3.1,
pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

/-- At a regular PL height on a prescribed affine boundary,
the actual relative superlevel has a local halfspace chart.
The same chart retains the full old and new faces as the
two signed halves of its boundary and fixes the original
point. Only its source is required to remain in the original
carrier interior. See Hatcher Theorem 3.1, pp. 45--46 and
M76 derivation 270. -/
theorem exists_nonvertex_relative_corner_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → ℝ} (hf : K.AffineOnFaces f) {x : E}
    (hx : x ∈ interior K.space) (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : E →ᴬ[ℝ] ℝ) (hzero : ∀ y ∈ B.space, psi y = 0)
    (u : E) (hu : psi.contLinear u = 1) :
    ∃ (b : E →ᴬ[ℝ] ℝ) (w : E) (T : OpenPartialHomeomorph E E),
      b.contLinear w = 1 ∧ psi.contLinear w = 0 ∧ b x = 0 ∧
      x ∈ T.source ∧ T x = x ∧ T.source ⊆ interior K.space ∧
      T ∈ piecewiseAffineGroupoid E ∧
      (∀ y ∈ T.source, (0 ≤ psi y ∧ f x ≤ f y) ↔ 0 ≤ psi (T y)) ∧
      (∀ y ∈ T.source,
        (psi y = 0 ∧ f x ≤ f y) ↔ (psi (T y) = 0 ∧ 0 ≤ b (T y))) ∧
      ∀ y ∈ T.source,
        (f y = f x ∧ 0 ≤ psi y) ↔ (psi (T y) = 0 ∧ b (T y) ≤ 0) := by
  have hpsix : psi x = 0 := hzero x hxB
  obtain ⟨ell, w, H, hellw, hpsiw, hxH, hHx, hHs, _, hHPL, hheight, hHpsi, _⟩ :=
    K.exists_nonvertex_height_chart_preserving_affine hK hf hx hreg B hBK hxB
      psi (fun y hy => (hzero y hy).trans hpsix.symm)
  let b := ell - ContinuousAffineMap.const ℝ E (f x)
  have hbw : b.contLinear w = 1 := by
    simpa only [b, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using hellw
  have hbx : b x = 0 := by
    have hellx : ell x = f x := by simpa only [hHx] using hheight x hxH
    change ell x - f x = 0
    rw [hellx, sub_self]
  let v : E := u - b.contLinear u • w
  have hpsiv : psi.contLinear v = 1 := by
    dsimp only [v]
    rw [map_sub, map_smul, hu, hpsiw, smul_zero, sub_zero]
  have hbv : b.contLinear v = 0 := by
    dsimp only [v]
    rw [map_sub, map_smul, hbw]
    change b.contLinear u - b.contLinear u * 1 = 0
    ring
  obtain ⟨C, hCPL, _, _, hCfix, hCquad, hCold, hCnew⟩ :=
    psi.exists_corner_straightening b v w hpsiv hbv hpsiw hbw
  let T := H.trans C.toOpenPartialHomeomorph
  have hbH (y : E) (hy : y ∈ H.source) : b (H y) = f y - f x := by
    change ell (H y) - f x = f y - f x
    rw [hheight y hy]
  refine ⟨b, w, T, hbw, hpsiw, hbx, ⟨hxH, mem_univ _⟩, ?_,
    (fun y hy => hHs hy.1), (piecewiseAffineGroupoid E).trans hHPL hCPL, ?_, ?_, ?_⟩
  · change C (H x) = x
    rw [hHx]
    exact hCfix x hpsix hbx
  · intro y hy
    change (0 ≤ psi y ∧ f x ≤ f y) ↔ 0 ≤ psi (C (H y))
    simpa only [hHpsi y, hbH y hy.1, sub_nonneg] using hCquad (H y)
  · intro y hy
    change (psi y = 0 ∧ f x ≤ f y) ↔ (psi (C (H y)) = 0 ∧ 0 ≤ b (C (H y)))
    simpa only [hHpsi y, hbH y hy.1, sub_nonneg] using hCold (H y)
  · intro y hy
    change (f y = f x ∧ 0 ≤ psi y) ↔ (psi (C (H y)) = 0 ∧ b (C (H y)) ≤ 0)
    simpa only [hHpsi y, hbH y hy.1, sub_eq_zero] using hCnew (H y)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.CompactPLRegularLevels
section
/-!
# Regular levels of compactly supported PL functions

A finite local affine cover of the complete compact middle
band is selected before excluding its vertex heights. Every
point of the resulting actual level has a compatible PL
height chart. No global triangulation or sphere boundary is
assumed. See Hamilton 1976, Lemma 2, pp. 64--66, Hudson 1969,
pp. 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- A compactly supported PL function admits an actual
regular level in every strictly positive open interval.
Its superlevel is compact and every exact level point
has a compatible PL chart retaining the same height.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem exists_compact_PL_regular_superlevel
    {M E ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {w : M → ℝ} (hw : Continuous w)
    (hwPL : ∀ i, LocallyPiecewiseAffineOn (w ∘ (e i).symm) (e i).target)
    {C : Set M} (hC : IsCompact C) (hzero : ∀ x, x ∉ C → w x = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b, IsCompact {x | t ≤ w x} ∧
      ∀ x : M, w x = t →
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : OpenPartialHomeomorph M E),
          ell.contLinear v = 1 ∧ x ∈ H.source ∧
          (∀ i, (e i).symm.trans H ∈ piecewiseAffineGroupoid E) ∧
          ∀ y ∈ H.source, ell (H y) = w y := by
  classical
  let S : Set M := w ⁻¹' Icc a b
  have hSC : S ⊆ C := by
    intro x hx
    by_contra hxc
    have hax : a ≤ w x := hx.1
    rw [hzero x hxc] at hax
    exact (not_le_of_gt ha) hax
  have hS : IsCompact S := hC.of_isClosed_subset (isClosed_Icc.preimage hw) hSC
  have hchoose (x : S) : ∃ (i : ι) (K : SimplicialComplex ℝ E),
      K.faces.Finite ∧ (x : M) ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.AffineOnFaces (w ∘ (e i).symm) := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨K, hK, hxK, hKt, hfK⟩ := hwPL i (e i x) ((e i).mapsTo hxi)
    exact ⟨i, K, hK, hxi, hxK, hKt, hfK⟩
  choose i K hK hsource hxK hKt hfK using hchoose
  let V : S → Set M := fun x => (e (i x)).source ∩ (e (i x)) ⁻¹' interior (K x).space
  have hV (x : S) : IsOpen (V x) :=
    (e (i x)).continuousOn_toFun.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  have hxV (x : S) : (x : M) ∈ V x := ⟨hsource x, hxK x⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let F : Set ℝ := ⋃ x ∈ s, (w ∘ (e (i x)).symm) '' (K x).vertices
  have hF : F.Finite := s.finite_toSet.biUnion fun x _ =>
    ((K x).finite_vertices_of_finite_faces (hK x)).image _
  obtain ⟨t, ht, htF⟩ := (Ioo_infinite hab).exists_notMem_finite hF
  have ht0 : 0 < t := ha.trans ht.1
  have hlevelC : {x | t ≤ w x} ⊆ C := by
    intro x hx
    by_contra hxc
    have htx : t ≤ w x := hx
    rw [hzero x hxc] at htx
    exact (not_le_of_gt ht0) htx
  refine ⟨t, ht, hC.of_isClosed_subset (isClosed_le continuous_const hw) hlevelC, ?_⟩
  intro x hxt
  have hxS : x ∈ S := by
    change w x ∈ Icc a b
    rw [hxt]
    exact ⟨ht.1.le, ht.2.le⟩
  obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp (hs hxS)
  have hheight : (w ∘ (e (i q)).symm) (e (i q) x) = t := by
    change w ((e (i q)).symm (e (i q) x)) = t
    rw [(e (i q)).left_inv hxq.1, hxt]
  have hreg : ∀ z ∈ (K q).vertices,
      (w ∘ (e (i q)).symm) z ≠ (w ∘ (e (i q)).symm) (e (i q) x) := by
    intro z hz heq
    apply htF
    exact mem_iUnion₂.mpr ⟨q, hqs, z, hz, heq.trans hheight⟩
  obtain ⟨ell, v, H, hell, hxH, _, _, _, hHPL, hHheight⟩ :=
    (K q).exists_nonvertex_height_chart (hK q) (hfK q) hxq.2 hreg
  let T := (e (i q)).trans H
  refine ⟨ell, v, T, hell, ⟨hxq.1, hxH⟩, ?_, ?_⟩
  · intro j
    change (e j).symm.trans ((e (i q)).trans H) ∈ piecewiseAffineGroupoid E
    rw [← OpenPartialHomeomorph.trans_assoc]
    exact (piecewiseAffineGroupoid E).trans (hcompat j (i q)) hHPL
  · intro y hy
    change ell (H (e (i q) y)) = w y
    rw [hHheight (e (i q) y) hy.2]
    change w ((e (i q)).symm (e (i q) y)) = w y
    rw [(e (i q)).left_inv hy.1]

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.CompactPLRelativeRegularLevels
section
/-!

# One regular PL level with all original boundary corners

A finite cover of the compact original-boundary band is
chosen before the level. Avoiding its vertex heights and
then applying the ambient supplier gives one level with
all ambient height charts and all actual relative corner
charts, retaining both labelled faces. See Hatcher,
Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- One positive regular scalar level has both its complete
ambient height charts and all relative corner charts along
an actual original PL boundary. The literal ambient and
relative superlevels are compact, and every corner chart
retains the entire local old face and new face.
See Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_compact_PL_relative_regular_level
    {M E ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {w : M → ℝ} (hw : Continuous w)
    (hwPL : ∀ i, LocallyPiecewiseAffineOn (w ∘ (e i).symm) (e i).target)
    {Q R : Set M} (hQ : IsCompact Q) (hzero : ∀ x, x ∉ Q → w x = 0)
    (hR : IsClosed R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (u : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear u = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b,
      IsCompact {x | t ≤ w x} ∧ IsCompact {x | x ∈ R ∧ t ≤ w x} ∧
      (∀ x : M, w x = t →
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : OpenPartialHomeomorph M E),
          ell.contLinear v = 1 ∧ x ∈ H.source ∧
          (∀ i, (e i).symm.trans H ∈ piecewiseAffineGroupoid E) ∧
          ∀ y ∈ H.source, ell (H y) = w y) ∧
      ∀ x ∈ frontier R, w x = t →
        ∃ (psi ell : E →ᴬ[ℝ] ℝ) (u v : E) (C : OpenPartialHomeomorph M E),
          psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ ell.contLinear v = 1 ∧
          x ∈ C.source ∧ psi (C x) = 0 ∧ ell (C x) = 0 ∧
          (∀ i, (e i).symm.trans C ∈ piecewiseAffineGroupoid E) ∧
          (∀ y ∈ C.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ psi (C y)) ∧
          (∀ y ∈ C.source,
            (y ∈ frontier R ∧ t ≤ w y) ↔ (psi (C y) = 0 ∧ 0 ≤ ell (C y))) ∧
          ∀ y ∈ C.source,
            (w y = t ∧ y ∈ R) ↔ (psi (C y) = 0 ∧ ell (C y) ≤ 0) := by
  classical
  have hbandQ : w ⁻¹' Icc a b ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hax : a ≤ w x := hx.1
    rw [hzero x hxQ] at hax
    exact (not_le_of_gt ha) hax
  have hband : IsCompact (w ⁻¹' Icc a b) :=
    hQ.of_isClosed_subset (isClosed_Icc.preimage hw) hbandQ
  let S : Set M := (w ⁻¹' Icc a b) ∩ frontier R
  have hS : IsCompact S := hband.inter_right isClosed_frontier
  obtain ⟨s, B, psi, u, K, hnorm, hK, _, hfK, halign, hBPL, hBR, hcoverB⟩ :=
    exists_finite_PL_boundary_chart_cover e hcover hwPL hS inter_subset_right hboundary
  let Z : Set ℝ := ⋃ i : s, (w ∘ (B i).symm) '' (K i).vertices
  have hZ : Z.Finite := finite_iUnion fun i =>
    ((K i).finite_vertices_of_finite_faces (hK i)).image _
  obtain ⟨z, hz, hzZ⟩ := (Ioo_infinite hab).exists_notMem_finite hZ
  have hopen : IsOpen (Ioo a b \ Z) := isOpen_Ioo.inter hZ.isClosed.isOpen_compl
  obtain ⟨l, r, hlr, hsub⟩ := hopen.exists_Ioo_subset ⟨z, hz, hzZ⟩
  let m : ℝ := (l + r) / 2
  have hml : l < m := by dsimp only [m]; linarith
  have hmr : m < r := by dsimp only [m]; linarith
  have hm0 : 0 < m := ha.trans (hsub ⟨hml, hmr⟩).1.1
  obtain ⟨t, ht, hNt, hcharts⟩ := exists_compact_PL_regular_superlevel
    e hcompat hcover hw hwPL hQ hzero hm0 hmr
  have htZ : t ∈ Ioo a b \ Z := hsub ⟨hml.trans ht.1, ht.2⟩
  refine ⟨t, htZ.1, hNt, hNt.inter_left hR, hcharts, ?_⟩
  intro x hxR hxt
  have hxS : x ∈ S := by
    refine ⟨?_, hxR⟩
    change w x ∈ Icc a b
    rw [hxt]
    exact ⟨htZ.1.1.le, htZ.1.2.le⟩
  obtain ⟨i, hxB, hxK⟩ := hcoverB x hxS
  have hlin : (psi i).toAffineMap.linear ≠ 0 := by
    intro hlinzero
    have huvalue : (psi i).toAffineMap.linear (u i) = 1 := hnorm i
    rw [hlinzero, LinearMap.zero_apply] at huvalue
    exact zero_ne_one huvalue
  have himage : (B i).IsImage (frontier R) {z | psi i z = 0} :=
    (B i).isImage_frontier_of_affine_nonneg (psi i) hlin (hBR i)
  have hxpsi : psi i (B i x) = 0 := (himage.apply_mem_iff hxB).mpr hxR
  have hheight : (w ∘ (B i).symm) (B i x) = t := by
    change w ((B i).symm (B i x)) = t
    rw [(B i).left_inv hxB, hxt]
  have hreg : ∀ z ∈ (K i).vertices,
      (w ∘ (B i).symm) z ≠ (w ∘ (B i).symm) (B i x) := by
    intro z hzK heq
    apply htZ.2
    exact mem_iUnion.mpr ⟨i, z, hzK, heq.trans hheight⟩
  let L := (K i).affineZeroSubcomplex (psi i).toAffineMap
  have hLs : L.space = (K i).space ∩ {z | psi i z = 0} :=
    (K i).affineZeroSubcomplex_space (psi i).toAffineMap (halign i)
  have hLK : L ≤ K i := fun _ hs => hs.1
  have hxL : B i x ∈ L.space := by
    rw [hLs]
    exact ⟨interior_subset hxK, hxpsi⟩
  have hLzero : ∀ z ∈ L.space, psi i z = 0 := by
    intro z hzL
    rw [hLs] at hzL
    exact hzL.2
  obtain ⟨ell, v, T, hellv, hpsiv, hellx, hxT, hTx, _, hTPL, hquad, hold, hnew⟩ :=
    (K i).exists_nonvertex_relative_corner_chart (hK i) (hfK i) hxK hreg
      L hLK hxL (psi i) hLzero (u i) (hnorm i)
  let C := (B i).trans T
  have hfy (y : M) (hy : y ∈ (B i).source) :
      (w ∘ (B i).symm) (B i y) = w y := by
    change w ((B i).symm (B i y)) = w y
    rw [(B i).left_inv hy]
  refine ⟨psi i, ell, u i, v, C, hnorm i, hpsiv, hellv, ⟨hxB, hxT⟩, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · change psi i (T (B i x)) = 0
    rw [hTx]
    exact hxpsi
  · change ell (T (B i x)) = 0
    rw [hTx]
    exact hellx
  · intro j
    change (e j).symm.trans ((B i).trans T) ∈ piecewiseAffineGroupoid E
    rw [← trans_assoc]
    exact (piecewiseAffineGroupoid E).trans (hBPL i j) hTPL
  · intro y hy
    change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ psi i (T (B i y))
    simpa only [hheight, hfy y hy.1, (hBR i y hy.1).symm] using hquad (B i y) hy.2
  · intro y hy
    have hyfront : psi i (B i y) = 0 ↔ y ∈ frontier R := himage.apply_mem_iff hy.1
    change (y ∈ frontier R ∧ t ≤ w y) ↔
      (psi i (T (B i y)) = 0 ∧ 0 ≤ ell (T (B i y)))
    simpa only [hheight, hfy y hy.1, hyfront] using hold (B i y) hy.2
  · intro y hy
    change (w y = t ∧ y ∈ R) ↔
      (psi i (T (B i y)) = 0 ∧ ell (T (B i y)) ≤ 0)
    simpa only [hheight, hfy y hy.1, (hBR i y hy.1).symm] using hnew (B i y) hy.2

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.RelativePLSuperlevelFrontier
section
/-!

# The entire frontier of a relative regular superlevel

At one fixed level, relative corner charts, ambient level charts
and original boundary charts assemble into actual compatible
halfspace charts along the entire literal intersection frontier.
Every restriction keeps the same total chart maps. See Hatcher,
Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- At a fixed scalar level, actual corner, ordinary level
and old boundary charts give compatible halfspace charts for
the entire frontier of the literal relative superlevel.
No deformation or new level is chosen. See Hatcher Theorem
3.1, pp. 45--46 and M76 derivation 270. -/
theorem relative_superlevel_frontier_charts
    {M E ι : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M E)
    {w : M → ℝ} (hw : Continuous w) {R : Set M} (hR : IsClosed R) {t : ℝ}
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    (hlevel : ∀ x : M, w x = t →
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, ell (B y) = w y)
    (hcorner : ∀ x ∈ frontier R, w x = t →
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier {y | y ∈ R ∧ t ≤ w y},
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y) := by
  have hrestrict (B : OpenPartialHomeomorph M E)
      (hB : ∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) (U : Set M) :
      ∀ i, (e i).symm.trans (B.restr U) ∈ piecewiseAffineGroupoid E := by
    intro i
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (hB i)).mono
      ((e i).symm.trans (B.restr U)).open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hclosed : IsClosed {y | y ∈ R ∧ t ≤ w y} :=
    hR.inter (isClosed_le continuous_const hw)
  intro x hx
  have hxN : x ∈ R ∧ t ≤ w x := hclosed.closure_subset hx.1
  by_cases hxt : w x = t
  · by_cases hxold : x ∈ frontier R
    · exact hcorner x hxold hxt
    · have hxint : x ∈ interior R := by
        by_contra hxnot
        exact hxold ⟨subset_closure hxN.1, hxnot⟩
      obtain ⟨ell, v, B, hellv, hxB, hBPL, hheight⟩ := hlevel x hxt
      let ell0 := ell - ContinuousAffineMap.const ℝ E t
      let C := B.restr (interior R)
      have hxC : x ∈ C.source := ⟨hxB, by simpa only [interior_interior] using hxint⟩
      refine ⟨ell0, v, C, ?_, hxC, ?_, hrestrict B hBPL _, ?_⟩
      · simpa only [ell0, ContinuousAffineMap.sub_contLinear,
          ContinuousAffineMap.const_contLinear, sub_zero] using hellv
      · change ell (B x) - t = 0
        rw [hheight x hxB, hxt, sub_self]
      · intro y hy
        have hyR : y ∈ R := interior_subset (interior_subset hy.2)
        change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y) - t
        rw [hheight y hy.1]
        simp only [hyR, true_and, sub_nonneg]
  · have hstrict : t < w x := lt_of_le_of_ne hxN.2 (Ne.symm hxt)
    let U : Set M := {y | t < w y}
    have hU : IsOpen U := isOpen_lt continuous_const hw
    have hxold : x ∈ frontier R := by
      refine ⟨subset_closure hxN.1, ?_⟩
      intro hxint
      apply hx.2
      exact interior_maximal
        (show interior R ∩ U ⊆ {y | y ∈ R ∧ t ≤ w y} from
          fun y hy => ⟨interior_subset hy.1, (show t < w y from hy.2).le⟩)
        (isOpen_interior.inter hU) ⟨hxint, hstrict⟩
    obtain ⟨ell, v, B, hellv, hxB, hellx, hBPL, hBR⟩ := hboundary x hxold
    let C := B.restr U
    have hxC : x ∈ C.source := ⟨hxB, hU.interior_eq.symm ▸ hstrict⟩
    refine ⟨ell, v, C, hellv, hxC, hellx, hrestrict B hBPL U, ?_⟩
    intro y hy
    have hyU : y ∈ U := interior_subset hy.2
    have hystrict : t < w y := hyU
    change (y ∈ R ∧ t ≤ w y) ↔ 0 ≤ ell (B y)
    simp only [hystrict.le, and_true, hBR y hy.1]

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactPLRelativeDeformationNeighborhood
section
/-!

# A relative deformation neighborhood in the original manifold

The same original positive superlevel deformation is restricted
to the actual closed cut region. Its complete old boundary is
preserved throughout, and one common regular level supplies the
whole frontier charts and both labelled corner faces. See
Hatcher, Theorem 3.1, pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

/-- An actual finite model retaining the complete original
cut and zero sets gives a compact relative neighborhood of
the unchanged image. Its complete homotopy stays in the
original region and preserves the old boundary. The image
lies in the ambient superlevel interior; the relative
frontier and both labelled corner faces have actual
compatible charts. See Hatcher Theorem 3.1, pp. 45--46
and M76 derivation 270. -/
theorem exists_compact_PL_relative_deformation_neighborhood
    {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {C A R : Set M} (hC : IsCompact C) (hACint : A ⊆ interior C) (hAR : A ⊆ R)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Continuous F)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (halign : K.RespectsAffineHyperplane ell)
    (hR : IsClosed R)
    (hcut : ∀ x ∈ C, x ∈ R ↔ 0 ≤ ell (F x))
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ ell (F x) = 0)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (z : M → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ A, z x = 1) ∧
      let P : Set M := {x | t ≤ z x}
      let N : Set M := {x | x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ A ⊆ interior P ∧ A ⊆ N ∧ N ⊆ interior C ∧
        (∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
          (∀ x : N, T (0, x) = (x : M)) ∧
          (∀ x : N, T (1, x) ∈ A) ∧
          (∀ (tau : I) (x : N), (x : M) ∈ A → T (tau, x) = (x : M)) ∧
          ∀ (tau : I) (x : N), (x : M) ∈ frontier R → T (tau, x) ∈ frontier R) ∧
        (∀ x ∈ frontier N,
          ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
        ∀ x ∈ frontier R, z x = t →
          ∃ (psi eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ psi (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier R ∧ t ≤ z y) ↔ (psi (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ y ∈ R) ↔ (psi (B y) = 0 ∧ eta (B y) ≤ 0) := by
  obtain ⟨z, Q, hQ, _, hz, hzoff, hzPL, hzA, hdeform⟩ :=
    exists_compact_PL_cut_deformation_family e hC hACint K J hK hJ
      H F hF hFPL hHF hJA ell halign
  obtain ⟨t, ht, hP, hN, hlevel, hcorners⟩ :=
    exists_compact_PL_relative_regular_level e hcompat hcover hz hzPL
      hQ hzoff hR hboundary
      (a := (1 / 3 : ℝ)) (b := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have ht0 : 0 < t := lt_trans (by norm_num) ht.1
  have ht1 : t < 1 := lt_trans ht.2 (by norm_num)
  obtain ⟨_, hAP, hPC, D, hDP, hD0, hD1, hDfix, hDpos, hDzero⟩ := hdeform t ht0 ht1
  let P : Set M := {x | t ≤ z x}
  let N : Set M := {x | x ∈ R ∧ t ≤ z x}
  have hNP : N ⊆ P := fun _ hx => hx.2
  have hNC : N ⊆ interior C := hNP.trans hPC
  let j : N → P := fun x => ⟨x, x.property.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let T : C(I × N, M) := ⟨fun p => D (p.1, j p.2),
    D.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd))⟩
  have hTC (tau : I) (x : N) : T (tau, x) ∈ C :=
    interior_subset (hPC (hDP (tau, j x)))
  have hxC (x : N) : (x : M) ∈ C := interior_subset (hNC x.property)
  have hTN (p : I × N) : T p ∈ N := by
    refine ⟨(hcut _ (hTC p.1 p.2)).mpr ?_, hDP (p.1, j p.2)⟩
    exact hDpos p.1 (j p.2) ((hcut _ (hxC p.2)).mp p.2.property.1)
  have hTzero (tau : I) (x : N) (hx : (x : M) ∈ frontier R) :
      T (tau, x) ∈ frontier R := by
    apply (hzero _ (hTC tau x)).mpr
    exact hDzero tau (j x) ((hzero _ (hxC x)).mp hx)
  have hcorner : ∀ x ∈ frontier R, z x = t →
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, (y ∈ R ∧ t ≤ z y) ↔ 0 ≤ psi (B y) := by
    intro x hx hxt
    obtain ⟨psi, eta, u, v, B, hpsi, _, _, hxB, hpsix, _, hBPL, hBR, _, _⟩ :=
      hcorners x hx hxt
    exact ⟨psi, u, B, hpsi, hxB, hpsix, hBPL, hBR⟩
  exact ⟨z, t, ht, hz, hzA, hP, hN, hAP,
    fun x hx => ⟨hAR hx, (show x ∈ P from interior_subset (hAP hx))⟩, hNC,
    ⟨T, hTN, fun x => hD0 (j x), fun x => hD1 (j x),
      fun tau x hx => hDfix tau (j x) hx, hTzero⟩,
    relative_superlevel_frontier_charts e hz hR hboundary hlevel hcorner, hcorners⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralImageRelativeDeformationNeighborhood
section
/-!

# Relative neighborhoods of the literal original PL image

The compact scalar graph model, affine alignment and exact
possibly singular image triangulation are all constructed
from the original map and original cut scalar. The resulting
relative deformation retains the whole old boundary and
both labelled corner faces. See Hatcher, Theorem 3.1,
pp. 45--46 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace OpenPartialHomeomorph

/-- A finite original PL image in an actual scalar cut has
a compact relative deformation neighborhood inside the
prescribed open region. The complete image, old-boundary
homotopy, whole-frontier charts and labelled corner faces
are retained. Source injectivity is not required. See
Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 270. -/
theorem exists_polyhedral_image_relative_deformation_neighborhood
    {M E D ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : PolyhedralPLInCharts e f S.space)
    {W R : Set M} (hW : IsOpen W) (hfW : MapsTo f S.space W)
    (hfR : MapsTo f S.space R) (hR : IsClosed R)
    {r : M → ℝ} (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target)
    (hcut : ∀ x ∈ W, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ W, x ∈ frontier R ↔ r x = 0)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ psi (B y)) :
    ∃ (z : M → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ f '' S.space, z x = 1) ∧
      let P : Set M := {x | t ≤ z x}
      let N : Set M := {x | x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ f '' S.space ⊆ interior P ∧
        f '' S.space ⊆ N ∧ N ⊆ W ∧
        (∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
          (∀ x : N, T (0, x) = (x : M)) ∧
          (∀ x : N, T (1, x) ∈ f '' S.space) ∧
          (∀ (tau : I) (x : N), (x : M) ∈ f '' S.space → T (tau, x) = (x : M)) ∧
          ∀ (tau : I) (x : N), (x : M) ∈ frontier R → T (tau, x) ∈ frontier R) ∧
        (∀ x ∈ frontier N,
          ∃ (psi : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear v = 1 ∧ x ∈ B.source ∧ psi (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
        ∀ x ∈ frontier R, z x = t →
          ∃ (psi eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph M E),
            psi.contLinear u = 1 ∧ psi.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ psi (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ psi (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier R ∧ t ≤ z y) ↔ (psi (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ y ∈ R) ↔ (psi (B y) = 0 ∧ eta (B y) ≤ 0) := by
  classical
  let A : Set M := f '' S.space
  have hA : IsCompact A := (S.isCompact_space_of_finite hS).image_of_continuousOn hf.continuousOn
  have hAW : A ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfW hx
  have hAR : A ⊆ R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfR hx
  obtain ⟨s, G, C, K, H, hC, hAC, hCW, hK, hG, hGPL, hGr, _, hHG, _⟩ :=
    exists_compact_PL_scalar_neighborhood_model e hcompat hcover hr hrPL hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (s → ℝ × E) ℝ).toContinuousAffineMap.toAffineMap
  have hellG (x : M) : ell (G x) = r x := hGr x
  let n := hK.toFinset.sup Finset.card
  have hn (b : Finset ((s → ℝ × E) × ℝ)) (hb : b ∈ K.faces) : b.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hb)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, hLell⟩ := K.exists_subdivision_respectsAffineHyperplane hK hn ell
  let H' : C ≃ₜ L.space := H.trans (Homeomorph.setCongr hLK.space_eq.symm)
  have hHG' (x : C) : (H' x : (s → ℝ × E) × ℝ) = G x := hHG x
  have hGf : FinitePiecewiseAffineOn (G ∘ f) S.space :=
    hf.finitePiecewiseAffineOn_comp S hS hGPL
  obtain ⟨J, hJ, hJs⟩ := hGf.exists_finite_triangulation_image
  have hJA : J.space = G '' A := hJs.trans (image_image G f S.space).symm
  have hcutC (x : M) (hx : x ∈ C) : x ∈ R ↔ 0 ≤ ell (G x) := by
    rw [hellG]
    exact hcut x (hCW hx)
  have hzeroC (x : M) (hx : x ∈ C) : x ∈ frontier R ↔ ell (G x) = 0 := by
    rw [hellG]
    exact hzero x (hCW hx)
  obtain ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, hNC, hT, hfront, hcorner⟩ :=
    exists_compact_PL_relative_deformation_neighborhood e hcompat hcover hC hAC hAR
      L J hL hJ H' G hG hGPL hHG' hJA ell hLell hR hcutC hzeroC hboundary
  exact ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN,
    hNC.trans (interior_subset.trans hCW), hT, hfront, hcorner⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.OriginalStageNeighborhood
section
/-!
# The actual compact relative neighborhood of an original stage

The full original halfspace charts, pulled back through the retained
projection, construct the compact relative region and its entire
frontier. The original deformation is corestricted to this same region,
with the same fixed image and whole old boundary.
See Hatcher's 3-manifold notes, p. 46, and Dehn derivation 009.
-/

set_option autoImplicit false

open Set Geometry unitInterval

namespace Geometry.OriginalPLTower

variable {U E M ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C R : Set M}

/-- Construct the actual compact relative neighborhood from the
original source image and original domain. The scalar, full frontier
charts, intrinsic deformation and both labelled corner faces belong
to this same region. See Dehn derivation 009. -/
theorem Stage.exists_compact_relative_neighborhood
    (s : Stage e S f r C) (hS : S.faces.Finite)
    (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target)
    (hcut : ∀ x ∈ C, x ∈ R ↔ 0 ≤ r x)
    (hzero : ∀ x ∈ C, x ∈ frontier R ↔ r x = 0)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (z : s.Carrier → ℝ) (t : ℝ), t ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧
      Continuous z ∧ (∀ x ∈ s.sourceMap '' S.space, z x = 1) ∧
      let P : Set s.Carrier := {x | t ≤ z x}
      let N : Set s.Carrier := {x | s.projection x ∈ R ∧ t ≤ z x}
      IsCompact P ∧ IsCompact N ∧ s.sourceMap '' S.space ⊆ interior P ∧
        s.sourceMap '' S.space ⊆ N ∧
        (∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (s.sourceMap '' S.space))),
          range a = Subtype.val ⁻¹' (s.sourceMap '' S.space) ∧
          ∀ (tau : I) (x : N), (x : s.Carrier) ∈ frontier (s.projection ⁻¹' R) →
            (H (tau, x) : s.Carrier) ∈ frontier (s.projection ⁻¹' R)) ∧
        (∀ x ∈ frontier N,
          ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph s.Carrier E),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        ∀ x ∈ frontier (s.projection ⁻¹' R), z x = t →
          ∃ (ell eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph s.Carrier E),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (s.projection ⁻¹' R) ∧ t ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = t ∧ s.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0) := by
  have hsourceR : MapsTo s.sourceMap S.space (s.projection ⁻¹' R) := by
    intro x hx
    change s.projection (s.sourceMap x) ∈ R
    rw [s.source_eq x hx]
    exact hfR hx
  have hcut' (x : s.Carrier) (_ : x ∈ (univ : Set s.Carrier)) :
      x ∈ s.projection ⁻¹' R ↔ 0 ≤ (r ∘ s.projection) x :=
    hcut (s.projection x) (s.projection_mem x)
  have hzero' (x : s.Carrier) (_ : x ∈ (univ : Set s.Carrier)) :
      x ∈ frontier (s.projection ⁻¹' R) ↔ (r ∘ s.projection) x = 0 := by
    rw [s.frontier_region R]
    exact hzero (s.projection x) (s.projection_mem x)
  obtain ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, _, hT, hfront, hcorner⟩ :=
    OpenPartialHomeomorph.exists_polyhedral_image_relative_deformation_neighborhood
      s.charts s.compatible s.cover S hS s.sourcePL
      isOpen_univ (fun _ _ => mem_univ _) hsourceR (hR.preimage s.projection.continuous)
      (hr.comp s.projection.continuous) (s.cutPL hrPL) hcut' hzero'
      (s.halfspace_boundary hboundary)
  obtain ⟨T, hTN, hT0, hT1, hfix, hTzero⟩ := hT
  obtain ⟨a, H, hHT, ha⟩ :=
    ContinuousMap.exists_intrinsic_image_homotopy T hTN hT0 hT1 hfix
  refine ⟨z, t, ht, hz, hzA, hP, hN, hAP, hAN, ⟨a, H, ha, ?_⟩, hfront, hcorner⟩
  intro tau x hx
  rw [hHT (tau, x)]
  exact hTzero tau x hx

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalTerminalPair
section
/-!
# The actual compact terminal pair of the original PL source

Start with the original map and domain. Construct its first stage,
finite actual covering chain, compact relative terminal region, original
finite boundary pair and literal degree-one chain exactness. All chart
projections and both same-image deformations belong to these same sets.
See Hatcher's 3-manifold notes, pp. 45--46, and Dehn derivation 009.
No purity, sphere or disk conclusion is inferred here.
-/

set_option autoImplicit false

universe u v w z

open Set Topology Geometry unitInterval
open PreAbstractSimplicialComplex.ModTwoCochains

namespace Geometry.OriginalPLTower

variable {U : Type u} {E : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]

/-- Construct the entire actual relative terminal pair from the
original finite PL map. The full old boundary, finite chain, original
chart coordinates and exact incidence maps remain explicit.
See Hatcher p. 46 and Dehn derivation 009. -/
theorem exists_original_terminal_pair
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : U → M} (hf : PolyhedralPLInCharts e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (C : Set M) (s0 st : Stage e S f r C),
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      (∀ (Y : Type (max w v)) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False) ∧
      ∃ (z : st.Carrier → ℝ) (c : ℝ) (N : Set st.Carrier),
        c ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧ Continuous z ∧
        N = {x | st.projection x ∈ R ∧ c ≤ z x} ∧
        IsCompact N ∧ IsCompact {x | c ≤ z x} ∧
        st.sourceMap '' S.space ⊆ interior {x | c ≤ z x} ∧
        st.sourceMap '' S.space ⊆ N ∧
        (∀ x ∈ frontier N,
          ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph st.Carrier E),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        (∀ x ∈ frontier (st.projection ⁻¹' R), z x = c →
          ∃ (ell eta : E →ᴬ[ℝ] ℝ) (u v : E) (B : OpenPartialHomeomorph st.Carrier E),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (st.projection ⁻¹' R) ∧ c ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = c ∧ st.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0)) ∧
        ∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (st.sourceMap '' S.space))),
          range a = Subtype.val ⁻¹' (st.sourceMap '' S.space) ∧
          (∀ (tau : I) (x : N), (x : st.Carrier) ∈ frontier (st.projection ⁻¹' R) →
            (H (tau, x) : st.Carrier) ∈ frontier (st.projection ⁻¹' R)) ∧
          ∃ (p : Finset N) (F : st.Carrier → (p → ℝ × E))
            (K L : SimplicialComplex ℝ (p → ℝ × E)) (J : N ≃ₜ K.space),
            Continuous F ∧
            (∀ k, LocallyPiecewiseAffineOn (F ∘ (st.charts k).symm) (st.charts k).target) ∧
            K.faces.Finite ∧ L ≤ K ∧ L.faces.Finite ∧
            K.space = F '' N ∧ L.space = F '' frontier N ∧
            (∀ x : N, (J x : (p → ℝ × E)) = F x) ∧
            (∀ x : N, (J x : (p → ℝ × E)) ∈ L.space ↔ (x : st.Carrier) ∈ frontier N) ∧
            (∀ x ∈ N, ∃ (k : st.Index) (V : Set st.Carrier) (b : (p → ℝ × E) →ᴬ[ℝ] E),
              IsOpen V ∧ x ∈ V ∧ V ⊆ (st.charts k).source ∧
                EqOn (b ∘ F) (st.charts k) V) ∧
            ∀ [Fintype K.vertices],
              let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
              LinearMap.ker (edgeCoboundary A) = LinearMap.range (vertexCoboundary A) ∧
                LinearMap.range (edgeCoboundary A).dualMap =
                  LinearMap.ker (vertexCoboundary A).dualMap := by
  obtain ⟨r, W, _, q, C, s0, _, _, _, hCW, hr, hrPL, _, _,
    hqinj, hF, hs0, hcut⟩ :=
    exists_original_graph_stage e hcompat hcover S hS hf v0 hfR hboundary
  have hterminalExists : ∃ st : Stage e S f r C, Reaches s0 st ∧
      ∀ (Y : Type (max w v)) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False :=
    exists_terminal_reachable q hqinj hF hS v0 hr hrPL s0
  obtain ⟨st, hreach, hterm⟩ := hterminalExists
  obtain ⟨z, c, hc, hz, _, hP, hN, hAP, hAN, hdeform, hfront, hcorner⟩ :=
    st.exists_compact_relative_neighborhood hS hfR hR hr hrPL
      (fun x hx => (hcut x (hCW hx)).1)
      (fun x hx => (hcut x (hCW hx)).2.1) hboundary
  let N : Set st.Carrier := {x | st.projection x ∈ R ∧ c ≤ z x}
  obtain ⟨a, H, ha, hHfront⟩ := hdeform
  obtain ⟨p, F, K, L, J, hFc, hFPL, hK, hLK, hL, hKs, hLs, hJF, hbound, hproj⟩ :=
    OpenPartialHomeomorph.exists_compact_PL_domain_finite_pair
      st.charts st.compatible st.cover hN hfront
  refine ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, rfl,
    hN, hP, hAP, hAN, hfront, hcorner, a, H, ha, hHfront,
    p, F, K, L, J, hFc, hFPL, hK, hLK, hL, hKs, hLs, hJF, hbound, hproj, ?_⟩
  intro instK
  have hend (x : st.Carrier) : st.endpoint x ∈ st.sourceMap '' S.space := by
    rw [← st.endpoint_range]
    exact mem_range_self x
  have haend (x : N) : (a x : st.Carrier) ∈ st.sourceMap '' S.space :=
    ha.subset (mem_range_self x)
  let B := K.finiteBarycentricHomeomorph.trans J.symm
  exact ⟨ker_edgeCoboundary_eq_range_vertexCoboundary
    K.vertexAbstractComplex.toPreAbstractSimplicialComplex
    K.vertexAbstractComplex.singleton_mem hAN st.deformation hend H haend B hterm,
    range_boundary2_eq_ker_boundary1 K.vertexAbstractComplex.toPreAbstractSimplicialComplex
      K.vertexAbstractComplex.singleton_mem hAN st.deformation hend H haend B hterm⟩

end Geometry.OriginalPLTower
end
