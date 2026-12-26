-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL041
import MyMathProject.TopologyPilot.HKPL048
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL053
import MyMathProject.TopologyPilot.HKPL054
import MyMathProject.TopologyPilot.HKPL055
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL057
import MyMathProject.TopologyPilot.HKPL058

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.NestedRetainedFibers
section
set_option maxHeartbeats 1200000
/-!
# Exact double fibers after nested annulus insertion

The actual inner disk homeomorphism and unchanged exterior give the
retained source copy. The inserted embedded annulus has singleton fibers,
including both seams, so every new double point is an old retained pair.
See Dehn022, section 10, and Hatcher 2014, section 3.1, pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip
open PoincareMT.M76.Dehn PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Transport the literal double relation of the constructed nested map.
Only the actual disk copy, embedded collar and seam equations are used. -/
theorem exists_nested_retained_fibers
    {X : Type*} {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hinjI : Function.Injective I)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1) (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (H : closure Q.inside ≃ₜ closure I.inside) (hH : H.IsFinitePL)
    {L d : ℝ} (c : squareAnnulus L d ≃ₜ ↥(closure P.inside \ I.inside))
    (f g : V2 → X) (a : P2 → X)
    (ha : Function.Injective (fun p : squareAnnulus L d => a p))
    (hkeep : ∀ x : closure Q.inside, g (H x) = f x)
    (hout : EqOn g f (D \ P.inside))
    (hcollar : ∀ p : squareAnnulus L d, g (c p) = a p)
    (hcross : ∀ x ∈ closure P.inside \ I.inside,
      ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y ↔ x = y) :
    ∃ j : (closure Q.inside ∪ (D \ P.inside) : Set V2) → V2,
      RetainedSquareMapFacts f g _ j ∧
      (∀ x : closure Q.inside, j ⟨x, Or.inl x.property⟩ = (H x : V2)) ∧
      (∀ x : ↥(D \ P.inside), j ⟨x, Or.inr x.property⟩ = x) ∧
      (∃ J : V2 → V2, FinitePiecewiseAffineOn J (closure Q.inside ∪ (D \ P.inside)) ∧
        ∀ x : (closure Q.inside ∪ (D \ P.inside) : Set V2), J x = j x) := by
  classical
  obtain ⟨hcover, _, _, hIO, _, hclosedO, _⟩ :=
    nested_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP
  obtain ⟨_, _, _, hQball⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  obtain ⟨_, _, _, hPball⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  have hQO : Disjoint (closure Q.inside) (D \ P.inside) :=
    hIO.mono_left (hQI.trans subset_closure)
  let jA : closure Q.inside → V2 := fun x => H x
  let jB : ↥(D \ P.inside) → V2 := Subtype.val
  let j := joinSourceCopies hQO jA jB
  have hrA : range jA = closure I.inside := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (H y).property
    · intro hx
      exact ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩
  have hrB : range jB = D \ P.inside := Subtype.range_val
  have hr : range j = closure I.inside ∪ (D \ P.inside) := by
    rw [joinSourceCopies_range, hrA, hrB]
  have hji : Function.Injective j := joinSourceCopies_injective hQO
    (Subtype.val_injective.comp H.injective) Subtype.val_injective
    (by rwa [hrA, hrB])
  have hjc : Continuous j := joinSourceCopies_continuous hQO isClosed_closure hclosedO
    (continuous_subtype_val.comp H.continuous) continuous_subtype_val
  have hcov : range j ∪ (closure P.inside \ I.inside) = D := by
    rw [hr]
    simpa only [union_assoc, union_left_comm, union_comm] using hcover
  have hkeep' (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) : g (j x) = f x :=
    joinSourceCopies_target hQO hkeep (fun y => hout y.property) x
  have hsingle : ∀ z ∈ closure P.inside \ I.inside, ∀ w ∈ D,
      g w = g z → w = z := by
    intro z hz w hw heq
    rcases hcov.symm.subset hw with hwj | hwc
    · exact ((hcross z hz w (hr.subset hwj)).mp heq.symm).symm
    · let p := c.symm ⟨z, hz⟩
      let q := c.symm ⟨w, hwc⟩
      have hp : (c p : V2) = z := congrArg Subtype.val (c.apply_symm_apply _)
      have hq : (c q : V2) = w := congrArg Subtype.val (c.apply_symm_apply _)
      have he : a q = a p := by rw [← hcollar, ← hcollar, hp, hq]; exact heq
      exact hq.symm.trans ((congrArg (fun v => (c v : V2)) (ha he)).trans hp)
  have hmap (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) : j x ∈ D :=
    hcov.subset (Or.inl (mem_range_self x))
  have hbd (x : (closure Q.inside ∪ (D \ P.inside) : Set V2)) :
      j x ∈ R ↔ (x : V2) ∈ R := by
    rcases x.property with hx | hx
    · rw [show j x = jA ⟨x, hx⟩ from joinSourceCopies_left hQO jA jB x hx]
      have hleft : jA ⟨x, hx⟩ ∈ ball 0 1 :=
        hPball (subset_closure (hIP (H ⟨x, hx⟩).property))
      have hright : (x : V2) ∈ ball 0 1 := hQball hx
      exact iff_of_false (fun h => (ne_of_lt hleft) h) (fun h => (ne_of_lt hright) h)
    · rw [show j x = jB ⟨x, hx⟩ from joinSourceCopies_right hQO jA jB x hx]
  refine ⟨j, ⟨union_subset (hQball.trans ball_subset_closedBall) sdiff_subset,
    hji, hjc, hmap, hkeep', hbd,
    retained_double_relation_eq j hji hcov hkeep' hsingle,
    retained_double_locus_eq j hji hcov hkeep' hsingle⟩,
    (fun x => joinSourceCopies_left hQO jA jB _ x.property),
    (fun x => joinSourceCopies_right hQO jA jB _ x.property), ?_⟩
  obtain ⟨J, hJ, hJval⟩ := hH
  obtain ⟨_, K, hK, hKs⟩ := exists_polygon_source_complement P hP hinjP hPsq
  have hid : FinitePiecewiseAffineOn (id : V2 → V2) (D \ P.inside) :=
    ⟨K, hK, hKs, fun _ _ => ⟨ContinuousAffineMap.id ℝ V2, fun _ _ => rfl⟩⟩
  exact joinSourceCopies_exists_finitePL_extension hQO jA jB
    ⟨J, hJ, fun x => (hJval x).symm⟩ ⟨id, hid, fun _ => rfl⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceDiskBoundary
section
set_option maxHeartbeats 1200000
/-!
# Whole boundaries under finite PL source disk copies

The finite PL image ball has the same carrier as the target ball.
Uniqueness of its intrinsic boundary therefore identifies the whole rim,
without imposing a separate boundary condition on the disk copy.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

theorem finitePL_ball_homeomorph_boundary
    {V E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S B : Set E} {T C : Set F}
    (hS : IsFinitePLBallPair V S B) (hT : IsFinitePLBallPair V T C)
    (H : S ≃ₜ T) (hH : H.IsFinitePL) (x : S) :
    (H x : F) ∈ C ↔ (x : E) ∈ B := by
  obtain ⟨f, hf, hfval⟩ := hH
  have hi : InjOn f S := by
    intro y hy z hz he
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hfval ⟨y, hy⟩).trans (he.trans (hfval ⟨z, hz⟩).symm))))
  have him : f '' S = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hfval ⟨z, hz⟩]
      exact (H ⟨z, hz⟩).property
    · intro hy
      exact ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property,
        (hfval _).symm.trans (congrArg Subtype.val (H.apply_symm_apply _))⟩
  have hb := hS.image hf hi
  rw [him] at hb
  have hboundary : f '' B = C := hb.boundary_eq_of_same_carrier hT
  rw [hfval, ← hboundary]
  constructor
  · rintro ⟨y, hy, he⟩
    exact hi (hS.1 hy) x.property he ▸ hy
  · intro hx
    exact mem_image_of_mem f hx

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.NestedSourceRestriction
section
set_option maxHeartbeats 1200000
/-!
# Open retained source neighborhoods after nested circle surgery

The actual inner disk copy preserves its whole intrinsic boundary.
Removing the discarded closed annulus therefore gives an open source
homeomorphism containing every retained old double point. This is the
source neighborhood needed to transport the original raw crossing charts.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1

theorem nested_retained_open_source_restriction
    {X : Type*} {f g : V2 → X} {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hI : I.HasSimplicialEdges) (hinjI : Function.Injective I)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (H : closure Q.inside ≃ₜ closure I.inside) (hH : H.IsFinitePL)
    (j : (closure Q.inside ∪ (D \ P.inside) : Set V2) → V2)
    (facts : RetainedSquareMapFacts f g _ j)
    (hjQ : ∀ x : closure Q.inside, j ⟨x, Or.inl x.property⟩ = (H x : V2))
    (hjO : ∀ x : ↥(D \ P.inside), j ⟨x, Or.inr x.property⟩ = x)
    (havoid : ∀ x ∈ closure Q.inside ∪ (D \ P.inside),
      x ∈ doubleLocusOn f D → x ∉ closure P.inside \ Q.inside) :
    Nonempty (RetainedSourceOpenHomeomorph f g _ j) := by
  obtain ⟨hcover, hseam, _, _, hclosedC, hclosedO, _⟩ :=
    nested_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP
  obtain ⟨hQball, hiQ, hfQ, _⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ convex_univ (subset_univ _)
  obtain ⟨hIball, _, _, _⟩ := polygon_source_region I
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hI hinjI convex_univ (subset_univ _)
  have hQrim : Q.boundary ℝ = closure Q.inside \ Q.inside := by
    rw [← hfQ, frontier, isClosed_closure.closure_eq, hiQ]
  have hK : IsCompact (closure Q.inside ∪ (D \ P.inside)) :=
    hQball.isCompact.union ((isCompact_closedBall _ _).of_isClosed_subset hclosedO sdiff_subset)
  have hB : IsClosed (closure P.inside \ Q.inside) :=
    isClosed_closure.sdiff (hiQ ▸ isOpen_interior)
  have holdcover : D ⊆ (closure Q.inside ∪ (D \ P.inside)) ∪
      (closure P.inside \ Q.inside) := by
    intro x hx
    by_cases hp : x ∈ P.inside
    · by_cases hq : x ∈ Q.inside
      · exact Or.inl (Or.inl (subset_closure hq))
      · exact Or.inr ⟨subset_closure hp, hq⟩
    · exact Or.inl (Or.inr ⟨hx, hp⟩)
  have hnewcover : D ⊆ range j ∪ (closure P.inside \ I.inside) := by
    intro x hx
    rcases hcover.symm.subset hx with (hi | hc) | ho
    · let y := H.symm ⟨x, hi⟩
      refine Or.inl ⟨⟨y, Or.inl y.property⟩, (hjQ y).trans ?_⟩
      exact congrArg Subtype.val (H.apply_symm_apply _)
    · exact Or.inr hc
    · exact Or.inl ⟨⟨x, Or.inr ho⟩, hjO ⟨x, ho⟩⟩
  have hcontact (x : (closure Q.inside ∪ (D \ P.inside) : Set V2))
      (hx : j x ∈ closure P.inside \ I.inside) :
      (x : V2) ∈ closure P.inside \ Q.inside := by
    rcases x.property with hq | ho
    · have hj : j x = (H ⟨x, hq⟩ : V2) := hjQ ⟨x, hq⟩
      have hb : (H ⟨x, hq⟩ : V2) ∈ I.boundary ℝ := hseam ▸
        (show (H ⟨x, hq⟩ : V2) ∈ closure I.inside ∩ (closure P.inside \ I.inside)
          from ⟨(H ⟨x, hq⟩).property, hj ▸ hx⟩)
      have hqb := (finitePL_ball_homeomorph_boundary hQball hIball H hH ⟨x, hq⟩).mp hb
      exact ⟨subset_closure (hIP (subset_closure (hQI hq))), (hQrim ▸ hqb).2⟩
    · have hj : j x = (x : V2) := hjO ⟨x, ho⟩
      exact ⟨(hj ▸ hx).1, fun hq => ho.2 (hIP (subset_closure (hQI (subset_closure hq))))⟩
  exact facts.nonempty_open_source_restriction hK hB hclosedC holdcover hnewcover
    hcontact (fun x hx => havoid x x.property hx)

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.OriginalRetention
section
set_option maxHeartbeats 1200000
/-!
# Retention for the constructed paired-circle collars

The actual source collars determine whole-component retention and exclude
the selected double circles and every replacement seam from retained data.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

theorem PairedCircleCollars.source_cases_retention (G : PairedCircleCollars D L d) :
    closure (G.collar 1).outer.inside ⊆ (G.collar 0).inner.inside ∨
      closure (G.collar 0).outer.inside ⊆ (G.collar 1).inner.inside ∨
      Disjoint (closure (G.collar 0).outer.inside)
        (closure (G.collar 1).outer.inside) := by
  exact G.source_cases

theorem PairedCircleCollars.component_geometry (G : PairedCircleCollars D L d)
    (hd : 0 < d) (j : Fin 2) :
    old.pieces (if j = 0 then i else old.mate i) ⊆
        (G.collar j).outer.inside \ closure (G.collar j).inner.inside ∧
      Disjoint (doubleLocusOn f D2)
        ((G.collar j).outer.boundary ℝ ∪ (G.collar j).inner.boundary ℝ) ∧
      ∀ k, k ≠ (if j = 0 then i else old.mate i) →
        Disjoint (old.pieces k)
          (closure (G.collar j).outer.inside \ (G.collar j).inner.inside) := by
  exact D.actual_collar_component_geometry j hd (G.collar j).chart
    (G.source_clip j) (G.middle_image j) (G.collar j).outer (G.collar j).inner
    (G.collar j).outer_simplicial (G.collar j).outer_injective
    (G.collar j).inner_simplicial (G.collar j).inner_injective
    (G.collar j).nested (G.collar j).carrier false
    (G.collar j).outer_depth (G.collar j).inner_depth

theorem PairedCircleCollars.selected_disjoint_rim (G : PairedCircleCollars D L d)
    (j : Fin 2) : Disjoint (old.pieces (if j = 0 then i else old.mate i)) Q2 := by
  apply disjoint_left.mpr
  intro x hx hq
  obtain ⟨p, _, rfl⟩ := (G.middle_image j).symm.subset hx
  exact disjoint_left.mp sphere_disjoint_ball.symm
    (G.source_interior j ((G.collar j).chart p).property) hq

theorem PairedCircleCollars.nested_retention (G : PairedCircleCollars D L d)
    (hd : 0 < d) (j : Fin 2)
    (hnested : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    let K := closure (G.collar j.rev).inner.inside ∪ (D2 \ (G.collar j).outer.inside)
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      Disjoint (old.pieces (if j = 0 then i else old.mate i) ∪
        old.pieces (if j.rev = 0 then i else old.mate i)) K ∧
      ¬ old.pieces (if j = 0 then i else old.mate i) ⊆ K ∧
      ¬ old.pieces (if j.rev = 0 then i else old.mate i) ⊆ K ∧
      Disjoint (K ∩ doubleLocusOn f D2)
        (closure (G.collar j).outer.inside \ (G.collar j.rev).inner.inside) := by
  obtain ⟨hs₀, hb₀, ha₀⟩ := G.component_geometry hd j
  obtain ⟨hs₁, hb₁, ha₁⟩ := G.component_geometry hd j.rev
  exact old.nested_collar_retention _ _
    (G.collar j).outer (G.collar j).inner
    (G.collar j.rev).outer (G.collar j.rev).inner
    (G.collar j).outer_simplicial (G.collar j).outer_injective
    (G.collar j).inner_simplicial (G.collar j).inner_injective
    (G.collar j.rev).inner_simplicial (G.collar j.rev).inner_injective
    (G.collar j).nested (G.collar j.rev).nested hnested hs₀ hs₁ ha₀ ha₁ hb₀ hb₁

theorem PairedCircleCollars.disjoint_retention (G : PairedCircleCollars D L d)
    (hd : 0 < d)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    let K := (closure (G.collar 0).inner.inside ∪ closure (G.collar 1).inner.inside) ∪
      (D2 \ ((G.collar 0).outer.inside ∪ (G.collar 1).outer.inside))
    (∀ k, old.pieces k ⊆ K ∨ Disjoint (old.pieces k) K) ∧
      (∀ k, k ≠ i → k ≠ old.mate i → old.pieces k ⊆ K) ∧
      Disjoint (old.pieces i ∪ old.pieces (old.mate i)) K ∧
      ¬ old.pieces i ⊆ K ∧ ¬ old.pieces (old.mate i) ⊆ K ∧
      Disjoint (K ∩ doubleLocusOn f D2)
        ((closure (G.collar 0).outer.inside \ (G.collar 0).inner.inside) ∪
          (closure (G.collar 1).outer.inside \ (G.collar 1).inner.inside)) := by
  obtain ⟨hs₀, hb₀, ha₀⟩ := G.component_geometry hd 0
  obtain ⟨hs₁, hb₁, ha₁⟩ := G.component_geometry hd 1
  simpa only [ite_true, ite_false, Fin.isValue, zero_ne_one, one_ne_zero] using
    old.disjoint_collar_retention i (old.mate i)
      (G.collar 0).outer (G.collar 0).inner
      (G.collar 1).outer (G.collar 1).inner
      (G.collar 0).outer_simplicial (G.collar 0).outer_injective
      (G.collar 0).inner_simplicial (G.collar 0).inner_injective
      (G.collar 1).outer_simplicial (G.collar 1).outer_injective
      (G.collar 1).inner_simplicial (G.collar 1).inner_injective
      (G.collar 0).nested (G.collar 1).nested hdis hs₀ hs₁ ha₀ ha₁ hb₀ hb₁

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.OrdinaryModel
section
set_option maxHeartbeats 1200000
/-!
# Ordinary double curves and strict decrease after circle replacement

An actual retained source copy transports the raw crossing charts and
constructs the whole surviving ordinary model. Its exact double locus
computes the intrinsic component counts; removal of an interior circle
strictly lowers the interior count without increasing the boundary count.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem RetainedSquareMapFacts.ordinary_circle_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f g : V2 → X} {R : Set X}
    {K : Set V2} {j : K → V2}
    (facts : RetainedSquareMapFacts f g K j) (old : OrdinaryDoubleCurveModel e f R)
    (hf : ContinuousOn f D2) (hg : ContinuousOn g D2)
    (hPL : ∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x)
    (H : RetainedSourceOpenHomeomorph f g K j)
    (hwhole : ∀ i, old.pieces i ⊆ K ∨ Disjoint (old.pieces i) K)
    (i : old.Index) (hiQ : Disjoint (old.pieces i) Q2) (hiK : ¬ old.pieces i ⊆ K) :
    Nonempty (OrdinaryDoubleCurveModel e g R) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 := by
  let : Finite old.Index := old.finiteIndex
  have hK : IsCompact K := by obtain ⟨J, hJ, _⟩ := hPL; exact hJ.isCompact
  have hcross := H.exists_raw_crossings facts hf hg old.partner old.unique_partner old.crossings
  refine ⟨facts.nonempty_ordinary_model old hK hPL hwhole hcross, ?_⟩
  exact retained_double_component_interior_counts_decrease old.pieces old.mate old.partner
    rfl old.cover old.compact old.connected old.disjoint
    (fun x => (old.partner_value x).symm) (fun x => Ne.symm (old.partner_free x))
    old.unique_partner old.partner_component facts.old_subset hwhole j facts.injective
    facts.continuous facts.double_locus facts.boundary i hiQ hiK

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.NestedCircleStep
section
set_option maxHeartbeats 1200000
/-!
# Strict circle reduction for the actual nested source collars

The constructed annulus insertion preserves the complete original rim and
properness. Its retained source neighborhoods transport the raw crossing
charts and give an ordinary disk with strictly fewer interior components.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

theorem PairedCircleCollars.exists_nested_circle_resolution
    (G : PairedCircleCollars D L d) (hd : 0 < d) (hwidth : 4 * d < L)
    {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : PolyhedralPLInCharts e f D2)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid V3)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (j : Fin 2)
    (hnest : closure (G.collar j.rev).outer.inside ⊆ (G.collar j).inner.inside) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  let P := (G.collar j).outer
  let I := (G.collar j).inner
  let Q := (G.collar j.rev).inner
  have hQI : closure Q.inside ⊆ I.inside :=
    (G.collar j.rev).nested.trans (subset_closure.trans hnest)
  obtain ⟨H, J, a, g, hH, hJ, hJH, hJimage, haemb, haPL, hgPL, hglocal,
    hJvalue, houtside, hrim, hcollar, hfullimage, hcross, hpreimage,
    hproper, hball, hasub, haperiod⟩ :=
    G.exists_nested_insertion hd hwidth hb hbd hf hcompat j hnest
  have hkeep (x : closure Q.inside) : g (H x) = f x := by
    rw [← hJH x]
    exact hJvalue x x.property
  obtain ⟨copy, facts, hcopyQ, hcopyO, hcopyPL⟩ :=
    _root_.Dehn.exists_nested_retained_fibers P I Q
      (G.collar j).outer_simplicial (G.collar j).outer_injective
      (G.collar j).inner_simplicial (G.collar j).inner_injective
      (G.collar j.rev).inner_simplicial (G.collar j.rev).inner_injective
      (G.boundaries_interior j).1 (G.boundaries_interior j.rev).2
      (G.collar j).nested hQI H hH (G.collar j).regionChart f g a
      haemb.injective hkeep houtside hcollar hcross
  obtain ⟨hwhole, _, hremoved, _, havoid⟩ := G.nested_retention hd j hnest
  obtain ⟨Hopen⟩ := _root_.Dehn.nested_retained_open_source_restriction P I Q
    (G.collar j).outer_simplicial (G.collar j).outer_injective
    (G.collar j).inner_simplicial (G.collar j).inner_injective
    (G.collar j.rev).inner_simplicial (G.collar j.rev).inner_injective
    (G.boundaries_interior j).1 (G.collar j).nested hQI H hH copy facts
    hcopyQ hcopyO (fun x hx hg => disjoint_left.mp havoid ⟨hx, hg⟩)
  obtain ⟨Mnew, hboundaryCount, hinteriorCount⟩ :=
    facts.ordinary_circle_resolution old hf.continuousOn hgPL.continuousOn hcopyPL Hopen
      hwhole (if j = 0 then i else old.mate i) (G.selected_disjoint_rim j) hremoved
  have hPsq : closure P.inside ⊆ ball 0 1 := by
    obtain ⟨_, _, _, h⟩ := _root_.Dehn.polygon_source_region P
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
      (G.collar j).outer_simplicial (G.collar j).outer_injective
      (convex_ball _ _) (G.boundaries_interior j).1
    exact h
  have hQsq : closure Q.inside ⊆ D2 :=
    (hQI.trans (subset_closure.trans (G.collar j).nested)).trans
      (subset_closure.trans (hPsq.trans ball_subset_closedBall))
  have hgR : MapsTo g D2 R := by
    intro x hx
    rcases hfullimage.subset (mem_image_of_mem g hx) with (hQ | hO) | hA
    · obtain ⟨y, hy, heq⟩ := hQ
      exact heq ▸ hin (hQsq hy)
    · obtain ⟨y, hy, heq⟩ := hO
      exact heq ▸ hin hy.1
    · obtain ⟨z, hz, heq⟩ := hasub hA
      exact heq ▸ interior_subset (G.tube_interior hz)
  have htube : Disjoint (G.tube '' _root_.Dehn.identityTube L d) (frontier R) := by
    apply disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ hx
    exact disjoint_left.mp disjoint_interior_frontier (G.tube_interior hz) hx
  exact ⟨g, hgPL, hgR, hrim, (hproper (frontier R) hfront htube).1,
    hboundaryCount, hinteriorCount, Mnew⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.DisjointSourceDisk
section
set_option maxHeartbeats 1200000
/-!
# Source disk for interchanging disjoint polygonal disks

Extend a prescribed whole-boundary correspondence over the first disk,
and use the inverse extension for the second. The complement stays
pointwise fixed. The three actual source copies cover the original
square, have exactly the prescribed boundary contacts, and retain the
entire original rim. See Dehn022, section 10 (identity monodromy), and
Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

private theorem source_copy_image {A B : Set V2} (H : A ≃ₜ B)
    {j : V2 → V2} (hj : ∀ x : A, (H x : V2) = j x) : j '' A = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hj ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  · intro hy
    refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
    rw [← hj, H.apply_symm_apply]

private theorem source_copy_embedding {A B : Set V2} (H : A ≃ₜ B)
    {j : V2 → V2} (hj : ∀ x : A, (H x : V2) = j x) :
    Topology.IsEmbedding (fun x : A => j x) := by
  have heq : (fun x : A => j x) = fun x : A => (H x : V2) :=
    funext fun x => (hj x).symm
  rw [heq]
  exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding

/-- Interchange two disjoint canonical source disks by inverse finite
PL copies and retain the literal complement by the identity. Each
retained piece is embedded, the two disk images are disjoint, and all
contacts with the complement are the prescribed whole-boundary seams. -/
theorem exists_disjoint_circle_source_disk {m n : ℕ}
    (P : Polygon V2 (m + 3)) (Q : Polygon V2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPsq : P.boundary ℝ ⊆ ball 0 1)
    (hQsq : Q.boundary ℝ ⊆ ball 0 1)
    (hdisj : Disjoint (closure P.inside) (closure Q.inside))
    (eb : P.boundary ℝ ≃ₜ Q.boundary ℝ) (heb : eb.IsFinitePL) :
    ∃ (H : closure P.inside ≃ₜ closure Q.inside) (jP jQ : V2 → V2),
      H.IsFinitePL ∧
      FinitePiecewiseAffineOn jP (closure P.inside) ∧
      FinitePiecewiseAffineOn jQ (closure Q.inside) ∧
      (∀ x : closure P.inside, jP x = (H x : V2)) ∧
      (∀ x : closure Q.inside, jQ x = (H.symm x : V2)) ∧
      Topology.IsEmbedding (fun x : closure P.inside => jP x) ∧
      Topology.IsEmbedding (fun x : closure Q.inside => jQ x) ∧
      jP '' closure P.inside = closure Q.inside ∧
      jQ '' closure Q.inside = closure P.inside ∧
      (∀ x ∈ closure P.inside, jQ (jP x) = x) ∧
      (∀ x ∈ closure Q.inside, jP (jQ x) = x) ∧
      (∀ x : P.boundary ℝ, jP x = (eb x : V2)) ∧
      (∀ x : Q.boundary ℝ, jQ x = (eb.symm x : V2)) ∧
      (∀ x ∈ closure P.inside, ∀ y ∈ D \ (P.inside ∪ Q.inside),
        jP x = y ↔ ∃ hx : x ∈ P.boundary ℝ, (eb ⟨x, hx⟩ : V2) = y) ∧
      (∀ x ∈ closure Q.inside, ∀ y ∈ D \ (P.inside ∪ Q.inside),
        jQ x = y ↔ ∃ hx : x ∈ Q.boundary ℝ, (eb.symm ⟨x, hx⟩ : V2) = y) ∧
      Disjoint (jP '' closure P.inside) (jQ '' closure Q.inside) ∧
      jP '' closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ ∧
      jQ '' closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ ∧
      ((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) ∪
        (D \ (P.inside ∪ Q.inside)) = D ∧
      IsFinitePLBallPair V2 (((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) ∪
        (D \ (P.inside ∪ Q.inside))) R ∧
      R ⊆ D \ (P.inside ∪ Q.inside) ∧
      Disjoint ((jP '' closure P.inside) ∪ (jQ '' closure Q.inside)) R ∧
      (closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ) ∧
      (closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ) := by
  obtain ⟨hdP, hiP, hfP, hsP⟩ := polygon_source_region P
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP hinjP (convex_ball _ _) hPsq
  obtain ⟨hdQ, hiQ, hfQ, hsQ⟩ := polygon_source_region Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ hinjQ (convex_ball _ _) hQsq
  obtain ⟨H, hH, hHb, hHmem⟩ := hdP.exists_extension hdQ eb heb
  obtain ⟨jP, hjP, hHP⟩ := hH
  obtain ⟨jQ, hjQ, hHQ⟩ := (show H.IsFinitePL from ⟨jP, hjP, hHP⟩).symm
  have himP := source_copy_image H hHP
  have himQ := source_copy_image H.symm hHQ
  have hbP (x : P.boundary ℝ) : jP x = (eb x : V2) := by
    have h := congrArg Subtype.val (hHb x)
    rwa [hHP] at h
  have hbQ (x : Q.boundary ℝ) : jQ x = (eb.symm x : V2) := by
    have h := hHb (eb.symm x)
    have h' : H ⟨eb.symm x, hdP.1 (eb.symm x).property⟩ = ⟨x, hdQ.1 x.property⟩ := by
      simpa only [eb.apply_symm_apply] using h
    have h'' := congrArg (fun y => (H.symm y : V2)) h'
    simpa only [H.symm_apply_apply, hHQ] using h''.symm
  have hPD : closure P.inside ⊆ D := hsP.trans ball_subset_closedBall
  have hQD : closure Q.inside ⊆ D := hsQ.trans ball_subset_closedBall
  have hcP : closure P.inside ∩ (D \ (P.inside ∪ Q.inside)) = P.boundary ℝ := by
    rw [← hfP, frontier, isClosed_closure.closure_eq, hiP]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun h => hx.2.2 (Or.inl h)⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, hPD hx, ?_⟩
      rintro (h | h)
      · exact hxi h
      · exact Set.disjoint_left.mp hdisj hx (subset_closure h)
  have hcQ : closure Q.inside ∩ (D \ (P.inside ∪ Q.inside)) = Q.boundary ℝ := by
    rw [← hfQ, frontier, isClosed_closure.closure_eq, hiQ]
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun h => hx.2.2 (Or.inr h)⟩
    · rintro ⟨hx, hxi⟩
      refine ⟨hx, hQD hx, ?_⟩
      rintro (h | h)
      · exact Set.disjoint_left.mp hdisj (subset_closure h) hx
      · exact hxi h
  have hcover : (jP '' closure P.inside ∪ jQ '' closure Q.inside) ∪
      (D \ (P.inside ∪ Q.inside)) = D := by
    rw [himP, himQ]
    apply Subset.antisymm (union_subset (union_subset hQD hPD) sdiff_subset)
    intro x hx
    by_cases hp : x ∈ P.inside
    · exact Or.inl (Or.inr (subset_closure hp))
    by_cases hq : x ∈ Q.inside
    · exact Or.inl (Or.inl (subset_closure hq))
    exact Or.inr ⟨hx, fun h => h.elim hp hq⟩
  refine ⟨H, jP, jQ, ⟨jP, hjP, hHP⟩, hjP, hjQ,
    fun x => (hHP x).symm, fun x => (hHQ x).symm,
    source_copy_embedding H hHP, source_copy_embedding H.symm hHQ,
    himP, himQ, ?_, ?_, hbP, hbQ, ?_, ?_, ?_, ?_, ?_, hcover, ?_, ?_, ?_, hcP, hcQ⟩
  · intro x hx
    rw [← hHP ⟨x, hx⟩, ← hHQ, H.symm_apply_apply]
  · intro x hx
    rw [← hHQ ⟨x, hx⟩, ← hHP, H.apply_symm_apply]
  · intro x hx y hy
    constructor
    · intro heq
      have hxb : x ∈ P.boundary ℝ := (hHmem ⟨x, hx⟩).mpr (by
        rw [hHP, heq]
        exact hcQ ▸ ⟨heq ▸ (himP ▸ mem_image_of_mem jP hx), hy⟩)
      exact ⟨hxb, (hbP ⟨x, hxb⟩).symm.trans heq⟩
    · rintro ⟨hxb, heq⟩
      exact (hbP ⟨x, hxb⟩).trans heq
  · intro x hx y hy
    constructor
    · intro heq
      have hyb : y ∈ P.boundary ℝ :=
        hcP ▸ ⟨heq ▸ (himQ ▸ mem_image_of_mem jQ hx), hy⟩
      have hxb : x ∈ Q.boundary ℝ := by
        have h := (hHmem (H.symm ⟨x, hx⟩)).mp (by rwa [hHQ, heq])
        simpa only [H.apply_symm_apply] using h
      exact ⟨hxb, (hbQ ⟨x, hxb⟩).symm.trans heq⟩
    · rintro ⟨hxb, heq⟩
      exact (hbQ ⟨x, hxb⟩).trans heq
  · rw [himP, himQ]
    exact hdisj.symm
  · rwa [himP]
  · rwa [himQ]
  · rw [hcover]
    exact isFinitePLBallPair_unit_cube
  · intro x hx
    refine ⟨sphere_subset_closedBall hx, ?_⟩
    rintro (hp | hq)
    · exact (ne_of_lt (hsP (subset_closure hp))) hx
    · exact (ne_of_lt (hsQ (subset_closure hq))) hx
  · rw [himP, himQ]
    apply Set.disjoint_left.mpr
    rintro x (hq | hp) hx
    · exact (ne_of_lt (hsQ hq)) hx
    · exact (ne_of_lt (hsP hp)) hx

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.DisjointAnnulusSource
section
set_option maxHeartbeats 1200000
/-!
# The source partition for two disjoint annulus insertions

The two canonical closed outer disks are disjoint. Their closed collars,
their inner disks and their literal common exterior cover the original
square with just the prescribed whole polygon boundary seams.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Use the same whole correspondence in the two exchange directions. -/
def exchangedCircleHomeomorph {A : Bool → Type*} [∀ i, TopologicalSpace (A i)]
    (e : A false ≃ₜ A true) : (i : Bool) → A (!i) ≃ₜ A i
  | false => e.symm
  | true => e

/-- Exact geometry of the five literal source pieces. -/
theorem disjoint_annulus_source_partition {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).HasSimplicialEdges) (hinjP : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).HasSimplicialEdges) (hinjI : ∀ i, Function.Injective (I i))
    (hPsq : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (hdis : Disjoint (closure (P false).inside) (closure (P true).inside)) :
    let S := fun i => closure (I i).inside
    let C := fun i => closure (P i).inside \ (I i).inside
    let O := D \ ((P false).inside ∪ (P true).inside)
    ((S false ∪ S true) ∪ O) ∪ (C false ∪ C true) = D ∧
      (∀ i, S i ∩ C i = (I i).boundary ℝ) ∧
      (∀ i, C i ∩ O = (P i).boundary ℝ) ∧
      Disjoint (S false) (S true) ∧ Disjoint (S false ∪ S true) O ∧
      Disjoint (C false) (C true) ∧
      (∀ i, Disjoint (S (!i)) (C i)) ∧
      (∀ i, IsClosed (C i)) ∧ IsClosed O ∧
      (∀ i, S i ⊆ ball 0 1) ∧ (∀ i, C i ⊆ ball 0 1) ∧ R ⊆ O := by
  dsimp
  have hregion (i : Bool) := polygon_source_region (P i)
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hP i) (hinjP i) (convex_ball _ _) (hPsq i)
  have hpart (i : Bool) := nested_annulus_source_partition (P i) (I i)
    (hP i) (hinjP i) (hI i) (hinjI i) (hPsq i) (hIP i)
  have hSP (i : Bool) : closure (I i).inside ⊆ closure (P i).inside := (hIP i).trans subset_closure
  have hO (i : Bool) : D \ ((P false).inside ∪ (P true).inside) ⊆ D \ (P i).inside := by
    intro x hx
    cases i
    · exact ⟨hx.1, fun hi => hx.2 (Or.inl hi)⟩
    · exact ⟨hx.1, fun hi => hx.2 (Or.inr hi)⟩
  have hPpair (i : Bool) : Disjoint (closure (P (!i)).inside) (closure (P i).inside) := by
    cases i
    · exact hdis.symm
    · exact hdis
  have hbdC (i : Bool) : (P i).boundary ℝ ⊆ closure (P i).inside \ (I i).inside :=
    fun _ hx => ((hpart i).2.2.1.symm ▸ hx).1
  refine ⟨?_, fun i => (hpart i).2.1, ?_, hdis.mono (hSP false) (hSP true), ?_,
    hdis.mono sdiff_subset sdiff_subset, ?_, fun i => (hpart i).2.2.2.2.1, ?_,
    fun i => (hSP i).trans (hregion i).2.2.2, fun i => sdiff_subset.trans (hregion i).2.2.2, ?_⟩
  · apply Subset.antisymm
    · exact union_subset
        (union_subset (union_subset
          ((hSP false).trans ((hregion false).2.2.2.trans ball_subset_closedBall))
          ((hSP true).trans ((hregion true).2.2.2.trans ball_subset_closedBall))) sdiff_subset)
        (union_subset (sdiff_subset.trans ((hregion false).2.2.2.trans ball_subset_closedBall))
          (sdiff_subset.trans ((hregion true).2.2.2.trans ball_subset_closedBall)))
    · intro x hx
      by_cases hp0 : x ∈ (P false).inside
      · by_cases hi0 : x ∈ (I false).inside
        · exact Or.inl (Or.inl (Or.inl (subset_closure hi0)))
        · exact Or.inr (Or.inl ⟨subset_closure hp0, hi0⟩)
      by_cases hp1 : x ∈ (P true).inside
      · by_cases hi1 : x ∈ (I true).inside
        · exact Or.inl (Or.inl (Or.inr (subset_closure hi1)))
        · exact Or.inr (Or.inr ⟨subset_closure hp1, hi1⟩)
      exact Or.inl (Or.inr ⟨hx, fun h => h.elim hp0 hp1⟩)
  · intro i
    ext x
    constructor
    · exact fun hx => (hpart i).2.2.1 ▸ ⟨hx.1, hO i hx.2⟩
    · intro hx
      have hxC := hbdC i hx
      have hxnot : x ∉ (P i).inside := ((hpart i).2.2.1.symm ▸ hx).2.2
      have hxother : x ∉ (P (!i)).inside := fun ho =>
        Set.disjoint_left.mp (hPpair i) (subset_closure ho) hxC.1
      refine ⟨hxC, (hregion i).2.2.2.trans ball_subset_closedBall hxC.1, ?_⟩
      cases i <;> exact fun h => h.elim (by assumption) (by assumption)
  · apply Set.disjoint_left.mpr
    rintro x (hx | hx) ho
    · exact (hO false ho).2 (hIP false hx)
    · exact (hO true ho).2 (hIP true hx)
  · intro i
    exact (hPpair i).mono (hSP (!i)) sdiff_subset
  · exact isClosed_closedBall.sdiff
      (((hregion false).2.1 ▸ isOpen_interior).union ((hregion true).2.1 ▸ isOpen_interior))
  · intro x hx
    exact ⟨sphere_subset_closedBall hx, fun h => h.elim
      ((hpart false).2.2.2.2.2.2 hx).2 ((hpart true).2.2.2.2.2.2 hx).2⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.IdentityAnnulusPair
section
set_option maxHeartbeats 1200000
/-!
# The two disjoint identity-monodromy resolving annuli

Both maps are constructed from the original tube. Its complete fiber
law proves their full target images disjoint, including their boundary
curves. Each retains the literal square-annulus frontier and misses the
whole old double-circle axis. See Dehn022, section 10, and Hatcher 2014,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

/-- The complete upper and lower replacement images remain disjoint
after projection through the original trivial-period tube. -/
theorem identity_resolving_strip_images_disjoint
    {X : Type*} {L d b : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    Disjoint (τ '' (strip b true '' rectangle (4 * L) d))
      (τ '' (strip b false '' rectangle (4 * L) d)) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨_, ⟨p, hp, rfl⟩, hpy⟩ ⟨_, ⟨q, hq, rfl⟩, hqy⟩
  have h := ((hfib _ (identity_strip_mapsTo hbd true hp)
    _ (identity_strip_mapsTo hbd false hq)).mp (hpy.trans hqy.symm)).1
  have hh := congrArg Prod.snd h
  change max |p.2| b = -max |q.2| b at hh
  linarith [le_max_right |p.2| b, le_max_right |q.2| b]

/-- Construct both actual annuli together. Their entire target images
are disjoint; all period values and both source frontiers are retained. -/
theorem exists_identity_resolving_annulus_pair
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    ∃ g : Bool → (ℝ × ℝ) → X,
      (∀ positive,
        Topology.IsEmbedding (fun x : squareAnnulus L d => g positive x) ∧
        PolyhedralPLInCharts e (g positive) (squareAnnulus L d) ∧
        (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
          g positive (annulusMap L (by linarith) ((s : AddCircle (4 * L)), u)) =
            τ ((u, signedHeight b positive u), s)) ∧
        g positive '' squareAnnulus L d = τ '' (strip b positive '' rectangle (4 * L) d) ∧
        squareAnnulus L d ∩ g positive ⁻¹' (τ '' identityTubeSide L d) =
          frontier (squareAnnulus L d) ∧
        Disjoint (g positive '' squareAnnulus L d) (τ '' identityTubeAxis L d)) ∧
      Disjoint (g true '' squareAnnulus L d) (g false '' squareAnnulus L d) := by
  classical
  choose a E g h using fun positive =>
    exists_identity_resolving_annulus e hcompat hd hwidth hb hbd positive τ hτ hfib
  refine ⟨g, ?_, ?_⟩
  · intro positive
    obtain ⟨_, hgemb, hgPL, hE, hgE, hperiod, himage, _, _, _, haxis, hfront⟩ := h positive
    refine ⟨hgemb, hgPL, ?_, himage, hfront, haxis⟩
    intro s hs u
    rw [← hE ((s : AddCircle (4 * L)), u), hgE]
    exact hperiod s hs u
  · have htrue := (h true).2.2.2.2.2.2.1
    have hfalse := (h false).2.2.2.2.2.2.1
    rw [htrue, hfalse]
    exact identity_resolving_strip_images_disjoint hb hbd.le τ hfib

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.DisjointResolvedAnnuli
section
set_option maxHeartbeats 1200000
/-!
# Actual disjoint identity-monodromy annulus insertion

The retained inner disks are exchanged by one finite PL extension and
its inverse. The two actual resolving annuli occupy the two original
closed source collars. Their target images are disjoint, and original
whole tube-preimage contacts prove exact mixed seam fibers. Finite PL
pasting constructs the locally embedded disk map with its original rim.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip
open scoped Topology
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

/-- Construct the two actual annuli, inverse inner copies and pasted
map from original source collars, corner parameters and tube fibers. -/
theorem exists_disjoint_resolved_annuli_map
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).HasSimplicialEdges) (hinjP : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).HasSimplicialEdges) (hinjI : ∀ i, Function.Injective (I i))
    (hPsq : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIsq : ∀ i, (I i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (hdisP : Disjoint (closure (P false).inside) (closure (P true).inside))
    (eb : (I false).boundary ℝ ≃ₜ (I true).boundary ℝ) (heb : eb.IsFinitePL)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (c : (i : Bool) → squareAnnulus L d ≃ₜ ↥(closure (P i).inside \ (I i).inside))
    (hc : ∀ i, (c i).IsFinitePL)
    (hnegative : ∀ i (p : squareAnnulus L d),
      (c i p : V2) ∈ (P i).boundary ℝ ↔ depth L p = -d)
    (hpositive : ∀ i (p : squareAnnulus L d),
      (c i p : V2) ∈ (I i).boundary ℝ ↔ depth L p = d)
    (f : V2 → X) (hf : PolyhedralPLInCharts e f D)
    (hlocal : IsLocallyInjective (fun x : D => f x))
    (τ : (P2 × ℝ) → X) (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)))
    (houter : ∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d),
      (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d) →
        f (c i p) = τ ((-d, if i then d else -d), s))
    (hinner : ∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d)
      (x : (I (!i)).boundary ℝ),
      (p : P2) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), d) →
      (exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2) = c i p →
        f x = τ ((d, if i then d else -d), s))
    (Told : Set V2) (htube : D ∩ f ⁻¹' (τ '' identityTube L d) = Told)
    (htouter : Told ∩ (D \ ((P false).inside ∪ (P true).inside)) =
      (P false).boundary ℝ ∪ (P true).boundary ℝ)
    (htinner : ∀ i, Told ∩ closure (I i).inside = (I i).boundary ℝ) :
    let S := fun i => closure (I i).inside
    let C := fun i => closure (P i).inside \ (I i).inside
    let O := D \ ((P false).inside ∪ (P true).inside)
    ∃ (H : S false ≃ₜ S true) (j : Bool → V2 → V2) (a : Bool → P2 → X) (g : V2 → X),
      H.IsFinitePL ∧
      (∀ i, FinitePiecewiseAffineOn (j i) (S (!i))) ∧
      (∀ i (x : S (!i)),
        j i x = (exchangedCircleHomeomorph (A := fun k => ↥(S k)) H i x : V2)) ∧
      (∀ i, j i '' S (!i) = S i) ∧
      (∀ i, ∀ x ∈ S (!i), j (!i) (j i x) = x) ∧
      (∀ i (x : (I (!i)).boundary ℝ), j i x =
        (exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2)) ∧
      (∀ i, Topology.IsEmbedding (fun p : squareAnnulus L d => a i p) ∧
        PolyhedralPLInCharts e (a i) (squareAnnulus L d)) ∧
      Disjoint (a false '' squareAnnulus L d) (a true '' squareAnnulus L d) ∧
      PolyhedralPLInCharts e g D ∧ IsLocallyInjective (fun x : D => g x) ∧
      (∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
        Topology.IsEmbedding (fun y : K => g (y : D))) ∧
      (∀ i, ∀ x ∈ S (!i), g (j i x) = f x) ∧ EqOn g f O ∧ EqOn g f R ∧
      (∀ i (p : squareAnnulus L d), g (c i p) = a i p) ∧
      (∀ i (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a i (annulusMap L (by linarith) ((s : AddCircle (4 * L)), u)) =
          τ ((u, signedHeight b i u), s)) ∧
      g '' D = ((f '' S false ∪ f '' S true) ∪ f '' O) ∪
        (a false '' squareAnnulus L d ∪ a true '' squareAnnulus L d) ∧
      (∀ x ∈ C false ∪ C true, ∀ y ∈ (S false ∪ S true) ∪ O,
        g x = g y ↔ x = y) ∧
      (∀ W : Set X, D ∩ g ⁻¹' W =
        ((j false '' (S true ∩ f ⁻¹' W) ∪ j true '' (S false ∩ f ⁻¹' W)) ∪ (O ∩ f ⁻¹' W)) ∪
          ((fun p : squareAnnulus L d => (c false p : V2)) '' {p | a false p ∈ W} ∪
           (fun p : squareAnnulus L d => (c true p : V2)) '' {p | a true p ∈ W})) ∧
      (∀ Z : Set X, (∀ x ∈ D, f x ∈ Z ↔ x ∈ R) →
        Disjoint (τ '' identityTube L d) Z →
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ R) ∧ IsFinitePLBallPair V2 D (D ∩ g ⁻¹' Z)) := by
  classical
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  obtain ⟨hcover, hseamI, hseamP, hdisI, hdisIO, hdisC, hdisIC, hclosedC, hclosedO,
      hSball, hCball, hrim⟩ :=
    disjoint_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP hdisP
  have hSsub (i : Bool) : S i ⊆ D := (hSball i).trans ball_subset_closedBall
  have hCsub (i : Bool) : C i ⊆ D := (hCball i).trans ball_subset_closedBall
  obtain ⟨H, j0, j1, hH, hj0, hj1, hj0H, hj1H, hemb0, hemb1, him0, him1,
    hinv0, hinv1, hb0, hb1, _⟩ := exists_disjoint_circle_source_disk
      (I false) (I true) (hI false) (hinjI false) (hI true) (hinjI true)
      (hIsq false) (hIsq true) hdisI eb heb
  let j : Bool → V2 → V2 := fun i => if i then j0 else j1
  have hj (i : Bool) : FinitePiecewiseAffineOn (j i) (S (!i)) := by cases i <;> assumption
  have hjH (i : Bool) (x : S (!i)) :
      j i x = (exchangedCircleHomeomorph (A := fun k => ↥(S k)) H i x : V2) := by
    cases i
    · exact hj1H x
    · exact hj0H x
  have hjimage (i : Bool) : j i '' S (!i) = S i := by cases i <;> assumption
  have hjmap (i : Bool) : MapsTo (j i) (S (!i)) (S i) :=
    fun _ hx => hjimage i ▸ mem_image_of_mem (j i) hx
  have hjinv (i : Bool) (x : V2) (hx : x ∈ S (!i)) : j (!i) (j i x) = x := by
    cases i
    · exact hinv1 x hx
    · exact hinv0 x hx
  have hjb (i : Bool) (x : (I (!i)).boundary ℝ) :
      j i x =
        (exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ)) eb i x : V2) := by
    cases i
    · exact hb1 x
    · exact hb0 x
  have hji (i : Bool) : InjOn (j i) (S (!i)) := by
    intro x hx y hy heq
    exact (hjinv i x hx).symm.trans ((congrArg (j (!i)) heq).trans (hjinv i y hy))
  obtain ⟨a, ha, hadis⟩ :=
    exists_identity_resolving_annulus_pair e hcompat hd hwidth hb hbd τ hτ hfib
  have hasub (i : Bool) : a i '' squareAnnulus L d ⊆ τ '' identityTube L d := by
    rw [(ha i).2.2.2.1]
    exact image_mono (image_subset_iff.mpr (identity_strip_mapsTo hbd.le i))
  choose rC hrC hrCc using fun i => (hc i).symm
  have hrmap (i : Bool) : MapsTo (rC i) (C i) (squareAnnulus L d) := by
    intro x hx
    rw [← hrCc i ⟨x, hx⟩]
    exact ((c i).symm ⟨x, hx⟩).property
  have hrci (i : Bool) (p : squareAnnulus L d) : rC i (c i p) = p := by
    rw [← hrCc, (c i).symm_apply_apply]
  have hcoord (i : Bool) (x : C i) : (c i ⟨rC i x, hrmap i x.property⟩ : V2) = x := by
    have he : (⟨rC i x, hrmap i x.property⟩ : squareAnnulus L d) = (c i).symm x :=
      Subtype.ext (hrCc i x).symm
    rw [he, (c i).apply_symm_apply]
  have hcorners (i : Bool) (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) :
      a i (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) =
        τ ((-d, if i then d else -d), s) ∧
      a i (annulusMap L (by linarith) ((s : AddCircle (4 * L)), d)) =
        τ ((d, if i then d else -d), s) := by
    have hm := (ha i).2.2.1 s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := (ha i).2.2.1 s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [signedHeight, height, abs_neg, abs_of_pos hd, max_eq_left hbd.le] using
      And.intro hm hp
  have hagreeP (i : Bool) (x : V2) (hx : x ∈ (P i).boundary ℝ) :
      a i (rC i x) = f x := by
    have hxC : x ∈ C i := ((hseamP i).symm ▸ hx).1
    let p : squareAnnulus L d := ⟨rC i x, hrmap i hxC⟩
    have hcp : (c i p : V2) = x := hcoord i ⟨x, hxC⟩
    have hdepth := (hnegative i p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    rw [hdepth] at hsp
    exact (congrArg (a i) hsp).trans ((hcorners i s hs).1.trans
      ((houter i s hs p hsp).symm.trans (congrArg f hcp)))
  have hboundaryS (i : Bool) : (I i).boundary ℝ ⊆ S i := by
    obtain ⟨hball, _⟩ := polygon_source_region (I i)
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hI i) (hinjI i) (convex_ball _ _) (hIsq i)
    exact hball.1
  have hagreeI (i : Bool) (x : V2) (hx : x ∈ (I i).boundary ℝ) :
      a i (rC i x) = f (j (!i) x) := by
    have hxC : x ∈ C i := ((hseamI i).symm ▸ hx).2
    let p : squareAnnulus L d := ⟨rC i x, hrmap i hxC⟩
    let E := exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ)) eb i
    let q : (I (!i)).boundary ℝ := E.symm ⟨x, hx⟩
    have hq : j i q = x := (hjb i q).trans
      (congrArg Subtype.val (E.apply_symm_apply _))
    have hrq : j (!i) x = q := by rw [← hq]; exact hjinv i q (hboundaryS (!i) q.property)
    have hcp : (c i p : V2) = x := hcoord i ⟨x, hxC⟩
    have hdepth := (hpositive i p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    rw [hdepth] at hsp
    have heq : (E q : V2) = c i p :=
      (congrArg Subtype.val (E.apply_symm_apply _)).trans hcp.symm
    rw [hrq]
    exact (congrArg (a i) hsp).trans ((hcorners i s hs).2.trans (hinner i s hs p q hsp heq).symm)
  have hjtarget (i : Bool) : FinitePiecewiseAffineOn (j (!i)) (S i) := by
    simpa only [Bool.not_not] using hj (!i)
  have hjtargetmap (i : Bool) : MapsTo (j (!i)) (S i) (S (!i)) := by
    simpa only [Bool.not_not] using hjmap (!i)
  choose KI hKI hKIs hKIaff using fun i => hjtarget i
  choose KC hKC hKCs hKCaff using fun i => hrC i
  obtain ⟨KO, hKO, hKOs⟩ := exists_two_polygon_source_complement
    (P false) (P true) (hP false) (hinjP false) (hP true) (hinjP true) (hPsq false) (hPsq true)
  have hfi (i : Bool) : PolyhedralPLInCharts e (f ∘ j (!i)) (KI i).space :=
    hf.comp_finitePiecewiseAffineOn (KI i) (hKI i) (by simpa only [hKIs i] using hjtarget i)
      (fun _ hx => hSsub (!i) (hjtargetmap i ((hKIs i).subset hx)))
  have hfa (i : Bool) : PolyhedralPLInCharts e (a i ∘ rC i) (KC i).space :=
    (ha i).2.1.comp_finitePiecewiseAffineOn (KC i) (hKC i) (by simpa only [hKCs i] using hrC i)
      (fun _ hx => hrmap i ((hKCs i).subset hx))
  have hfo : PolyhedralPLInCharts e f KO.space :=
    hf.restrict_finite KO hKO (fun _ hx => (hKOs.subset hx).1)
  obtain ⟨vI, hvI, hvi0, hvi1⟩ := exists_circle_attachment_map_union hcompat
    (KI false) (KI true) (hKI false) (hKI true) (hfi false) (hfi true)
      (fun x hx hy =>
        (Set.disjoint_left.mp hdisI ((hKIs false).subset hx) ((hKIs true).subset hy)).elim)
  obtain ⟨KII, hKII, hKIIs⟩ :=
    (KI false).exists_finite_triangulation_union (KI true) (hKI false) (hKI true)
  obtain ⟨vR, hvR, hvri, hvro⟩ := exists_circle_attachment_map_union hcompat KII KO hKII hKO
    (by simpa only [hKIIs] using hvI) hfo (by
      intro x hx hy
      have hxI : x ∈ S false ∪ S true := by simpa only [hKIIs, hKIs] using hx
      exact (Set.disjoint_left.mp hdisIO hxI (hKOs.subset hy)).elim)
  obtain ⟨KR, hKR, hKRs⟩ := KII.exists_finite_triangulation_union KO hKII hKO
  obtain ⟨vA, hvA, hva0, hva1⟩ := exists_circle_attachment_map_union hcompat
    (KC false) (KC true) (hKC false) (hKC true) (hfa false) (hfa true)
      (fun x hx hy =>
        (Set.disjoint_left.mp hdisC ((hKCs false).subset hx) ((hKCs true).subset hy)).elim)
  obtain ⟨KA, hKA, hKAs⟩ :=
    (KC false).exists_finite_triangulation_union (KC true) (hKC false) (hKC true)
  have hretI (i : Bool) (x : V2) (hx : x ∈ S i) : vR x = f (j (!i) x) := by
    cases i
    · exact (hvri (hKIIs.symm ▸ Or.inl ((hKIs false).symm ▸ hx))).trans
        (hvi0 ((hKIs false).symm ▸ hx))
    · exact (hvri (hKIIs.symm ▸ Or.inr ((hKIs true).symm ▸ hx))).trans
        (hvi1 ((hKIs true).symm ▸ hx))
  have hretO (x : V2) (hx : x ∈ O) : vR x = f x := hvro (hKOs.symm ▸ hx)
  have hann (i : Bool) (x : V2) (hx : x ∈ C i) : vA x = a i (rC i x) := by
    cases i
    · exact hva0 ((hKCs false).symm ▸ hx)
    · exact hva1 ((hKCs true).symm ▸ hx)
  have hKRspace : KR.space = (S false ∪ S true) ∪ O := by rw [hKRs, hKIIs, hKIs, hKIs, hKOs]
  have hKAspace : KA.space = C false ∪ C true := by rw [hKAs, hKCs, hKCs]
  have hagree (i : Bool) (x : V2) (hx : x ∈ C i) (hy : x ∈ (S false ∪ S true) ∪ O) :
      vR x = vA x := by
    rw [hann i x hx]
    rcases hy with (hy0 | hy1) | hyO
    · cases i
      · exact (hretI false x hy0).trans (hagreeI false x (hseamI false ▸ ⟨hy0, hx⟩)).symm
      · exact (Set.disjoint_left.mp (hdisIC true) hy0 hx).elim
    · cases i
      · exact (Set.disjoint_left.mp (hdisIC false) hy1 hx).elim
      · exact (hretI true x hy1).trans (hagreeI true x (hseamI true ▸ ⟨hy1, hx⟩)).symm
    · exact (hretO x hyO).trans (hagreeP i x (hseamP i ▸ ⟨hx, hyO⟩)).symm
  obtain ⟨g, hg, hgr, hga⟩ := exists_circle_attachment_map_union hcompat KR KA hKR hKA
    (by simpa only [hKRs] using hvR) (by simpa only [hKAs] using hvA) (by
      intro x hx hy
      rcases hKAspace.subset hy with hy0 | hy1
      · exact hagree false x hy0 (hKRspace.subset hx)
      · exact hagree true x hy1 (hKRspace.subset hx))
  have hdom : KR.space ∪ KA.space = D := by rw [hKRspace, hKAspace]; exact hcover
  have hgD : PolyhedralPLInCharts e g D := by simpa only [hdom] using hg
  have hgi (i : Bool) (x : V2) (hx : x ∈ S i) : g x = f (j (!i) x) := by
    have hxR : x ∈ (S false ∪ S true) ∪ O := by
      cases i
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
    exact (hgr (hKRspace.symm ▸ hxR)).trans (hretI i x hx)
  have hgo : EqOn g f O := fun x hx =>
    (hgr (hKRspace.symm ▸ Or.inr hx)).trans (hretO x hx)
  have hgc (i : Bool) (x : V2) (hx : x ∈ C i) : g x = a i (rC i x) := by
    have hxA : x ∈ C false ∪ C true := by
      cases i
      · exact Or.inl hx
      · exact Or.inr hx
    exact (hga (hKAspace.symm ▸ hxA)).trans (hann i x hx)
  have hgj (i : Bool) (x : V2) (hx : x ∈ S (!i)) : g (j i x) = f x := by
    rw [hgi i (j i x) (hjmap i hx), hjinv i x hx]
  have hgca (i : Bool) (p : squareAnnulus L d) : g (c i p) = a i p := by
    rw [hgc i (c i p) (c i p).property, hrci i p]
  have hinjCi (i : Bool) : InjOn g (C i) := by
    intro x hx y hy heq
    rw [hgc i x hx, hgc i y hy] at heq
    have hp := (ha i).1.injective (show a i (⟨rC i x, hrmap i hx⟩ : squareAnnulus L d) =
      a i (⟨rC i y, hrmap i hy⟩ : squareAnnulus L d) from heq)
    exact (hcoord i ⟨x, hx⟩).symm.trans
      ((congrArg (fun p => (c i p : V2)) hp).trans (hcoord i ⟨y, hy⟩))
  have hCimages (i : Bool) (x : V2) (hx : x ∈ C i) : g x ∈ a i '' squareAnnulus L d :=
    ⟨rC i x, hrmap i hx, (hgc i x hx).symm⟩
  have hinjC : InjOn g (C false ∪ C true) := by
    intro x hx y hy heq
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · exact hinjCi false hx0 hy0 heq
    · exact (Set.disjoint_left.mp hadis (hCimages true y hy1) (heq ▸ hCimages false x hx0)).elim
    · exact (Set.disjoint_left.mp hadis (hCimages true x hx1)
        (heq.symm ▸ hCimages false y hy0)).elim
    · exact hinjCi true hx1 hy1 heq
  have hcross : ∀ x ∈ C false ∪ C true, ∀ y ∈ (S false ∪ S true) ∪ O,
      g x = g y → x = y := by
    intro x hx y hy heq
    have hxtube : g x ∈ τ '' identityTube L d := by
      rcases hx with hx0 | hx1
      · exact hasub false (hCimages false x hx0)
      · exact hasub true (hCimages true x hx1)
    have hytube : g y ∈ τ '' identityTube L d := heq ▸ hxtube
    have hcap (i : Bool) (hyI : y ∈ S i) : y ∈ C i := by
      rw [hgi i y hyI] at hytube
      have hqbd : j (!i) y ∈ (I (!i)).boundary ℝ := htinner (!i) ▸
        ⟨htube ▸ ⟨hSsub (!i) (hjtargetmap i hyI), hytube⟩, hjtargetmap i hyI⟩
      have hybd : y ∈ (I i).boundary ℝ := by
        have he := (hjb i ⟨j (!i) y, hqbd⟩).symm.trans
          (by simpa only [Bool.not_not] using
            hjinv (!i) y (by simpa only [Bool.not_not] using hyI))
        let E := exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ)) eb i
        rw [← show (E ⟨j (!i) y, hqbd⟩ : V2) = y from he]
        exact (E ⟨j (!i) y, hqbd⟩).property
      exact ((hseamI i).symm ▸ hybd).2
    apply hinjC hx ?_ heq
    rcases hy with (hy0 | hy1) | hyO
    · exact Or.inl (hcap false hy0)
    · exact Or.inr (hcap true hy1)
    · rw [hgo hyO] at hytube
      have hybd := htouter ▸ (show y ∈ Told ∩ O from ⟨htube ▸ ⟨hyO.1, hytube⟩, hyO⟩)
      exact hybd.elim (fun h => Or.inl (((hseamP false).symm ▸ h).1))
        (fun h => Or.inr (((hseamP true).symm ▸ h).1))
  have hlocalI (i : Bool) : IsLocallyInjective (fun x : S i => g x) := by
    let k : S i → D := fun x => ⟨j (!i) x, hSsub (!i) (hjtargetmap i x.property)⟩
    have hk : Continuous k := ((hjtarget i).continuousOn.domRestrict).subtype_mk _
    have hki : Function.Injective k := by
      intro x y heq
      apply Subtype.ext
      exact hji (!i) (by simpa only [Bool.not_not] using x.property)
        (by simpa only [Bool.not_not] using y.property) (congrArg (fun z : D => (z : V2)) heq)
    have he : (fun x : S i => g x) = (fun x : D => f x) ∘ k := funext fun x => hgi i x x.property
    rw [he]
    exact hlocal.comp_right hk hki
  have hlocalO : IsLocallyInjective (fun x : O => g x) := by
    have he : (fun x : O => g x) =
        (fun x : D => f x) ∘ Set.inclusion (show O ⊆ D from sdiff_subset) :=
      funext fun x => hgo x.property
    rw [he]
    exact hlocal.comp_right (continuous_inclusion _) (Set.inclusion_injective _)
  have hlocalII := isLocallyInjective_on_disjoint_closed_union isClosed_closure isClosed_closure
    hdisI (hlocalI false) (hlocalI true)
  have hlocalR := isLocallyInjective_on_disjoint_closed_union
    (isClosed_closure.union isClosed_closure) hclosedO hdisIO hlocalII hlocalO
  have hlocalC : IsLocallyInjective (fun x : ↥(C false ∪ C true) => g x) := by
    have hi : Function.Injective (fun x : ↥(C false ∪ C true) => g x) :=
      fun x y heq => Subtype.ext (hinjC x.property y.property heq)
    exact hi.IsLocallyInjective
  have hlocalAll := isLocallyInjective_on_closed_union ((hclosedC false).union (hclosedC true))
    ((isClosed_closure.union isClosed_closure).union hclosedO) hlocalC hlocalR hcross
  have hwhole : (C false ∪ C true) ∪ ((S false ∪ S true) ∪ O) = D := by
    rw [union_comm]; exact hcover
  have hlocalg : IsLocallyInjective (fun x : D => g x) :=
    hlocalAll.comp_right (Homeomorph.setCongr hwhole.symm).continuous
      (Homeomorph.setCongr hwhole.symm).injective
  have hembed : ∀ x : D, ∃ K : Set D, IsCompact K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => g (y : D)) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
    exact exists_compact_embedded_neighborhood hgD.continuousOn.domRestrict hlocalg
  refine ⟨H, j, a, g, hH, hj, hjH, hjimage, hjinv, hjb, fun i => ⟨(ha i).1, (ha i).2.1⟩,
    hadis.symm, hgD, hlocalg, hembed, hgj, hgo, fun _ hx => hgo (hrim hx), hgca,
    fun i => (ha i).2.2.1, ?_, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | hxO) | (hxC0 | hxC1)
      · exact Or.inl (Or.inl (Or.inr ⟨j true x, hjtargetmap false hx0, (hgi false x hx0).symm⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨j false x, hjtargetmap true hx1, (hgi true x hx1).symm⟩))
      · exact Or.inl (Or.inr ⟨x, hxO, (hgo hxO).symm⟩)
      · exact Or.inr (Or.inl (hCimages false x hxC0))
      · exact Or.inr (Or.inr (hCimages true x hxC1))
    · rintro _ (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · exact ⟨j true x, hSsub true (hjmap true hx), hgj true x hx⟩
      · exact ⟨j false x, hSsub false (hjmap false hx), hgj false x hx⟩
      · exact ⟨x, hx.1, hgo hx⟩
      · exact ⟨c false ⟨p, hp⟩, hCsub false (c false ⟨p, hp⟩).property, hgca false ⟨p, hp⟩⟩
      · exact ⟨c true ⟨p, hp⟩, hCsub true (c true ⟨p, hp⟩).property, hgca true ⟨p, hp⟩⟩
  · intro x hx y hy
    exact ⟨hcross x hx y hy, congrArg g⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      change g x ∈ W at hxW
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | hxO) | (hxC0 | hxC1)
      · exact Or.inl (Or.inl (Or.inl ⟨j true x,
          ⟨hjtargetmap false hx0, by rwa [hgi false x hx0] at hxW⟩, hjinv true x hx0⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j false x,
          ⟨hjtargetmap true hx1, by rwa [hgi true x hx1] at hxW⟩, hjinv false x hx1⟩))
      · exact Or.inl (Or.inr ⟨hxO, by rwa [hgo hxO] at hxW⟩)
      · exact Or.inr (Or.inl ⟨⟨rC false x, hrmap false hxC0⟩,
          by rwa [hgc false x hxC0] at hxW, hcoord false ⟨x, hxC0⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨rC true x, hrmap true hxC1⟩,
          by rwa [hgc true x hxC1] at hxW, hcoord true ⟨x, hxC1⟩⟩)
    · rintro (((⟨y, ⟨hy, hyW⟩, rfl⟩ | ⟨y, ⟨hy, hyW⟩, rfl⟩) | ⟨hxO, hxW⟩) |
        (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩))
      · exact ⟨hSsub false (hjmap false hy), by rwa [mem_preimage, hgj false y hy]⟩
      · exact ⟨hSsub true (hjmap true hy), by rwa [mem_preimage, hgj true y hy]⟩
      · exact ⟨hxO.1, by rwa [mem_preimage, hgo hxO]⟩
      · exact ⟨hCsub false (c false p).property, by rwa [mem_preimage, hgca false p]⟩
      · exact ⟨hCsub true (c true p).property, by rwa [mem_preimage, hgca true p]⟩
  · intro Z hproper havoid
    have hnewproper : ∀ x ∈ D, g x ∈ Z ↔ x ∈ R := by
      intro x hx
      have hcap (i : Bool) (hi : x ∈ S i) : g x ∈ Z ↔ x ∈ R := by
        have hleft : g x ∉ Z := by
          rw [hgi i x hi]
          intro hZ
          exact (ne_of_lt (hSball (!i) (hjtargetmap i hi)))
            ((hproper _ (hSsub (!i) (hjtargetmap i hi))).mp hZ)
        exact iff_of_false hleft (fun hr => (ne_of_lt (hSball i hi)) hr)
      have hannulus (i : Bool) (hi : x ∈ C i) : g x ∈ Z ↔ x ∈ R :=
        iff_of_false (Set.disjoint_left.mp havoid (hasub i (hCimages i x hi)))
          (fun hr => (ne_of_lt (hCball i hi)) hr)
      rcases hcover.symm ▸ hx with ((hx0 | hx1) | hxO) | (hxC0 | hxC1)
      · exact hcap false hx0
      · exact hcap true hx1
      · rw [hgo hxO]; exact hproper x hxO.1
      · exact hannulus false hxC0
      · exact hannulus true hxC1
    refine ⟨hnewproper, ?_⟩
    have hr : D ∩ g ⁻¹' Z = R := by
      ext x
      exact ⟨fun hx => (hnewproper x hx.1).mp hx.2,
        fun hx =>
          ⟨sphere_subset_closedBall hx, (hnewproper x (sphere_subset_closedBall hx)).mpr hx⟩⟩
    rw [hr]
    exact isFinitePLBallPair_unit_cube

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.DisjointRetainedFibers
section
set_option maxHeartbeats 1200000
/-!
# Exact retained double fibers of disjoint circle surgery

Exchange the two actual inner disks and keep the exterior fixed. Both
inserted annuli have singleton fibers, including their seams, so the
whole new double relation is exactly the copied old retained relation.
See Dehn022, section 10, and Hatcher 2014, section 3.1, pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry PLAnnularStrip
open PoincareMT.M76.Dehn PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1

theorem exists_disjoint_retained_fibers
    {X : Type*} {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).HasSimplicialEdges) (hinjP : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).HasSimplicialEdges) (hinjI : ∀ i, Function.Injective (I i))
    (hPsq : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (hdisP : Disjoint (closure (P false).inside) (closure (P true).inside))
    (H : closure (I false).inside ≃ₜ closure (I true).inside) (hH : H.IsFinitePL)
    {L d : ℝ}
    (c : (i : Bool) → squareAnnulus L d ≃ₜ ↥(closure (P i).inside \ (I i).inside))
    (f g : V2 → X) (a : Bool → P2 → X)
    (ha : ∀ i, Function.Injective (fun p : squareAnnulus L d => a i p))
    (hadis : Disjoint (a false '' squareAnnulus L d) (a true '' squareAnnulus L d))
    (hkeep0 : ∀ x : closure (I false).inside, g (H x) = f x)
    (hkeep1 : ∀ x : closure (I true).inside, g (H.symm x) = f x)
    (hout : EqOn g f (D \ ((P false).inside ∪ (P true).inside)))
    (hcollar : ∀ i (p : squareAnnulus L d), g (c i p) = a i p)
    (hcross : ∀ x ∈ (closure (P false).inside \ (I false).inside) ∪
        (closure (P true).inside \ (I true).inside),
      ∀ y ∈ (closure (I false).inside ∪ closure (I true).inside) ∪
        (D \ ((P false).inside ∪ (P true).inside)), g x = g y ↔ x = y) :
    let K := (closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside))
    ∃ j : K → V2, RetainedSquareMapFacts f g K j ∧ range j = K ∧
      (∀ x : closure (I false).inside, j ⟨x, Or.inl (Or.inl x.property)⟩ = (H x : V2)) ∧
      (∀ x : closure (I true).inside, j ⟨x, Or.inl (Or.inr x.property)⟩ = (H.symm x : V2)) ∧
      (∀ x : ↥(D \ ((P false).inside ∪ (P true).inside)),
        j ⟨x, Or.inr x.property⟩ = x) ∧
      (∃ J : V2 → V2, FinitePiecewiseAffineOn J K ∧ ∀ x : K, J x = j x) := by
  classical
  dsimp only
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  let K := (S false ∪ S true) ∪ O
  obtain ⟨hcover, _, _, hdisI, hdisIO, _, _, _, hclosedO, hSball, _, _⟩ :=
    disjoint_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP hdisP
  let j0 : S false → V2 := fun x => H x
  let j1 : S true → V2 := fun x => H.symm x
  let jA := joinSourceCopies hdisI j0 j1
  let jB : O → V2 := Subtype.val
  let j := joinSourceCopies hdisIO jA jB
  have hr0 : range j0 = S true := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (H y).property,
      fun hx => ⟨H.symm ⟨x, hx⟩, congrArg Subtype.val (H.apply_symm_apply _)⟩⟩
  have hr1 : range j1 = S false := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (H.symm y).property,
      fun hx => ⟨H ⟨x, hx⟩, congrArg Subtype.val (H.symm_apply_apply _)⟩⟩
  have hrA : range jA = S false ∪ S true := by
    rw [joinSourceCopies_range, hr0, hr1, union_comm]
  have hrB : range jB = O := Subtype.range_val
  have hr : range j = K := by rw [joinSourceCopies_range, hrA, hrB]
  have hAi : Function.Injective jA := joinSourceCopies_injective hdisI
    (Subtype.val_injective.comp H.injective) (Subtype.val_injective.comp H.symm.injective)
    (by rw [hr0, hr1]; exact hdisI.symm)
  have hji : Function.Injective j := joinSourceCopies_injective hdisIO hAi
    Subtype.val_injective (by rwa [hrA, hrB])
  have hAc : Continuous jA := joinSourceCopies_continuous hdisI isClosed_closure
    isClosed_closure (continuous_subtype_val.comp H.continuous)
    (continuous_subtype_val.comp H.symm.continuous)
  have hjc : Continuous j := joinSourceCopies_continuous hdisIO
    (isClosed_closure.union isClosed_closure) hclosedO hAc continuous_subtype_val
  have hkeepA (x : (S false ∪ S true : Set V2)) : g (jA x) = f x :=
    joinSourceCopies_target hdisI hkeep0 hkeep1 x
  have hkeep (x : K) : g (j x) = f x :=
    joinSourceCopies_target hdisIO hkeepA (fun y => hout y.property) x
  have hcov : range j ∪ (C false ∪ C true) = D := by rw [hr]; exact hcover
  have hcval (i : Bool) (x : C i) : (c i ((c i).symm x) : V2) = x :=
    congrArg Subtype.val ((c i).apply_symm_apply x)
  have hsingle : ∀ z ∈ C false ∪ C true, ∀ w ∈ D, g w = g z → w = z := by
    intro z hz w hw heq
    rcases hcov.symm.subset hw with hwj | hwc
    · exact ((hcross z hz w (hr.subset hwj)).mp heq.symm).symm
    · obtain ⟨i, hi⟩ : ∃ i : Bool, z ∈ C i := hz.elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      obtain ⟨l, hl⟩ : ∃ l : Bool, w ∈ C l := hwc.elim
        (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      let p := (c i).symm ⟨z, hi⟩
      let q := (c l).symm ⟨w, hl⟩
      have hp : (c i p : V2) = z := hcval i _
      have hq : (c l q : V2) = w := hcval l _
      have he : a l q = a i p := by rw [← hcollar, ← hcollar, hp, hq]; exact heq
      by_cases hli : l = i
      · subst l
        exact hq.symm.trans ((congrArg (fun v => (c i v : V2)) (ha i he)).trans hp)
      · have hnot : Disjoint (a l '' squareAnnulus L d) (a i '' squareAnnulus L d) := by
          cases l <;> cases i
          · exact False.elim (hli rfl)
          · exact hadis
          · exact hadis.symm
          · exact False.elim (hli rfl)
        exact False.elim (disjoint_left.mp hnot ⟨q, q.property, rfl⟩ ⟨p, p.property, he.symm⟩)
  have hKsub : K ⊆ D := union_subset
    (union_subset ((hSball false).trans ball_subset_closedBall)
      ((hSball true).trans ball_subset_closedBall)) sdiff_subset
  have hbdA (x : (S false ∪ S true : Set V2)) : jA x ∈ R ↔ (x : V2) ∈ R := by
    have hleft : jA x ∈ ball 0 1 := union_subset (hSball false) (hSball true)
      (hrA.subset (mem_range_self x))
    have hright : (x : V2) ∈ ball 0 1 := union_subset (hSball false) (hSball true) x.property
    exact iff_of_false (fun h => (ne_of_lt hleft) h) (fun h => (ne_of_lt hright) h)
  have hbd (x : K) : j x ∈ R ↔ (x : V2) ∈ R := by
    rcases x.property with hx | hx
    · rw [show j x = jA ⟨x, hx⟩ from joinSourceCopies_left hdisIO jA jB x hx]
      exact hbdA ⟨x, hx⟩
    · rw [show j x = jB ⟨x, hx⟩ from joinSourceCopies_right hdisIO jA jB x hx]
  refine ⟨j, ⟨hKsub, hji, hjc, fun x => hKsub (hr.subset (mem_range_self x)),
    hkeep, hbd, retained_double_relation_eq j hji hcov hkeep hsingle,
    retained_double_locus_eq j hji hcov hkeep hsingle⟩, hr, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (joinSourceCopies_left hdisIO jA jB _ (Or.inl x.property)).trans
      (joinSourceCopies_left hdisI j0 j1 _ x.property)
  · intro x
    exact (joinSourceCopies_left hdisIO jA jB _ (Or.inr x.property)).trans
      (joinSourceCopies_right hdisI j0 j1 _ x.property)
  · intro x
    exact joinSourceCopies_right hdisIO jA jB _ x.property
  · have hHsymm := hH.symm
    obtain ⟨J0, hJ0, hJ0val⟩ := hH
    obtain ⟨J1, hJ1, hJ1val⟩ := hHsymm
    obtain ⟨_, K0, hK0, hK0s⟩ := exists_polygon_source_complement (P false)
      (hP false) (hinjP false) (hPsq false)
    obtain ⟨_, K1, hK1, hK1s⟩ := exists_polygon_source_complement (P true)
      (hP true) (hinjP true) (hPsq true)
    obtain ⟨KO, hKO, hKOs⟩ := K0.exists_finite_triangulation_inter K1 hK0 hK1
    have hKOspace : KO.space = O := by
      rw [hKOs, hK0s, hK1s]
      ext x
      simp only [O, mem_inter_iff, mem_sdiff, mem_union, not_or]
      tauto
    have hid : FinitePiecewiseAffineOn (id : V2 → V2) O :=
      ⟨KO, hKO, hKOspace, fun _ _ => ⟨ContinuousAffineMap.id ℝ V2, fun _ _ => rfl⟩⟩
    exact joinSourceCopies_exists_finitePL_extension hdisIO jA jB
      (joinSourceCopies_exists_finitePL_extension hdisI j0 j1
        ⟨J0, hJ0, fun x => (hJ0val x).symm⟩ ⟨J1, hJ1, fun x => (hJ1val x).symm⟩)
      ⟨id, hid, fun _ => rfl⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.DisjointSourceRestriction
section
set_option maxHeartbeats 1200000
/-!
# Open retained source neighborhoods after disjoint circle surgery

The exchanged inner disks preserve their whole boundaries. Their copied
seams and the fixed exterior therefore give the actual open retained source
homeomorphism containing every surviving old double point.
-/

set_option autoImplicit false

open Set Metric Geometry
open PoincareMT.M76.Dehn PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1

theorem disjoint_retained_open_source_restriction
    {X : Type*} {f g : V2 → X} {m n : Bool → ℕ}
    (P : (i : Bool) → Polygon V2 (m i + 3)) (I : (i : Bool) → Polygon V2 (n i + 3))
    (hP : ∀ i, (P i).HasSimplicialEdges) (hinjP : ∀ i, Function.Injective (P i))
    (hI : ∀ i, (I i).HasSimplicialEdges) (hinjI : ∀ i, Function.Injective (I i))
    (hPsq : ∀ i, (P i).boundary ℝ ⊆ ball 0 1)
    (hIP : ∀ i, closure (I i).inside ⊆ (P i).inside)
    (hdisP : Disjoint (closure (P false).inside) (closure (P true).inside))
    (H : closure (I false).inside ≃ₜ closure (I true).inside) (hH : H.IsFinitePL)
    (j : ((closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside)) : Set V2) → V2)
    (facts : RetainedSquareMapFacts f g _ j)
    (hrange : range j = (closure (I false).inside ∪ closure (I true).inside) ∪
      (D \ ((P false).inside ∪ (P true).inside)))
    (hj0 : ∀ x : closure (I false).inside,
      j ⟨x, Or.inl (Or.inl x.property)⟩ = (H x : V2))
    (hj1 : ∀ x : closure (I true).inside,
      j ⟨x, Or.inl (Or.inr x.property)⟩ = (H.symm x : V2))
    (hjO : ∀ x : ↥(D \ ((P false).inside ∪ (P true).inside)), j ⟨x, Or.inr x.property⟩ = x)
    (havoid : ∀ x ∈ (closure (I false).inside ∪ closure (I true).inside) ∪
        (D \ ((P false).inside ∪ (P true).inside)),
      x ∈ doubleLocusOn f D → x ∉ (closure (P false).inside \ (I false).inside) ∪
        (closure (P true).inside \ (I true).inside)) :
    Nonempty (RetainedSourceOpenHomeomorph f g _ j) := by
  let S := fun i => closure (I i).inside
  let C := fun i => closure (P i).inside \ (I i).inside
  let O := D \ ((P false).inside ∪ (P true).inside)
  let K := (S false ∪ S true) ∪ O
  obtain ⟨hcover, hseam, _, _, _, _, hdisIC, hclosedC, hclosedO, _, _, _⟩ :=
    disjoint_annulus_source_partition P I hP hinjP hI hinjI hPsq hIP hdisP
  have hregions (i : Bool) := polygon_source_region (I i)
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hI i) (hinjI i) convex_univ (subset_univ _)
  have hrim (i : Bool) : (I i).boundary ℝ = S i \ (I i).inside := by
    rw [← (hregions i).2.2.1, frontier, isClosed_closure.closure_eq, (hregions i).2.1]
  have hbC (i : Bool) : (I i).boundary ℝ ⊆ C i := by
    intro x hx
    rw [hrim] at hx
    exact ⟨subset_closure (hIP i hx.1), hx.2⟩
  have hK : IsCompact K :=
    ((hregions false).1.isCompact.union (hregions true).1.isCompact).union
      ((isCompact_closedBall _ _).of_isClosed_subset hclosedO sdiff_subset)
  have hcontact (x : K) (hx : j x ∈ C false ∪ C true) : (x : V2) ∈ C false ∪ C true := by
    rcases x.property with (hx0 | hx1) | hxo
    · have hj : j x = (H ⟨x, hx0⟩ : V2) := hj0 ⟨x, hx0⟩
      rw [hj] at hx
      rcases hx with hc0 | hc1
      · exact False.elim (disjoint_left.mp (hdisIC false) (H ⟨x, hx0⟩).property hc0)
      · have hb : (H ⟨x, hx0⟩ : V2) ∈ (I true).boundary ℝ :=
          hseam true ▸ ⟨(H ⟨x, hx0⟩).property, hc1⟩
        exact Or.inl (hbC false ((finitePL_ball_homeomorph_boundary
          (hregions false).1 (hregions true).1 H hH ⟨x, hx0⟩).mp hb))
    · have hj : j x = (H.symm ⟨x, hx1⟩ : V2) := hj1 ⟨x, hx1⟩
      rw [hj] at hx
      rcases hx with hc0 | hc1
      · have hb : (H.symm ⟨x, hx1⟩ : V2) ∈ (I false).boundary ℝ :=
          hseam false ▸ ⟨(H.symm ⟨x, hx1⟩).property, hc0⟩
        exact Or.inr (hbC true ((finitePL_ball_homeomorph_boundary
          (hregions true).1 (hregions false).1 H.symm hH.symm ⟨x, hx1⟩).mp hb))
      · exact False.elim (disjoint_left.mp (hdisIC true) (H.symm ⟨x, hx1⟩).property hc1)
    · exact (show j x = (x : V2) from hjO ⟨x, hxo⟩) ▸ hx
  apply facts.nonempty_open_source_restriction hK
    ((hclosedC false).union (hclosedC true)) ((hclosedC false).union (hclosedC true))
    hcover.symm.subset
  · rw [hrange]
    exact hcover.symm.subset
  · exact hcontact
  · exact fun x hx => havoid x x.property hx

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.DisjointCircleStep
section
set_option maxHeartbeats 1200000
/-!
# Disjoint surgery from the original paired circle collars

The actual synchronized collar parameters determine the exchanged inner
boundary correspondence and every corner value of the resolving annuli.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace PoincareMT.M76.Dehn.PairedCircleCollars

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
  {D : OrdinaryIntervalMarkedModel old i} {L d : ℝ}

private theorem regionChart_value {A : Set V2}
    (B : _root_.Dehn.OrientedPolygonCollar L d A) (p : squareAnnulus L d) :
    (B.regionChart p : V2) = B.chart p := rfl

theorem exists_disjoint_boundary_data (G : PairedCircleCollars D L d)
    (hd : 0 < d) (hwidth : 4 * d < L) :
    let B := fun b : Bool => G.collar (if b then 1 else 0)
    let I := fun b => (B b).inner
    let c := fun b => (B b).regionChart
    ∃ eb : (I false).boundary ℝ ≃ₜ (I true).boundary ℝ,
      eb.IsFinitePL ∧
      (∀ b s (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d),
        (p : P2) = annulusMap L G.length_pos ((s : AddCircle (4 * L)), -d) →
          f (c b p) = G.tube ((-d, if b then d else -d), s)) ∧
      (∀ b s (_hs : s ∈ Icc 0 (4 * L)) (p : squareAnnulus L d)
        (x : (I (!b)).boundary ℝ),
        (p : P2) = annulusMap L G.length_pos ((s : AddCircle (4 * L)), d) →
        (_root_.Dehn.exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ))
          eb b x : V2) = c b p →
          f x = G.tube ((d, if b then d else -d), s)) := by
  classical
  dsimp only
  let B := fun b : Bool => G.collar (if b then 1 else 0)
  let I := fun b => (B b).inner
  let c := fun b => (B b).regionChart
  obtain ⟨eb, heb, _, _, heval⟩ :=
    _root_.Dehn.exists_synchronized_collar_boundary_homeomorph
      (G.collar 0).inner (G.collar 1).inner
      (G.collar 0).inner_simplicial (G.collar 0).inner_injective
      (G.collar 0).boundary_subset_source.2 (G.collar 1).boundary_subset_source.2
      (G.collar 0).chart (G.collar 1).chart
      (G.collar 0).chart_PL (G.collar 1).chart_PL
      (G.collar 0).inner_depth (G.collar 1).inner_depth
  have hswap (b : Bool) (p : squareAnnulus L d) (hp : depth L p = d) :
      (_root_.Dehn.exchangedCircleHomeomorph (A := fun k => ↥((I k).boundary ℝ))
        eb b ⟨c (!b) p, ((B (!b)).inner_depth p).mpr hp⟩ : V2) = c b p := by
    cases b
    · have he : eb ⟨(G.collar 0).chart p, ((G.collar 0).inner_depth p).mpr hp⟩ =
          ⟨(G.collar 1).chart p, ((G.collar 1).inner_depth p).mpr hp⟩ :=
        Subtype.ext (heval p hp)
      have hh := congrArg eb.symm he
      simpa [Homeomorph.symm_apply_apply, c, B, I, _root_.Dehn.exchangedCircleHomeomorph,
        regionChart_value] using (congrArg Subtype.val hh).symm
    · exact heval p hp
  refine ⟨eb, heb, ?_, ?_⟩
  · intro b s hs p hp
    have h := G.period_value (if b then 1 else 0) s hs
      ⟨-d, ⟨le_rfl, by linarith⟩⟩ p hp
    cases b <;> simpa [sourceTubeDiagonal, regionChart_value] using h
  · intro b s hs p x hp hx
    have hdepth : depth L p = d := by
      rw [hp]
      exact depth_annulusMap G.length_pos (by simpa only [abs_of_pos hd] using hwidth) _
    let y : (I (!b)).boundary ℝ := ⟨c (!b) p, ((B (!b)).inner_depth p).mpr hdepth⟩
    have hxy : x = y :=
      (_root_.Dehn.exchangedCircleHomeomorph
        (A := fun k => ↥((I k).boundary ℝ)) eb b).injective
          (Subtype.ext (hx.trans (hswap b p hdepth).symm))
    rw [hxy]
    have h := G.period_value (if !b then 1 else 0) s hs
      ⟨d, ⟨by linarith, le_rfl⟩⟩ p hp
    cases b <;> simpa [sourceTubeDiagonal, y, c, B, I, regionChart_value] using h

/-- Resolve the disjoint original circle collars and construct the complete
ordinary model with strictly fewer interior double components. -/
theorem exists_disjoint_step [T2Space X] (G : PairedCircleCollars D L d)
    (hd : 0 < d) (hwidth : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : PolyhedralPLInCharts e f D2)
    (hcompat : ∀ k l, (e k).symm.trans (e l) ∈ piecewiseAffineGroupoid V3)
    (hfR : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ EqOn g f Q2 ∧
      MapsTo g D2 R ∧ (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      ∀ Z : Set X, (∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) →
        Disjoint (G.tube '' _root_.Dehn.identityTube L d) Z →
        (∀ x ∈ D2, g x ∈ Z ↔ x ∈ Q2) ∧
          IsFinitePLBallPair V2 D2 (D2 ∩ g ⁻¹' Z) := by
  classical
  let B := fun b : Bool => G.collar (if b then 1 else 0)
  let P := fun b => (B b).outer
  let I := fun b => (B b).inner
  let c := fun b => (B b).regionChart
  let S := fun b => closure (I b).inside
  let C := fun b => closure (P b).inside \ (I b).inside
  let O := D2 \ ((P false).inside ∪ (P true).inside)
  have hP b := (B b).outer_simplicial
  have hPi b := (B b).outer_injective
  have hI b := (B b).inner_simplicial
  have hIi b := (B b).inner_injective
  have hPsq b : (P b).boundary ℝ ⊆ ball 0 1 :=
    (G.boundaries_interior (if b then 1 else 0)).1
  have hIsq b : (I b).boundary ℝ ⊆ ball 0 1 :=
    (G.boundaries_interior (if b then 1 else 0)).2
  have hn b := (B b).nested
  obtain ⟨hcover, hseamI, hseamP, hdisI, hdisIO, hdisC, hdisIC, hclosedC,
      hclosedO, hSball, hCball, hrim⟩ :=
    _root_.Dehn.disjoint_annulus_source_partition P I hP hPi hI hIi hPsq hn hdis
  have hpre : D2 ∩ f ⁻¹' (G.tube '' _root_.Dehn.identityTube L d) = C false ∪ C true := by
    rw [G.full_preimage, (G.collar 0).carrier, (G.collar 1).carrier]
    rfl
  have htouter : (C false ∪ C true) ∩ O =
      (P false).boundary ℝ ∪ (P true).boundary ℝ := by
    rw [union_inter_distrib_right, hseamP false, hseamP true]
  have htinner (b : Bool) : (C false ∪ C true) ∩ S b = (I b).boundary ℝ := by
    have hother : C (!b) ∩ S b = ∅ :=
      (disjoint_left.mpr (fun x hx hy =>
        disjoint_left.mp (hdisIC (!b)) (by cases b <;> exact hy) hx)).inter_eq
    cases b
    · change C true ∩ S false = ∅ at hother
      rw [union_inter_distrib_right, hother, union_empty, inter_comm, hseamI false]
    · change C false ∩ S true = ∅ at hother
      rw [union_inter_distrib_right, hother, empty_union, inter_comm, hseamI true]
  obtain ⟨eb, heb, houter, hinner⟩ := G.exists_disjoint_boundary_data hd hwidth
  obtain ⟨H, js, a, g, hH, hjs, hjsH, hjsImage, hjsInv, hjsBoundary,
      ha, hadis, hg, hglocal, hgcompact, hkeep, hout, hgr, hcollar,
      hresolved, himage, hcross, hpreimage, hproper⟩ :=
    _root_.Dehn.exists_disjoint_resolved_annuli_map e hcompat P I hP hPi hI hIi
      hPsq hIsq hn hdis eb heb hd hwidth hb hbd c
      (fun b => (B b).regionChart_PL) (fun b => (B b).outer_depth)
      (fun b => (B b).inner_depth) f hf old.isLocallyInjective
      G.tube G.tube_PL G.tube_fibers houter hinner (C false ∪ C true) hpre htouter htinner
  have hkeep0 (x : S false) : g (H x) = f x := by
    rw [← show js true x = (H x : V2) from hjsH true x]
    exact hkeep true x x.property
  have hkeep1 (x : S true) : g (H.symm x) = f x := by
    rw [← show js false x = (H.symm x : V2) from hjsH false x]
    exact hkeep false x x.property
  obtain ⟨j, facts, hjrange, hj0, hj1, hjO, hjPL⟩ :=
    _root_.Dehn.exists_disjoint_retained_fibers P I hP hPi hI hIi hPsq hn hdis H hH c
      f g a (fun b => (ha b).1.injective) hadis hkeep0 hkeep1 hout hcollar hcross
  obtain ⟨hwhole, _, _, hiK, _, havoid⟩ := G.disjoint_retention hd hdis
  obtain ⟨Hopen⟩ := _root_.Dehn.disjoint_retained_open_source_restriction
    P I hP hPi hI hIi hPsq hn hdis H hH j facts hjrange hj0 hj1 hjO
      (fun x hx hd => disjoint_left.mp havoid ⟨hx, hd⟩)
  obtain ⟨hmodel, hboundary, hinterior⟩ := facts.ordinary_circle_resolution old
    hf.continuousOn hg.continuousOn hjPL Hopen hwhole i (G.selected_disjoint_rim 0) hiK
  have hasub (k : Bool) : a k '' squareAnnulus L d ⊆
      G.tube '' _root_.Dehn.identityTube L d := by
    rintro z ⟨p, hp, rfl⟩
    let q : squareAnnulus L d := ⟨p, hp⟩
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth q
    let u : Icc (-d) d := ⟨depth L q, mem_squareAnnulus_iff_depth.mp hp⟩
    have hv := hresolved k s hs u
    rw [← hsp] at hv
    refine ⟨((u, signedHeight b k u), s), ?_, hv.symm⟩
    exact _root_.Dehn.identity_strip_mapsTo hbd.le k (x := (s, (u : ℝ))) ⟨hs, u.property⟩
  have htR : G.tube '' _root_.Dehn.identityTube L d ⊆ R :=
    image_subset_iff.mpr (G.tube_interior.mono_right interior_subset)
  have hgR : MapsTo g D2 R := by
    intro x hx
    rcases himage.subset (mem_image_of_mem g hx) with ((hx0 | hx1) | hxo) | (ha0 | ha1)
    · obtain ⟨y, hy, heq⟩ := hx0
      exact heq ▸ hfR (ball_subset_closedBall (hSball false hy))
    · obtain ⟨y, hy, heq⟩ := hx1
      exact heq ▸ hfR (ball_subset_closedBall (hSball true hy))
    · obtain ⟨y, hy, heq⟩ := hxo
      exact heq ▸ hfR hy.1
    · exact htR (hasub false ha0)
    · exact htR (hasub true ha1)
  have htfront : Disjoint (G.tube '' _root_.Dehn.identityTube L d) (frontier R) :=
    disjoint_left.mpr (fun z hz hzfront => by
      obtain ⟨w, hw, rfl⟩ := hz
      exact disjoint_left.mp disjoint_interior_frontier (G.tube_interior hw) hzfront)
  exact ⟨g, hg, hgr, hgR, (hproper (frontier R) hfront htfront).1,
    hmodel, hboundary, hinterior, hproper⟩

/-- The disjoint branch in the original paired-circle resolution step. -/
theorem exists_disjoint_circle_resolution [T2Space X] (G : PairedCircleCollars D L d)
    (hd : 0 < d) (hwidth : 4 * d < L) {b : ℝ} (hb : 0 < b) (hbd : b < d)
    (hf : PolyhedralPLInCharts e f D2)
    (hcompat : ∀ k l, (e k).symm.trans (e l) ∈ piecewiseAffineGroupoid V3)
    (hfR : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hdis : Disjoint (closure (G.collar 0).outer.inside)
      (closure (G.collar 1).outer.inside)) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  obtain ⟨g, hg, hrim, hin, hfront, hmodel, hboundary, hinterior, _⟩ :=
    G.exists_disjoint_step hd hwidth hb hbd hf hcompat hfR hfront hdis
  exact ⟨g, hg, hin, hrim, hfront, hboundary, hinterior, hmodel⟩

end PoincareMT.M76.Dehn.PairedCircleCollars
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.PairedCircleStep
section
set_option maxHeartbeats 1200000
/-!
# Constructed surgery on an original paired interior double circle

The original ordinary disk produces its own marked model, physical tube,
source annuli, oriented polygon collars and synchronized replacement map.
Planar separation selects the nested or disjoint construction, and the
result retains the complete rim while strictly lowering the circle count.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_paired_circle_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hi : old.mate i ≠ i)
    {n : ℕ} (P : Polygon V2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hPi : Function.Injective P) (hPs : P.boundary ℝ = old.pieces i)
    (hQ : Disjoint (old.pieces i) Q2) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  obtain ⟨D, _, _, _, hcore, _⟩ := old.exists_paired_circle_marked_model
    hf he hin hfront i hi P hP hPi hPs hQ
  obtain ⟨G⟩ := D.nonempty_paired_circle_collars hcore hfront P hP hPi hPs
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  rcases G.source_cases with hn | hn | hdis
  · exact G.exists_nested_circle_resolution (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin hfront 0 hn
  · exact G.exists_nested_circle_resolution (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin hfront 1 hn
  · exact G.exists_disjoint_circle_resolution (by norm_num) (by norm_num)
      (b := 1 / 2) (by norm_num) (by norm_num) hf he.compatible hin hfront hdis

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.PairedTermination
section
set_option maxHeartbeats 1200000
/-!
# Finite removal of paired interior double circles

Each actual paired-circle surgery strictly lowers the intrinsic interior
component count. Induction constructs an ordinary proper disk with the
identical whole rim whose remaining interior components are self-paired.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_disk_without_paired_interior_circles
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (hin : MapsTo f D2 R)
    (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (model : OrdinaryDoubleCurveModel e g R),
      PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 ≤ doubleInteriorComponentCount f D2 Q2 ∧
      ∀ i, Disjoint (model.pieces i) Q2 → model.mate i = i := by
  classical
  generalize hn : doubleInteriorComponentCount f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hself : ∀ i, Disjoint (old.pieces i) Q2 → old.mate i = i
    · exact ⟨f, old, hf, hin, fun _ _ => rfl, hfront, le_rfl, hn.le, hself⟩
    push Not at hself
    obtain ⟨i, hQ, hi⟩ := hself
    have hpoly : ∃ (m : ℕ) (P : Polygon V2 (m + 3)), Function.Injective P ∧
        P.HasSimplicialEdges ∧ P.boundary ℝ = old.pieces i := by
      rcases old.models i with hb | ⟨m, P, hPi, hP, hPs, _⟩
      · obtain ⟨x, hx, hxQ⟩ := (old.interval_iff_meets_rim i).mp hb
        exact (disjoint_left.mp hQ hx hxQ).elim
      · exact ⟨m, P, hPi, hP, hPs⟩
    obtain ⟨m, P, hPi, hP, hPs⟩ := hpoly
    obtain ⟨g, hg, hgR, hgr, hgfront, hboundary, hless, ⟨model⟩⟩ :=
      old.exists_paired_circle_resolution hf he hin hfront i hi P hP hPi hPs hQ
    obtain ⟨g', model', hg', hg'R, hg'r, hg'front, hboundary', hcircle', hself'⟩ :=
      ih (doubleInteriorComponentCount g D2 Q2) (hn ▸ hless) model hg hgR hgfront rfl
    exact ⟨g', model', hg', hg'R, hg'r.trans hgr, hg'front,
      hboundary'.trans hboundary, hcircle'.trans (hn ▸ hless.le), hself'⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.StageProjectionReduction
section
set_option maxHeartbeats 1200000
/-!
# Reduce an actual marked stage projection to self-paired circles

Construct the ordinary projection, pull the original normal subgroup
back along the actual marked projection and basepoint path, remove all
boundary double arcs, and then remove every paired interior circle.
The resulting proper disk retains exclusion in the original mark.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Starting from the original upper marked disk, construct a lower
proper marked disk whose only remaining double components are self-paired
interior circles. No ordinary model, subgroup lift, or surgery is supplied. -/
theorem Step.exists_marked_projection_with_self_paired_components
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)} [Jgroup.Normal]
    (old : StageMarkedDisk t R Fmark base Jgroup) :
    ∃ (initial : StageMarkedDisk t R Fmark base Jgroup)
      (g : V2 → s.Carrier) (rim : C(Q2, Fmark))
      (basepath : Path base (rim squareRimBase))
      (model : OrdinaryDoubleCurveModel s.charts g (s.projection ⁻¹' R)),
      Nonempty (OrdinaryDoubleCurveModel s.charts
        (step.projection ∘ step.inclusion ∘ initial.map) (s.projection ⁻¹' R)) ∧
      PolyhedralPLInCharts s.charts g D2 ∧ MapsTo g D2 (s.projection ⁻¹' R) ∧
      (∀ x : Q2, s.projection (g x) = (rim x : M)) ∧
      (∀ x ∈ D2, s.projection (g x) ∈ Fmark ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Q2) ∧
      basepath.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ Jgroup ∧
      doubleBoundaryComponentCount g D2 Q2 = 0 ∧
      doubleInteriorComponentCount g D2 Q2 ≤
        doubleInteriorComponentCount (step.projection ∘ step.inclusion ∘ initial.map) D2 Q2 ∧
      IsEmbedding (fun x : Q2 ↦ g x) ∧ ∀ i, model.mate i = i := by
  classical
  obtain ⟨initial, ⟨model⟩⟩ := step.exists_ordinary_marked_projection he hF hopen old
  let d : V2 → s.Carrier := step.projection ∘ step.inclusion ∘ initial.map
  let Rs := s.projection ⁻¹' R
  let Fs := s.projection ⁻¹' Fmark
  have hd : PolyhedralPLInCharts s.charts d D2 :=
    initial.piecewiseAffine.project step.chartIndex
      (step.projection.continuous.comp step.inclusion.continuous)
      step.chart_source (fun k x _ ↦ congrFun (step.chart_forward k) x)
  have horiginal (x : V2) : s.projection (d x) = t.projection (initial.map x) :=
    (step.original_eq (initial.map x)).symm
  have hin : MapsTo d D2 Rs := by
    intro x hx
    change s.projection (d x) ∈ R
    rw [horiginal]
    exact initial.inside hx
  have hfront : ∀ x ∈ D2, d x ∈ frontier Rs ↔ x ∈ Q2 := by
    intro x hx
    rw [show frontier Rs = s.projection ⁻¹' frontier R from s.frontier_region R]
    change s.projection (d x) ∈ frontier R ↔ x ∈ Q2
    rw [horiginal]
    have h := initial.whole_boundary_iff ⟨x, hx⟩
    rwa [t.frontier_region R] at h
  have heS : PoincareMT.M76.PLDomain s.charts Rs :=
    ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
      s.halfspace_boundary he.halfspace⟩
  have hFS : Fs ⊆ frontier Rs := by
    rw [show frontier Rs = s.projection ⁻¹' frontier R from s.frontier_region R]
    exact preimage_mono hF
  have hFopen : IsOpen ((Subtype.val : frontier Rs → s.Carrier) ⁻¹' Fs) := by
    let q : frontier Rs → frontier R := fun x ↦
      ⟨s.projection x, (s.frontier_region R).subset x.property⟩
    have hq : Continuous q :=
      (s.projection.continuous.comp continuous_subtype_val).subtype_mk _
    exact hopen.preimage hq
  have hboundary (x : Q2) : s.projection (d x) = (initial.rim x : M) :=
    (horiginal x).trans (initial.boundary_values x)
  have hboundaryS (x : Q2) : d x ∈ Fs := by
    change s.projection (d x) ∈ Fmark
    rw [hboundary x]
    exact (initial.rim x).property
  let rimS : C(Q2, Fs) :=
    ⟨fun x ↦ ⟨d x, hboundaryS x⟩,
      (hd.continuousOn.comp_continuous continuous_subtype_val
        (fun x ↦ sphere_subset_closedBall x.property)).subtype_mk hboundaryS⟩
  let projection : C(Fs, Fmark) :=
    ⟨fun x ↦ ⟨s.projection x, x.property⟩,
      (s.projection.continuous.comp continuous_subtype_val).subtype_mk
        (fun x : Fs ↦ x.property)⟩
  have hprojection (x : Q2) : projection (rimS x) = initial.rim x :=
    Subtype.ext (hboundary x)
  let baseS : Fs := rimS squareRimBase
  have hbase : projection baseS = initial.rim squareRimBase := hprojection squareRimBase
  let q : Path base (projection baseS) := initial.basepath.cast rfl hbase
  let Φ := markedProjectionHom projection q
  let Js : Subgroup (FundamentalGroup Fs baseS) := Jgroup.comap Φ
  let : Js.Normal := Subgroup.normal_comap Φ
  have hout : (Path.refl baseS).whiskeredLoopClass
      (squareRimLoop.map rimS.continuous) ∉ Js := by
    intro h
    change Φ ((Path.refl baseS).whiskeredLoopClass (squareRimLoop.map rimS.continuous)) ∈ Jgroup at h
    rw [markedProjectionHom_refl_whiskered] at h
    have hloop : (squareRimLoop.map rimS.continuous).map projection.continuous =
        (squareRimLoop.map initial.rim.continuous).cast hbase hbase := by
      ext u
      exact congrArg Subtype.val (hprojection (squareRimLoop u))
    rw [hloop] at h
    change (initial.basepath.cast rfl hbase).whiskeredLoopClass
      ((squareRimLoop.map initial.rim.continuous).cast hbase hbase) ∈ Jgroup at h
    rw [whiskeredLoopClass_cast_rim] at h
    exact initial.outside h
  obtain ⟨a, rimA, pathA, ha, haR, haRim, _haF, haFront, haOut,
    haZero, haCount, ⟨modelA⟩, _haEmbedding⟩ :=
    model.exists_marked_disk_without_boundary_double_curves hd heS hFS hFopen rimS
      (fun _ ↦ rfl) (Path.refl baseS) hout hin hfront
  obtain ⟨g, modelG, hg, hgR, hgRim, hgFront, hgBoundary, hgCount, hgSelf⟩ :=
    modelA.exists_disk_without_paired_interior_circles ha heS haR haFront
  have hgZero : doubleBoundaryComponentCount g D2 Q2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact hgBoundary.trans_eq haZero
  have hgBoundaryValues (x : Q2) : g x = (rimA x : s.Carrier) :=
    (hgRim x.property).trans (haRim x)
  let rim : C(Q2, Fmark) := projection.comp rimA
  let path : Path base (rim squareRimBase) := q.trans (pathA.map projection.continuous)
  have hword : Φ (pathA.whiskeredLoopClass (squareRimLoop.map rimA.continuous)) =
      path.whiskeredLoopClass (squareRimLoop.map rim.continuous) := by
    rw [markedProjectionHom_whiskered]
    rfl
  have hglobalOut : path.whiskeredLoopClass (squareRimLoop.map rim.continuous) ∉ Jgroup := by
    intro h
    apply haOut
    change Φ (pathA.whiskeredLoopClass (squareRimLoop.map rimA.continuous)) ∈ Jgroup
    rwa [hword]
  refine ⟨initial, g, rim, path, modelG, ⟨model⟩, hg, hgR, ?_, ?_, hgFront,
    hglobalOut, hgZero, hgCount.trans haCount,
    modelG.isEmbedding_rim_of_boundary_count_zero hg.continuousOn hgZero, ?_⟩
  · intro x
    rw [hgBoundaryValues x]
    rfl
  · intro x hx
    constructor
    · intro h
      exact (hgFront x hx).mp (hFS h)
    · intro hq
      have hv := hgBoundaryValues ⟨x, hq⟩
      change g x ∈ Fs
      rw [hv]
      exact (rimA ⟨x, hq⟩).property
  · intro i
    apply hgSelf i
    apply (modelG.double_locus_disjoint_rim_of_boundary_count_zero hgZero).mono_left
    intro x hx
    exact modelG.cover.subset (mem_iUnion.mpr ⟨i, hx⟩)

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.ComponentAxisCharts
section
set_option maxHeartbeats 1200000
/-!
# Isolated physical axes for all ordinary components

The raw two-branch chart identifies the whole double image with its
coordinate axis. Removing the other finite components isolates any one
physical component, including a circle preserved by the partner involution.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

theorem RawCrossingChart.double_image_axis
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : RawCrossingChart e f R x y) (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' doubleLocusOn f D2 ↔ z ∈ R ∧ C.chart z 0 = 0 ∧ C.chart z 1 = 0 := by
  have hpair : z ∈ f '' doubleLocusOn f D2 ↔ z ∈ f '' C.left ∧ z ∈ f '' C.right := by
    constructor
    · rintro ⟨a, ⟨ha, b, hb, hab, hne⟩, haz⟩
      have hbz : f b = z := hab.symm.trans haz
      have ha' := C.whole_preimage.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      have hb' := C.whole_preimage.subset ⟨hb, by change f b ∈ C.chart.source; rwa [hbz]⟩
      rcases ha' with haL | haR <;> rcases hb' with hbL | hbR
      · exact (hne (congrArg Subtype.val (C.left_embedding.injective
          (a₁ := ⟨a, haL⟩) (a₂ := ⟨b, hbL⟩) hab))).elim
      · exact ⟨⟨a, haL, haz⟩, ⟨b, hbR, hbz⟩⟩
      · exact ⟨⟨b, hbL, hbz⟩, ⟨a, haR, haz⟩⟩
      · exact (hne (congrArg Subtype.val (C.right_embedding.injective
          (a₁ := ⟨a, haR⟩) (a₂ := ⟨b, hbR⟩) hab))).elim
    · rintro ⟨⟨a, ha, haz⟩, b, hb, hbz⟩
      refine ⟨a, ⟨C.left_subset ha, b, C.right_subset hb, haz.trans hbz.symm, ?_⟩, haz⟩
      rintro rfl
      exact disjoint_left.mp C.disjoint ha hb
  rw [hpair, C.left_image z hz, C.right_image z hz]
  tauto

/-- Isolate the entire selected physical component from every other double
component without requiring a distinct mate or globally embedded branches. -/
theorem OrdinaryDoubleCurveModel.exists_isolated_component_target
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (M : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ O : Set X, IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' doubleLocusOn f D2) = f '' M.pieces i := by
  classical
  have : Finite M.Index := M.finiteIndex
  let C : Set V2 := ⋃ j : {j : M.Index // j ≠ i ∧ j ≠ M.mate i}, M.pieces j.val
  have hCc : IsCompact C := isCompact_iUnion (fun j ↦ M.compact j.val)
  have hCD : C ⊆ D2 := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (M.piece_subset_double j.val hj).1
  have hCf : IsClosed (f '' C) :=
    (hCc.image_of_continuousOn (hf.continuousOn.mono hCD)).isClosed
  let O := W \ (f '' C)
  have hAO : f '' M.pieces i ⊆ O := by
    intro z hz
    refine ⟨hAW hz, ?_⟩
    rintro ⟨x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hxim := (M.piece_image_preimage i x (M.piece_subset_double j.val hj).1).mp
      (hxz.symm ▸ hz)
    exact hxim.elim (disjoint_left.mp (M.disjoint j.property.1) hj)
      (disjoint_left.mp (M.disjoint j.property.2) hj)
  refine ⟨O, hW.sdiff hCf, hAO, sdiff_subset, ?_⟩
  apply Subset.antisymm
  · rintro z ⟨hzO, x, hx, hxz⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (M.cover.symm ▸ hx)
    by_cases hji : j = i
    · exact ⟨x, hji ▸ hj, hxz⟩
    by_cases hjm : j = M.mate i
    · rw [← M.piece_image_mate i]
      exact ⟨x, hjm ▸ hj, hxz⟩
    · exact (hzO.2 ⟨x, mem_iUnion.mpr ⟨⟨j, hji, hjm⟩, hj⟩, hxz⟩).elim
  · intro z hz
    exact ⟨hAO hz, image_mono (M.piece_subset_double i) hz⟩

/-- Construct a compatible chart family on an isolated physical component.
Each complete chart sees exactly the selected axis and the original two raw
branches; these branches may exchange around a closed component. -/
theorem OrdinaryDoubleCurveModel.exists_component_axis_charts
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (M : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (i : M.Index) {W : Set X} (hW : IsOpen W) (hAW : f '' M.pieces i ⊆ W) :
    ∃ (O : Set X) (B : f '' M.pieces i → OpenPartialHomeomorph X V3),
      IsOpen O ∧ f '' M.pieces i ⊆ O ∧ O ⊆ W ∧
      O ∩ (f '' doubleLocusOn f D2) = f '' M.pieces i ∧
      ∀ z : f '' M.pieces i,
        (z : X) ∈ (B z).source ∧ (B z).source ⊆ O ∧
        (∀ k, (e k).symm.trans (B z) ∈ piecewiseAffineGroupoid V3) ∧
        (∀ y ∈ (B z).source,
          y ∈ f '' M.pieces i ↔ y ∈ R ∧ B z y 0 = 0 ∧ B z y 1 = 0) ∧
        ∃ (x y : V2) (C : RawCrossingChart e f R x y),
          f x = z ∧ (B z : X → V3) = C.chart ∧ (B z).source ⊆ C.chart.source := by
  classical
  obtain ⟨O, hO, hAO, hOW, hisolated⟩ := M.exists_isolated_component_target hf i hW hAW
  have hcharts (z : f '' M.pieces i) : ∃ B : OpenPartialHomeomorph X V3,
      (z : X) ∈ B.source ∧ B.source ⊆ O ∧
      (∀ k, (e k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ B.source,
        y ∈ f '' M.pieces i ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0) ∧
      ∃ (x y : V2) (C : RawCrossingChart e f R x y),
        f x = z ∧ (B : X → V3) = C.chart ∧ B.source ⊆ C.chart.source := by
    obtain ⟨x, hx, hxz⟩ := z.property
    let a : doubleLocusOn f D2 := ⟨x, M.piece_subset_double i hx⟩
    obtain ⟨C⟩ := M.crossings x a.property.1 (M.partner a) (M.partner a).property.1
      (M.partner_free a).symm (M.partner_value a).symm
    let B := C.chart.restrOpen O hO
    refine ⟨B, ⟨hxz ▸ C.point, hAO z.property⟩, fun _ hy ↦ hy.2, ?_, ?_,
      x, M.partner a, C, hxz, rfl, fun _ hy ↦ hy.1⟩
    · intro k
      apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
      exact ((mem_piecewiseAffineGroupoid_iff_forward _).mp (C.compatible k)).mono
        ((e k).symm.trans B).open_source (fun _ hy ↦ ⟨hy.1, hy.2.1⟩)
    · intro y hy
      rw [← hisolated, mem_inter_iff, and_iff_right hy.2]
      exact C.double_image_axis y hy.1
  choose B hB using hcharts
  exact ⟨O, B, hO, hAO, hOW, hisolated, hB⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentAxisModel
section
set_option maxHeartbeats 1200000
/-!
# A common finite model of an arbitrary physical double component

The finite source component supplies its complete image mark and the raw
crossing charts supply its entire affine stars. No distinct-mate assumption
is needed, so the same construction retains a self-paired circle.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_component_axis_model_with_raw_branches
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    (P : SimplicialComplex ℝ V2) (hP : P.faces.Finite) (hPs : P.space = old.pieces i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ (s : Finset (f '' old.pieces i)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (B : f '' old.pieces i → OpenPartialHomeomorph X V3),
      IsCompact C ∧ f '' old.pieces i ⊆ interior C ∧ C ⊆ W ∧ Continuous F ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧ A ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' C ∧ A.space = (F ∘ f) '' old.pieces i ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z ↦ (g z : X)) K.space ∧
      FinitePiecewiseAffineOn (F ∘ f) (old.pieces i) ∧
      (∀ y, (y : X) ∈ (B y).source ∧ (B y).source ⊆ W ∧
        (∀ k, (e k).symm.trans (B y) ∈ piecewiseAffineGroupoid V3) ∧
        ∀ z ∈ (B y).source,
          z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      (∀ p ∈ A.vertices, ∃ y : f '' old.pieces i,
        MapsTo (fun z ↦ (g z : X)) (K.closedStar p).space (B y).source ∧
        (K.closedStar p).AffineOnFaces (fun z ↦ B y (g z))) ∧
      (∀ z : f '' old.pieces i, ∃ (x y : V2) (D : RawCrossingChart e f R x y),
        f x = z ∧ (B z : X → V3) = D.chart ∧ (B z).source ⊆ D.chart.source) ∧
      ∃ (S : SimplicialComplex ℝ (s → ℝ × V3)) (T : SimplicialComplex ℝ V2),
        S ≤ K ∧ (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ S.vertices) → t ∈ S.faces) ∧
        T.faces.Finite ∧ T.space = D2 ∩ f ⁻¹' C ∧
        FinitePiecewiseAffineOn (F ∘ f) T.space ∧
        S.space = (F ∘ f) '' T.space := by
  classical
  obtain ⟨O, B, hO, hAO, hOW, _, hB⟩ := old.exists_component_axis_charts hf i hW hAW
  have hPD : P.space ⊆ D2 := fun x hx ↦ (old.piece_subset_double i (hPs ▸ hx)).1
  have hAc : IsCompact (f '' old.pieces i) := (old.compact i).image_of_continuousOn
    (hf.continuousOn.mono (fun x hx ↦ (old.piece_subset_double i hx).1))
  have hAn : (f '' old.pieces i).Nonempty := (old.connected i).nonempty.image f
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Q, hQ, hQs, _⟩, _⟩, _⟩ :=
    (isFinitePLBallPair_unit_cube : IsFinitePLBallPair V2 D2 (sphere (0 : V2) 1))
  let sources (b : Bool) := if b then Q else P
  have hsourceFinite (b : Bool) : (sources b).faces.Finite := by
    cases b <;> assumption
  have hsourcePL (b : Bool) : PolyhedralPLInCharts e f (sources b).space := by
    cases b
    · exact hf.restrict_finite P hP hPD
    · exact hQs.symm ▸ hf
  obtain ⟨s, F, C, K0, J, H0, g, T, hC, hAC, hCO, hFc, _, hsep, hK0,
      hJ, hK0s, _, _, hJimage, hT, hH0, _, hg, hgPL, _⟩ :=
    exists_original_signed_tube_model he hAc hAn hO hAO (fun _ : Bool ↦ V2)
      sources hsourceFinite (fun _ ↦ f) hsourcePL
  have htrace : K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) =
      F '' (f '' old.pieces i) := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨g z, hgz, ?_⟩
      exact (congrArg F (hg ⟨z, hz⟩)).trans ((hH0 (H0.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩)))
    · rintro ⟨x, hx, rfl⟩
      have hxC : x ∈ C := interior_subset (hAC hx)
      have hxK : F x ∈ K0.space := hK0s.symm ▸ mem_image_of_mem F hxC
      refine ⟨hxK, ?_⟩
      have hv : (g (F x) : X) = x := by
        simpa only [hH0, H0.symm_apply_apply] using hg (H0 ⟨x, hxC⟩)
      change (g (F x) : X) ∈ f '' old.pieces i
      rw [hv]
      exact hx
  have hJa : (J (.inr false)).space =
      K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) := by
    rw [hJimage, htrace, show (sources false).space = P.space from rfl, hPs]
    congr 1
    exact inter_eq_right.mpr (fun x hx ↦ interior_subset (hAC hx))
  let G (q : (K0.space ∩ (fun z ↦ (g z : X)) ⁻¹' (f '' old.pieces i) : Set _)) :=
    B ⟨g q, q.property.2⟩
  have hJK (j : Sum Bool Bool) : (J j).space ⊆ K0.space :=
    SimplicialComplex.space_subset_of_le (hJ j).1
  obtain ⟨K, M, hK, hKK0, hM, hstars⟩ := exists_selected_compatible_chart_stars
    e he.compatible he.cover K0 hK0 hgPL hAc.isClosed G
      (fun q k ↦ (hB ⟨g q, q.property.2⟩).2.2.1 k)
      (fun q ↦ (hB ⟨g q, q.property.2⟩).1)
      J (fun j ↦ (hJ j).2.1) hJK (.inr false) hJa
  let H : C ≃ₜ K.space := H0.trans (Homeomorph.setCongr hKK0.space_eq.symm)
  have hTspace : (T false).space = old.pieces i := by
    rw [(hT false).2.1, show (sources false).space = P.space from rfl, hPs]
    apply inter_eq_left.mpr
    intro x hx
    change f x ∈ C
    exact interior_subset (hAC ⟨x, hx, rfl⟩)
  have hAs : (M (.inr false)).space = (F ∘ f) '' old.pieces i := by
    rw [(hM (.inr false)).2.1, hJa, htrace, image_comp]
  have hFf : FinitePiecewiseAffineOn (F ∘ f) (old.pieces i) := by
    simpa only [hTspace] using (hT false).2.2.1
  refine ⟨s, F, C, K, M (.inr false), H, g, B, hC, hAC, hCO.trans hOW, hFc, hsep,
    hK, (hM (.inr false)).1, (hM (.inr false)).2.2, hKK0.space_eq.trans hK0s,
    hAs, hH0, (fun z ↦ hg ⟨z, hKK0.space_eq.subset z.property⟩),
    hKK0.space_eq.symm ▸ hgPL, hFf, ?_, ?_, fun z => (hB z).2.2.2.2, ?_⟩
  · intro y
    exact ⟨(hB y).1, (hB y).2.1.trans hOW, (hB y).2.2.1, (hB y).2.2.2.1⟩
  · intro p hp
    obtain ⟨q, hq⟩ := hstars p hp
    exact ⟨⟨g q, q.property.2⟩, hq⟩
  · refine ⟨M (.inr true), T true, (hM (.inr true)).1, (hM (.inr true)).2.2,
      (hT true).1, ?_, (hT true).2.2.1, ?_⟩
    · simpa only [sources, if_true, hQs] using (hT true).2.1
    · exact (hM (.inr true)).2.1.trans (hT true).2.2.2.symm

/-- The original component-axis interface is the projection of the
construction that also retains both raw local branches and the whole disk. -/
theorem OrdinaryDoubleCurveModel.exists_component_axis_model
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    (P : SimplicialComplex ℝ V2) (hP : P.faces.Finite) (hPs : P.space = old.pieces i)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ (s : Finset (f '' old.pieces i)) (F : X → (s → ℝ × V3)) (C : Set X)
      (K A : SimplicialComplex ℝ (s → ℝ × V3))
      (H : C ≃ₜ K.space) (g : (s → ℝ × V3) → C)
      (B : f '' old.pieces i → OpenPartialHomeomorph X V3),
      IsCompact C ∧ f '' old.pieces i ⊆ interior C ∧ C ⊆ W ∧ Continuous F ∧
      (∀ x ∈ C, ∀ y : X, F x = F y → x = y) ∧ K.faces.Finite ∧ A ≤ K ∧
      (∀ t ∈ K.faces, (∀ v ∈ t, v ∈ A.vertices) → t ∈ A.faces) ∧
      K.space = F '' C ∧ A.space = (F ∘ f) '' old.pieces i ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      PolyhedralPLInCharts e (fun z ↦ (g z : X)) K.space ∧
      FinitePiecewiseAffineOn (F ∘ f) (old.pieces i) ∧
      (∀ y, (y : X) ∈ (B y).source ∧ (B y).source ⊆ W ∧
        (∀ k, (e k).symm.trans (B y) ∈ piecewiseAffineGroupoid V3) ∧
        ∀ z ∈ (B y).source,
          z ∈ f '' old.pieces i ↔ z ∈ R ∧ B y z 0 = 0 ∧ B y z 1 = 0) ∧
      ∀ p ∈ A.vertices, ∃ y : f '' old.pieces i,
        MapsTo (fun z ↦ (g z : X)) (K.closedStar p).space (B y).source ∧
        (K.closedStar p).AffineOnFaces (fun z ↦ B y (g z)) := by
  obtain ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, hfull,
    hKs, hAs, hH, hg, hgPL, hF, hB, hstar, _, _⟩ :=
    old.exists_component_axis_model_with_raw_branches hf he i P hP hPs hW hAW
  exact ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, hfull,
    hKs, hAs, hH, hg, hgPL, hF, hB, hstar⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.ComponentBranchModel
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- An actual common model retaining the entire source disk image and the
raw local branches. The branch labels are local and can exchange around
the selected physical circle. -/
structure ComponentBranchModel
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R) (i : old.Index) where
  sample : Finset (f '' old.pieces i)
  graph : X → (sample → ℝ × V3)
  core : Set X
  complex : SimplicialComplex ℝ (sample → ℝ × V3)
  axis : SimplicialComplex ℝ (sample → ℝ × V3)
  diskImage : SimplicialComplex ℝ (sample → ℝ × V3)
  source : SimplicialComplex ℝ V2
  homeomorph : core ≃ₜ complex.space
  inverse : (sample → ℝ × V3) → core
  charts : f '' old.pieces i → OpenPartialHomeomorph X V3
  core_compact : IsCompact core
  core_neighborhood : f '' old.pieces i ⊆ interior core
  graph_continuous : Continuous graph
  graph_separates : ∀ x ∈ core, ∀ y : X, graph x = graph y → x = y
  complex_finite : complex.faces.Finite
  axis_le : axis ≤ complex
  axis_full : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ axis.vertices) → t ∈ axis.faces
  complex_space : complex.space = graph '' core
  axis_space : axis.space = (graph ∘ f) '' old.pieces i
  homeomorph_value : ∀ x : core, (homeomorph x : sample → ℝ × V3) = graph x
  inverse_value : ∀ z : complex.space, (inverse z : X) = (homeomorph.symm z : X)
  inverse_PL : PolyhedralPLInCharts e (fun z ↦ (inverse z : X)) complex.space
  selected_PL : FinitePiecewiseAffineOn (graph ∘ f) (old.pieces i)
  chart_point : ∀ y, (y : X) ∈ (charts y).source
  chart_compatible : ∀ y k, (e k).symm.trans (charts y) ∈ piecewiseAffineGroupoid V3
  chart_axis : ∀ y z, z ∈ (charts y).source →
    (z ∈ f '' old.pieces i ↔ z ∈ R ∧ charts y z 0 = 0 ∧ charts y z 1 = 0)
  raw_charts : ∀ z : f '' old.pieces i, ∃ (x y : V2) (D : RawCrossingChart e f R x y),
    f x = z ∧ (charts z : X → V3) = D.chart ∧ (charts z).source ⊆ D.chart.source
  selected_stars : ∀ p ∈ axis.vertices, ∃ y : f '' old.pieces i,
    MapsTo (fun z ↦ (inverse z : X)) (complex.closedStar p).space (charts y).source ∧
    (complex.closedStar p).AffineOnFaces (fun z ↦ charts y (inverse z))
  diskImage_le : diskImage ≤ complex
  diskImage_full : ∀ t ∈ complex.faces, (∀ v ∈ t, v ∈ diskImage.vertices) →
    t ∈ diskImage.faces
  source_finite : source.faces.Finite
  source_space : source.space = D2 ∩ f ⁻¹' core
  source_PL : FinitePiecewiseAffineOn (graph ∘ f) source.space
  source_image : diskImage.space = (graph ∘ f) '' source.space

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- Construct the entire local-branch model from the ordinary disk and its
selected component, with no supplied local source or sheet marks. -/
theorem OrdinaryDoubleCurveModel.exists_component_branch_model [T2Space X]
    (old : OrdinaryDoubleCurveModel e f R) (hf : PolyhedralPLInCharts e f D2)
    (he : PLDomain e R) (i : old.Index)
    {W : Set X} (hW : IsOpen W) (hAW : f '' old.pieces i ⊆ W) :
    ∃ D : ComponentBranchModel old i, D.core ⊆ W ∧
      ∀ y, (D.charts y).source ⊆ W := by
  obtain ⟨P, hP, hPs, _⟩ := (old.models i).finitePL_id
  obtain ⟨s, F, C, K, A, H, g, B, hC, hAC, hCW, hFc, hsep, hK, hAK, hfull,
    hKs, hAs, hH, hg, hgPL, hF, hB, hstar, hraw, S, T, hSK, hSfull,
    hT, hTs, hTPL, hSs⟩ :=
    old.exists_component_axis_model_with_raw_branches hf he i P hP hPs hW hAW
  exact ⟨{
    sample := s, graph := F, core := C, complex := K, axis := A, diskImage := S,
    source := T, homeomorph := H, inverse := g, charts := B,
    core_compact := hC, core_neighborhood := hAC, graph_continuous := hFc,
    graph_separates := hsep, complex_finite := hK, axis_le := hAK, axis_full := hfull,
    complex_space := hKs, axis_space := hAs, homeomorph_value := hH,
    inverse_value := hg, inverse_PL := hgPL, selected_PL := hF,
    chart_point := fun y => (hB y).1, chart_compatible := fun y => (hB y).2.2.1,
    chart_axis := fun y => (hB y).2.2.2, raw_charts := hraw, selected_stars := hstar,
    diskImage_le := hSK, diskImage_full := hSfull, source_finite := hT,
    source_space := hTs, source_PL := hTPL, source_image := hSs }, hCW,
    fun y => (hB y).2.1⟩

theorem ComponentBranchModel.graph_inverse (D : ComponentBranchModel old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) : D.graph (D.inverse z) = z := by
  rw [← D.homeomorph_value]
  have heq : D.inverse z = D.homeomorph.symm ⟨z, hz⟩ := Subtype.ext (D.inverse_value ⟨z, hz⟩)
  rw [heq, D.homeomorph.apply_symm_apply]

/-- The whole disk-image mark recognizes all old source points in the
model, including both local sheets at each selected crossing. -/
theorem ComponentBranchModel.mem_diskImage (D : ComponentBranchModel old i)
    (z : D.sample → ℝ × V3) (hz : z ∈ D.complex.space) :
    z ∈ D.diskImage.space ↔ (D.inverse z : X) ∈ f '' D2 := by
  rw [D.source_image]
  constructor
  · rintro ⟨x, hx, hfx⟩
    have hx' := D.source_space.subset hx
    refine ⟨x, hx'.1, ?_⟩
    exact D.graph_separates (f x) hx'.2 (D.inverse z)
      (hfx.trans (D.graph_inverse z hz).symm)
  · rintro ⟨x, hx, hfx⟩
    refine ⟨x, D.source_space.symm.subset ⟨hx, ?_⟩, ?_⟩
    · change f x ∈ D.core
      rw [hfx]
      exact (D.inverse z).property
    · change D.graph (f x) = z
      rw [hfx, D.graph_inverse z hz]

/-- Every actual local crossing sees the complete old disk as the union
of its two coordinate sheets. -/
theorem RawCrossingChart.disk_image_iff
    {x y : V2} (C : RawCrossingChart e f R x y)
    (z : X) (hz : z ∈ C.chart.source) :
    z ∈ f '' D2 ↔ z ∈ R ∧ (C.chart z 0 = 0 ∨ C.chart z 1 = 0) := by
  have h : z ∈ f '' D2 ↔ z ∈ f '' C.left ∪ f '' C.right := by
    constructor
    · rintro ⟨a, ha, haz⟩
      have ha' := C.whole_preimage.subset ⟨ha, by change f a ∈ C.chart.source; rwa [haz]⟩
      exact ha'.elim (fun hL => Or.inl ⟨a, hL, haz⟩) (fun hR => Or.inr ⟨a, hR, haz⟩)
    · rintro (⟨a, ha, haz⟩ | ⟨a, ha, haz⟩)
      · exact ⟨a, C.left_subset ha, haz⟩
      · exact ⟨a, C.right_subset ha, haz⟩
  rw [h, mem_union, C.left_image z hz, C.right_image z hz]
  tauto

/-- Construct an actual raw crossing chart for each selected affine star,
with the full disk mark equal to its two coordinate planes on that star. -/
theorem ComponentBranchModel.exists_raw_star (D : ComponentBranchModel old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    ∃ (x y : V2) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      ∀ z ∈ (D.complex.closedStar p).space,
        z ∈ D.diskImage.space ↔ (D.inverse z : X) ∈ R ∧
          (C.chart (D.inverse z) 0 = 0 ∨ C.chart (D.inverse z) 1 = 0) := by
  obtain ⟨q, hmap, hface⟩ := D.selected_stars p hp
  obtain ⟨x, y, C, _, hB, hBC⟩ := D.raw_charts q
  refine ⟨x, y, C, fun _ hz => hBC (hmap hz), ?_, ?_⟩
  · simpa only [hB] using hface
  · intro z hz
    rw [D.mem_diskImage z (SimplicialComplex.space_subset_of_le
      (show D.complex.closedStar p ≤ D.complex from fun _ ht => ht.1) hz)]
    exact C.disk_image_iff _ (hBC (hmap hz))

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalBranchSourceComplex
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Pull back an entire finite target polyhedron under a finite PL map. -/
theorem finitePL_exists_source_complex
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

/-- Every simplex inside a raw crossing preimage belongs wholly to one
of its two disjoint open source branches. -/
theorem RawCrossingChart.face_in_one_branch
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : RawCrossingChart e f R x y) (K : SimplicialComplex ℝ V2)
    (hKD : K.space ⊆ D2) (hKC : MapsTo f K.space C.chart.source)
    (s : Finset V2) (hs : s ∈ K.faces) :
    convexHull ℝ (s : Set V2) ⊆ C.left ∨ convexHull ℝ (s : Set V2) ⊆ C.right := by
  let A := convexHull ℝ (s : Set V2)
  have hAD : A ⊆ D2 := (K.convexHull_subset_space hs).trans hKD
  have hAi : (Subtype.val : D2 → V2) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : D2 → V2) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hAi]
    exact (convex_convexHull ℝ _).isPreconnected
  have hcover : (Subtype.val : D2 → V2) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.whole_preimage.subset ⟨z.property, hKC (K.convexHull_subset_space hs hz)⟩
  have hdis : Disjoint ((Subtype.val : D2 → V2) ⁻¹' C.left) (Subtype.val ⁻¹' C.right) :=
    C.disjoint.preimage Subtype.val
  rcases hconn.subset_or_subset C.left_open C.right_open hdis hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)

/-- Both complete source clips are actual finite subcomplexes, obtained
by separating the original source simplices with the raw open branches. -/
theorem RawCrossingChart.vertexSubcomplex_space
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : RawCrossingChart e f R x y) (K : SimplicialComplex ℝ V2)
    (hKD : K.space ⊆ D2) (hKC : MapsTo f K.space C.chart.source) :
    (K.vertexSubcomplex C.left).space = K.space ∩ C.left ∧
    (K.vertexSubcomplex C.right).space = K.space ∩ C.right := by
  have hside (A B : Set V2) (hdis : Disjoint A B)
      (hfaces : ∀ s ∈ K.faces, convexHull ℝ (s : Set V2) ⊆ A ∨
        convexHull ℝ (s : Set V2) ⊆ B) : (K.vertexSubcomplex A).space = K.space ∩ A := by
    ext z
    constructor
    · intro hz
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      refine ⟨K.convexHull_subset_space hs.1 hzs, ?_⟩
      rcases hfaces s hs.1 with hA | hB
      · exact hA hzs
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
        exact (disjoint_left.mp hdis (hs.2 v hv) (hB (subset_convexHull ℝ _ hv))).elim
    · rintro ⟨hz, hzA⟩
      obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
      have hsA : convexHull ℝ (s : Set V2) ⊆ A :=
        (hfaces s hs).resolve_right (fun hB => disjoint_left.mp hdis hzA (hB hzs))
      exact SimplicialComplex.mem_space_iff.mpr ⟨s,
        ⟨hs, fun v hv => hsA (subset_convexHull ℝ _ hv)⟩, hzs⟩
  exact ⟨hside C.left C.right C.disjoint (C.face_in_one_branch K hKD hKC),
    hside C.right C.left C.disjoint.symm (fun s hs => (C.face_in_one_branch K hKD hKC s hs).symm)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.LocalBranchInverses
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- An actual finite part of one raw chart has two complete finite PL
source inverses, one for each literal coordinate sheet. -/
theorem ComponentBranchModel.exists_local_branch_inverses
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : V2} (C : RawCrossingChart e f R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source) :
    let branch (j : Bool) := if j then C.right else C.left
    let sheet (j : Bool) := L.space ∩
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
    ∃ (P : Bool → SimplicialComplex ℝ V2) (u : ∀ j, sheet j ≃ₜ (P j).space),
      (∀ j, (P j).faces.Finite) ∧
      (∀ j, (P j).space = (D2 ∩ (D.graph ∘ f) ⁻¹' L.space) ∩ branch j) ∧
      (∀ j, (u j).IsFinitePL ∧ (u j).symm.IsFinitePL) ∧
      (∀ j (z : sheet j), f (u j z) = (D.inverse z : X) ∧ D.graph (f (u j z)) = z) ∧
      (∀ j (a : (P j).space), ((u j).symm a : D.sample → ℝ × V3) = D.graph (f a)) ∧
      (P false).space ∪ (P true).space = D2 ∩ (D.graph ∘ f) ⁻¹' L.space := by
  classical
  dsimp only
  let branch (j : Bool) := if j then C.right else C.left
  let sheet (j : Bool) := L.space ∩
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
  obtain ⟨T, hT, hTs⟩ := finitePL_exists_source_complex D.source_PL L hL
  have hTsource : T.space = D2 ∩ (D.graph ∘ f) ⁻¹' L.space := by
    rw [hTs, D.source_space]
    apply Subset.antisymm
    · intro a ha
      exact ⟨ha.1.1, ha.2⟩
    intro a ha
    have hmodel := D.graph_inverse ((D.graph ∘ f) a) (hLK ha.2)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.graph_separates _ (D.inverse _).property _ hmodel
    exact ⟨⟨ha.1, show f a ∈ D.core from hfx ▸ (D.inverse _).property⟩, ha.2⟩
  have hTD : T.space ⊆ D2 := hTsource.subset.trans inter_subset_left
  have hTC : MapsTo f T.space C.chart.source := by
    intro a ha
    have haL := (hTsource.subset ha).2
    have hmodel := D.graph_inverse ((D.graph ∘ f) a) (hLK haL)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.graph_separates _ (D.inverse _).property _ hmodel
    exact hfx ▸ hLC haL
  have hspaces := C.vertexSubcomplex_space T hTD hTC
  let P (j : Bool) := T.vertexSubcomplex (branch j)
  have hP (j : Bool) : (P j).faces.Finite := T.vertexSubcomplex_finite _ hT
  have hPs (j : Bool) : (P j).space = T.space ∩ branch j := by
    cases j
    · exact hspaces.1
    · exact hspaces.2
  have hPsource (j : Bool) : (P j).space ⊆ D.source.space :=
    ((hPs j).subset.trans inter_subset_left).trans (hTs.subset.trans inter_subset_left)
  have hPPL (j : Bool) : FinitePiecewiseAffineOn (D.graph ∘ f) (P j).space :=
    D.source_PL.restrict (P j) (hP j) (hPsource j)
  have hbranchInj (j : Bool) : InjOn f (branch j) := by
    cases j
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.left_embedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.right_embedding.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have hPInj (j : Bool) : InjOn (D.graph ∘ f) (P j).space := by
    intro a ha b hb hab
    exact hbranchInj j ((hPs j).subset ha).2 ((hPs j).subset hb).2
      (D.graph_separates (f a) (D.source_space.subset (hPsource j ha)).2 (f b) hab)
  have hbranchImage (j : Bool) (z : X) (hz : z ∈ C.chart.source) :
      z ∈ f '' branch j ↔ z ∈ R ∧ C.chart z (if j then 1 else 0) = 0 := by
    cases j
    · exact (C.left_image z hz).trans and_comm
    · exact (C.right_image z hz).trans and_comm
  have hbranchD (j : Bool) : branch j ⊆ D2 := by
    cases j
    · exact C.left_subset
    · exact C.right_subset
  have hPimage (j : Bool) : (D.graph ∘ f) '' (P j).space = sheet j := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      have haT := ((hPs j).subset ha).1
      have haL := (hTsource.subset haT).2
      have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
        D.graph_separates _ (D.inverse _).property _ (D.graph_inverse _ (hLK haL))
      refine ⟨haL, (hbranchImage j _ (hLC haL)).mp ?_⟩
      exact ⟨a, ((hPs j).subset ha).2, hfx.symm⟩
    · rintro ⟨hzL, hz⟩
      obtain ⟨a, ha, haf⟩ := (hbranchImage j _ (hLC hzL)).mpr hz
      have hgraph : D.graph (f a) = z := (congrArg D.graph haf).trans (D.graph_inverse z (hLK hzL))
      exact ⟨a, (hPs j).symm.subset ⟨hTsource.symm.subset
        ⟨hbranchD j ha, show D.graph (f a) ∈ L.space from hgraph.symm ▸ hzL⟩, ha⟩, hgraph⟩
  have hex (j : Bool) : ∃ q : (P j).space ≃ₜ sheet j,
      q.IsFinitePL ∧ ∀ a : (P j).space, (q a : D.sample → ℝ × V3) = D.graph (f a) := by
    obtain ⟨q, hq, hqval⟩ := (hPPL j).exists_homeomorph_image (hPInj j)
    exact ⟨q.trans (Homeomorph.setCongr (hPimage j)),
      hq.setCongr rfl (hPimage j), hqval⟩
  choose q hq hqval using hex
  let u (j : Bool) := (q j).symm
  refine ⟨P, u, hP, fun j => (hPs j).trans (congrArg (fun s => s ∩ branch j) hTsource),
    fun j => ⟨(hq j).symm, hq j⟩, ?_, hqval, ?_⟩
  · intro j z
    have hgraph : D.graph (f (u j z)) = z := by
      rw [← hqval j, Homeomorph.apply_symm_apply]
    refine ⟨?_, hgraph⟩
    exact (D.graph_separates (D.inverse z) (D.inverse z).property (f (u j z))
      ((D.graph_inverse z (hLK z.property.1)).trans hgraph.symm)).symm
  · rw [hPs false, hPs true, ← inter_union_distrib_left]
    apply Subset.antisymm
    · exact fun a ha => hTsource.subset ha.1
    · intro a ha
      have haT := hTsource.symm.subset ha
      exact ⟨haT, C.whole_preimage.subset ⟨hTD haT, hTC haT⟩⟩

/-- The selected star itself constructs its raw chart and both whole
finite PL branch inverses; no chart, source clip, or inverse is supplied. -/
theorem ComponentBranchModel.exists_star_branch_inverses
    {X ι : Type*} [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}
    (D : ComponentBranchModel old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    ∃ (x y : V2) (C : RawCrossingChart e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.closedStar p).space C.chart.source ∧
      (D.complex.closedStar p).AffineOnFaces (fun z ↦ C.chart (D.inverse z)) ∧
      let branch (j : Bool) := if j then C.right else C.left
      let sheet (j : Bool) := (D.complex.closedStar p).space ∩
        {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
      ∃ (P : Bool → SimplicialComplex ℝ V2) (u : ∀ j, sheet j ≃ₜ (P j).space),
        (∀ j, (P j).faces.Finite) ∧
        (∀ j, (P j).space =
          (D2 ∩ (D.graph ∘ f) ⁻¹' (D.complex.closedStar p).space) ∩ branch j) ∧
        (∀ j, (u j).IsFinitePL ∧ (u j).symm.IsFinitePL) ∧
        (∀ j (z : sheet j), f (u j z) = (D.inverse z : X) ∧ D.graph (f (u j z)) = z) ∧
        (∀ j (a : (P j).space), ((u j).symm a : D.sample → ℝ × V3) = D.graph (f a)) ∧
        (P false).space ∪ (P true).space =
          D2 ∩ (D.graph ∘ f) ⁻¹' (D.complex.closedStar p).space := by
  obtain ⟨x, y, C, hmap, hface, _⟩ := D.exists_raw_star p hp
  refine ⟨x, y, C, hmap, hface, ?_⟩
  exact D.exists_local_branch_inverses (D.complex.closedStar p)
    (SimplicialComplex.finite_closedStar_faces D.complex_finite p)
    (SimplicialComplex.space_subset_of_le (fun _ ht => ht.1)) C hmap

end PoincareMT.M76.Dehn
end
