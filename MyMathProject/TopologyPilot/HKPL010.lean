-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Closure
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL009

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.ContinuousGraphShear
section
/-!
# Straightening the graph of a continuous function

Subtracting a continuous function in the second coordinate is a
homeomorphism with the corresponding addition as inverse. The
absolute-value case straightens polygon corners. See Erickson,
Simple Polygons, pp. 2--3 and M76 derivation 98.
-/

set_option autoImplicit false

/-- The ambient shear subtracting a continuous graph from the
second coordinate. See M76 derivation 98. -/
def Homeomorph.subContinuousGraph {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    (f : X → G) (hf : Continuous f) : X × G ≃ₜ X × G where
  toFun q := (q.1, q.2 - f q.1)
  invFun q := (q.1, q.2 + f q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))

/-- The shear takes exactly the prescribed graph to height zero.
See M76 derivation 98. -/
theorem Homeomorph.subContinuousGraph_snd_eq_zero_iff {X G : Type*} [TopologicalSpace X]
    [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]
    (f : X → G) (hf : Continuous f) (q : X × G) :
    ((Homeomorph.subContinuousGraph f hf) q).2 = 0 ↔ q.2 = f q.1 := sub_eq_zero
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PlanarSegmentLocalModel
section
/-!
# Ambient line models at interior points of planar segments

The height shear flattens a nonvertical segment near an interior
point. Coordinate exchange handles vertical segments. See
Erickson, Simple Polygons, pp. 2--3 and M76 derivation 98.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace PlanarSegment

/-- An interior point of a nonvertical segment lies strictly
between its endpoint horizontal coordinates. See M76 derivation 98. -/
theorem fst_mem_uIoo_of_mem_segment {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1)
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    q.1 ∈ uIoo a.1 b.1 := by
  have hm := (mem_segment_iff hab).mp hq
  have hqa' : q.1 ≠ a.1 := by
    intro heq
    apply hqa
    exact Prod.ext heq (by rw [hm.2, heq, height_left])
  have hqb' : q.1 ≠ b.1 := by
    intro heq
    apply hqb
    exact Prod.ext heq (by rw [hm.2, heq, height_right hab])
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · rw [uIcc_of_le hlt.le] at hm
    exact mem_uIoo_of_lt (lt_of_le_of_ne hm.1.1 hqa'.symm)
      (lt_of_le_of_ne hm.1.2 hqb')
  · rw [uIcc_of_ge hlt.le] at hm
    exact mem_uIoo_of_gt (lt_of_le_of_ne hm.1.1 hqb'.symm)
      (lt_of_le_of_ne hm.1.2 hqa')

/-- The height shear gives an ambient line model near each
nonendpoint point of a nonvertical segment. See M76 derivation 98. -/
theorem exists_local_line_of_nonvertical {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1)
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ segment ℝ a b ↔ (e x).2 = 0 := by
  let e := Homeomorph.subContinuousGraph (height a b) (continuous_height a b)
  have hzero (x : ℝ × ℝ) : (e x).2 = 0 ↔ x.2 = height a b x.1 :=
    Homeomorph.subContinuousGraph_snd_eq_zero_iff _ _ x
  refine ⟨e, (hzero q).mpr ((mem_segment_iff hab).mp hq).2, ?_⟩
  have hnhds : ∀ᶠ x in 𝓝 q, x.1 ∈ uIoo a.1 b.1 :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds
      (fst_mem_uIoo_of_mem_segment hab hq hqa hqb)
  filter_upwards [hnhds] with x hx
  rw [mem_segment_iff hab, hzero x]
  exact and_iff_right (uIoo_subset_uIcc_self hx)

/-- Every nonendpoint point of a planar segment has an ambient
straight-line neighborhood, including vertical segments.
See Erickson pp. 2--3 and M76 derivation 98. -/
theorem exists_local_line {a b q : ℝ × ℝ}
    (hq : q ∈ segment ℝ a b) (hqa : q ≠ a) (hqb : q ≠ b) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ segment ℝ a b ↔ (e x).2 = 0 := by
  by_cases hab : a.1 = b.1
  · have hab' : a.2 ≠ b.2 := by
      intro heq
      have heq' : a = b := Prod.ext hab heq
      exact hqa (by simpa only [heq', segment_same, mem_singleton_iff] using hq)
    let f : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) := AffineEquiv.prodComm ℝ ℝ ℝ
    let s : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ
    have hmap (x : ℝ × ℝ) : s x ∈ segment ℝ (s a) (s b) ↔ x ∈ segment ℝ a b := by
      change f x ∈ segment ℝ (f a) (f b) ↔ x ∈ segment ℝ a b
      have hf : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
        image_segment ℝ f.toAffineMap a b
      rw [← hf]
      exact f.injective.mem_set_image
    obtain ⟨e, he, hlocal⟩ := exists_local_line_of_nonvertical hab'
      ((hmap q).mpr hq) (s.injective.ne hqa) (s.injective.ne hqb)
    refine ⟨s.trans e, he, ?_⟩
    filter_upwards [(s.continuous.tendsto q).eventually hlocal] with x hx
    exact (hmap x).symm.trans hx
  · exact exists_local_line_of_nonvertical hab hq hqa hqb

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.SegmentSubdivision
section
/-!
# Splitting a segment at a point between its endpoints

The two subsegments cover the original segment. Collinear
adjacent edges meeting only at their shared endpoint therefore
form a single segment. See Erickson, Simple Polygons, pp. 2--3
and M76 derivation 98.
-/

set_option autoImplicit false

open Set AffineMap

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Subdividing a segment at a point weakly between its endpoints
does not change its underlying set. See M76 derivation 98. -/
theorem Wbtw.segment_union {a b c : E} (h : Wbtw R a b c) :
    segment R a b ∪ segment R b c = segment R a c := by
  obtain ⟨t, ht, rfl⟩ := h
  have hsplit : segment R (0 : R) t ∪ segment R t 1 = Icc (0 : R) 1 := by
    rw [segment_eq_uIcc, segment_eq_uIcc, uIcc_of_le ht.1, uIcc_of_le ht.2]
    exact Icc_union_Icc_eq_Icc ht.1 ht.2
  calc
    segment R a (lineMap a c t) ∪ segment R (lineMap a c t) c =
        lineMap a c '' (segment R (0 : R) t ∪ segment R t 1) := by
      rw [image_union, image_segment, image_segment]
      simp
    _ = segment R a c := by rw [hsplit, segment_eq_image_lineMap]

/-- If two nondegenerate collinear segments meet only at their
shared endpoint, that endpoint lies strictly between the outer
ones. See Erickson pp. 2--3 and M76 derivation 98. -/
theorem Collinear.sbtw_of_segment_inter_subset {a b c : E}
    (h : Collinear R ({a, b, c} : Set E)) (hab : a ≠ b) (hcb : c ≠ b)
    (hinter : segment R a b ∩ segment R b c ⊆ {b}) : Sbtw R a b c := by
  refine ⟨?_, hab.symm, hcb.symm⟩
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact h
  · exact (hcb (hinter ⟨h.symm.mem_segment, right_mem_segment R b c⟩)).elim
  · exact (hab (hinter ⟨left_mem_segment R a b, h.symm.mem_segment⟩)).elim
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PlanarCornerLocalModel
section
/-!
# Local line models for planar corners

An independent corner is an affine image of the absolute-value
graph. A collinear corner with exact endpoint intersection is
already a segment. See Erickson, Simple Polygons, pp. 2--3
and M76 derivation 98.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- An independent planar corner has an ambient straight-line
model near its center. See Erickson pp. 2--3 and M76 derivation 98. -/
theorem AffineIndependent.exists_local_line_segments {a b c : ℝ × ℝ}
    (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e b).2 = 0 ∧
      ∀ᶠ x in 𝓝 b, x ∈ segment ℝ a b ∪ segment ℝ b c ↔ (e x).2 = 0 := by
  obtain ⟨f, ha, hb, hc⟩ := h.exists_planar_corner_coordinates
  let s := Homeomorph.subContinuousGraph (abs : ℝ → ℝ) continuous_abs
  let e := f.toHomeomorph.trans s
  have hmap (x : ℝ × ℝ) :
      x ∈ segment ℝ a b ∪ segment ℝ b c ↔
        f x ∈ segment ℝ (-1, 1) (0, 0) ∪ segment ℝ (0, 0) (1, 1) := by
    have hab : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
      image_segment ℝ f.toAffineEquiv.toAffineMap a b
    have hbc : f '' segment ℝ b c = segment ℝ (f b) (f c) :=
      image_segment ℝ f.toAffineEquiv.toAffineMap b c
    rw [← ha, ← hb, ← hc, ← hab, ← hbc, ← image_union]
    exact f.injective.mem_set_image.symm
  refine ⟨e, ?_, ?_⟩
  · change (f b).2 - |(f b).1| = 0
    simp [hb]
  · have hnhds : ∀ᶠ x in 𝓝 b, |(f x).1| < 1 :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp f.continuous))
        continuous_const).mem_nhds (by simp [hb])
    filter_upwards [hnhds] with x hx
    rw [hmap x, mem_reference_corner_iff hx]
    exact (Homeomorph.subContinuousGraph_snd_eq_zero_iff abs continuous_abs (f x)).symm

/-- Two nondegenerate planar segments meeting only at their shared
endpoint have a local ambient line model there. Collinear triples
are included. See Erickson pp. 2--3 and M76 derivation 98. -/
theorem exists_local_line_of_segment_corner {a b c : ℝ × ℝ}
    (hab : a ≠ b) (hcb : c ≠ b)
    (hinter : segment ℝ a b ∩ segment ℝ b c ⊆ {b}) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e b).2 = 0 ∧
      ∀ᶠ x in 𝓝 b, x ∈ segment ℝ a b ∪ segment ℝ b c ↔ (e x).2 = 0 := by
  by_cases h : AffineIndependent ℝ ![a, b, c]
  · exact h.exists_local_line_segments
  · have hc : Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) := by
      simpa only [affineIndependent_iff_not_collinear_set, not_not] using h
    have hb := hc.sbtw_of_segment_inter_subset hab hcb hinter
    rw [hb.wbtw.segment_union]
    exact PlanarSegment.exists_local_line hb.wbtw.mem_segment hab.symm hcb.symm
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.LocalComplementarySides
section
/-!
# Complementary components from local side neighborhoods

A closed connected set with two preconnected local sides at every
point has at most two complementary components. This formalizes
the side-propagation step of Erickson, Simple Polygons, Section 1.2,
pp. 2--3, via component frontiers. See M76 derivation 97.
-/

set_option autoImplicit false

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- Every point has an open neighborhood whose complement of the
set is covered by two preconnected sides, each accumulating on
the entire local set. No consistent global labelling or
disjointness is assumed. See Erickson pp. 2--3 and derivation 97. -/
def Set.HasLocalComplementarySides (A : Set X) : Prop :=
  ∀ a ∈ A, ∃ U L R : Set X, IsOpen U ∧ a ∈ U ∧
    IsPreconnected L ∧ IsPreconnected R ∧ U \ A = L ∪ R ∧
    A ∩ U ⊆ closure L ∧ A ∩ U ⊆ closure R

/-- A preconnected set in a region that meets one of its components
is contained in that component. See the component maximality
argument in M76 derivation 97. -/
theorem IsPreconnected.subset_connectedComponentIn_of_inter_nonempty
    {A S : Set X} {x : X} (hS : IsPreconnected S) (hSA : S ⊆ A)
    (hinter : (S ∩ _root_.connectedComponentIn A x).Nonempty) :
    S ⊆ _root_.connectedComponentIn A x := by
  obtain ⟨y, hyS, hyC⟩ := hinter
  rw [connectedComponentIn_eq hyC]
  exact hS.subset_connectedComponentIn hyS hSA

variable [LocallyConnectedSpace X]

/-- The frontier of a component of the complement of a closed set
is contained in the set. See M76 derivation 97. -/
theorem IsClosed.frontier_connectedComponentIn_compl_subset {A : Set X}
    (hA : IsClosed A) (x : X) : frontier (connectedComponentIn Aᶜ x) ⊆ A := by
  intro q hq
  by_contra hqa
  have hC : IsOpen (connectedComponentIn Aᶜ x) := hA.isOpen_compl.connectedComponentIn
  have hD : IsOpen (connectedComponentIn Aᶜ q) := hA.isOpen_compl.connectedComponentIn
  obtain ⟨y, hyD, hyC⟩ := mem_closure_iff.mp hq.1 _ hD (mem_connectedComponentIn hqa)
  have heq : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ q :=
    (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyD).symm
  exact hq.2 (by rw [hC.interior_eq, heq]; exact mem_connectedComponentIn hqa)

omit [LocallyConnectedSpace X] in
/-- With local complementary sides, each complementary component's
frontier is relatively open in the separating set. See Erickson
pp. 2--3 and M76 derivation 97. -/
theorem Set.HasLocalComplementarySides.isOpen_component_frontier
    {A : Set X} (hsides : A.HasLocalComplementarySides) (x : X) :
    IsOpen {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} := by
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨U, L, R, hU, haU, hL, hR, hcover, hclL, hclR⟩ := hsides a.val a.property
  have hLR : L ∪ R ⊆ Aᶜ := by
    rw [← hcover]
    exact fun _ h => h.2
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp ha.1 U hU haU
  have hyLR : y ∈ L ∪ R := hcover ▸ ⟨hyU, connectedComponentIn_subset Aᶜ x hyC⟩
  have hprop (S : Set X) (hS : IsPreconnected S) (hSA : S ⊆ Aᶜ)
      (hyS : y ∈ S) (hcl : A ∩ U ⊆ closure S) :
      A ∩ U ⊆ frontier (connectedComponentIn Aᶜ x) := by
    have hSC := hS.subset_connectedComponentIn_of_inter_nonempty hSA ⟨y, hyS, hyC⟩
    intro b hb
    refine ⟨closure_mono hSC (hcl hb), ?_⟩
    intro hi
    exact connectedComponentIn_subset Aᶜ x (interior_subset hi) hb.1
  have hfront : A ∩ U ⊆ frontier (connectedComponentIn Aᶜ x) := by
    rcases hyLR with hyL | hyR
    · exact hprop L hL (subset_union_left.trans hLR) hyL hclL
    · exact hprop R hR (subset_union_right.trans hLR) hyR hclR
  exact ⟨Subtype.val ⁻¹' U, fun b hb => hfront ⟨b.property, hb⟩,
    hU.preimage continuous_subtype_val, haU⟩

variable [PreconnectedSpace X]

/-- Every complementary component has the whole closed connected
set as its frontier when the local-side conditions hold. See
Erickson pp. 2--3 and M76 derivation 97. -/
theorem Set.HasLocalComplementarySides.frontier_component_eq
    {A : Set X} (hsides : A.HasLocalComplementarySides) (hA : IsClosed A)
    (hconn : IsConnected A) {x : X} (hx : x ∈ Aᶜ) :
    frontier (connectedComponentIn Aᶜ x) = A := by
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hsub := hA.frontier_connectedComponentIn_compl_subset x
  have hproper : connectedComponentIn Aᶜ x ≠ univ := by
    obtain ⟨a, ha⟩ := hconn.nonempty
    intro heq
    exact connectedComponentIn_subset Aᶜ x (by rw [heq]; trivial) ha
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩, hproper⟩
  have hcl : IsClopen {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} :=
    ⟨isClosed_frontier.preimage continuous_subtype_val, hsides.isOpen_component_frontier x⟩
  have hall := hcl.eq_univ ⟨⟨a, hsub ha⟩, ha⟩
  apply hsub.antisymm
  intro b hb
  have hm : (⟨b, hb⟩ : A) ∈ {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} := by
    rw [hall]
    trivial
  exact hm

/-- Two selected complementary components exhaust all components
when a closed connected set has two local sides. They may be the
same component. See Erickson pp. 2--3 and M76 derivation 97. -/
theorem Set.HasLocalComplementarySides.exists_two_components
    {A : Set X} (hsides : A.HasLocalComplementarySides) (hA : IsClosed A)
    (hconn : IsConnected A) :
    ∃ l ∈ Aᶜ, ∃ r ∈ Aᶜ, ∀ x ∈ Aᶜ,
      connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ l ∨
      connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ r := by
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨U, L, R, hU, haU, hL, hR, hcover, hclL, hclR⟩ := hsides a ha
  have hLR : L ∪ R ⊆ Aᶜ := by
    rw [← hcover]
    exact fun _ h => h.2
  obtain ⟨l, hl⟩ := closure_nonempty_iff.mp (show (closure L).Nonempty from ⟨a, hclL ⟨ha, haU⟩⟩)
  obtain ⟨r, hr⟩ := closure_nonempty_iff.mp (show (closure R).Nonempty from ⟨a, hclR ⟨ha, haU⟩⟩)
  refine ⟨l, hLR (Or.inl hl), r, hLR (Or.inr hr), ?_⟩
  intro x hx
  have haC : a ∈ closure (connectedComponentIn Aᶜ x) :=
    frontier_subset_closure (by rw [hsides.frontier_component_eq hA hconn hx]; exact ha)
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp haC U hU haU
  have hyLR : y ∈ L ∪ R := hcover ▸ ⟨hyU, connectedComponentIn_subset Aᶜ x hyC⟩
  rcases hyLR with hyL | hyR
  · have hy := hL.subset_connectedComponentIn hl (subset_union_left.trans hLR) hyL
    exact Or.inl ((connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm)
  · have hy := hR.subset_connectedComponentIn hr (subset_union_right.trans hLR) hyR
    exact Or.inr ((connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm)
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.LocalPlanarSides
section
/-!
# Local complementary sides from planar line models

A local ambient homeomorphism carrying a set to a line supplies
two complementary side neighborhoods by pulling back open
half-rectangles. See Erickson, Simple Polygons, Section 1.2,
pp. 2--3 and M76 derivation 97.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- A local straight-line model of a set supplies preconnected
side neighborhoods with the required common boundary. The model
equality is required only near the selected point. See Erickson
pp. 2--3 and M76 derivation 97. -/
theorem Homeomorph.exists_local_complementary_sides
    {A : Set X} {a : X} (e : X ≃ₜ (ℝ × ℝ)) (ha : (e a).2 = 0)
    (hlocal : ∀ᶠ x in 𝓝 a, x ∈ A ↔ (e x).2 = 0) :
    ∃ U L R : Set X, IsOpen U ∧ a ∈ U ∧ IsPreconnected L ∧ IsPreconnected R ∧
      U \ A = L ∪ R ∧ A ∩ U ⊆ closure L ∧ A ∩ U ⊆ closure R := by
  have ht : ∀ᶠ y in 𝓝 (e a), e.symm y ∈ A ↔ y.2 = 0 := by
    have he : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := by
      simpa only [Homeomorph.symm_apply_apply] using e.symm.continuous.tendsto (e a)
    simpa only [Homeomorph.apply_symm_apply] using
      he.eventually hlocal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  let J := Ioo ((e a).1 - δ) ((e a).1 + δ)
  let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
  let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
  let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
  have hmodel (x : X) (hx : x ∈ U) : x ∈ A ↔ (e x).2 = 0 := by
    have hmem : e x ∈ Metric.ball (e a) δ := by
      rw [← Prod.eta (e a), ← ball_prod_same, Real.ball_eq_Ioo,
        Real.ball_eq_Ioo, ha, zero_sub, zero_add]
      exact hx
    simpa only [mem_ofPred_eq, Homeomorph.symm_apply_apply] using hball hmem
  have hleft : L ⊆ U := by
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans hδ⟩
  have hright : R ⊆ U := by
    intro x hx
    exact ⟨hx.1, (neg_lt_zero.mpr hδ).trans hx.2.1, hx.2.2⟩
  refine ⟨U, L, R, (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous, ?_,
    e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo),
    e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo), ?_, ?_, ?_⟩
  · change (e a).1 ∈ J ∧ (e a).2 ∈ Ioo (-δ) δ
    rw [ha]
    exact ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, neg_lt_zero.mpr hδ, hδ⟩
  · ext x
    constructor
    · rintro ⟨hxU, hxA⟩
      have hne : (e x).2 ≠ 0 := fun h => hxA ((hmodel x hxU).mpr h)
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · exact Or.inl ⟨hxU.1, hxU.2.1, hneg⟩
      · exact Or.inr ⟨hxU.1, hpos, hxU.2.2⟩
    · rintro (hxL | hxR)
      · exact ⟨hleft hxL, fun hxA => hxL.2.2.ne ((hmodel x (hleft hxL)).mp hxA)⟩
      · exact ⟨hright hxR, fun hxA => hxR.2.1.ne' ((hmodel x (hright hxR)).mp hxA)⟩
  · intro x hx
    have heq := (hmodel x hx.2).mp hx.1
    change x ∈ closure (e ⁻¹' (J ×ˢ Ioo (-δ) 0))
    rw [← e.preimage_closure]
    change e x ∈ closure (J ×ˢ Ioo (-δ) 0)
    rw [closure_prod_eq, closure_Ioo (neg_ne_zero.mpr hδ.ne')]
    exact ⟨subset_closure hx.2.1, by rw [heq]; exact ⟨neg_nonpos.mpr hδ.le, le_rfl⟩⟩
  · intro x hx
    have heq := (hmodel x hx.2).mp hx.1
    change x ∈ closure (e ⁻¹' (J ×ˢ Ioo 0 δ))
    rw [← e.preimage_closure]
    change e x ∈ closure (J ×ˢ Ioo 0 δ)
    rw [closure_prod_eq, closure_Ioo hδ.ne]
    exact ⟨subset_closure hx.2.1, by rw [heq]; exact ⟨le_rfl, hδ.le⟩⟩

/-- Local straight-line models at every point give the side
condition used to bound complementary components. See Erickson
pp. 2--3 and M76 derivation 97. -/
theorem Set.hasLocalComplementarySides_of_local_line_models {A : Set X}
    (h : ∀ a ∈ A, ∃ e : X ≃ₜ (ℝ × ℝ), (e a).2 = 0 ∧
      ∀ᶠ x in 𝓝 a, x ∈ A ↔ (e x).2 = 0) : A.HasLocalComplementarySides := by
  intro a ha
  obtain ⟨e, he, hlocal⟩ := h a ha
  exact e.exists_local_complementary_sides he hlocal
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonLocalLineModel
section
/-!
# Local straightening of simple planar polygons

Finite edge neighborhoods reduce the boundary to one segment
at a nonvertex point and two at a vertex. Their explicit ambient
line models supply the complementary sides. See Erickson,
Simple Polygons, pp. 2--3 and M76 derivations 97--98.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)

include hP hinj

/-- Every boundary point of a simple planar polygon has an
ambient straight-line neighborhood. Collinear vertices and
vertical edges are allowed. See M76 derivation 98. -/
theorem exists_local_line_model {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ (e x).2 = 0 := by
  by_cases hqv : q ∈ range P
  · obtain ⟨i, rfl⟩ := hqv
    have hn (j : Fin (n + 3)) : finRotate (n + 3) j ≠ j := by
      rw [finRotate_apply]
      intro h
      have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [add_zero] using h)
      have hval := congrArg Fin.val h1
      change 1 % (n + 3) = 0 at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact Nat.one_ne_zero hval
    have hp : (finRotate (n + 3)).symm i ≠ i := by
      intro h
      exact hn i (by simpa only [Equiv.apply_symm_apply] using
        (congrArg (finRotate (n + 3)) h).symm)
    have hinter : segment ℝ (P ((finRotate (n + 3)).symm i)) (P i) ∩
        segment ℝ (P i) (P (finRotate (n + 3) i)) ⊆ {P i} := by
      simpa only [edgeSet, Equiv.apply_symm_apply, affineSegment_eq_segment] using
        (P.adjacent_edgeSet_inter hP hinj ((finRotate (n + 3)).symm i)).subset
    obtain ⟨e, he, hlocal⟩ := exists_local_line_of_segment_corner
      (hinj.ne hp) (hinj.ne (hn i)) hinter
    refine ⟨e, he, ?_⟩
    filter_upwards [P.eventually_boundary_iff_adjacent_edges hP hinj i, hlocal] with x hx hy
    exact hx.trans (by simpa only [edgeSet, Equiv.apply_symm_apply,
      affineSegment_eq_segment] using hy)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    obtain ⟨e, he, hlocal⟩ := PlanarSegment.exists_local_line
      (show q ∈ segment ℝ (P i) (P (finRotate (n + 3) i)) by
        simpa only [edgeSet, affineSegment_eq_segment] using hi)
      (fun h => hqv ⟨i, h.symm⟩) (fun h => hqv ⟨_, h.symm⟩)
    refine ⟨e, he, ?_⟩
    filter_upwards [P.eventually_boundary_iff_single_edge hP hinj hqv hi, hlocal] with x hx hy
    exact hx.trans (by simpa only [edgeSet, affineSegment_eq_segment] using hy)

/-- The boundary of a simple planar polygon has two local
preconnected complementary sides with the full local boundary
in both closures. See Erickson pp. 2--3 and M76 derivation 97. -/
theorem hasLocalComplementarySides_boundary :
    (P.boundary ℝ).HasLocalComplementarySides :=
  Set.hasLocalComplementarySides_of_local_line_models
    (fun _ hq => P.exists_local_line_model hP hinj hq)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonBoundaryHomeomorph
section
/-!
# Simplicial homeomorphisms between polygon boundaries

Distinct cyclic vertices and the geometric intersection condition
determine a polygon boundary up to a homeomorphism affine on every
edge in both directions. See Alexander 1924, p. 6 and M76 derivation 93.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private theorem vertex_assignment_preserves_faces (P : Polygon E n) (Q : Polygon F n)
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (v : E → F) (hv : ∀ i, v (P i) = Q i) :
    ∀ s ∈ (P.simplicialComplex hP).faces,
      ∃ t ∈ (Q.simplicialComplex hQ).faces, v '' (s : Set E) ⊆ (t : Set F) := by
  classical
  intro s hs
  obtain ⟨_, i, hsi⟩ := (P.mem_simplicialComplex_faces hP s).mp hs
  refine ⟨Q.edgeVertices i, Q.edgeVertices_mem_faces hQ i, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hchoice : x = P i ∨ x = P (finRotate n i) := by
    simpa only [edgeVertices, Finset.mem_insert, Finset.mem_singleton] using hsi hx
  rcases hchoice with rfl | rfl
  · rw [hv]
    exact Finset.mem_insert_self _ _
  · rw [hv]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Matching cyclic labels produce a simplicial homeomorphism with
explicit affine extensions in both directions, agreeing with the vertex
labels. See Alexander p. 6 and M76 derivation 93. -/
theorem exists_simplicial_homeomorph (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hinjQ : Function.Injective Q) :
    ∃ (f : E → F) (g : F → E)
      (e : (P.simplicialComplex hP).space ≃ₜ (Q.simplicialComplex hQ).space),
      (P.simplicialComplex hP).AffineOnFaces f ∧
      (Q.simplicialComplex hQ).AffineOnFaces g ∧
      (∀ i, f (P i) = Q i) ∧ (∀ i, g (Q i) = P i) ∧
      (∀ x, (e x : F) = f x) ∧ (∀ y, (e.symm y : E) = g y) := by
  classical
  let v : E → F := fun x => Q (Function.invFun P x)
  let w : F → E := fun y => P (Function.invFun Q y)
  have hv (i) : v (P i) = Q i := congrArg Q (Function.leftInverse_invFun hinjP i)
  have hw (i) : w (Q i) = P i := congrArg P (Function.leftInverse_invFun hinjQ i)
  obtain ⟨f, g, e, hf, hg, hfv, hgw, hef, heg⟩ :=
    (P.simplicialComplex hP).exists_homeomorph_of_vertex_maps (Q.simplicialComplex hQ)
      (P.finite_simplicialComplex_faces hP) v w
      (vertex_assignment_preserves_faces P Q hP hQ v hv)
      (vertex_assignment_preserves_faces Q P hQ hP w hw)
      (by
        intro x hx
        rw [P.simplicialComplex_vertices hP] at hx
        obtain ⟨i, rfl⟩ := hx
        rw [hv, hw])
      (by
        intro y hy
        rw [Q.simplicialComplex_vertices hQ] at hy
        obtain ⟨i, rfl⟩ := hy
        rw [hw, hv])
  refine ⟨f, g, e, hf, hg, ?_, ?_, hef, heg⟩
  · intro i
    exact (hfv (by rw [P.simplicialComplex_vertices]; exact mem_range_self i)).trans (hv i)
  · intro i
    exact (hgw (by rw [Q.simplicialComplex_vertices]; exact mem_range_self i)).trans (hw i)

/-- Two simple simplicial polygons with the same number of vertices have
homeomorphic boundaries with their subspace topologies. See Alexander
p. 6 and M76 derivation 93. -/
theorem nonempty_boundary_homeomorph (P : Polygon E (n + 3)) (Q : Polygon F (n + 3))
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hinjQ : Function.Injective Q) :
    Nonempty (P.boundary ℝ ≃ₜ Q.boundary ℝ) := by
  obtain ⟨_, _, e, _⟩ := P.exists_simplicial_homeomorph Q hP hQ hinjP hinjQ
  exact ⟨((Homeomorph.setCongr (P.simplicialComplex_space hP).symm).trans e).trans
    (Homeomorph.setCongr (Q.simplicialComplex_space hQ))⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.PlanarRadialArc
section
/-!
# Central projection of a straight planar edge

The segment from one to a unit vector at angle theta in (0, pi)
projects exactly to the short circle arc with angles in [0, theta].
See Cairns 1940, Section 6, p. 802 and M76 derivation 21.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Complex

/-- The endpoints of a short positively oriented circle arc are
independent as real position vectors. See Cairns p. 802 and M76 derivation 21. -/
theorem linearIndependent_one_circleExp {theta : ℝ} (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) :
    LinearIndependent ℝ ((↑) : ↥({(1 : ℂ), (Circle.exp theta : ℂ)} : Set ℂ) → ℂ) := by
  change LinearIndepOn ℝ id {(1 : ℂ), (Circle.exp theta : ℂ)}
  apply linearIndepOn_id_pair one_ne_zero
  intro a ha
  have hi := congrArg Complex.im ha
  have hsin := Real.sin_pos_of_pos_of_lt_pi htheta.1 htheta.2
  simp only [smul_im, one_im, smul_zero, Circle.coe_exp, exp_ofReal_mul_I_im] at hi
  linarith

/-- Rotated imaginary part in polar coordinates. See the planar cone
calculation in Cairns p. 802 and M76 derivation 21. -/
theorem im_circleExp_neg_mul (theta : ℝ) (z : ℂ) :
    ((Circle.exp (-theta) : ℂ) * z).im = ‖z‖ * Real.sin (z.arg - theta) := by
  calc
    ((Circle.exp (-theta) : ℂ) * z).im = Real.cos theta * z.im - Real.sin theta * z.re := by
      simp only [mul_im, Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
        Real.cos_neg, Real.sin_neg]
      ring
    _ = ‖z‖ * Real.sin (z.arg - theta) := by
      rw [← norm_mul_sin_arg z, ← norm_mul_cos_arg z, Real.sin_sub]
      ring

/-- Two oriented half-plane bounds put a nonzero vector's argument
in the short angular interval. See Cairns p. 802 and M76 derivation 21. -/
theorem arg_mem_Icc_of_short_sector {theta : ℝ} (htheta : theta ∈ Ioo (0 : ℝ) Real.pi)
    {z : ℂ} (hz : z ≠ 0) (him : 0 ≤ z.im)
    (hrot : ((Circle.exp (-theta) : ℂ) * z).im ≤ 0) : z.arg ∈ Icc (0 : ℝ) theta := by
  refine ⟨arg_nonneg_iff.mpr him, ?_⟩
  rw [im_circleExp_neg_mul] at hrot
  by_contra hle
  have hthetaarg : theta < z.arg := lt_of_not_ge hle
  have hsin : 0 < Real.sin (z.arg - theta) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hthetaarg) (by
      have harg := arg_le_pi z
      linarith [htheta.1])
  exact (not_lt_of_ge hrot) (mul_pos (norm_pos_iff.mpr hz) hsin)

/-- The straight edge for a short arc stays in the principal argument's
continuity domain. See Cairns p. 802 and M76 derivation 21. -/
theorem segment_one_circleExp_subset_slitPlane {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) :
    segment ℝ (1 : ℂ) (Circle.exp theta) ⊆ slitPlane := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simp [hb0, ha1, mem_slitPlane_iff]
  · apply Or.inr
    have hsin := Real.sin_pos_of_pos_of_lt_pi htheta.1 htheta.2
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    simpa only [add_im, smul_im, one_im, smul_zero, zero_add, Circle.coe_exp,
      exp_ofReal_mul_I_im, smul_eq_mul, mul_zero] using (mul_pos hbpos hsin).ne'

/-- Every projected edge direction lies between its endpoint angles.
See Cairns p. 802 and M76 derivation 21. -/
theorem arg_mem_Icc_of_mem_segment_one_circleExp {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) {z : ℂ}
    (hz : z ∈ segment ℝ (1 : ℂ) (Circle.exp theta)) : z.arg ∈ Icc (0 : ℝ) theta := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (segment_one_circleExp_subset_slitPlane htheta hz)
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  apply arg_mem_Icc_of_short_sector htheta hz0
  · simpa only [add_im, smul_im, one_im, smul_zero, zero_add, Circle.coe_exp,
      exp_ofReal_mul_I_im, smul_eq_mul, mul_zero] using
      mul_nonneg hb (Real.sin_nonneg_of_nonneg_of_le_pi htheta.1.le htheta.2.le)
  · have he : ((Circle.exp (-theta) : ℂ) *
        (a • (1 : ℂ) + b • (Circle.exp theta : ℂ))).im = -a * Real.sin theta := by
      simp only [mul_im, add_im, smul_im, one_im, add_re, smul_re, one_re, smul_eq_mul,
        Circle.coe_exp, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      ring
    rw [he]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (Real.sin_nonneg_of_nonneg_of_le_pi htheta.1.le htheta.2.le)

/-- The arguments of all points of the straight edge fill the entire
short angular interval. See Cairns p. 802 and M76 derivation 21. -/
theorem arg_image_segment_one_circleExp {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) :
    Complex.arg '' segment ℝ (1 : ℂ) (Circle.exp theta) = Icc (0 : ℝ) theta := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact arg_mem_Icc_of_mem_segment_one_circleExp htheta hz
  · intro phi hphi
    let f : ℝ → ℂ := fun t => (1 - t) • (1 : ℂ) + t • (Circle.exp theta : ℂ)
    have hfseg : MapsTo f (Icc (0 : ℝ) 1) (segment ℝ (1 : ℂ) (Circle.exp theta)) := by
      intro t ht
      exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
    have hf : Continuous f := by fun_prop
    have harg : ContinuousOn (Complex.arg ∘ f) (Icc (0 : ℝ) 1) :=
      continuousOn_arg.comp hf.continuousOn
        (fun t ht => segment_one_circleExp_subset_slitPlane htheta (hfseg ht))
    have hends : phi ∈ Icc ((Complex.arg ∘ f) 0) ((Complex.arg ∘ f) 1) := by
      simpa only [Function.comp_apply, f, sub_zero, one_smul, zero_smul, add_zero, arg_one,
        sub_self, zero_add, Circle.arg_exp (by linarith [Real.pi_pos, htheta.1]) htheta.2.le]
        using hphi
    obtain ⟨t, ht, htf⟩ := intermediate_value_Icc zero_le_one harg hends
    exact ⟨f t, hfseg ht, htf⟩

/-- Normalizing a nonzero complex number gives its unit argument vector.
See Cairns' central projection on p. 802 and M76 derivation 21. -/
theorem normalize_eq_circleExp_arg {z : ℂ} (hz : z ≠ 0) :
    NormedSpace.normalize z = (Circle.exp z.arg : ℂ) := by
  have hpolar : ‖z‖ • (Circle.exp z.arg : ℂ) = z := by
    simpa only [Circle.coe_exp, real_smul] using norm_mul_exp_arg_mul_I z
  calc
    NormedSpace.normalize z = ‖z‖⁻¹ • (‖z‖ • (Circle.exp z.arg : ℂ)) :=
      congrArg (fun x : ℂ => ‖z‖⁻¹ • x) hpolar.symm
    _ = (Circle.exp z.arg : ℂ) := inv_smul_smul₀ (norm_ne_zero_iff.mpr hz) _

/-- Central projection of the straight edge is exactly the short unit
circle arc, with both endpoints included. See Cairns p. 802 and
M76 derivation 21. -/
theorem normalize_image_segment_one_circleExp {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) :
    NormedSpace.normalize '' segment ℝ (1 : ℂ) (Circle.exp theta) =
      (fun phi => (Circle.exp phi : ℂ)) '' Icc (0 : ℝ) theta := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z.arg, arg_mem_Icc_of_mem_segment_one_circleExp htheta hz,
      (normalize_eq_circleExp_arg
        (slitPlane_ne_zero (segment_one_circleExp_subset_slitPlane htheta hz))).symm⟩
  · rintro _ ⟨phi, hphi, rfl⟩
    obtain ⟨z, hz, harg⟩ := (arg_image_segment_one_circleExp htheta).symm.subset hphi
    refine ⟨z, hz, ?_⟩
    rw [normalize_eq_circleExp_arg
      (slitPlane_ne_zero (segment_one_circleExp_subset_slitPlane htheta hz)), harg]

/-- Unit rotations commute with central projection, including at zero.
See Cairns p. 802 and M76 derivation 21. -/
theorem normalize_circle_mul (a : Circle) (z : ℂ) :
    NormedSpace.normalize ((a : ℂ) * z) = (a : ℂ) * NormedSpace.normalize z := by
  simp only [NormedSpace.normalize, norm_mul, Circle.norm_coe, one_mul, mul_smul_comm]

/-- A short edge with arbitrary lifted endpoint angles is a rotation of
the edge based at one. See Cairns p. 802 and M76 derivation 21. -/
theorem circleExp_mul_image_segment (a b : ℝ) :
    (fun z : ℂ => (Circle.exp a : ℂ) * z) ''
      segment ℝ (1 : ℂ) (Circle.exp (b - a)) =
        segment ℝ (Circle.exp a : ℂ) (Circle.exp b) := by
  have h := image_segment ℝ (rotation (Circle.exp a)).toLinearEquiv.toAffineMap
    (1 : ℂ) (Circle.exp (b - a))
  change (fun z : ℂ => (Circle.exp a : ℂ) * z) '' _ =
    segment ℝ ((Circle.exp a : ℂ) * 1)
      ((Circle.exp a : ℂ) * (Circle.exp (b - a) : ℂ)) at h
  simpa only [mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel] using h

/-- Distinct endpoints of any positively oriented arc shorter than a
half-turn are independent as real position vectors. The lifted angles
may cross the argument cut. See Cairns p. 802 and M76 derivation 21. -/
theorem linearIndependent_circleExp_pair {a b : ℝ} (hab : a < b) (hba : b - a < Real.pi) :
    LinearIndependent ℝ ((↑) : ↥({(Circle.exp a : ℂ), (Circle.exp b : ℂ)} : Set ℂ) → ℂ) := by
  change LinearIndepOn ℝ id ({(Circle.exp a : ℂ), (Circle.exp b : ℂ)} : Set ℂ)
  have h : LinearIndepOn ℝ id ({(1 : ℂ), (Circle.exp (b - a) : ℂ)} : Set ℂ) :=
    linearIndependent_one_circleExp ⟨sub_pos.mpr hab, hba⟩
  have hr := h.id_imageₛ (f := (rotation (Circle.exp a)).toLinearEquiv.toLinearMap)
    (rotation (Circle.exp a)).injective.injOn
  simpa only [image_pair, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    rotation_apply, mul_one, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel] using hr

/-- Central projection of an arbitrary short straight circle edge is
the closed short arc between its lifted angles. This statement also
covers arcs crossing the argument cut. See Cairns p. 802 and
M76 derivation 21. -/
theorem normalize_image_segment_circleExp {a b : ℝ} (hab : a < b)
    (hba : b - a < Real.pi) :
    NormedSpace.normalize '' segment ℝ (Circle.exp a : ℂ) (Circle.exp b) =
      (fun phi => (Circle.exp phi : ℂ)) '' Icc a b := by
  rw [← circleExp_mul_image_segment a b, image_image]
  simp_rw [normalize_circle_mul]
  rw [← image_image, normalize_image_segment_one_circleExp ⟨sub_pos.mpr hab, hba⟩,
    image_image]
  simp only [← Circle.coe_mul, ← Circle.exp_add]
  apply Subset.antisymm
  · rintro _ ⟨phi, hphi, rfl⟩
    exact ⟨a + phi, ⟨by linarith [hphi.1], by linarith [hphi.2]⟩, rfl⟩
  · rintro _ ⟨phi, hphi, rfl⟩
    refine ⟨phi - a, ⟨sub_nonneg.mpr hphi.1, sub_le_sub_right hphi.2 a⟩, ?_⟩
    simp only [add_sub_cancel]

end Complex
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Arcs.CircleGapConfigurations
section
/-!
# Angular-gap configurations for normalized circle triangulations

Positive cyclic gaps shorter than a semicircle, with total angle two pi and
a prescribed first gap, form a nonempty convex and hence contractible space.
These are the coordinate conditions for the circle-triangulation step in
Cairns 1940, Section 6, p. 802, and Lemma 11.1, p. 807, footnote 14.
See M76 derivation 13. The geometric correspondence with Brouwer-star
transverse-plane spaces is a separate obligation.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Smoothing

/-- Cyclic short-arc gap coordinates for n+3 vertices, with the first two
marked vertices separated by `theta`. See Cairns pp. 802, 807 and
M76 derivation 13. -/
def shortArcGapSpace (n : ℕ) (theta : ℝ) : Set (Fin (n + 3) → ℝ) :=
  {w | (∀ i, w i ∈ Ioo (0 : ℝ) Real.pi) ∧
    (∑ i, w i) = 2 * Real.pi ∧ w 0 = theta}

/-- The angular-gap constraints are convex, so linear interpolation preserves
them. This is the coordinate calculation behind Cairns p. 807, footnote 14;
see M76 derivation 13. -/
theorem convex_shortArcGapSpace (n : ℕ) (theta : ℝ) :
    Convex ℝ (shortArcGapSpace n theta) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact (convex_Ioo (0 : ℝ) Real.pi) (hx.1 i) (hy.1 i) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
  · change a * x 0 + b * y 0 = theta
    rw [hx.2.2, hy.2.2, ← add_mul, hab, one_mul]

/-- Equal gaps on the complementary arc give a configuration for every
admissible first gap. See Cairns p. 807, footnote 14 and M76 derivation 13. -/
theorem nonempty_shortArcGapSpace (n : ℕ) {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) : (shortArcGapSpace n theta).Nonempty := by
  let r : ℝ := (2 * Real.pi - theta) / (n + 2)
  have hn : (0 : ℝ) < n + 2 := by positivity
  have hr0 : 0 < r := div_pos (by linarith [Real.pi_pos, htheta.2]) hn
  have hrpi : r < Real.pi := by
    rw [div_lt_iff₀ hn]
    nlinarith [htheta.1, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨Fin.cons theta (fun _ : Fin (n + 2) => r), ?_, ?_, by simp⟩
  · intro i
    exact Fin.cases htheta (fun _ => ⟨hr0, hrpi⟩) i
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    dsimp only [r]
    field_simp [ne_of_gt hn]
    ring

/-- The normalized short-arc coordinate space is contractible. The geometric
identification with Cairns' T(r^1) is separate; see p. 807, footnote 14 and
M76 derivation 13. -/
theorem contractible_shortArcGapSpace (n : ℕ) {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi) :
    ContractibleSpace (shortArcGapSpace n theta) :=
  (convex_shortArcGapSpace n theta).contractibleSpace (nonempty_shortArcGapSpace n htheta)

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Arcs.CircleGapVertices
section
/-!
# Circle vertices recovered from angular gaps

Prefix sums of positive cyclic gaps give distinct, continuously varying
vertices of the additive circle, with the first marked edge fixed. This is
the angular-coordinate step for Cairns 1940, Section 6, p. 802, and
Lemma 11.1, p. 807, footnote 14. See M76 derivation 13.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Smoothing

variable {n : ℕ} {theta : ℝ}

/-- The real angle of a vertex is the sum of preceding cyclic gaps.
See Cairns p. 802 and M76 derivation 13. -/
def gapAngle (w : Fin (n + 3) → ℝ) (i : Fin (n + 3)) : ℝ :=
  ∑ j ∈ Finset.Iio i, w j

/-- The first vertex is at angle zero. See M76 derivation 13. -/
@[simp] theorem gapAngle_zero (w : Fin (n + 3) → ℝ) : gapAngle w 0 = 0 := by
  change (∑ j ∈ Finset.Iio (⊥ : Fin (n + 3)), w j) = 0
  rw [Finset.Iio_bot, Finset.sum_empty]

/-- Consecutive lifted angles differ by their intervening gap.
See Cairns p. 802 and M76 derivation 13. -/
theorem gapAngle_succ (w : Fin (n + 3) → ℝ) (i : Fin (n + 2)) :
    gapAngle w i.succ = gapAngle w i.castSucc + w i.castSucc := by
  have hset : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  simp only [gapAngle]
  rw [hset, Finset.sum_insert (by simp)]
  exact add_comm _ _

/-- Positive gaps give strictly ordered lifted vertex angles.
See Cairns p. 802 and M76 derivation 13. -/
theorem strictMono_gapAngle {w : Fin (n + 3) → ℝ} (hw : w ∈ shortArcGapSpace n theta) :
    StrictMono (gapAngle w) := by
  intro i j hij
  apply Finset.sum_lt_sum_of_subset
    (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iio.mp hk).trans hij))
    (Finset.mem_Iio.mpr hij) (by simp) (hw.1 i).1
  intro k _ _
  exact (hw.1 k).1.le

/-- Every lifted vertex angle lies in one fundamental interval, with a
strict upper bound even at the final vertex. See M76 derivation 13. -/
theorem gapAngle_mem_Ico {w : Fin (n + 3) → ℝ} (hw : w ∈ shortArcGapSpace n theta)
    (i : Fin (n + 3)) : gapAngle w i ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  refine ⟨Finset.sum_nonneg (fun j _ => (hw.1 j).1.le), ?_⟩
  calc
    gapAngle w i < ∑ j, w j :=
      Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ i)
        (by simp) (hw.1 i).1 (fun j _ _ => (hw.1 j).1.le)
    _ = 2 * Real.pi := hw.2.1

/-- The second marked vertex is at the prescribed angle.
See Cairns p. 802 and M76 derivation 13. -/
theorem gapAngle_one {w : Fin (n + 3) → ℝ} (hw : w ∈ shortArcGapSpace n theta) :
    gapAngle w 1 = theta := by
  have h := gapAngle_succ w (0 : Fin (n + 2))
  simpa [hw.2.2] using h

/-- Lifted vertex angles depend continuously on the gap coordinates.
See M76 derivation 13. -/
theorem continuous_gapAngle (i : Fin (n + 3)) :
    Continuous (fun w : Fin (n + 3) → ℝ => gapAngle w i) :=
  continuous_finsetSum _ fun j _ => continuous_apply j

/-- The cyclic vertices in the circle of circumference two pi.
See Cairns p. 802 and M76 derivation 13. -/
noncomputable def circleGapVertices (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    AddCircle (2 * Real.pi) := (gapAngle w i : AddCircle (2 * Real.pi))

/-- The recovered circle vertices are pairwise distinct. Reduction modulo
two pi cannot identify two lifted angles in the fundamental interval.
See M76 derivation 13. -/
theorem injective_circleGapVertices (w : shortArcGapSpace n theta) :
    Function.Injective (circleGapVertices w) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  intro i j hij
  apply (strictMono_gapAngle w.property).injective
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0)
    (by simpa using gapAngle_mem_Ico w.property i)
    (by simpa using gapAngle_mem_Ico w.property j)).mp hij

/-- The circle vertices move continuously with the angular-gap parameters.
See Cairns p. 802 and M76 derivation 13. -/
theorem continuous_circleGapVertices :
    Continuous (circleGapVertices : shortArcGapSpace n theta → Fin (n + 3) →
      AddCircle (2 * Real.pi)) := by
  apply continuous_pi
  intro i
  exact (AddCircle.continuous_mk' (2 * Real.pi)).comp
    ((continuous_gapAngle i).comp continuous_subtype_val)

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Coordinates.CircleAngleCoordinates
section
/-!
# Inverse coordinates for circle configurations

Prefix sums identify normalized short-arc gaps with normalized lifted
angles. Both directions are continuous. This supplies the real-coordinate
part of Cairns 1940, Section 6, p. 802, and p. 807, footnote 14.
See M76 derivation 15 for normalization and empty-space cases.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Smoothing

variable {n : ℕ} {theta : ℝ}

/-- Normalized lifted angles for a labelled short-arc circle subdivision.
The final inequality controls the closing edge. See Cairns p. 802 and
M76 derivation 15. -/
def shortArcAngleSpace (n : ℕ) (theta : ℝ) : Set (Fin (n + 3) → ℝ) :=
  {a | a 0 = 0 ∧ a 1 = theta ∧
    (∀ i : Fin (n + 2), a i.succ - a i.castSucc ∈ Ioo (0 : ℝ) Real.pi) ∧
    2 * Real.pi - a (Fin.last (n + 2)) ∈ Ioo (0 : ℝ) Real.pi}

/-- Consecutive differences recover the gaps, with a full-turn endpoint
for the closing edge. See Cairns p. 802 and M76 derivation 15. -/
noncomputable def angleGaps (a : Fin (n + 3) → ℝ) : Fin (n + 3) → ℝ :=
  Fin.lastCases (2 * Real.pi - a (Fin.last (n + 2)))
    (fun i => a i.succ - a i.castSucc)

/-- The last prefix sum and the closing gap give the total angle.
See M76 derivation 15. -/
theorem gapAngle_last_add (w : Fin (n + 3) → ℝ) :
    gapAngle w (Fin.last (n + 2)) + w (Fin.last (n + 2)) = ∑ i, w i := by
  have hs : Finset.univ = insert (Fin.last (n + 2))
      (Finset.Iio (Fin.last (n + 2))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff,
      Fin.ext_iff, Fin.lt_def, Fin.val_last]
    omega
  rw [hs, Finset.sum_insert (by simp)]
  exact add_comm _ _

/-- Taking consecutive differences undoes prefix sums when the total
angle is one full turn. See M76 derivation 15. -/
theorem angleGaps_gapAngle (w : Fin (n + 3) → ℝ) (hw : (∑ i, w i) = 2 * Real.pi) :
    angleGaps (gapAngle w) = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [angleGaps, Fin.lastCases_last]
    linarith [gapAngle_last_add w]
  · simp [angleGaps, gapAngle_succ]

/-- Prefix sums of consecutive differences recover all angles relative
to the first. See M76 derivation 15. -/
theorem gapAngle_angleGaps (a : Fin (n + 3) → ℝ) (i : Fin (n + 3)) :
    gapAngle (angleGaps a) i = a i - a 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
      rw [gapAngle_succ, ih]
      simp only [angleGaps, Fin.lastCases_castSucc]
      ring

/-- The sum of all recovered gaps is the full turn minus the first
angle. See M76 derivation 15. -/
theorem sum_angleGaps (a : Fin (n + 3) → ℝ) :
    (∑ i, angleGaps a i) = 2 * Real.pi - a 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [angleGaps, Fin.lastCases_castSucc, Fin.lastCases_last,
    Finset.sum_sub_distrib]
  have hfirst := Fin.sum_univ_succ a
  have hlast := Fin.sum_univ_castSucc a
  linarith

/-- Normalized gaps yield normalized lifted angles.
See Cairns p. 802 and M76 derivation 15. -/
theorem gapAngle_mem_shortArcAngleSpace {w : Fin (n + 3) → ℝ}
    (hw : w ∈ shortArcGapSpace n theta) : gapAngle w ∈ shortArcAngleSpace n theta := by
  refine ⟨gapAngle_zero w, gapAngle_one hw, ?_, ?_⟩
  · intro i
    simpa [gapAngle_succ] using hw.1 i.castSucc
  · have hlast : 2 * Real.pi - gapAngle w (Fin.last (n + 2)) =
        w (Fin.last (n + 2)) := by linarith [gapAngle_last_add w, hw.2.1]
    rw [hlast]
    exact hw.1 _

/-- Normalized lifted angles yield normalized short-arc gaps.
See Cairns p. 802 and M76 derivation 15. -/
theorem angleGaps_mem_shortArcGapSpace {a : Fin (n + 3) → ℝ}
    (ha : a ∈ shortArcAngleSpace n theta) : angleGaps a ∈ shortArcGapSpace n theta := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [angleGaps, Fin.lastCases_last] using ha.2.2.2
    · simpa only [angleGaps, Fin.lastCases_castSucc] using ha.2.2.1 j
  · rw [sum_angleGaps, ha.1, sub_zero]
  · change angleGaps a (Fin.castSucc (0 : Fin (n + 2))) = theta
    rw [angleGaps, Fin.lastCases_castSucc]
    simpa using sub_eq_iff_eq_add.mpr (show a 1 = theta + a 0 by rw [ha.1, ha.2.1, add_zero])

/-- The difference map is continuous, including the closing coordinate.
See M76 derivation 15. -/
theorem continuous_angleGaps :
    Continuous (angleGaps : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [angleGaps, Fin.lastCases_last]
    exact continuous_const.sub (continuous_apply _)
  · simp only [angleGaps, Fin.lastCases_castSucc]
    exact (continuous_apply _).sub (continuous_apply _)

/-- Gap coordinates and lifted-angle coordinates have the same topology.
See Cairns p. 802 and M76 derivation 15. -/
noncomputable def gapAngleHomeomorph (n : ℕ) (theta : ℝ) :
    shortArcGapSpace n theta ≃ₜ shortArcAngleSpace n theta where
  toFun w := ⟨gapAngle w, gapAngle_mem_shortArcAngleSpace w.property⟩
  invFun a := ⟨angleGaps a, angleGaps_mem_shortArcGapSpace a.property⟩
  left_inv w := by
    apply Subtype.ext
    exact angleGaps_gapAngle w.val w.property.2.1
  right_inv a := Subtype.ext (funext fun i => by
    change gapAngle (angleGaps a.val) i = a.val i
    rw [gapAngle_angleGaps, a.property.1, sub_zero])
  continuous_toFun := (continuous_pi (fun i =>
    (continuous_gapAngle i).comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := (continuous_angleGaps.comp continuous_subtype_val).subtype_mk _

/-- The inequalities defining lifted angles force strict order.
See Cairns p. 802 and M76 derivation 15. -/
theorem strictMono_shortArcAngles {a : Fin (n + 3) → ℝ}
    (ha : a ∈ shortArcAngleSpace n theta) : StrictMono a := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact sub_pos.mp (ha.2.2.1 i).1

/-- Every normalized lifted vertex is in the fundamental interval.
See M76 derivation 15. -/
theorem shortArcAngles_mem_Ico {a : Fin (n + 3) → ℝ}
    (ha : a ∈ shortArcAngleSpace n theta) (i : Fin (n + 3)) :
    a i ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  have hmono := (strictMono_shortArcAngles ha).monotone
  constructor
  · simpa [ha.1] using hmono (Fin.zero_le i)
  · have hle := hmono (Fin.le_last i)
    linarith [ha.2.2.2.1]

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.ShortCircleArc
section
/-!
# Short arcs of an additive circle

An interval of length at most half the period embeds isometrically in the
additive circle and is homeomorphic to its image. This is the elementary
short-geodesic fact used in Cairns 1940, Section 6, p. 802.
See M76 derivation 15. Empty intervals are allowed.
-/

set_option autoImplicit false

open Set

namespace AddCircle

variable {p a b : ℝ}

/-- The quotient onto a circle preserves distances on any interval of
length at most half the positive period. See Cairns p. 802 and
M76 derivation 15. -/
theorem isometry_coe_shortInterval (hp : 0 < p) (hab : b - a ≤ p / 2) :
    Isometry (fun x : Icc a b => (x.val : AddCircle p)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Subtype.dist_eq, Real.dist_eq]
  apply (norm_coe_eq_abs_iff p hp.ne').mpr
  rw [abs_of_pos hp, abs_le]
  constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]

/-- A closed interval shorter than half the period has no quotient
identifications. See Cairns p. 802 and M76 derivation 15. -/
theorem injOn_coe_shortInterval (hp : 0 < p) (hab : b - a ≤ p / 2) :
    InjOn (fun x : ℝ => (x : AddCircle p)) (Icc a b) := by
  intro x hx y hy hxy
  exact congrArg Subtype.val
    ((isometry_coe_shortInterval hp hab).injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

/-- A short closed arc has its usual interval topology. The forward map
is reduction modulo the period. See Cairns p. 802 and M76 derivation 15. -/
noncomputable def shortArcHomeomorph (hp : 0 < p) (hab : b - a ≤ p / 2) :
    Icc a b ≃ₜ (fun x : ℝ => (x : AddCircle p)) '' Icc a b :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ (injOn_coe_shortInterval hp hab))
    ((AddCircle.continuous_mk' p).comp continuous_subtype_val |>.subtype_mk _)

/-- The short-arc homeomorphism is the usual quotient map.
See M76 derivation 15. -/
theorem shortArcHomeomorph_apply (hp : 0 < p) (hab : b - a ≤ p / 2) (x : Icc a b) :
    (shortArcHomeomorph hp hab x : AddCircle p) = (x.val : AddCircle p) := rfl

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Barycentric.CircleSubdivision
section
/-!
# Short-arc circle subdivisions from gap coordinates

Normalized gap data give embedded geodesic arcs covering the circle with
pairwise disjoint interiors. This verifies the one-dimensional geodesic
subdivision underlying Cairns 1940, Section 6, p. 802, and the configuration
space on p. 807. See M76 derivation 15.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Smoothing

variable {n : ℕ} {theta : ℝ}

/-- The closed arc beginning at the vertex indexed by `i`.
See Cairns p. 802 and M76 derivation 15. -/
def circleGapArc (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    Set (AddCircle (2 * Real.pi)) :=
  (fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' Icc (gapAngle w i) (gapAngle w i + w.val i)

/-- The open part of a gap arc, excluding its two vertices.
See Cairns p. 802 and M76 derivation 15. -/
def circleGapArcInterior (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    Set (AddCircle (2 * Real.pi)) :=
  (fun x : ℝ => (x : AddCircle (2 * Real.pi))) '' Ioo (gapAngle w i) (gapAngle w i + w.val i)

/-- The lifted end of any edge is at most one full turn.
See M76 derivation 15. -/
theorem gapAngle_add_le_fullTurn (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    gapAngle w i + w.val i ≤ 2 * Real.pi := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact (gapAngle_last_add w.val).trans w.property.2.1 |>.le
  · rw [← gapAngle_succ]
    exact (gapAngle_mem_Ico w.property j.succ).2.le

/-- An edge ends before any later vertex. See M76 derivation 15. -/
theorem gapAngle_add_le_of_lt (w : shortArcGapSpace n theta)
    {i j : Fin (n + 3)} (hij : i < j) : gapAngle w i + w.val i ≤ gapAngle w j := by
  have hi : i.val < n + 2 := by have := j.isLt; exact Nat.lt_of_lt_of_le hij (by omega)
  let k : Fin (n + 2) := ⟨i.val, hi⟩
  have hki : k.castSucc = i := Fin.ext rfl
  calc
    gapAngle w i + w.val i = gapAngle w k.succ := by rw [← hki, gapAngle_succ]
    _ ≤ gapAngle w j := (strictMono_gapAngle w.property).monotone (by
      change k.val + 1 ≤ j.val
      exact hij)

/-- Every real angle in the full turn belongs to at least one edge
interval, including both terminal endpoints. See M76 derivation 15. -/
theorem exists_gapAngle_interval (w : shortArcGapSpace n theta) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (2 * Real.pi)) :
    ∃ i, x ∈ Icc (gapAngle w i) (gapAngle w i + w.val i) := by
  classical
  let s : Finset (Fin (n + 3)) := Finset.univ.filter (fun i => gapAngle w i ≤ x)
  have hs : s.Nonempty := ⟨0, by simp [s, hx.1]⟩
  let i := s.max' hs
  have himem : i ∈ s := Finset.max'_mem _ _
  refine ⟨i, (Finset.mem_filter.mp himem).2, ?_⟩
  by_cases hilast : i = Fin.last (n + 2)
  · rw [hilast, gapAngle_last_add, w.property.2.1]
    exact hx.2
  · have hi : i.val < n + 2 := by
      have hil := i.isLt
      have hine : i.val ≠ n + 2 := fun h => hilast (Fin.ext h)
      omega
    let j : Fin (n + 2) := ⟨i.val, hi⟩
    have hji : j.castSucc = i := Fin.ext rfl
    have hnot : j.succ ∉ s := by
      intro hmem
      have hle : j.succ ≤ i := Finset.le_max' _ _ hmem
      change j.val + 1 ≤ i.val at hle
      dsimp [j] at hle
      omega
    have hxj : x < gapAngle w j.succ := by
      apply lt_of_not_ge
      intro hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    rw [gapAngle_succ, hji] at hxj
    exact hxj.le

/-- The closed short arcs cover the entire circle.
See Cairns p. 802 and M76 derivation 15. -/
theorem iUnion_circleGapArc (w : shortArcGapSpace n theta) :
    ⋃ i, circleGapArc w i = univ := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨x, hx, hxz⟩ := AddCircle.eq_coe_Ico z
  obtain ⟨i, hi⟩ := exists_gapAngle_interval w (Ico_subset_Icc_self hx)
  exact mem_iUnion.mpr ⟨i, ⟨x, hi, hxz⟩⟩

/-- The interiors of distinct arcs do not overlap. No identification
across the branch cut occurs in an arc interior. See M76 derivation 15. -/
theorem pairwise_disjoint_circleGapArcInterior (w : shortArcGapSpace n theta) :
    Pairwise (fun i j => Disjoint (circleGapArcInterior w i) (circleGapArcInterior w j)) := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
  have hxrange : x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gapAngle_mem_Ico w.property i).1.trans hx.1.le,
      by simpa using hx.2.trans_le (gapAngle_add_le_fullTurn w i)⟩
  have hyrange : y ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gapAngle_mem_Ico w.property j).1.trans hy.1.le,
      by simpa using hy.2.trans_le (gapAngle_add_le_fullTurn w j)⟩
  have hxy : x = y :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hxrange hyrange).mp (hxz.trans hyz.symm)
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hle := gapAngle_add_le_of_lt w hij
    linarith [hx.2, hy.1]
  · have hle := gapAngle_add_le_of_lt w hji
    linarith [hy.2, hx.1]

/-- Each gap interval embeds isometrically into the circle, so the arc
has its short-geodesic parametrization. See Cairns p. 802 and M76 derivation 15. -/
theorem isometry_circleGapArc (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    Isometry (fun x : Icc (gapAngle w i) (gapAngle w i + w.val i) =>
      (x.val : AddCircle (2 * Real.pi))) :=
  AddCircle.isometry_coe_shortInterval (by positivity) (by linarith [(w.property.1 i).2])

/-- The short arc is homeomorphic to its lifted interval.
See Cairns p. 802 and M76 derivation 15. -/
noncomputable def circleGapArcHomeomorph (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    Icc (gapAngle w i) (gapAngle w i + w.val i) ≃ₜ circleGapArc w i :=
  AddCircle.shortArcHomeomorph (by positivity) (by linarith [(w.property.1 i).2])

/-- The upper endpoint of an arc is the next cyclic vertex, including
the closing edge. See Cairns p. 802 and M76 derivation 15. -/
theorem circleGapArc_endpoint (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    ((gapAngle w i + w.val i : ℝ) : AddCircle (2 * Real.pi)) =
      circleGapVertices w (i + 1) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [gapAngle_last_add, w.property.2.1, Fin.last_add_one]
    simp [circleGapVertices, AddCircle.coe_period]
  · rw [Fin.coeSucc_eq_succ, ← gapAngle_succ]
    rfl

/-- No vertex lies in any open edge. See M76 derivation 15. -/
theorem circleGapVertex_notMem_arcInterior (w : shortArcGapSpace n theta)
    (i k : Fin (n + 3)) : circleGapVertices w k ∉ circleGapArcInterior w i := by
  let : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rintro ⟨x, hx, hxk⟩
  have hxrange : x ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) :=
    ⟨(gapAngle_mem_Ico w.property i).1.trans hx.1.le,
      by simpa using hx.2.trans_le (gapAngle_add_le_fullTurn w i)⟩
  change (x : AddCircle (2 * Real.pi)) = (gapAngle w k : AddCircle (2 * Real.pi)) at hxk
  have hxreal : x = gapAngle w k :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico hxrange
      (by simpa using gapAngle_mem_Ico w.property k)).mp hxk
  rcases le_or_gt k i with hki | hik
  · have hle := (strictMono_gapAngle w.property).monotone hki
    linarith [hx.1]
  · have hle := gapAngle_add_le_of_lt w hik
    linarith [hx.2]

/-- Each closed edge is its open edge together with precisely its two
cyclic endpoint vertices. See Cairns p. 802 and M76 derivation 15. -/
theorem circleGapArc_eq_interior_union_endpoints (w : shortArcGapSpace n theta)
    (i : Fin (n + 3)) : circleGapArc w i =
      circleGapArcInterior w i ∪ {circleGapVertices w i, circleGapVertices w (i + 1)} := by
  unfold circleGapArc circleGapArcInterior
  rw [← Ioo_union_both (show gapAngle w i ≤ gapAngle w i + w.val i by
    linarith [(w.property.1 i).1]), image_union, image_pair, circleGapArc_endpoint]
  rfl

/-- Vertex-edge incidence is exactly the combinatorial cycle incidence.
See Cairns p. 802 and M76 derivation 15. -/
theorem circleGapVertex_mem_arc_iff (w : shortArcGapSpace n theta)
    (i k : Fin (n + 3)) : circleGapVertices w k ∈ circleGapArc w i ↔ k = i ∨ k = i + 1 := by
  rw [circleGapArc_eq_interior_union_endpoints, mem_union,
    or_iff_right (circleGapVertex_notMem_arcInterior w i k)]
  simp only [mem_insert_iff, mem_singleton_iff, (injective_circleGapVertices w).eq_iff]

/-- Distinct closed edges meet only along their common endpoint vertices.
See Cairns p. 802 and M76 derivation 15. -/
theorem circleGapArc_inter (w : shortArcGapSpace n theta) {i j : Fin (n + 3)} (hij : i ≠ j) :
    circleGapArc w i ∩ circleGapArc w j =
      {circleGapVertices w i, circleGapVertices w (i + 1)} ∩
        {circleGapVertices w j, circleGapVertices w (j + 1)} := by
  ext z
  rw [circleGapArc_eq_interior_union_endpoints, circleGapArc_eq_interior_union_endpoints]
  constructor
  · rintro ⟨hi, hj⟩
    have hnoti : z ∉ circleGapArcInterior w i := by
      intro hz
      rcases hj with hj | hj
      · exact (pairwise_disjoint_circleGapArcInterior w hij).le_bot ⟨hz, hj⟩
      · rcases hj with rfl | hj
        · exact circleGapVertex_notMem_arcInterior w i j hz
        · rw [mem_singleton_iff] at hj
          subst z
          exact circleGapVertex_notMem_arcInterior w i (j + 1) hz
    have hiends := hi.resolve_left hnoti
    refine ⟨hiends, hj.resolve_left ?_⟩
    intro hz
    rcases hiends with rfl | hiends
    · exact circleGapVertex_notMem_arcInterior w j i hz
    · rw [mem_singleton_iff] at hiends
      subst z
      exact circleGapVertex_notMem_arcInterior w j (i + 1) hz
  · rintro ⟨hi, hj⟩
    exact ⟨Or.inr hi, Or.inr hj⟩

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Arcs.PlanarCircleEdges
section
/-!
# Straight planar edges of a cyclic circle configuration

Short cyclic gaps give a polygonal curve with injective radial projection
onto the circle. Distinct edges intersect only at their common vertices.
This is the planar link construction in Cairns 1940, Section 6, p. 802;
see M76 derivation 22.
-/

set_option autoImplicit false

open Set NormedSpace

namespace PoincareMT.M76.Smoothing

variable {n : ℕ} {theta : ℝ}

/-- The unit complex vertices of a short-gap circle configuration.
See Cairns p. 802 and M76 derivation 22. -/
noncomputable def planarGapVertices (w : shortArcGapSpace n theta) (i : Fin (n + 3)) : ℂ :=
  Circle.exp (gapAngle w i)

/-- The complex-plane vertex map is the standard embedding of the
additive-circle vertex map. See Cairns p. 802 and M76 derivation 22. -/
theorem planarGapVertices_eq_circle (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    planarGapVertices w i = (AddCircle.homeomorphCircle' (circleGapVertices w i) : ℂ) := rfl

/-- All vertices are unit vectors. See Cairns p. 802 and M76 derivation 22. -/
theorem norm_planarGapVertices (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    ‖planarGapVertices w i‖ = 1 := Circle.norm_coe _

/-- The labelled planar vertices are distinct.
See Cairns p. 802 and M76 derivation 22. -/
theorem injective_planarGapVertices (w : shortArcGapSpace n theta) :
    Function.Injective (planarGapVertices w) := by
  intro i j hij
  apply injective_circleGapVertices w
  apply AddCircle.homeomorphCircle'.injective
  exact Subtype.ext hij

/-- The planar vertices depend continuously on the gap parameters in
the product topology. See Cairns p. 802 and M76 derivation 22. -/
theorem continuous_planarGapVertices :
    Continuous (planarGapVertices : shortArcGapSpace n theta → Fin (n + 3) → ℂ) := by
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (Circle.exp.continuous.comp
    ((continuous_gapAngle i).comp continuous_subtype_val))

/-- The lifted upper angle gives the next cyclic vertex, including the
last edge. See Cairns p. 802 and M76 derivation 22. -/
theorem planarGapVertices_endpoint (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    (Circle.exp (gapAngle w i + w.val i) : ℂ) = planarGapVertices w (i + 1) :=
  congrArg (fun z : AddCircle (2 * Real.pi) => (AddCircle.homeomorphCircle' z : ℂ))
    (circleGapArc_endpoint w i)

/-- The position vectors at the two ends of an edge are independent.
See Cairns p. 802 and M76 derivation 22. -/
theorem linearIndependent_planarGapEdge (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    LinearIndependent ℝ
      ((↑) : ↥({planarGapVertices w i, planarGapVertices w (i + 1)} : Set ℂ) → ℂ) := by
  have h := Complex.linearIndependent_circleExp_pair
    (a := gapAngle w i) (b := gapAngle w i + w.val i)
    (by linarith [(w.property.1 i).1]) (by simpa using (w.property.1 i).2)
  rw [planarGapVertices_endpoint] at h
  exact h

/-- The straight edge between consecutive cyclic vertices.
See Cairns p. 802 and M76 derivation 22. -/
def planarGapEdge (w : shortArcGapSpace n theta) (i : Fin (n + 3)) : Set ℂ :=
  segment ℝ (planarGapVertices w i) (planarGapVertices w (i + 1))

/-- Central projection is injective on each full straight edge.
See Cairns p. 802 and M76 derivation 22. -/
theorem injOn_normalize_planarGapEdge (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (planarGapEdge w i) := by
  simpa only [convexHull_pair, planarGapEdge] using
    (linearIndependent_planarGapEdge w i).injOn_normalize_convexHull

/-- A straight edge projects onto exactly its short circle arc.
See Cairns p. 802 and M76 derivation 22. -/
theorem normalize_image_planarGapEdge (w : shortArcGapSpace n theta) (i : Fin (n + 3)) :
    NormedSpace.normalize '' planarGapEdge w i =
      (fun z : AddCircle (2 * Real.pi) => (AddCircle.homeomorphCircle' z : ℂ)) ''
        circleGapArc w i := by
  calc
    NormedSpace.normalize '' planarGapEdge w i =
        (fun phi => (Circle.exp phi : ℂ)) '' Icc (gapAngle w i) (gapAngle w i + w.val i) := by
      unfold planarGapEdge
      rw [← planarGapVertices_endpoint]
      exact Complex.normalize_image_segment_circleExp
        (by linarith [(w.property.1 i).1]) (by simpa using (w.property.1 i).2)
    _ = _ := by rw [circleGapArc, image_image]; rfl

private theorem planar_circle_endpoint (w : shortArcGapSpace n theta) (i : Fin (n + 3))
    {z : AddCircle (2 * Real.pi)}
    (hz : z ∈ ({circleGapVertices w i, circleGapVertices w (i + 1)} :
      Set (AddCircle (2 * Real.pi)))) :
    (AddCircle.homeomorphCircle' z : ℂ) ∈
      ({planarGapVertices w i, planarGapVertices w (i + 1)} : Set ℂ) := by
  rcases hz with rfl | hz
  · exact mem_insert _ _
  · rw [mem_singleton_iff] at hz
    subst z
    exact mem_insert_of_mem _ (mem_singleton _)

private theorem planar_endpoint_mem_edge (w : shortArcGapSpace n theta) (i : Fin (n + 3))
    {z : ℂ} (hz : z ∈ ({planarGapVertices w i, planarGapVertices w (i + 1)} : Set ℂ)) :
    z ∈ planarGapEdge w i := by
  rw [planarGapEdge, ← convexHull_pair]
  exact subset_convexHull ℝ _ hz

/-- Distinct edges with a common projected direction meet at the same
unit vertex, which is an endpoint of each edge.
See Cairns p. 802 and M76 derivation 22. -/
theorem planarGapEdges_common_direction (w : shortArcGapSpace n theta)
    {i j : Fin (n + 3)} (hij : i ≠ j) {x y : ℂ}
    (hx : x ∈ planarGapEdge w i) (hy : y ∈ planarGapEdge w j)
    (hxy : NormedSpace.normalize x = NormedSpace.normalize y) :
    x = y ∧ x ∈ ({planarGapVertices w i, planarGapVertices w (i + 1)} : Set ℂ) ∩
      {planarGapVertices w j, planarGapVertices w (j + 1)} := by
  obtain ⟨z, hz, hzx⟩ := (normalize_image_planarGapEdge w i).subset ⟨x, hx, rfl⟩
  obtain ⟨z', hz', hzy⟩ := (normalize_image_planarGapEdge w j).subset ⟨y, hy, rfl⟩
  have hzz : z = z' := AddCircle.homeomorphCircle'.injective
    (Subtype.ext (hzx.trans (hxy.trans hzy.symm)))
  subst z'
  have hends := (circleGapArc_inter w hij).subset ⟨hz, hz'⟩
  have he_i := planar_circle_endpoint w i hends.1
  have he_j := planar_circle_endpoint w j hends.2
  have hunit : NormedSpace.normalize (AddCircle.homeomorphCircle' z : ℂ) =
      (AddCircle.homeomorphCircle' z : ℂ) :=
    normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)
  have hxe : x = (AddCircle.homeomorphCircle' z : ℂ) :=
    injOn_normalize_planarGapEdge w i hx (planar_endpoint_mem_edge w i he_i)
      (hzx.symm.trans hunit.symm)
  have hye : y = (AddCircle.homeomorphCircle' z : ℂ) :=
    injOn_normalize_planarGapEdge w j hy (planar_endpoint_mem_edge w j he_j)
      (hzy.symm.trans hunit.symm)
  exact ⟨hxe.trans hye.symm, hxe ▸ ⟨he_i, he_j⟩⟩

/-- The polygonal union meets each positive ray at most once.
See Cairns p. 802 and M76 derivation 22. -/
theorem injOn_normalize_iUnion_planarGapEdge (w : shortArcGapSpace n theta) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (⋃ i, planarGapEdge w i) := by
  intro x hx y hy hxy
  obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
  by_cases hij : i = j
  · subst j
    exact injOn_normalize_planarGapEdge w i hxi hyj hxy
  · exact (planarGapEdges_common_direction w hij hxi hyj hxy).1

/-- Any two straight edges satisfy the simplicial intersection law.
See Cairns p. 802 and M76 derivation 22. -/
theorem planarGapEdge_inter_subset (w : shortArcGapSpace n theta) (i j : Fin (n + 3)) :
    planarGapEdge w i ∩ planarGapEdge w j ⊆
      convexHull ℝ ({planarGapVertices w i, planarGapVertices w (i + 1)} ∩
        {planarGapVertices w j, planarGapVertices w (j + 1)}) := by
  by_cases hij : i = j
  · subst j
    rw [inter_self, inter_self, convexHull_pair]
    exact Subset.rfl
  · intro x hx
    exact subset_convexHull ℝ _ (planarGapEdges_common_direction w hij hx.1 hx.2 rfl).2

/-- Every unit direction occurs on the polygonal union.
See Cairns p. 802 and M76 derivation 22. -/
theorem normalize_image_iUnion_planarGapEdge (w : shortArcGapSpace n theta) :
    NormedSpace.normalize '' (⋃ i, planarGapEdge w i) = Metric.sphere (0 : ℂ) 1 := by
  rw [image_iUnion]
  simp_rw [normalize_image_planarGapEdge]
  rw [← image_iUnion, iUnion_circleGapArc]
  apply Subset.antisymm
  · rintro _ ⟨z, _, rfl⟩
    simpa only [Metric.mem_sphere, dist_zero_right] using Circle.norm_coe
      (AddCircle.homeomorphCircle' z)
  · intro z hz
    let u : Circle := ⟨z, hz⟩
    exact ⟨AddCircle.homeomorphCircle'.symm u, mem_univ _,
      congrArg Subtype.val (AddCircle.homeomorphCircle'.apply_symm_apply u)⟩

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.SmoothAtlas.Arcs.PlanarCircleComplex
section
/-!
# Faithful planar realizations of the cyclic link

A short-gap circle configuration supplies a finite geometric complex
realizing the abstract cycle. Its faces have independent position vectors
and its radial projection is a bijection onto the unit circle. This is
the planar link in Cairns 1940, Section 6, p. 802; see M76 derivation 22.
-/

set_option autoImplicit false

open Set Geometry NormedSpace

namespace PoincareMT.M76.Smoothing

variable {n : ℕ} {theta : ℝ}

/-- The finite vertex set of one straight edge of the polygon.
See Cairns p. 802 and M76 derivation 22. -/
noncomputable def planarGapEdgeVertices (w : shortArcGapSpace n theta)
    (i : Fin (n + 3)) : Finset ℂ := by
  classical
  exact {planarGapVertices w i, planarGapVertices w (i + 1)}

private theorem planar_generators_independent (w : shortArcGapSpace n theta) :
    ∀ s ∈ range (planarGapEdgeVertices w), AffineIndependent ℝ ((↑) : s → ℂ) := by
  rintro _ ⟨i, rfl⟩
  have h := (linearIndependent_planarGapEdge w i).affineIndependent
  have he : (planarGapEdgeVertices w i : Set ℂ) =
      {planarGapVertices w i, planarGapVertices w (i + 1)} := by
    simp only [planarGapEdgeVertices, Finset.coe_pair]
  rw [← he] at h
  exact h

private theorem planar_generators_inter (w : shortArcGapSpace n theta) :
    ∀ s ∈ range (planarGapEdgeVertices w), ∀ t ∈ range (planarGapEdgeVertices w),
      convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ) ⊆
        convexHull ℝ ((s : Set ℂ) ∩ t) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simpa only [planarGapEdgeVertices, Finset.coe_pair, convexHull_pair, planarGapEdge] using
    planarGapEdge_inter_subset w i j

/-- The finite geometric polygon determined by a short-gap configuration.
See Cairns p. 802 and M76 derivation 22. -/
noncomputable def planarCircleComplex (w : shortArcGapSpace n theta) : SimplicialComplex ℝ ℂ :=
  SimplicialComplex.ofGenerators (range (planarGapEdgeVertices w))
    (planar_generators_independent w) (planar_generators_inter w)

/-- Polygon faces are precisely the nonempty subsets of its edge pairs.
See Cairns p. 802 and M76 derivation 22. -/
theorem mem_planarCircleComplex_faces (w : shortArcGapSpace n theta) (s : Finset ℂ) :
    s ∈ (planarCircleComplex w).faces ↔ s.Nonempty ∧ ∃ i, s ⊆ planarGapEdgeVertices w i := by
  change (s.Nonempty ∧ ∃ t ∈ range (planarGapEdgeVertices w), s ⊆ t) ↔ _
  constructor
  · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
    exact ⟨hs, i, hsi⟩
  · rintro ⟨hs, i, hsi⟩
    exact ⟨hs, _, mem_range_self i, hsi⟩

/-- The polygon has finitely many faces.
See Cairns p. 802 and M76 derivation 22. -/
theorem finite_planarCircleComplex_faces (w : shortArcGapSpace n theta) :
    (planarCircleComplex w).faces.Finite :=
  SimplicialComplex.finite_ofGenerators_faces (finite_range _) _ _

/-- The polygon's carrier is the union of its straight edges.
See Cairns p. 802 and M76 derivation 22. -/
theorem planarCircleComplex_space (w : shortArcGapSpace n theta) :
    (planarCircleComplex w).space = ⋃ i, planarGapEdge w i := by
  rw [planarCircleComplex, SimplicialComplex.space_ofGenerators]
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i, by
      simpa only [planarGapEdgeVertices, Finset.coe_pair, convexHull_pair, planarGapEdge]
        using hxi⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨_, mem_range_self i, ?_⟩
    simpa only [planarGapEdgeVertices, Finset.coe_pair, convexHull_pair, planarGapEdge] using hxi

/-- Each polygon face has linearly independent position vectors.
See Cairns p. 802 and M76 derivation 22. -/
theorem linearIndependent_planarCircleComplex_face (w : shortArcGapSpace n theta)
    {s : Finset ℂ} (hs : s ∈ (planarCircleComplex w).faces) :
    LinearIndependent ℝ ((↑) : s → ℂ) := by
  obtain ⟨_, i, hsi⟩ := (mem_planarCircleComplex_faces w s).mp hs
  change LinearIndepOn ℝ id (s : Set ℂ)
  have hi : LinearIndepOn ℝ id
      ({planarGapVertices w i, planarGapVertices w (i + 1)} : Set ℂ) :=
    linearIndependent_planarGapEdge w i
  apply hi.mono
  change (s : Set ℂ) ⊆ (planarGapEdgeVertices w i : Set ℂ) at hsi
  simpa only [planarGapEdgeVertices, Finset.coe_pair] using hsi

/-- Central projection is injective on the polygon's entire carrier.
See Cairns p. 802 and M76 derivation 22. -/
theorem injOn_normalize_planarCircleComplex (w : shortArcGapSpace n theta) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (planarCircleComplex w).space := by
  rw [planarCircleComplex_space]
  exact injOn_normalize_iUnion_planarGapEdge w

/-- The projected polygon fills the unit circle.
See Cairns p. 802 and M76 derivation 22. -/
theorem normalize_image_planarCircleComplex (w : shortArcGapSpace n theta) :
    NormedSpace.normalize '' (planarCircleComplex w).space = Metric.sphere (0 : ℂ) 1 := by
  rw [planarCircleComplex_space]
  exact normalize_image_iUnion_planarGapEdge w

/-- The abstract cycle on at least three labels, including all nonempty
subfaces of its cyclic edges. See Cairns p. 802 and M76 derivation 22. -/
def cyclicEdgeComplex (n : ℕ) : AbstractSimplicialComplex (Fin (n + 3)) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1}}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hsi⟩
    exact ⟨hs, fun t hts ht => ⟨ht, i, hts.trans hsi⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, i, by simp⟩

/-- The polygon's geometric faces are exactly the images of abstract
cycle faces under the labelled vertex assignment.
See Cairns p. 802 and M76 derivation 22. -/
theorem planarCircleComplex_faces_image (w : shortArcGapSpace n theta) :
    (planarCircleComplex w).faces =
      {t : Finset ℂ | ∃ s ∈ (cyclicEdgeComplex n).faces,
        (t : Set ℂ) = planarGapVertices w '' (s : Set (Fin (n + 3)))} := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨hne, i, hti⟩ := (mem_planarCircleComplex_faces w t).mp ht
    have hsub : t ⊆ ({i, i + 1} : Finset (Fin (n + 3))).image (planarGapVertices w) := by
      simpa only [Finset.image_insert, Finset.image_singleton, planarGapEdgeVertices] using hti
    obtain ⟨s, hsi, rfl⟩ := Finset.subset_image_iff.mp hsub
    exact ⟨s, ⟨Finset.image_nonempty.mp hne, i, hsi⟩, Finset.coe_image⟩
  · rintro ⟨s, ⟨hs, i, hsi⟩, hts⟩
    have ht : t = s.image (planarGapVertices w) :=
      Finset.coe_injective (hts.trans Finset.coe_image.symm)
    rw [ht, mem_planarCircleComplex_faces]
    refine ⟨Finset.image_nonempty.mpr hs, i, ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton, planarGapEdgeVertices] using
      Finset.image_subset_image (f := planarGapVertices w) hsi

/-- The gap-coordinate vertex assignment is a faithful radial embedding
of the abstract cycle. See Cairns p. 802 and M76 derivation 22. -/
theorem isRadialEmbedding_planarGapVertices (w : shortArcGapSpace n theta) :
    (cyclicEdgeComplex n).IsRadialEmbedding (planarGapVertices w) :=
  ⟨injective_planarGapVertices w, planarCircleComplex w, planarCircleComplex_faces_image w,
    fun _ hs => linearIndependent_planarCircleComplex_face w hs,
    injOn_normalize_planarCircleComplex w⟩

/-- A gap configuration gives a unit radial embedding, with the actual
subspace topology on its vertex positions.
See Cairns p. 802 and M76 derivation 22. -/
noncomputable def planarGapEmbedding (w : shortArcGapSpace n theta) :
    (cyclicEdgeComplex n).UnitRadialEmbedding ℂ :=
  ⟨⟨planarGapVertices w, isRadialEmbedding_planarGapVertices w⟩, norm_planarGapVertices w⟩

/-- The resulting unit radial embedding varies continuously with the
gap parameters. See Cairns pp. 801--802 and M76 derivation 22. -/
theorem continuous_planarGapEmbedding :
    Continuous (planarGapEmbedding : shortArcGapSpace n theta →
      (cyclicEdgeComplex n).UnitRadialEmbedding ℂ) :=
  (continuous_planarGapVertices.subtype_mk _).subtype_mk _

end PoincareMT.M76.Smoothing
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCircle
section
/-!
# Simple simplicial polygon boundaries are circles

Match the cyclic vertices with an existing short-gap circle polygon.
The simplicial correspondence and its radial projection give an actual
homeomorphism to the unit circle. This works in any finite-dimensional
real normed ambient space. See Alexander 1924, p. 6, Cairns 1940,
p. 802, and M76 derivation 93.
-/

set_option autoImplicit false

open Set Geometry NormedSpace PoincareMT.M76.Smoothing

private noncomputable def reference_circle_homeomorph {n : ℕ} {theta : ℝ}
    (w : shortArcGapSpace n theta) : (planarCircleComplex w).space ≃ₜ Circle := by
  let K := planarCircleComplex w
  have hK : IsCompact K.space :=
    K.isCompact_space_of_finite (finite_planarCircleComplex_faces w)
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp hK
  have hc : ContinuousOn (NormedSpace.normalize : ℂ → ℂ) K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    apply (continuousAt_normalize_of_ne_zero ?_).continuousWithinAt
    intro hzero
    exact (linearIndependent_planarCircleComplex_face w hs).zero_notMem_convexHull
      (hzero ▸ hxs)
  let e : K.space ≃ₜ NormedSpace.normalize '' K.space :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn _ _ (injOn_normalize_planarCircleComplex w))
      (hc.domRestrict.subtype_mk _)
  exact e.trans (Homeomorph.setCongr (normalize_image_planarCircleComplex w))

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- A polygon of at least three distinct vertices satisfying the
simplicial edge-intersection law has boundary homeomorphic to the unit
circle. No convexity or radial-injectivity assumption on this polygon is
required. See Alexander p. 6 and M76 derivation 93. -/
theorem nonempty_boundary_homeomorph_circle (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P) :
    Nonempty (P.boundary ℝ ≃ₜ Circle) := by
  obtain ⟨w, hw⟩ := nonempty_shortArcGapSpace n
    (show Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi from
      ⟨half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩)
  let w' : shortArcGapSpace n (Real.pi / 2) := ⟨w, hw⟩
  let Q : Polygon ℂ (n + 3) := ⟨planarGapVertices w'⟩
  have hQ : Q.HasSimplicialEdges := by
    intro i j
    simpa only [Polygon.edgeSet, Polygon.edgeVertices, Finset.coe_pair,
      affineSegment_eq_segment, finRotate_apply, planarGapEdge] using
      planarGapEdge_inter_subset w' i j
  have hboundary : Q.boundary ℝ = (planarCircleComplex w').space := by
    simpa only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
      finRotate_apply, planarGapEdge] using (planarCircleComplex_space w').symm
  obtain ⟨e⟩ := P.nonempty_boundary_homeomorph Q hP hQ hinjP
    (injective_planarGapVertices w')
  exact ⟨(e.trans (Homeomorph.setCongr hboundary)).trans (reference_circle_homeomorph w')⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.DoubleCurve.PolygonCrossingJump
section
/-!
# Crossing-index jumps across an isolated polygon edge

At a nonvertex point belonging to only one edge, small vertical
perturbations give complementary points with different crossing
indices. See Erickson, Simple Polygons, Section 1.2, p. 4,
and M76 derivation 96.
-/

set_option autoImplicit false

open Set Filter PlanarSegment
open scoped Topology BigOperators

namespace Polygon

variable {n : ℕ}

private theorem eventually_vertical_avoids {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ y in 𝓝 q.2, (q.1, y) ∉ segment ℝ a b := by
  by_cases hx : q.1 ∈ uIcc a.1 b.1
  · have hy : q.2 ≠ height a b q.1 := fun h => hq ((mem_segment_iff hab).mpr ⟨hx, h⟩)
    filter_upwards [eventually_ne_nhds hy] with y hy
    simpa only [mem_segment_iff hab, hx, true_and] using hy
  · exact Eventually.of_forall fun y => by simp only [mem_segment_iff hab, hx, false_and,
      not_false_eq_true]

private theorem eventually_vertical_contribution {a b q : ℝ × ℝ}
    (hab : a.1 ≠ b.1) (hq : q ∉ segment ℝ a b) :
    ∀ᶠ y in 𝓝 q.2, crossingContribution a b (q.1, y) = crossingContribution a b q := by
  have hc : Continuous (fun y : ℝ => (q.1, y)) := continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.eventually (eventually_crossingContribution hab hq)]
    with y hy
  simpa only [crossingContribution, horizontalStep] using hy

/-- Near an isolated point of one edge, the index along the
vertical line is its value on the edge plus the signed endpoint
step times the lower-half-line indicator. See Erickson p. 4 and
M76 derivation 96. -/
theorem eventually_crossingIndex_vertical (P : Polygon (ℝ × ℝ) n)
    (hP : P.HasNonverticalEdges) {q : ℝ × ℝ} {i : Fin n}
    (hqi : q ∈ P.edgeSet ℝ i)
    (hother : ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j) :
    ∀ᶠ y in 𝓝 q.2,
      P.crossingIndex (q.1, y) = P.crossingIndex q +
        (horizontalStep (P i).1 q - horizontalStep (P (finRotate n i)).1 q) *
          (if y < q.2 then 1 else 0) := by
  classical
  have hheight : q.2 = height (P i) (P (finRotate n i)) q.1 :=
    ((mem_segment_iff (hP i)).mp (by
      simpa only [edgeSet, affineSegment_eq_segment] using hqi)).2
  have hzero : crossingContribution (P i) (P (finRotate n i)) q = 0 := by
    simp only [crossingContribution, aboveLine, ← hheight, lt_self_iff_false,
      if_false, mul_zero]
  have hrest (j : Fin n) (hj : j ∈ Finset.univ.erase i) : ∀ᶠ y in 𝓝 q.2,
      crossingContribution (P j) (P (finRotate n j)) (q.1, y) =
        crossingContribution (P j) (P (finRotate n j)) q := by
    apply eventually_vertical_contribution (hP j)
    simpa only [edgeSet, affineSegment_eq_segment] using
      hother j (Finset.ne_of_mem_erase hj)
  filter_upwards [(Finset.univ.erase i).eventually_all.mpr hrest] with y hy
  have hsum : (∑ j ∈ Finset.univ.erase i,
      crossingContribution (P j) (P (finRotate n j)) (q.1, y)) =
      ∑ j ∈ Finset.univ.erase i, crossingContribution (P j) (P (finRotate n j)) q :=
    Finset.sum_congr rfl fun j hj => hy j hj
  unfold crossingIndex
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => crossingContribution (P j) (P (finRotate n j)) q)
      (Finset.mem_univ i), hsum, hzero, add_zero]
  simp only [crossingContribution, aboveLine, ← hheight, horizontalStep]

/-- If a regular nonvertex point belongs to only one polygon edge,
the complement contains two points with different crossing indices.
See Erickson p. 4 and M76 derivation 96. -/
theorem exists_crossingIndex_ne_of_isolated_edge (P : Polygon (ℝ × ℝ) n)
    (hP : P.HasNonverticalEdges) {q : ℝ × ℝ} {i : Fin n}
    (hqi : q ∈ P.edgeSet ℝ i) (hregular : ∀ j, q.1 ≠ (P j).1)
    (hother : ∀ j, j ≠ i → q ∉ P.edgeSet ℝ j) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.crossingIndex a ≠ P.crossingIndex b := by
  classical
  have hsegment := (mem_segment_iff (hP i)).mp (show
      q ∈ segment ℝ (P i) (P (finRotate n i)) by
    simpa only [edgeSet, affineSegment_eq_segment] using hqi)
  let d := horizontalStep (P i).1 q - horizontalStep (P (finRotate n i)).1 q
  have hd : d ≠ 0 := by
    rcases mem_uIcc.mp hsegment.1 with h | h
    · have hb : q.1 < (P (finRotate n i)).1 := lt_of_le_of_ne h.2 (hregular _)
      norm_num only [d, horizontalStep, if_pos h.1, if_neg (not_le_of_gt hb)]
    · have ha : q.1 < (P i).1 := lt_of_le_of_ne h.2 (hregular _)
      norm_num only [d, horizontalStep, if_pos h.1, if_neg (not_le_of_gt ha)]
  have havoid (j : Fin n) : ∀ᶠ y in 𝓝 q.2, j ≠ i → (q.1, y) ∉ P.edgeSet ℝ j := by
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ => fun h => (h hji).elim
    · have hj := eventually_vertical_avoids (hP j) (show
          q ∉ segment ℝ (P j) (P (finRotate n j)) by
        simpa only [edgeSet, affineSegment_eq_segment] using hother j hji)
      filter_upwards [hj] with y hy
      simpa only [edgeSet, affineSegment_eq_segment] using fun _ : j ≠ i => hy
  have hnear := (P.eventually_crossingIndex_vertical hP hqi hother).and
    (Filter.eventually_all.mpr havoid)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hlow : q.2 - ε / 2 ∈ Metric.ball q.2 ε := by
    rw [Metric.mem_ball, Real.dist_eq,
      show q.2 - ε / 2 - q.2 = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hhigh : q.2 + ε / 2 ∈ Metric.ball q.2 ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hlowlt : q.2 - ε / 2 < q.2 := sub_lt_self _ (half_pos hε)
  have hhighgt : q.2 < q.2 + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  have hcomp (y : ℝ) (hy : y ≠ q.2)
      (havoids : ∀ j, j ≠ i → (q.1, y) ∉ P.edgeSet ℝ j) :
      (q.1, y) ∈ (P.boundary ℝ)ᶜ := by
    intro hm
    obtain ⟨j, hj⟩ := mem_iUnion.mp hm
    by_cases hji : j = i
    · subst j
      have hj' := (mem_segment_iff (hP i)).mp (show
          (q.1, y) ∈ segment ℝ (P i) (P (finRotate n i)) by
        simpa only [edgeSet, affineSegment_eq_segment] using hj)
      exact hy (hj'.2.trans hsegment.2.symm)
    · exact havoids j hji hj
  refine ⟨_, hcomp _ hlowlt.ne (hball hlow).2,
    _, hcomp _ hhighgt.ne' (hball hhigh).2, ?_⟩
  have hl := (hball hlow).1
  have hh := (hball hhigh).1
  simp only [if_pos hlowlt, mul_one] at hl
  simp only [if_neg (not_lt_of_ge hhighgt.le), mul_zero, add_zero] at hh
  rw [hl, hh]
  change P.crossingIndex q + d ≠ P.crossingIndex q
  omega

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSeparation
section
/-!
# Separation by a simple polygon

An isolated regular edge point supplies different values of the
locally constant crossing count on the complement. Consequently
that complement is not preconnected. This is the at-least-two
direction in Erickson, Simple Polygons, Section 1.2, p. 4;
see M76 derivation 96.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The complement of a simple simplicial polygon with nonvertical
edges has a nonconstant signed ray count. See Erickson p. 4 and
M76 derivation 96. -/
theorem exists_crossingIndex_ne {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hnv : P.HasNonverticalEdges) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.crossingIndex a ≠ P.crossingIndex b := by
  obtain ⟨q, hq, hreg, hother⟩ := P.exists_regular_point_on_edge hP hinj hnv 0
  exact P.exists_crossingIndex_ne_of_isolated_edge hnv hq hreg hother

/-- The complement of a simple simplicial polygon with nonvertical
edges is not preconnected. This asserts separation, not that there
are exactly two components. See Erickson p. 4 and M76 derivation 96. -/
theorem not_isPreconnected_compl_of_nonvertical {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hnv : P.HasNonverticalEdges) :
    ¬ IsPreconnected (P.boundary ℝ)ᶜ := by
  intro h
  let : PreconnectedSpace ↥((P.boundary ℝ)ᶜ) := isPreconnected_iff_preconnectedSpace.mp h
  obtain ⟨a, ha, b, hb, hne⟩ := P.exists_crossingIndex_ne hP hinj hnv
  exact hne ((P.isLocallyConstant_crossingIndex hnv).apply_eq_of_preconnectedSpace
    (⟨a, ha⟩ : ↥((P.boundary ℝ)ᶜ)) ⟨b, hb⟩)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonComplementComponents
section
/-!
# The two complementary components of a simple polygon

The boundary circle and explicit local sides give at most two
components, each with the whole polygon as frontier. For
nonvertical edges the crossing index makes them distinct.
See Erickson, Simple Polygons, pp. 2--4 and M76 derivation 97.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)

include hP hinj

/-- The boundary of a simple planar polygon is nonempty and
connected, by its checked circle homeomorphism.
See Erickson pp. 2--3 and M76 derivation 97. -/
theorem isConnected_boundary : IsConnected (P.boundary ℝ) := by
  obtain ⟨e⟩ := P.nonempty_boundary_homeomorph_circle hP hinj
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr inferInstance)

/-- Every complementary component of a simple polygon has the
entire polygon as its frontier. No orientation restriction is
needed. See Erickson pp. 2--3 and M76 derivation 97. -/
theorem frontier_complement_component {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    frontier (connectedComponentIn (P.boundary ℝ)ᶜ q) = P.boundary ℝ :=
  (P.hasLocalComplementarySides_boundary hP hinj).frontier_component_eq
    P.isClosed_boundary (P.isConnected_boundary hP hinj) hq

/-- Two complementary components exhaust the complement of a
simple polygon. Distinctness is established separately using
the crossing index. See Erickson pp. 2--3 and M76 derivation 97. -/
theorem exists_two_complement_components :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  obtain ⟨a, ha, b, hb, hcomponents⟩ :=
    (P.hasLocalComplementarySides_boundary hP hinj).exists_two_components
      P.isClosed_boundary (P.isConnected_boundary hP hinj)
  refine ⟨a, ha, b, hb, Subset.antisymm ?_ ?_⟩
  · intro q hq
    rcases hcomponents q hq with heq | heq
    · exact Or.inl (heq ▸ mem_connectedComponentIn hq)
    · exact Or.inr (heq ▸ mem_connectedComponentIn hq)
  · exact union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

/-- A nonvertical simple polygon separates the plane into exactly
two distinct components. Their openness and common frontier follow
from the preceding local-side results. See Erickson pp. 2--4 and
M76 derivation 97. -/
theorem exists_distinct_two_complement_components_of_nonvertical
    (hnv : P.HasNonverticalEdges) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      connectedComponentIn (P.boundary ℝ)ᶜ a ≠ connectedComponentIn (P.boundary ℝ)ᶜ b ∧
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  obtain ⟨a, ha, b, hb, hcover⟩ := P.exists_two_complement_components hP hinj
  refine ⟨a, ha, b, hb, ?_, hcover⟩
  intro heq
  have hsingle : (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ b := by
    simpa only [heq, union_self] using hcover
  apply P.not_isPreconnected_compl_of_nonvertical hP hinj hnv
  rw [hsingle]
  exact isPreconnected_connectedComponentIn

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PolygonAffineImage
section
/-!
# Affine images of polygon boundaries

Affine maps carry polygon boundaries to the corresponding
boundary. Injectivity preserves the simplicial edge-intersection
law. See Erickson, Simple Polygons, pp. 2--4 and M76 derivation 99.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {n : ℕ}

/-- Apply one affine map to every labelled polygon vertex.
See M76 derivation 99. -/
def affineImage (P : Polygon E n) (f : E →ᵃ[ℝ] F) : Polygon F n := ⟨f ∘ P⟩

/-- An image polygon's edge is the image of its source edge.
See Erickson pp. 2--4 and M76 derivation 99. -/
theorem affineImage_edgeSet (P : Polygon E n) (f : E →ᵃ[ℝ] F) (i : Fin n) :
    (P.affineImage f).edgeSet ℝ i = f '' P.edgeSet ℝ i :=
  (affineSegment_image f _ _).symm

/-- The endpoint set of an image edge is the affine image of
the endpoint set. See M76 derivation 99. -/
theorem affineImage_edgeVertices (P : Polygon E n) (f : E →ᵃ[ℝ] F) (i : Fin n) :
    ((P.affineImage f).edgeVertices i : Set F) = f '' (P.edgeVertices i : Set E) := by
  classical
  simp [edgeVertices, affineImage, Function.comp_def, image_pair]

/-- The boundary of the image polygon equals the image of the
whole boundary, even for noninjective maps. See M76 derivation 99. -/
theorem affineImage_boundary (P : Polygon E n) (f : E →ᵃ[ℝ] F) :
    (P.affineImage f).boundary ℝ = f '' P.boundary ℝ := by
  simp only [boundary, affineImage_edgeSet, image_iUnion]

/-- Injective affine maps preserve the simplicial edge-intersection
law of a polygon. See Erickson pp. 2--4 and M76 derivation 99. -/
theorem hasSimplicialEdges_affineImage (P : Polygon E n) (hP : P.HasSimplicialEdges)
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) :
    (P.affineImage f).HasSimplicialEdges := by
  intro i j
  rw [P.affineImage_edgeSet, P.affineImage_edgeSet, ← image_inter hf,
    P.affineImage_edgeVertices, P.affineImage_edgeVertices, ← image_inter hf,
    ← f.image_convexHull]
  exact image_mono (hP i j)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePlanarShear
section
/-!
# Generic horizontal coordinates for a finite planar set

Avoid the finitely many shear parameters that identify two
horizontal coordinates. The resulting continuous linear
equivalence retains all incidence data. See Erickson,
Simple Polygons, pp. 2--4 and M76 derivation 99.
-/

set_option autoImplicit false

open Set

/-- A finite planar set admits continuous linear coordinates
with distinct first coordinates at distinct points. Empty
and singleton sets are included. See M76 derivation 99. -/
theorem Set.Finite.exists_planar_coordinates_injOn_fst
    {s : Set (ℝ × ℝ)} (hs : s.Finite) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), InjOn (fun x => (e x).1) s := by
  let slope : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)
  obtain ⟨t, ht⟩ := ((hs.prod hs).image slope).exists_notMem
  let swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let skew := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd
    (ContinuousLinearEquiv.refl ℝ ℝ) (t • ContinuousLinearMap.id ℝ ℝ)
  let e := (swap.trans skew).trans swap
  have he (q : ℝ × ℝ) : (e q).1 = q.1 + t * q.2 := rfl
  refine ⟨e, ?_⟩
  intro x hx y hy hxy
  change (e x).1 = (e y).1 at hxy
  rw [he, he] at hxy
  by_cases h : x.2 = y.2
  · apply Prod.ext _ h
    rw [h] at hxy
    exact add_right_cancel hxy
  · exfalso
    apply ht
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    change (y.1 - x.1) / (x.2 - y.2) = t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    nlinarith [hxy]
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonJordanSeparation
section
/-!
# Polygonal Jordan separation without coordinate restrictions

A generic ambient shear removes vertical edges. The crossing
index then separates the complement, and the local-side argument
gives exactly two components with the polygon as common frontier.
See Erickson, Simple Polygons, pp. 2--4 and M76 derivation 99.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)

include hP hinj

/-- The complement of every simple planar polygon is disconnected,
with no restrictions on edge directions. See Erickson pp. 2--4
and M76 derivation 99. -/
theorem not_isPreconnected_compl : ¬ IsPreconnected (P.boundary ℝ)ᶜ := by
  obtain ⟨e, he⟩ := (finite_range P).exists_planar_coordinates_injOn_fst
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q := P.affineImage f
  have hf : Function.Injective f := e.injective
  have hQ : Q.HasSimplicialEdges := P.hasSimplicialEdges_affineImage hP f hf
  have hQi : Function.Injective Q := e.injective.comp hinj
  have hfirst : Function.Injective (fun i => (Q i).1) := by
    intro i j hij
    exact hinj (he (mem_range_self i) (mem_range_self j) hij)
  have hnv : Q.HasNonverticalEdges := by
    intro i hi
    have hrot := (hfirst hi).symm
    have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
      (show i + 1 = i + 0 by simpa only [finRotate_apply, add_zero] using hrot)
    have hval := congrArg Fin.val h1
    change 1 % (n + 3) = 0 at hval
    rw [Nat.mod_eq_of_lt (by omega)] at hval
    exact Nat.one_ne_zero hval
  have hboundary : Q.boundary ℝ = e '' P.boundary ℝ := P.affineImage_boundary f
  have hcompl : e '' (P.boundary ℝ)ᶜ = (Q.boundary ℝ)ᶜ := by
    rw [hboundary]
    exact e.toHomeomorph.image_compl _
  intro hconn
  apply Q.not_isPreconnected_compl_of_nonvertical hQ hQi hnv
  rw [← hcompl]
  exact hconn.image e e.continuous.continuousOn

/-- Exactly two distinct connected components exhaust the complement
of a simple planar polygon. See Erickson pp. 2--4 and M76 derivation 99. -/
theorem exists_distinct_two_complement_components :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      connectedComponentIn (P.boundary ℝ)ᶜ a ≠ connectedComponentIn (P.boundary ℝ)ᶜ b ∧
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  obtain ⟨a, ha, b, hb, hcover⟩ := P.exists_two_complement_components hP hinj
  refine ⟨a, ha, b, hb, ?_, hcover⟩
  intro heq
  have hsingle : (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ b := by
    simpa only [heq, union_self] using hcover
  apply P.not_isPreconnected_compl hP hinj
  rw [hsingle]
  exact isPreconnected_connectedComponentIn

/-- A simple polygon has two nonempty disjoint open connected
complementary regions, with exactly its whole boundary as their
common frontier. See Erickson pp. 2--4 and M76 derivation 99. -/
theorem exists_complementary_regions :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ (P.boundary ℝ)ᶜ = U ∪ V ∧
      frontier U = P.boundary ℝ ∧ frontier V = P.boundary ℝ := by
  obtain ⟨a, ha, b, hb, hne, hcover⟩ := P.exists_distinct_two_complement_components hP hinj
  refine ⟨connectedComponentIn (P.boundary ℝ)ᶜ a,
    connectedComponentIn (P.boundary ℝ)ᶜ b,
    P.isClosed_boundary.isOpen_compl.connectedComponentIn,
    P.isClosed_boundary.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ha,
    isConnected_connectedComponentIn_iff.mpr hb, ?_, hcover,
    P.frontier_complement_component hP hinj ha, P.frontier_complement_component hP hinj hb⟩
  exact Set.disjoint_left.mpr fun _ hqa hqb =>
    hne ((connectedComponentIn_eq hqa).trans (connectedComponentIn_eq hqb).symm)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonBoundedRegions
section
/-!
# Bounded and unbounded polygon regions

The finite boundary is compact. Its two complementary components
are therefore a bounded inside and an unbounded outside. See
Erickson, Simple Polygons, pp. 1--8 and M76 derivation 100.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Every finite polygon boundary is compact in a real normed
ambient space, including degenerate or empty polygons.
See Erickson pp. 1--2 and M76 derivation 100. -/
theorem isCompact_boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (P : Polygon E n) : IsCompact (P.boundary ℝ) := by
  apply isCompact_iUnion
  intro i
  rw [P.edgeSet_eq_convexHull]
  exact (P.edgeVertices i).finite_toSet.isCompact_convexHull ℝ

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)

include hP hinj

/-- Exactly one of the two complementary components of a simple
planar polygon is bounded. See Erickson pp. 1--4 and derivation 100. -/
theorem exists_bounded_unbounded_complement_components :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ b) ∧
      (P.boundary ℝ)ᶜ = connectedComponentIn (P.boundary ℝ)ᶜ a ∪
        connectedComponentIn (P.boundary ℝ)ᶜ b := by
  have hdim : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  obtain ⟨x, hx, hxunbounded, hother⟩ :=
    P.isCompact_boundary.isBounded.exists_unique_unbounded_complement_component hdim
  obtain ⟨a, ha, b, hb, hne, hcover⟩ := P.exists_distinct_two_complement_components hP hinj
  have hxcover : x ∈ connectedComponentIn (P.boundary ℝ)ᶜ a ∪
      connectedComponentIn (P.boundary ℝ)ᶜ b := hcover ▸ hx
  rcases hxcover with hxa | hxb
  · have heq := connectedComponentIn_eq hxa
    refine ⟨b, hb, a, ha, hother b ?_, ?_, ?_⟩
    · exact fun h => hne (heq.trans h.symm)
    · rwa [heq]
    · rwa [union_comm]
  · have heq := connectedComponentIn_eq hxb
    refine ⟨a, ha, b, hb, hother a ?_, ?_, hcover⟩
    · exact fun h => hne (h.trans heq.symm)
    · rwa [heq]

/-- A simple polygon bounds one nonempty open connected bounded
region; its other region is open, connected and unbounded. Both
have the whole polygon as frontier. See Erickson pp. 1--8 and
M76 derivation 100. -/
theorem exists_bounded_complementary_regions :
    ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ (P.boundary ℝ)ᶜ = U ∪ V ∧
      frontier U = P.boundary ℝ ∧ frontier V = P.boundary ℝ ∧
      Bornology.IsBounded U ∧ ¬ Bornology.IsBounded V := by
  obtain ⟨a, ha, b, hb, habounded, hbunbounded, hcover⟩ :=
    P.exists_bounded_unbounded_complement_components hP hinj
  refine ⟨connectedComponentIn (P.boundary ℝ)ᶜ a,
    connectedComponentIn (P.boundary ℝ)ᶜ b,
    P.isClosed_boundary.isOpen_compl.connectedComponentIn,
    P.isClosed_boundary.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr ha,
    isConnected_connectedComponentIn_iff.mpr hb, ?_, hcover,
    P.frontier_complement_component hP hinj ha,
    P.frontier_complement_component hP hinj hb, habounded, hbunbounded⟩
  refine Set.disjoint_left.mpr fun _ hqa hqb => hbunbounded ?_
  rwa [← (connectedComponentIn_eq hqa).trans (connectedComponentIn_eq hqb).symm]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ComplementaryRegionClosures
section
/-!
# Closures of complementary regions with common frontier

Two disjoint regions exhausting a boundary's complement and
having that boundary as frontier have complementary closures.
See Erickson, Simple Polygons, pp. 4, 6--8 and M76 derivation 100.
-/

set_option autoImplicit false

open Set

variable {X : Type*} [TopologicalSpace X] {A U V : Set X}

/-- A region's closure is the complement of the other region
when the two exhaust the complement of its frontier.
See M76 derivation 100. -/
theorem closure_eq_compl_of_complementary_regions
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V) (hfront : frontier U = A) :
    closure U = Vᶜ := by
  rw [closure_eq_self_union_frontier, hfront]
  apply Subset.antisymm
  · rintro x (hxU | hxA) hxV
    · exact Set.disjoint_left.mp hdis hxU hxV
    · have hx : x ∈ Aᶜ := hcover.symm ▸ (Or.inr hxV : x ∈ U ∪ V)
      exact hx hxA
  · intro x hxV
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · have hx : x ∈ U ∪ V := hcover ▸ hxA
      exact Or.inl (hx.resolve_right hxV)

/-- Each complementary region is the interior of its closure
when both have the prescribed common frontier.
See M76 derivation 100. -/
theorem interior_closure_eq_of_complementary_regions
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V)
    (hU : frontier U = A) (hV : frontier V = A) : interior (closure U) = U := by
  have hcover' : Aᶜ = V ∪ U := hcover.trans (union_comm _ _)
  rw [closure_eq_compl_of_complementary_regions hcover hdis hU, interior_compl,
    closure_eq_compl_of_complementary_regions hcover' hdis.symm hV, compl_compl]

/-- Passing to a complementary region's closure leaves its
frontier unchanged. See M76 derivation 100. -/
theorem frontier_closure_eq_of_complementary_regions
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V)
    (hU : frontier U = A) (hV : frontier V = A) : frontier (closure U) = A := by
  rw [closure_eq_compl_of_complementary_regions hcover hdis hU, frontier_compl, hV]
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCompactRegion
section
/-!
# The compact closed region enclosed by a polygon

The closure of the bounded complementary region is compact,
with the original region as interior, the polygon as frontier,
and connected exterior. See Erickson, Simple Polygons,
pp. 4, 6--8 and M76 derivation 100.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A simple planar polygon encloses an open connected region
with compact closure, exact interior and frontier, and connected
exterior. A disk parameterization is a further construction.
See Erickson pp. 4, 6--8 and M76 derivation 100. -/
theorem exists_compact_region {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      interior (closure U) = U ∧ frontier (closure U) = P.boundary ℝ ∧
      IsConnected (closure U)ᶜ := by
  obtain ⟨U, V, hU, _, hUc, hVc, hdis, hcover, hfrontU, hfrontV, hbound, _⟩ :=
    P.exists_bounded_complementary_regions hP hinj
  refine ⟨U, hU, hUc, hbound.isCompact_closure,
    interior_closure_eq_of_complementary_regions hcover hdis hfrontU hfrontV,
    frontier_closure_eq_of_complementary_regions hcover hdis hfrontU hfrontV, ?_⟩
  rwa [closure_eq_compl_of_complementary_regions hcover hdis hfrontU, compl_compl]

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegions
section
/-!
# Canonical inside and outside of a simple polygon

The bounded complementary component defines the inside; the
unbounded component defines the outside. See Erickson, Simple
Polygons, pp. 1--8 and M76 derivation 100.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Points in bounded components of the polygon complement.
For a simple planar polygon this is one component.
See Erickson pp. 1--4 and M76 derivation 100. -/
def inside (P : Polygon E n) : Set E :=
  {q | q ∈ (P.boundary ℝ)ᶜ ∧ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)}

/-- Points in unbounded components of the polygon complement.
See Erickson pp. 1--4 and M76 derivation 100. -/
def outside (P : Polygon E n) : Set E :=
  {q | q ∈ (P.boundary ℝ)ᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)}

/-- The inside and outside partition the boundary complement
for every polygon. See M76 derivation 100. -/
theorem compl_boundary_eq_inside_union_outside (P : Polygon E n) :
    (P.boundary ℝ)ᶜ = P.inside ∪ P.outside := by
  classical
  ext q
  simp only [inside, outside, mem_union, mem_ofPred_eq]
  tauto

/-- Inside and outside are disjoint by their complementary
boundedness conditions. See M76 derivation 100. -/
theorem disjoint_inside_outside (P : Polygon E n) : Disjoint P.inside P.outside :=
  Set.disjoint_left.mpr fun _ hi ho => ho.2 hi.2

/-- For a simple planar polygon, its canonical inside and outside
are the bounded and unbounded complementary components.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem exists_inside_outside_components (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.inside = connectedComponentIn (P.boundary ℝ)ᶜ a ∧
      P.outside = connectedComponentIn (P.boundary ℝ)ᶜ b ∧
      Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ a) ∧
      ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ b) := by
  obtain ⟨a, ha, b, hb, habound, hbunbound, hcover⟩ :=
    P.exists_bounded_unbounded_complement_components hP hinj
  refine ⟨a, ha, b, hb, ?_, ?_, habound, hbunbound⟩
  · apply Subset.antisymm
    · intro q hq
      rcases hcover ▸ hq.1 with hqa | hqb
      · exact hqa
      · exact (hbunbound (by rw [connectedComponentIn_eq hqb]; exact hq.2)).elim
    · intro q hq
      exact ⟨connectedComponentIn_subset _ _ hq, by rwa [← connectedComponentIn_eq hq]⟩
  · apply Subset.antisymm
    · intro q hq
      rcases hcover ▸ hq.1 with hqa | hqb
      · exact (hq.2 (by rwa [← connectedComponentIn_eq hqa])).elim
      · exact hqb
    · intro q hq
      exact ⟨connectedComponentIn_subset _ _ hq, by rwa [← connectedComponentIn_eq hq]⟩

variable (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)

include hP hinj

/-- The inside of a simple planar polygon is open.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isOpen_inside : IsOpen P.inside := by
  obtain ⟨a, _, _, _, hI, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hI]
  exact P.isClosed_boundary.isOpen_compl.connectedComponentIn

/-- The outside of a simple planar polygon is open.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isOpen_outside : IsOpen P.outside := by
  obtain ⟨_, _, b, _, _, hO, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hO]
  exact P.isClosed_boundary.isOpen_compl.connectedComponentIn

/-- The inside of a simple planar polygon is nonempty and
connected. See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isConnected_inside : IsConnected P.inside := by
  obtain ⟨a, ha, _, _, hI, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hI]
  exact isConnected_connectedComponentIn_iff.mpr ha

/-- The outside of a simple planar polygon is nonempty and
connected. See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isConnected_outside : IsConnected P.outside := by
  obtain ⟨_, _, b, hb, _, hO, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hO]
  exact isConnected_connectedComponentIn_iff.mpr hb

/-- The inside of a simple planar polygon is bounded.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem isBounded_inside : Bornology.IsBounded P.inside := by
  obtain ⟨_, _, _, _, hI, _, hbound, _⟩ := P.exists_inside_outside_components hP hinj
  rwa [hI]

/-- The outside of a simple planar polygon is unbounded.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem not_isBounded_outside : ¬ Bornology.IsBounded P.outside := by
  obtain ⟨_, _, _, _, _, hO, _, hunbound⟩ := P.exists_inside_outside_components hP hinj
  rwa [hO]

/-- The entire polygon is the frontier of its inside.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem frontier_inside : frontier P.inside = P.boundary ℝ := by
  obtain ⟨a, ha, _, _, hI, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hI]
  exact P.frontier_complement_component hP hinj ha

/-- The entire polygon is the frontier of its outside.
See Erickson pp. 1--4 and M76 derivation 100. -/
theorem frontier_outside : frontier P.outside = P.boundary ℝ := by
  obtain ⟨_, _, b, hb, _, hO, _⟩ := P.exists_inside_outside_components hP hinj
  rw [hO]
  exact P.frontier_complement_component hP hinj hb

/-- The closed filled polygon is the complement of the outside.
See Erickson pp. 4, 6--8 and M76 derivation 100. -/
theorem closure_inside : closure P.inside = P.outsideᶜ :=
  closure_eq_compl_of_complementary_regions P.compl_boundary_eq_inside_union_outside
    P.disjoint_inside_outside (P.frontier_inside hP hinj)

/-- The inside is the exact interior of the closed filled polygon.
See Erickson pp. 4, 6--8 and M76 derivation 100. -/
theorem interior_closure_inside : interior (closure P.inside) = P.inside :=
  interior_closure_eq_of_complementary_regions P.compl_boundary_eq_inside_union_outside
    P.disjoint_inside_outside (P.frontier_inside hP hinj) (P.frontier_outside hP hinj)

/-- The closed filled polygon has exactly the polygon as frontier.
See Erickson pp. 4, 6--8 and M76 derivation 100. -/
theorem frontier_closure_inside : frontier (closure P.inside) = P.boundary ℝ :=
  frontier_closure_eq_of_complementary_regions P.compl_boundary_eq_inside_union_outside
    P.disjoint_inside_outside (P.frontier_inside hP hinj) (P.frontier_outside hP hinj)

/-- The closed filled polygon is compact.
See Erickson pp. 4, 6--8 and M76 derivation 100. -/
theorem isCompact_closure_inside : IsCompact (closure P.inside) :=
  (P.isBounded_inside hP hinj).isCompact_closure

end Polygon
end
