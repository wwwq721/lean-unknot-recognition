-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Subpath
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegionRecognition
section
/-!
# Recognizing a polygon inside from its frontier

A bounded nonempty open set with the polygon boundary as its
frontier equals the canonical inside. This recognizes convex
triangle fillings in the base case of Erickson's triangulation
theorem, pp. 8--9. See M76 derivation 113.
-/

set_option autoImplicit false

open Set

/-- A preconnected set meeting an open set while avoiding its
frontier is contained in that open set. See M76 derivation 113. -/
theorem IsPreconnected.m76_subset_of_disjoint_frontier {X : Type*} [TopologicalSpace X]
    {S U : Set X} (hS : IsPreconnected S) (hU : IsOpen U)
    (hdis : Disjoint (frontier U) S) (hmeet : (S ∩ U).Nonempty) : S ⊆ U := by
  exact hS.subset_of_disjoint_frontier hU hdis.symm hmeet

namespace Polygon

/-- A bounded nonempty open set with exactly the simple polygon
as its frontier is its canonical inside. See derivation 113. -/
theorem inside_eq_of_open_bounded_frontier {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hfront : frontier U = P.boundary ℝ) : P.inside = U := by
  have hsub : U ⊆ P.inside := by
    intro x hx
    have hxb : x ∈ (P.boundary ℝ)ᶜ := by
      rw [← hfront, frontier, hU.interior_eq]
      exact fun h => h.2 hx
    refine ⟨hxb, hb.subset ?_⟩
    apply isPreconnected_connectedComponentIn.m76_subset_of_disjoint_frontier hU
    · rw [hfront]
      apply Set.disjoint_left.mpr
      intro y hy hyC
      exact connectedComponentIn_subset _ _ hyC hy
    · exact ⟨x, mem_connectedComponentIn hxb, hx⟩
  apply Subset.antisymm ?_ hsub
  apply (P.isConnected_inside hP hinj).isPreconnected.m76_subset_of_disjoint_frontier hU
  · rw [hfront]
    exact Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hsub hx, hx⟩

/-- A compact convex body with nonempty interior and the polygon
as its frontier is the polygon's closed inside. See derivation 113. -/
theorem closure_inside_eq_of_compact_convex {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {C : Set (ℝ × ℝ)} (hcpt : IsCompact C) (hcv : Convex ℝ C)
    (hne : (interior C).Nonempty) (hfront : frontier C = P.boundary ℝ) :
    closure P.inside = C := by
  have hcl : closure (interior C) = C :=
    (hcv.closure_interior_eq_closure_of_nonempty_interior hne).trans hcpt.isClosed.closure_eq
  have hf : frontier (interior C) = P.boundary ℝ := by
    calc
      frontier (interior C) = C \ interior C := by rw [frontier, interior_interior, hcl]
      _ = frontier C := by rw [frontier, hcpt.isClosed.closure_eq]
      _ = P.boundary ℝ := hfront
  rw [P.inside_eq_of_open_bounded_frontier hP hinj isOpen_interior
    (hcpt.isBounded.subset interior_subset) hne hf]
  exact hcl

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionFrontier
section
/-!
# A bounded open region cannot have planar frontier

A nonconstant affine height attains its extrema on the frontier
of a bounded open set. This excludes the mutually enclosing
boundary configuration in Alexander's disk surgery. See
Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Metric

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_pos_smul_add_mem_of_isOpen {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (v : E) : ∃ t : ℝ, 0 < t ∧ t • v + x ∈ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let t := ε / (‖v‖ + 1)
  have hden : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos hε hden
  have hmul : t * (‖v‖ + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hden)
  refine ⟨t, ht, hball ?_⟩
  change dist (t • v + x) x < ε
  rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  nlinarith

/-- A nonconstant affine height bounded above on the frontier
of a bounded open set satisfies the same bound on its closure.
The positive direction rules out an interior maximum. See
Alexander p. 7 and derivation 247. -/
theorem IsOpen.affine_le_on_closure_of_le_frontier [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hfront : ∀ x ∈ frontier U, A x ≤ a) : ∀ x ∈ closure U, A x ≤ a := by
  intro x hx
  obtain ⟨y, hy, hmax⟩ := hbounded.isCompact_closure.exists_isMaxOn ⟨x, hx⟩
    A.continuous_of_finiteDimensional.continuousOn
  have hyfront : y ∈ frontier U := by
    refine ⟨hy, ?_⟩
    intro hyint
    obtain ⟨t, ht, htU⟩ := exists_pos_smul_add_mem_of_isOpen hU
      (interior_subset hyint) v
    have hle := hmax (subset_closure htU)
    have hheight : A (t • v + y) = t * A.linear v + A y := by
      simpa only [vadd_eq_add, map_smul, smul_eq_mul] using A.map_vadd y (t • v)
    change A (t • v + y) ≤ A y at hle
    rw [hheight] at hle
    linarith [mul_pos ht hv]
  exact (hmax hx).trans (hfront y hyfront)

/-- A bounded open subset with frontier in a proper affine
level is empty. The claim applies to a union of the two
putative bounded regions of Alexander's surgery. See Alexander
p. 7 and derivation 247. -/
theorem IsOpen.eq_empty_of_bounded_frontier_subset_affine_level [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hbounded : Bornology.IsBounded U)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hfront : frontier U ⊆ {x | A x = a}) : U = ∅ := by
  have hupper := hU.affine_le_on_closure_of_le_frontier hbounded A v hv
    (fun x hx => le_of_eq (hfront hx))
  have hneg : 0 < (-A).linear (-v) := by simpa using hv
  have hlower := hU.affine_le_on_closure_of_le_frontier hbounded (-A) (-v) hneg
    (a := -a) (fun x hx => by
      change -A x ≤ -a
      rw [hfront hx])
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxheight : A x = a := by
    have h₁ := hupper x (subset_closure hx)
    have h₂ := hlower x (subset_closure hx)
    change -A x ≤ -a at h₂
    linarith
  obtain ⟨t, ht, htU⟩ := exists_pos_smul_add_mem_of_isOpen hU hx v
  have hle := hupper (t • v + x) (subset_closure htU)
  have hheight : A (t • v + x) = t * A.linear v + A x := by
    simpa only [vadd_eq_add, map_smul, smul_eq_mul] using A.map_vadd x (t • v)
  rw [hheight, hxheight] at hle
  linarith [mul_pos ht hv]

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallTopology
section
/-!
# Compactness and interior density of finite PL ball pairs

The specified rim complement is nonempty and dense in the ball
carrier. This uses the convex model and preserves the actual
ambient topology. See Hudson 1969, pp. 15--19, Alexander 1924,
p. 7 and M76 derivation 140.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {d q : Set X}

/-- The carrier of a finite PL ball pair is compact.
See Hudson pp. 15--19 and M76 derivation 140. -/
theorem IsFinitePLBallPair.isCompact (hd : IsFinitePLBallPair E d q) : IsCompact d := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hspace, _⟩, _⟩, _⟩ := hd
  rw [← hspace]
  exact K.isCompact_space_of_finite hK

/-- A finite PL ball has a point off its entire specified rim.
This includes zero-dimensional models. See derivation 140. -/
theorem IsFinitePLBallPair.sdiff_nonempty (hd : IsFinitePLBallPair E d q) :
    (d \ q).Nonempty := by
  obtain ⟨_, C, _, _, ⟨y, hy⟩, e, _, heb⟩ := hd
  let z : C := ⟨y, interior_subset hy⟩
  refine ⟨e.symm z, (e.symm z).property, ?_⟩
  intro hq
  have hfront := (heb (e.symm z)).mp hq
  rw [e.apply_symm_apply] at hfront
  exact hfront.2 hy

/-- Removing the complete specified rim from a finite PL ball
leaves a dense subset of its carrier. See derivation 140. -/
theorem IsFinitePLBallPair.closure_sdiff (hd : IsFinitePLBallPair E d q) :
    closure (d \ q) = d := by
  have hdc := hd.isCompact.isClosed
  obtain ⟨_, C, hC, hcv, hne, e, _, heb⟩ := hd
  let I : Set C := (Subtype.val : C → E) ⁻¹' interior C
  have hIimage : (Subtype.val : C → E) '' I = interior C :=
    image_preimage_eq_of_subset (by simpa using (interior_subset : interior C ⊆ C))
  have hIclosure : closure I = univ := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hIimage,
      hcv.closure_interior_eq_closure_of_nonempty_interior hne, hC.isClosed.closure_eq]
    ext x
    simp only [mem_preimage, x.property, mem_univ]
  let g : C → X := fun y => e.symm y
  have hgc : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = d \ q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e.symm y).property, ?_⟩
      intro hq
      have hf := (heb (e.symm y)).mp hq
      rw [e.apply_symm_apply] at hf
      exact hf.2 hy
    · intro hx
      let z : d := ⟨x, hx.1⟩
      refine ⟨e z, ?_, by simp [g, z]⟩
      by_contra hi
      exact hx.2 ((heb z).mpr ⟨subset_closure (e z).property, hi⟩)
  apply Subset.antisymm (closure_minimal sdiff_subset hdc)
  intro x hx
  have him : x ∈ g '' closure I := by
    rw [hIclosure]
    exact ⟨e ⟨x, hx⟩, mem_univ _, by simp [g]⟩
  rw [← hgI]
  exact image_closure_subset_closure_image hgc him

/-- The specified rim complement is dense relative to any
containing carrier. See M76 derivation 140. -/
theorem IsFinitePLBallPair.closure_preimage_sdiff (hd : IsFinitePLBallPair E d q)
    {s : Set X} (hds : d ⊆ s) :
    closure ((Subtype.val : s → X) ⁻¹' (d \ q)) = (Subtype.val : s → X) ⁻¹' d := by
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using (sdiff_subset.trans hds : d \ q ⊆ s)),
    hd.closure_sdiff]

/-- When the rim complement is the exact relative interior,
the specified rim is the exact relative frontier.
See Alexander p. 7 and M76 derivation 140. -/
theorem IsFinitePLBallPair.frontier_preimage_val (hd : IsFinitePLBallPair E d q)
    {s : Set X} (hint : interior ((Subtype.val : s → X) ⁻¹' d) =
      (Subtype.val : s → X) ⁻¹' (d \ q)) :
    frontier ((Subtype.val : s → X) ⁻¹' d) = (Subtype.val : s → X) ⁻¹' q := by
  rw [frontier, (hd.isCompact.isClosed.preimage continuous_subtype_val).closure_eq, hint]
  ext x
  change ((x : X) ∈ d ∧ ¬ ((x : X) ∈ d ∧ (x : X) ∉ q)) ↔ (x : X) ∈ q
  constructor
  · intro hx
    by_contra hq
    exact hx.2 ⟨hx.1, hq⟩
  · intro hx
    exact ⟨hd.1 hx, fun h => h.2 hx⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionIncidence
section
/-!
# Incidence alternatives for the two capped bounded regions

Connected punctured cut disks choose sides of the other capped
frontier. Planarity excludes mutual enclosure. The resulting
closed regions either meet exactly in the cap or are nested.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

/-- A preconnected set avoiding the frontier of an open set
lies in that open set or outside its closure. See Alexander
p. 7 and M76 derivation 247. -/
theorem IsPreconnected.subset_or_subset_compl_closure {X : Type*}
    [TopologicalSpace X] {S U : Set X} (hS : IsPreconnected S)
    (hU : IsOpen U) (hdis : Disjoint (frontier U) S) :
    S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  by_cases hmeet : (S ∩ U).Nonempty
  · exact Or.inl (hS.m76_subset_of_disjoint_frontier hU hdis hmeet)
  · right
    intro x hx hxc
    have hxn : x ∉ U := fun hxU => hmeet ⟨x, hx, hxU⟩
    have hxf : x ∈ frontier U := ⟨hxc, fun hi => hxn (interior_subset hi)⟩
    exact Set.disjoint_left.mp hdis hxf hx

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Removing the entire specified boundary from a finite PL
ball leaves a connected nonempty set. This supplies side
selection for the actual cut disks. See Alexander p. 7 and
M76 derivation 247. -/
theorem IsFinitePLBallPair.isConnected_sdiff {d q : Set X}
    (hd : IsFinitePLBallPair E d q) : IsConnected (d \ q) := by
  obtain ⟨_, C, _, hcv, hne, e, _, heb⟩ := hd
  let I : Set C := (Subtype.val : C → E) ⁻¹' interior C
  have hIimage : (Subtype.val : C → E) '' I = interior C :=
    image_preimage_eq_of_subset (by simpa using (interior_subset : interior C ⊆ C))
  have hIpre : IsPreconnected I := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hIimage]
    exact hcv.interior.isPreconnected
  have hIne : I.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨⟨y, interior_subset hy⟩, hy⟩
  let g : C → X := fun y => e.symm y
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = d \ q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e.symm y).property, ?_⟩
      intro hq
      have hf := (heb (e.symm y)).mp hq
      rw [e.apply_symm_apply] at hf
      exact hf.2 hy
    · rintro ⟨hxd, hxq⟩
      let z : d := ⟨x, hxd⟩
      refine ⟨e z, ?_, by simp [g, z]⟩
      by_contra hi
      exact hxq ((heb z).mpr ⟨subset_closure (e z).property, hi⟩)
  rw [← hgI]
  exact (show IsConnected I from ⟨hIne, hIpre⟩).image g hg.continuousOn

/-- Closures of disjoint open sets meet exactly where their
frontiers meet. See Alexander p. 7 and derivation 247. -/
theorem closure_inter_eq_frontier_inter_of_disjoint_open {Y : Type*}
    [TopologicalSpace Y] {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) : closure U ∩ closure V = frontier U ∩ frontier V := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨⟨hx.1, ?_⟩, ⟨hx.2, ?_⟩⟩
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_right hU) (interior_subset hi) hx.2
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_left hV) hx.1 (interior_subset hi)
  · exact inter_subset_inter frontier_subset_closure frontier_subset_closure

private theorem disjoint_capped_frontier_of_outside
    {Y : Type*} [TopologicalSpace Y] {U V c d q : Set Y}
    (hU : IsOpen U) (hq : q ⊆ d) (hd : d ⊆ frontier U)
    (hVfront : frontier V = c ∪ d) (hc : c \ q ⊆ (closure U)ᶜ) :
    Disjoint (frontier V) U := by
  apply Set.disjoint_left.mpr
  intro x hxf hxU
  have hnotfront : x ∉ frontier U := by
    intro hf
    exact hf.2 (by rwa [hU.interior_eq])
  rw [hVfront] at hxf
  rcases hxf with hxc | hxd
  · by_cases hxq : x ∈ q
    · exact hnotfront (hd (hq hxq))
    · exact hc ⟨hxc, hxq⟩ (subset_closure hxU)
  · exact hnotfront (hd hxd)

/-- The actual bounded regions of two spheres capped along
one planar PL disk have three incidence possibilities: their
closures meet exactly in the disk, or one closure contains the
other. The desired overlap is derived, not assumed. Ambient
frontier and connected-region certificates remain explicit.
See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_bounded_region_incidence_open [FiniteDimensional ℝ X]
    {b c d q U V : Set X}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : X →ᵃ[ℝ] ℝ) (v : X) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d) :
    closure U ∩ closure V = d ∨ U ⊆ V ∨ V ⊆ U := by
  have hqd : q ⊆ d := by rw [← hbd]; exact inter_subset_right
  have hdU : d ⊆ frontier U := by rw [hUf]; exact subset_union_right
  have hdV : d ⊆ frontier V := by rw [hVf]; exact subset_union_right
  have hbU : b ⊆ closure U := by
    exact (show b ⊆ frontier U by rw [hUf]; exact subset_union_left).trans
      frontier_subset_closure
  have hcV : c ⊆ closure V := by
    exact (show c ⊆ frontier V by rw [hVf]; exact subset_union_left).trans
      frontier_subset_closure
  have havoidb : Disjoint (frontier V) (b \ q) := by
    apply Set.disjoint_left.mpr
    intro x hxf hxb
    rw [hVf] at hxf
    rcases hxf with hxc | hxd
    · exact hxb.2 (hbc ▸ And.intro hxb.1 hxc)
    · exact hxb.2 (hbd ▸ And.intro hxb.1 hxd)
  have havoidc : Disjoint (frontier U) (c \ q) := by
    apply Set.disjoint_left.mpr
    intro x hxf hxc
    rw [hUf] at hxf
    rcases hxf with hxb | hxd
    · exact hxc.2 (hbc ▸ And.intro hxb hxc.1)
    · exact hxc.2 (hcd ▸ And.intro hxc.1 hxd)
  have hsideb := hb.isConnected_sdiff.isPreconnected.subset_or_subset_compl_closure
    hV havoidb
  have hsidec := hc.isConnected_sdiff.isPreconnected.subset_or_subset_compl_closure
    hU havoidc
  rcases hsideb with hbin | hbout
  · rcases hsidec with hcin | hcout
    · have hfront : frontier (U ∪ V) ⊆ {x | A x = a} := by
        intro x hxf
        have hxn : x ∉ U ∪ V := by
          intro hx
          exact hxf.2 (by rwa [(hU.union hV).interior_eq])
        have hxcl : x ∈ closure U ∪ closure V := by
          rw [← closure_union]
          exact hxf.1
        apply hdplane
        rcases hxcl with hxU | hxV
        · have hx : x ∈ b ∪ d := hUf ▸
            (show x ∈ frontier U from ⟨hxU, fun hi => hxn (Or.inl (interior_subset hi))⟩)
          rcases hx with hxb | hxd
          · by_cases hxq : x ∈ q
            · exact hqd hxq
            · exact (hxn (Or.inr (hbin ⟨hxb, hxq⟩))).elim
          · exact hxd
        · have hx : x ∈ c ∪ d := hVf ▸
            (show x ∈ frontier V from ⟨hxV, fun hi => hxn (Or.inr (interior_subset hi))⟩)
          rcases hx with hxc | hxd
          · by_cases hxq : x ∈ q
            · exact hqd hxq
            · exact (hxn (Or.inl (hcin ⟨hxc, hxq⟩))).elim
          · exact hxd
      have hempty := (hU.union hV).eq_empty_of_bounded_frontier_subset_affine_level
        (hUb.union hVb) A v hv hfront
      obtain ⟨x, hx⟩ := hUc.nonempty
      exact (Set.notMem_empty x (hempty ▸ Or.inl hx)).elim
    · right
      left
      apply hUc.isPreconnected.m76_subset_of_disjoint_frontier hV
        (disjoint_capped_frontier_of_outside hU hqd hdU hVf hcout)
      obtain ⟨x, hx⟩ := hb.isConnected_sdiff.nonempty
      exact (closure_inter_open_nonempty_iff hV).mp ⟨x, hbU hx.1, hbin hx⟩
  · rcases hsidec with hcin | hcout
    · right
      right
      apply hVc.isPreconnected.m76_subset_of_disjoint_frontier hU
        (disjoint_capped_frontier_of_outside hV hqd hdV hUf hbout)
      obtain ⟨x, hx⟩ := hc.isConnected_sdiff.nonempty
      exact (closure_inter_open_nonempty_iff hU).mp ⟨x, hcV hx.1, hcin hx⟩
    · left
      have havoid := disjoint_capped_frontier_of_outside hU hqd hdU hVf hcout
      have hdis : Disjoint U V := by
        apply Set.disjoint_left.mpr
        intro x hxU hxV
        have hsub := hUc.isPreconnected.m76_subset_of_disjoint_frontier hV havoid
          ⟨x, hxU, hxV⟩
        obtain ⟨y, hy⟩ := hb.isConnected_sdiff.nonempty
        exact hbout hy ((closure_mono hsub) (hbU hy.1))
      rw [closure_inter_eq_frontier_inter_of_disjoint_open hU hV hdis, hUf, hVf]
      apply Subset.antisymm
      · intro x hx
        rcases hx.1 with hxb | hxd
        · rcases hx.2 with hxc | hxd
          · exact hqd (hbc ▸ And.intro hxb hxc)
          · exact hxd
        · exact hxd
      · intro x hx
        exact ⟨Or.inr hx, Or.inr hx⟩

/-- The closed-region form of the exact-cap-or-nesting
trichotomy. The open-region containments are retained in the
stronger supplier. See Alexander p. 7 and derivation 247. -/
theorem alexander_bounded_region_incidence [FiniteDimensional ℝ X]
    {b c d q U V : Set X}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : X →ᵃ[ℝ] ℝ) (v : X) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d) :
    closure U ∩ closure V = d ∨ closure U ⊆ closure V ∨ closure V ⊆ closure U := by
  rcases alexander_bounded_region_incidence_open hb hc hbc hbd hcd A v hv hdplane
    hU hV hUb hVb hUc hVc hUf hVf with hinter | hUV | hVU
  · exact Or.inl hinter
  · exact Or.inr (Or.inl (closure_mono hUV))
  · exact Or.inr (Or.inr (closure_mono hVU))

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ClosedRegionPatchIncidence
section
/-!
# Actual patch incidence with labelled closed regions

A connected set avoiding all region contacts lies in one
member of a finite closed cover. Two original off-mark graph
witnesses identify its exact four-region label. Applying this
to a ball's complete rim complement retains the whole actual
patch and its proper attachment. See Alexander 1924, pp. 6--8,
Hudson 1969, pp. 15--19 and M76 derivation 293.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- A connected set covered by finitely many closed regions
whose cross-contacts lie in an avoided set has its whole
closure in one original region. See Alexander pp. 6--8 and
M76 derivation 293. -/
theorem IsConnected.exists_closure_subset_of_finite_closed_cover
    {ι : Type*} [Finite ι] {s g : Set X} (hs : IsConnected s)
    (D : ι → Set X) (hD : ∀ i, IsClosed (D i))
    (hcover : s ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ g))
    (havoid : Disjoint s g) : ∃ i, closure s ⊆ D i := by
  classical
  obtain ⟨x, hxs⟩ := hs.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover hxs)
  let O : Set X := ⋃ j : {j : ι // j ≠ i}, D j
  have hO : IsClosed O := isClosed_iUnion_of_finite (fun j => hD j)
  have hsplit : s ⊆ D i ∪ O := by
    intro y hy
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hyj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)
  have hinter : s ∩ (D i ∩ O) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hys, hyi, hyO⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyO
    exact disjoint_left.mp havoid hys (hpair (Ne.symm j.property) ⟨hyi, hyj⟩)
  have hside := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    (D i) O (hD i) hO hsplit hinter
  have hsub : s ⊆ D i := hside.resolve_right fun hsO => by
    have hx : x ∈ s ∩ (D i ∩ O) := ⟨hxs, hxi, hsO hxs⟩
    rw [hinter] at hx
    exact hx
  exact ⟨i, closure_minimal hsub (hD i)⟩

/-- Two off-mark arc witnesses in the closure of a connected
patch determine its actual four-region label. Each witness
fixes one coordinate using the complete original graph contact.
See Alexander pp. 6--8 and M76 derivation 293. -/
theorem IsConnected.closure_subset_four_region_of_arc_witnesses
    {s : Set X} (hs : IsConnected s) (arc D : Bool × Bool → Set X)
    {a b : X} (hArc : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i))
    (hcover : s ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (hcontact : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (havoid : Disjoint s (⋃ j, arc j)) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ closure s, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ closure s, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) :
    closure s ⊆ D k := by
  obtain ⟨i, hi⟩ := hs.exists_closure_subset_of_finite_closed_cover D hD hcover hpair havoid
  have hi₂ : i.2 = k.2 := by
    obtain ⟨x, hxs, hxa, hxm⟩ := hw₀
    have hxrim := (hcontact i).subset ⟨hi hxs, mem_iUnion.mpr ⟨(false, k.2), hxa⟩⟩
    rcases hxrim with hxf | hxt
    · by_contra hne
      have hidx : (false, k.2) ≠ (false, i.2) :=
        fun h => hne (congrArg Prod.snd h).symm
      exact hxm ((hArc hidx).subset ⟨hxa, hxf⟩)
    · have hidx : (false, k.2) ≠ (true, i.1) := by simp
      exact (hxm ((hArc hidx).subset ⟨hxa, hxt⟩)).elim
  have hi₁ : i.1 = k.1 := by
    obtain ⟨x, hxs, hxa, hxm⟩ := hw₁
    have hxrim := (hcontact i).subset ⟨hi hxs, mem_iUnion.mpr ⟨(true, k.1), hxa⟩⟩
    rcases hxrim with hxf | hxt
    · have hidx : (true, k.1) ≠ (false, i.2) := by simp
      exact (hxm ((hArc hidx).subset ⟨hxa, hxf⟩)).elim
    · by_contra hne
      have hidx : (true, k.1) ≠ (true, i.1) :=
        fun h => hne (congrArg Prod.snd h).symm
      exact hxm ((hArc hidx).subset ⟨hxa, hxt⟩)
  have hik : i = k := Prod.ext hi₁ hi₂
  exact hik ▸ hi

end Set

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite PL patch whose interior avoids the graph is
entirely contained in the original region selected by two
off-mark axis witnesses. The interior is its specified rim
complement, not its ambient interior. See derivation 293. -/
theorem IsFinitePLBallPair.subset_four_region_of_arc_witnesses
    {d q : Set X} (hd : IsFinitePLBallPair E d q)
    (arc D : Bool × Bool → Set X) {a b : X}
    (hArc : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i)) (hcover : d ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (hcontact : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (hdgraph : d ∩ (⋃ j, arc j) ⊆ q) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ d, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ d, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) : d ⊆ D k := by
  have havoid : Disjoint (d \ q) (⋃ j, arc j) := by
    apply disjoint_left.mpr
    intro x hx hxg
    exact hx.2 (hdgraph ⟨hx.1, hxg⟩)
  have hw₀' : ∃ x ∈ closure (d \ q), x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X) := by
    rwa [hd.closure_sdiff]
  have hw₁' : ∃ x ∈ closure (d \ q), x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X) := by
    rwa [hd.closure_sdiff]
  have hsub := hd.isConnected_sdiff.closure_subset_four_region_of_arc_witnesses
    arc D hArc hD (sdiff_subset.trans hcover) hpair hcontact havoid k hw₀' hw₁'
  rwa [hd.closure_sdiff] at hsub

/-- Exact graph contact turns a labelled actual patch into
a properly attached subdisk of that original region. Its whole
axis arc is on the regional rim and every nonendpoint point
of its outer arc lies off that rim. See Alexander pp. 6--8
and M76 derivation 293. -/
theorem IsFinitePLBallPair.attached_to_four_region_of_graph_contact
    {d u w : Set X} (hd : IsFinitePLBallPair E d (u ∪ w))
    (arc D : Bool × Bool → Set X) {a b c e : X}
    (hArc : Pairwise (fun i j => arc i ∩ arc j = {a, b}))
    (hD : ∀ i, IsClosed (D i)) (hcover : d ⊆ ⋃ i, D i)
    (hpair : Pairwise (fun i j => D i ∩ D j ⊆ ⋃ k, arc k))
    (hcontact : ∀ i, D i ∩ (⋃ j, arc j) = arc (false, i.2) ∪ arc (true, i.1))
    (hdgraph : d ∩ (⋃ j, arc j) = u) (huw : u ∩ w = {c, e}) (k : Bool × Bool)
    (hw₀ : ∃ x ∈ d, x ∈ arc (false, k.2) ∧ x ∉ ({a, b} : Set X))
    (hw₁ : ∃ x ∈ d, x ∈ arc (true, k.1) ∧ x ∉ ({a, b} : Set X)) :
    d ⊆ D k ∧ u ⊆ arc (false, k.2) ∪ arc (true, k.1) ∧
      w \ {c, e} ⊆ D k \ (arc (false, k.2) ∪ arc (true, k.1)) := by
  have hsub := hd.subset_four_region_of_arc_witnesses arc D hArc hD hcover hpair
    hcontact (hdgraph.subset.trans subset_union_left) k hw₀ hw₁
  refine ⟨hsub, ?_, ?_⟩
  · intro x hx
    have hxgraph := hdgraph.symm.subset hx
    exact (hcontact k).subset ⟨hsub hxgraph.1, hxgraph.2⟩
  · intro x hx
    have hxd : x ∈ d := hd.1 (Or.inr hx.1)
    refine ⟨hsub hxd, ?_⟩
    intro hxrim
    have hxg := ((hcontact k).symm.subset hxrim).2
    exact hx.2 (huw.subset ⟨hdgraph.subset ⟨hxd, hxg⟩, hx.1⟩)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GeometricGraphEdgeIntervals
section
/-!
# Consecutive original vertices determine a whole graph edge

A straight interval in a finite one-dimensional carrier cannot
change faces without meeting an original vertex. Apply the finite
closed-cover lemma to its connected open interval and retain both
endpoints by closure. See Stallings, section 2.A.2, p. 11, and
Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E)

/-- Different original faces of a graph carrier meet only in
original vertices, including singleton faces. See Dehn 024,
section 2, for the exact image graph. -/
theorem graph_face_contacts_subset_vertices
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ K.vertices := by
  classical
  have hcard : (s ∩ t).card ≤ 1 := by
    by_contra h
    have htwo : 2 ≤ (s ∩ t).card := by omega
    have hs' : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      ((hdim s hs).trans htwo)
    have ht' : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
      ((hdim t ht).trans htwo)
    exact hne (hs'.symm.trans ht')
  have hcv : Convex ℝ ((s ∩ t : Finset E) : Set E) :=
    (Finset.card_le_one_iff_subsingleton.mp hcard).convex
  intro x hx
  have h := K.inter_subset_convexHull hs ht hx
  rw [← Finset.coe_inter, hcv.convexHull_eq] at h
  exact K.down_closed hs
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp h).1)
    (Finset.singleton_nonempty x)

/-- A whole straight segment in the finite graph carrier whose
open part avoids all original vertices is one original edge.
Both endpoints are retained; collinear neighboring edges are
not merged. See Dehn 024, section 2. -/
theorem pair_mem_faces_of_segment_avoids_vertices [DecidableEq E]
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    {a b : E} (ha : a ∈ K.vertices) (hb : b ∈ K.vertices)
    (hsegment : segment ℝ a b ⊆ K.space)
    (havoid : Disjoint (openSegment ℝ a b) K.vertices) :
    ({a, b} : Finset E) ∈ K.faces := by
  classical
  let : Finite K.faces := hK.to_subtype
  have hconnected : IsConnected (openSegment ℝ a b) :=
    (convex_openSegment a b).isConnected ⟨midpoint ℝ a b, midpoint_mem_openSegment a b⟩
  have hcover : openSegment ℝ a b ⊆
      ⋃ s : K.faces, convexHull ℝ (s.val : Set E) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp
      (hsegment (openSegment_subset_segment ℝ a b hx))
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨s, hs⟩ := hconnected.exists_closure_subset_of_finite_closed_cover
    (fun s : K.faces => convexHull ℝ (s.val : Set E))
    (fun s => s.val.finite_toSet.isClosed_convexHull ℝ) hcover
    (fun s t hst => K.graph_face_contacts_subset_vertices hdim s.property t.property
      (fun h => hst (Subtype.ext h))) havoid
  have hwhole : segment ℝ a b ⊆ convexHull ℝ (s.val : Set E) :=
    segment_subset_closure_openSegment.trans hs
  have has : a ∈ s.val := (K.vertex_mem_convexHull_iff ha s.property).mp
    (hwhole (left_mem_segment ℝ a b))
  have hbs : b ∈ s.val := (K.vertex_mem_convexHull_iff hb s.property).mp
    (hwhole (right_mem_segment ℝ a b))
  exact K.down_closed s.property
    (Finset.insert_subset_iff.mpr ⟨has, Finset.singleton_subset_iff.mpr hbs⟩)
    (Finset.insert_nonempty _ _)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FiniteOrderedPartition
section
/-!
# Increasing enumeration of finite interval partitions

A finite subset of an interval containing its distinct endpoints
has an increasing enumeration with those endpoints and empty
open gaps. This supplies the scalar partitions for PL polygon
subdivision in Hudson 1969, pp. 15--16; see M76 derivation 138.
-/

set_option autoImplicit false

open Set

namespace Finset

/-- Finite interval points including both distinct endpoints
enumerate as a strictly increasing partition. Consecutive values
have no other partition point between them.
See M76 derivation 138. -/
theorem exists_ordered_partition {α : Type*} [LinearOrder α]
    (T : Finset α) {l u : α} (hlu : l < u) (hT : (T : Set α) ⊆ Set.Icc l u)
    (hl : l ∈ T) (hu : u ∈ T) :
    ∃ (n : ℕ) (t : Fin (n + 2) → α), StrictMono t ∧ t 0 = l ∧
      t (Fin.last (n + 1)) = u ∧ Set.range t = T ∧
      ∀ i : Fin (n + 1), Disjoint (Set.Ioo (t i.castSucc) (t i.succ)) (T : Set α) := by
  classical
  have hcard : 2 ≤ T.card := by
    have hpair : ({l, u} : Finset α) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hl
      · exact Finset.mem_singleton.mp hx ▸ hu
    have h := Finset.card_le_card hpair
    simpa [hlu.ne] using h
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 2 := ⟨T.card - 2, by omega⟩
  let t := T.orderEmbOfFin hn
  have hmono : StrictMono t := t.strictMono
  have hrange : Set.range t = T := T.range_orderEmbOfFin hn
  have hmem (i : Fin (n + 2)) : t i ∈ T := T.orderEmbOfFin_mem hn i
  have hfirst : t 0 = l := by
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show l ∈ (T : Set α) from hl)
    exact le_antisymm (hi ▸ hmono.monotone (Fin.zero_le i)) (hT (hmem 0)).1
  have hlast : t (Fin.last (n + 1)) = u := by
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show u ∈ (T : Set α) from hu)
    exact le_antisymm (hT (hmem _)).2 (hi ▸ hmono.monotone (Fin.le_last i))
  refine ⟨n, t, hmono, hfirst, hlast, hrange, fun i => Set.disjoint_left.mpr ?_⟩
  intro x hx hxT
  obtain ⟨j, rfl⟩ := hrange.symm ▸ hxT
  have hleft := hmono.lt_iff_lt.mp hx.1
  have hright := hmono.lt_iff_lt.mp hx.2
  have hvleft : i.val < j.val := hleft
  have hvright : j.val < i.val + 1 := hright
  omega

end Finset

/-- The consecutive closed intervals of a finite monotone
sequence cover the interval between its first and last values.
Repeated values are allowed. See M76 derivation 138. -/
theorem Monotone.exists_mem_consecutive_Icc {α : Type*} [LinearOrder α]
    {n : ℕ} {t : Fin (n + 2) → α} (ht : Monotone t) {x : α}
    (hx : x ∈ Icc (t 0) (t (Fin.last (n + 1)))) :
    ∃ j : Fin (n + 1), x ∈ Icc (t j.castSucc) (t j.succ) := by
  classical
  let H : Finset (Fin (n + 2)) := Finset.univ.filter fun i => t i ≤ x
  have hH : H.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let i := H.max' hH
  have hi : t i ≤ x := (Finset.mem_filter.mp (H.max'_mem hH)).2
  by_cases hilast : i = Fin.last (n + 1)
  · refine ⟨Fin.last n, ?_, hx.2⟩
    exact (ht (Fin.le_last _)).trans (hilast ▸ hi)
  · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hilast
    refine ⟨j, hj ▸ hi, ?_⟩
    by_contra h
    have hmem : j.succ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge h⟩
    have hle : j.succ ≤ i := Finset.le_max' H _ hmem
    have hi' : i = j.castSucc := hj.symm
    rw [hi'] at hle
    exact (not_le_of_gt Fin.castSucc_lt_succ) hle

/-- Distinct consecutive intervals of an increasing sequence
can meet only at endpoints of both intervals.
See the polygon subdivision intersection check in derivation 138. -/
theorem StrictMono.eq_endpoints_of_mem_consecutive_Icc {α : Type*} [LinearOrder α]
    {n : ℕ} {t : Fin (n + 2) → α} (ht : StrictMono t)
    {j k : Fin (n + 1)} (hjk : j ≠ k) {x : α}
    (hj : x ∈ Icc (t j.castSucc) (t j.succ))
    (hk : x ∈ Icc (t k.castSucc) (t k.succ)) :
    (x = t j.castSucc ∨ x = t j.succ) ∧ (x = t k.castSucc ∨ x = t k.succ) := by
  have hordered {a b : Fin (n + 1)} (hab : a < b)
      (ha : x ∈ Icc (t a.castSucc) (t a.succ))
      (hb : x ∈ Icc (t b.castSucc) (t b.succ)) : x = t a.succ ∧ x = t b.castSucc := by
    have hab' : a.succ ≤ b.castSucc := by
      change a.val + 1 ≤ b.val
      exact Nat.succ_le_of_lt hab
    have hle := ht.monotone hab'
    exact ⟨le_antisymm ha.2 (hle.trans hb.1), le_antisymm (ha.2.trans hle) hb.1⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · obtain ⟨h1, h2⟩ := hordered h hj hk
    exact ⟨Or.inr h1, Or.inl h2⟩
  · obtain ⟨h1, h2⟩ := hordered h hk hj
    exact ⟨Or.inl h2, Or.inr h1⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineGraphPartition
section
/-!
# Split an actual affine interval at the original graph vertices

A nonconstant real affine map is injective. Its inverse image of
the finite vertex set is therefore finite. Sorting those actual
parameters gives full original edges between consecutive values.
See Stallings, section 2.A.2, p. 11, and Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set

namespace ContinuousAffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real affine line map is injective or is literally constant
at its value at zero. This distinguishes collapsed rim intervals
without an immersion premise. See Dehn 024, section 2. -/
theorem injective_or_const_real (A : ℝ →ᴬ[ℝ] E) :
    Function.Injective A ∨ ∀ t : ℝ, A t = A 0 := by
  have hformula (t : ℝ) : A t = AffineMap.lineMap (A 0) (A 1) t := by
    simpa only [AffineMap.lineMap_apply_module, sub_zero, add_zero, smul_eq_mul,
      mul_one, mul_zero, zero_add]
      using A.apply_lineMap (0 : ℝ) 1 t
  by_cases h : A 0 = A 1
  · right
    intro t
    rw [hformula, ← h, AffineMap.lineMap_same_apply]
  · left
    intro t u htu
    apply AffineMap.lineMap_injective ℝ h
    rw [← hformula, ← hformula]
    exact htu

end ContinuousAffineMap

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- An actual nonconstant affine interval in the original graph
subdivides at all original vertex preimages. Each consecutive
closed image interval is one whole original edge, and every
break value is an original vertex. See Dehn 024, section 2. -/
theorem exists_affine_graph_partition
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (A : ℝ →ᴬ[ℝ] E) (hinj : Function.Injective A)
    {l u : ℝ} (hlu : l < u) (hA : MapsTo A (Icc l u) K.space)
    (hl : A l ∈ K.vertices) (hu : A u ∈ K.vertices) :
    ∃ (n : ℕ) (t : Fin (n + 2) → ℝ), StrictMono t ∧ t 0 = l ∧
      t (Fin.last (n + 1)) = u ∧ (∀ i, A (t i) ∈ K.vertices) ∧
      ∀ i : Fin (n + 1), ({A (t i.castSucc), A (t i.succ)} : Finset E) ∈ K.faces := by
  classical
  have hfinite : (A ⁻¹' K.vertices ∩ Icc l u).Finite :=
    ((K.finite_vertices_of_finite_faces hK).preimage hinj.injOn).subset inter_subset_left
  let T := hfinite.toFinset
  have hT : (T : Set ℝ) ⊆ Icc l u := fun _ hx => (hfinite.mem_toFinset.mp hx).2
  have hlT : l ∈ T := hfinite.mem_toFinset.mpr ⟨hl, le_rfl, hlu.le⟩
  have huT : u ∈ T := hfinite.mem_toFinset.mpr ⟨hu, hlu.le, le_rfl⟩
  obtain ⟨n, t, ht, ht0, ht1, htrange, hgap⟩ := T.exists_ordered_partition hlu hT hlT huT
  have htmem (i : Fin (n + 2)) : t i ∈ T := htrange.subset (mem_range_self i)
  have hvertices (i : Fin (n + 2)) : A (t i) ∈ K.vertices :=
    (hfinite.mem_toFinset.mp (htmem i)).1
  refine ⟨n, t, ht, ht0, ht1, hvertices, fun i => ?_⟩
  have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
  have hlocal : Icc (t i.castSucc) (t i.succ) ⊆ Icc l u := fun x hx =>
    ⟨(hT (htmem _)).1.trans hx.1, hx.2.trans (hT (htmem _)).2⟩
  have hclosed : A '' Icc (t i.castSucc) (t i.succ) =
      segment ℝ (A (t i.castSucc)) (A (t i.succ)) := by
    rw [← segment_eq_Icc hlt.le]
    exact image_segment ℝ A.toAffineMap _ _
  have hopen : A '' Ioo (t i.castSucc) (t i.succ) =
      openSegment ℝ (A (t i.castSucc)) (A (t i.succ)) := by
    rw [← openSegment_eq_Ioo hlt]
    exact image_openSegment ℝ A.toAffineMap _ _
  apply K.pair_mem_faces_of_segment_avoids_vertices hK hdim (hvertices _) (hvertices _)
  · rw [← hclosed]
    rintro _ ⟨x, hx, rfl⟩
    exact hA (hlocal hx)
  · apply disjoint_left.mpr
    intro x hx hxv
    obtain ⟨y, hy, rfl⟩ := hopen.symm ▸ hx
    exact disjoint_left.mp (hgap i) hy
      (hfinite.mem_toFinset.mpr ⟨hxv, hlocal ⟨hy.1.le, hy.2.le⟩⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GraphWalkPaths
section
/-!
# Actual paths realizing finite graph walks

An assigned path on each directed edge gives an actual path for every
walk. Appending walks preserves its based path class, and a closed
walk shorter than a simple cycle cancels when reverse edges use
reverse paths. These are the literal path operations in Stallings,
section 2.A.2, p. 11, reconstructed in Dehn derivation 024, section 3.
-/

set_option autoImplicit false

namespace SimpleGraph.Walk

variable {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}
  (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))

/-- Realize the original finite walk by its actual directed-edge
paths, retaining both endpoint values. See Dehn 024, section 3. -/
noncomputable def realizePath : {u v : V} → G.Walk u v → _root_.Path (a u) (a v)
  | _, _, .nil => Path.refl _
  | _, _, .cons h p => (edge h).trans (realizePath p)

/-- The realization of an appended walk has exactly the concatenated
based path class. See Stallings p. 11 and Dehn 024, section 3. -/
theorem realizePath_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Path.Homotopic.Quotient.mk (realizePath a edge (p.append q)) =
      (Path.Homotopic.Quotient.mk (realizePath a edge p)).trans
        (Path.Homotopic.Quotient.mk (realizePath a edge q)) := by
  induction p with
  | nil =>
    simp only [nil_append, realizePath, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans]
  | cons h p ih =>
    change (Path.Homotopic.Quotient.mk (edge h)).trans
        (Path.Homotopic.Quotient.mk (realizePath a edge (p.append q))) =
      ((Path.Homotopic.Quotient.mk (edge h)).trans
        (Path.Homotopic.Quotient.mk (realizePath a edge p))).trans
        (Path.Homotopic.Quotient.mk (realizePath a edge q))
    rw [ih, Path.Homotopic.Quotient.trans_assoc]

/-- Empty loops and two-edge reversals have the constant based class;
a one-edge loop is impossible in a simple graph. This uses only the
actual reversal identity for edge paths. See Dehn 024, section 3. -/
theorem realizePath_short_closed
    (hreverse : ∀ {u v : V} (h : G.Adj u v), (edge h.symm).Homotopic (edge h).symm)
    {v : V} (p : G.Walk v v) (hp : p.length < 3) :
    Path.Homotopic.Quotient.mk (realizePath a edge p) =
      Path.Homotopic.Quotient.refl (a v) := by
  cases p with
  | nil => rfl
  | cons h p =>
    cases p with
    | nil => exact (G.loopless.irrefl _ h).elim
    | cons k p =>
      cases p with
      | nil =>
        have hr : Path.Homotopic.Quotient.mk (edge k) =
            (Path.Homotopic.Quotient.mk (edge h)).symm :=
          Path.Homotopic.Quotient.eq.mpr (hreverse h)
        simp only [realizePath, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
          hr, Path.Homotopic.Quotient.trans_symm]
      | cons l p => simp only [length_cons] at hp; omega

end SimpleGraph.Walk
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.WhiskeredLoopSplit
section
/-!
# Based class of a literal closed-subwalk split

The retained whisker reaches the actual current vertex. Splitting
off a closed middle path gives two loops at the original basepoint,
in Mathlib's reversed multiplication order. See Stallings, section
2.A.2, p. 11, and Dehn derivation 024, section 3.
-/

set_option autoImplicit false

namespace Path

variable {X : Type*} [TopologicalSpace X] {b v w : X}

/-- The class at the original basepoint obtained using the actual
path to the loop basepoint. See Dehn 024, section 3. -/
noncomputable def whiskeredLoopClass (p : Path b v) (q : Path v v) :
    FundamentalGroup X b :=
  FundamentalGroup.fromPath (Homotopic.Quotient.mk ((p.trans q).trans p.symm))

/-- A constant middle loop gives the identity at the original
basepoint, for every actual whisker. See Dehn 024, section 3. -/
theorem whiskeredLoopClass_refl (p : Path b v) :
    p.whiskeredLoopClass (Path.refl v) = 1 := by
  change FundamentalGroup.fromPath (((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.refl v)).trans
    (Homotopic.Quotient.mk p).symm) = 1
  rw [Homotopic.Quotient.trans_refl, Homotopic.Quotient.trans_symm]
  rfl

/-- The actual closed-middle-path split, with both factors still
based at the original point. Multiplication reverses geometric
concatenation order. See Stallings p. 11 and Dehn 024, section 3. -/
theorem whiskeredLoopClass_split (p : Path b v) (a : Path v w)
    (q : Path w w) (c : Path w v) :
    p.whiskeredLoopClass ((a.trans q).trans c) =
      p.whiskeredLoopClass (a.trans c) * (p.trans a).whiskeredLoopClass q := by
  simp only [whiskeredLoopClass, FundamentalGroup.mul_def, Path.trans_symm,
    Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
    Homotopic.Quotient.trans_assoc]
  rw [← Homotopic.Quotient.trans_assoc
      (Homotopic.Quotient.mk p).symm (Homotopic.Quotient.mk p),
    Homotopic.Quotient.symm_trans, Homotopic.Quotient.refl_trans,
    ← Homotopic.Quotient.trans_assoc
      (Homotopic.Quotient.mk a).symm (Homotopic.Quotient.mk a),
    Homotopic.Quotient.symm_trans, Homotopic.Quotient.refl_trans]

/-- If the original closed walk is excluded, one of the two actual
shorter loops remains excluded with its retained whisker. This step
needs only subgroup closure. See Dehn 024, section 3. -/
theorem whiskeredLoopClass_split_excluded
    (J : Subgroup (FundamentalGroup X b)) (p : Path b v) (a : Path v w)
    (q : Path w w) (c : Path w v)
    (h : p.whiskeredLoopClass ((a.trans q).trans c) ∉ J) :
    (p.trans a).whiskeredLoopClass q ∉ J ∨ p.whiskeredLoopClass (a.trans c) ∉ J := by
  classical
  by_cases hq : (p.trans a).whiskeredLoopClass q ∈ J
  · right
    intro hc
    apply h
    rw [whiskeredLoopClass_split]
    exact J.mul_mem hc hq
  · exact Or.inl hq

end Path
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GraphCycleExclusion
section
/-!
# An actual simple cycle outside the original based subgroup

Strict induction on the given walk's length retains an actual
whisker to its current vertex. A repeated tail vertex splits off
a nonempty shorter closed walk. At least one shorter factor stays
outside the original subgroup. See Stallings, section 2.A.2, p. 11,
and Dehn derivation 024, section 3.
-/

set_option autoImplicit false

namespace SimpleGraph.Walk

variable {V X : Type*} [TopologicalSpace X] {G : SimpleGraph V}

/-- A closed realized graph walk outside a subgroup produces an
actual simple cycle with an actual whisker from the same basepoint.
Every path remains in the original target space. This selection
uses only subgroup closure; normality is not needed until later
transport. See Stallings p. 11 and Dehn 024, section 3. -/
theorem exists_excluded_realized_cycle (a : V → X)
    (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (hreverse : ∀ {u v : V} (h : G.Adj u v), (edge h.symm).Homotopic (edge h).symm)
    {b : X} (J : Subgroup (FundamentalGroup X b))
    {v : V} (w : G.Walk v v) (p : _root_.Path b (a v))
    (houtside : p.whiskeredLoopClass (realizePath a edge w) ∉ J) :
    ∃ (u : V) (c : G.Walk u u) (q : _root_.Path b (a u)),
      c.IsCycle ∧ q.whiskeredLoopClass (realizePath a edge c) ∉ J := by
  classical
  have main : ∀ (n : ℕ) (v : V) (w : G.Walk v v), w.length = n →
      ∀ p : _root_.Path b (a v), p.whiskeredLoopClass (realizePath a edge w) ∉ J →
        ∃ (u : V) (c : G.Walk u u) (q : _root_.Path b (a u)),
          c.IsCycle ∧ q.whiskeredLoopClass (realizePath a edge c) ∉ J := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v w hn p hw
      by_cases hshort : w.length < 3
      · exfalso
        apply hw
        change FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk p).trans
          (Path.Homotopic.Quotient.mk (realizePath a edge w))).trans
          (Path.Homotopic.Quotient.mk p).symm) ∈ J
        rw [realizePath_short_closed a edge hreverse w hshort,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
        exact J.one_mem
      by_cases hcycle : w.IsCycle
      · exact ⟨v, w, p, hcycle, hw⟩
      cases w with
      | nil => simp only [length_nil] at hshort; omega
      | cons h t =>
        have ht : ¬t.IsPath := by
          intro ht
          apply hcycle
          apply isCycle_iff_isPath_tail_and_le_length.mpr
          refine ⟨?_, by omega⟩
          rw [tail_cons]
          exact (isPath_copy t _ _).mpr ht
        have hclosed : ∃ (u : V) (q : G.Walk u u), q.IsSubwalk t ∧ ¬q.Nil := by
          by_contra hnone
          apply ht
          apply isPath_iff_isSubwalk_imp_nil.mpr
          intro u q hq
          by_contra hnonempty
          exact hnone ⟨u, q, hq, hnonempty⟩
        obtain ⟨u, q, ⟨left, right, heq⟩, hq⟩ := hclosed
        subst t
        let first := cons h left
        have hqn : q.length < n := by
          simp only [length_cons, length_append] at hn
          omega
        have hremaining : (first.append right).length < n := by
          have hpositive := not_nil_iff_lt_length.mp hq
          simp only [length_cons, length_append] at hn
          dsimp [first]
          simp only [length_append]
          omega
        change p.whiskeredLoopClass
          (realizePath a edge ((first.append q).append right)) ∉ J at hw
        have hsplit : p.whiskeredLoopClass
            (((realizePath a edge first).trans (realizePath a edge q)).trans
              (realizePath a edge right)) ∉ J := by
          simpa only [Path.whiskeredLoopClass, Path.Homotopic.Quotient.mk_trans,
            realizePath_append] using hw
        rcases Path.whiskeredLoopClass_split_excluded J p
            (realizePath a edge first) (realizePath a edge q)
            (realizePath a edge right) hsplit with hqout | hremainingout
        · exact ih q.length hqn u q rfl (p.trans (realizePath a edge first)) hqout
        · apply ih (first.append right).length hremaining v (first.append right) rfl p
          simpa only [Path.whiskeredLoopClass, Path.Homotopic.Quotient.mk_trans,
            realizePath_append] using hremainingout
  exact main w.length v w rfl p houtside

end SimpleGraph.Walk
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexSubtypePaths
section
/-!
# Based path homotopies inside convex subsets

Straight segments and pointwise affine homotopies remain
inside their certified convex regions. Finite path families
that factor through one common point telescope with the
original endpoints fixed. These are the path calculations
for Hamilton's puncture end, p. 66; see M76 derivation270.
-/

set_option autoImplicit false

open Set
open scoped unitInterval

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual straight segment as a path in a prescribed
subtype, using its full segment inclusion. See derivation270. -/
noncomputable def segmentIn (s : Set E) (a b : s)
    (hseg : segment ℝ (a : E) (b : E) ⊆ s) : Path a b where
  toFun t := ⟨Path.segment (a : E) (b : E) t,
    hseg (by rw [← Path.range_segment]; exact mem_range_self _)⟩
  continuous_toFun := (Path.segment (a : E) (b : E)).continuous.subtype_mk _
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

/-- Forgetting the subtype from the certified segment
retains the literal real segment value. See derivation270. -/
theorem segmentIn_apply (s : Set E) (a b : s)
    (hseg : segment ℝ (a : E) (b : E) ⊆ s) (t : unitInterval) :
    (segmentIn s a b hseg t : E) = AffineMap.lineMap (a : E) (b : E) (t : ℝ) := rfl

/-- Two actual paths lying in one convex subset are
homotopic with both original endpoints fixed, in any
ambient subtype containing that convex subset.
See Hamilton p. 66 and M76 derivation270. -/
theorem homotopic_of_convex_range {U s : Set E} (hs : Convex ℝ s) (hsub : s ⊆ U)
    {a b : U} (p q : Path a b)
    (hp : ∀ t, (p t : E) ∈ s) (hq : ∀ t, (q t : E) ∈ s) : p.Homotopic q := by
  refine ⟨{
    toFun := fun z => ⟨AffineMap.lineMap (p z.2 : E) (q z.2 : E) (z.1 : ℝ),
      hsub (hs.lineMap_mem (hp z.2) (hq z.2) z.1.property)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · apply Continuous.subtype_mk
    dsimp [AffineMap.lineMap_apply]
    fun_prop
  · intro t
    apply Subtype.ext
    simp
  · intro t
    apply Subtype.ext
    simp
  · intro t x hx
    rcases hx with rfl | rfl <;> apply Subtype.ext <;> simp

/-- The certified straight segment lies in every convex
region containing its endpoints, independently of the
larger subtype in which it is regarded as a path.
See M76 derivation270. -/
theorem segmentIn_mem_convex {U s : Set E} (hs : Convex ℝ s)
    (a b : U) (hseg : segment ℝ (a : E) (b : E) ⊆ U)
    (ha : (a : E) ∈ s) (hb : (b : E) ∈ s) (t : unitInterval) :
    (segmentIn U a b hseg t : E) ∈ s :=
  hs.lineMap_mem ha hb t.property

end Path

namespace Path.Homotopic

/-- A finite family whose actual path classes factor
through one common point telescopes to the endpoint
factorization. This retains based homotopy throughout.
See Hamilton p. 66 and M76 derivation270. -/
theorem concat_radial {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin (n + 1) → X) (y : X)
    (r : (i : Fin (n + 1)) → Path y (a i))
    (p : (i : Fin n) → Path (a i.castSucc) (a i.succ))
    (hp : ∀ i, (p i).Homotopic ((r i.castSucc).symm.trans (r i.succ))) :
    (Path.concat a p).Homotopic ((r 0).symm.trans (r (Fin.last n))) := by
  induction n with
  | zero =>
    simpa only [Path.concat_zero, Fin.reduceLast] using (symm_trans (r 0)).symm
  | succ n ih =>
    rw [Path.concat_succ]
    have h := (ih (a ∘ Fin.castSucc) (fun i => r i.castSucc)
      (fun i => p i.castSucc) (fun i => hp i.castSucc)).hcomp (hp (Fin.last n))
    refine h.trans ?_
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (r (Fin.last n).castSucc)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
    rfl

end Path.Homotopic
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.GeometricWalkPaths
section
/-!
# The original geometric graph supplies its own edge paths

Each actual two-vertex face gives its literal straight segment in
the unchanged complex carrier. Reverse edges reverse those paths.
Thus the based cycle selection uses paths entirely inside the
original finite rim image. See Stallings, section 2.A.2, p. 11,
and Dehn derivation 024, sections 2--3.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- The actual directed edge is its whole straight segment in the
original complex carrier. See Dehn 024, section 2. -/
noncomputable def geometricEdgePath {u v : K.vertices}
    (h : K.vertexAbstractComplex.edgeGraph.Adj u v) :
    Path (⟨u, K.vertices_subset_space u.property⟩ : K.space)
      ⟨v, K.vertices_subset_space v.property⟩ :=
  Path.segmentIn K.space _ _ (by
    have hface := h.2
    change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
      at hface
    have he : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using hface
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using
      K.convexHull_subset_space he)

/-- Reversing the original geometric edge reverses its actual
subtype-valued path pointwise. See Dehn 024, section 2. -/
theorem geometricEdgePath_symm {u v : K.vertices}
    (h : K.vertexAbstractComplex.edgeGraph.Adj u v) :
    K.geometricEdgePath h.symm = (K.geometricEdgePath h).symm := by
  ext t
  change Path.segment (v : E) (u : E) t = (Path.segment (u : E) (v : E)).symm t
  exact congrArg (fun p : Path (v : E) (u : E) => p t)
    (Path.segment_symm (u : E) (v : E)).symm

/-- Realize a walk using precisely the original straight edges.
The whole path takes values in the unchanged geometric carrier.
See Stallings p. 11 and Dehn 024, section 2. -/
noncomputable def geometricWalkPath {u v : K.vertices}
    (w : K.vertexAbstractComplex.edgeGraph.Walk u v) :
    Path (⟨u, K.vertices_subset_space u.property⟩ : K.space)
      ⟨v, K.vertices_subset_space v.property⟩ :=
  w.realizePath (fun x : K.vertices => (⟨x, K.vertices_subset_space x.property⟩ : K.space))
    (fun h => K.geometricEdgePath h)

/-- An excluded original geometric walk yields a simple cycle
and a retained actual whisker inside the same carrier. All edge
path data are constructed from original faces here.
See Stallings p. 11 and Dehn 024, section 3. -/
theorem exists_excluded_geometric_cycle {b : K.space}
    (J : Subgroup (FundamentalGroup K.space b)) {v : K.vertices}
    (w : K.vertexAbstractComplex.edgeGraph.Walk v v)
    (p : Path b (⟨v, K.vertices_subset_space v.property⟩ : K.space))
    (houtside : p.whiskeredLoopClass (K.geometricWalkPath w) ∉ J) :
    ∃ (u : K.vertices) (c : K.vertexAbstractComplex.edgeGraph.Walk u u)
      (q : Path b (⟨u, K.vertices_subset_space u.property⟩ : K.space)),
      c.IsCycle ∧ q.whiskeredLoopClass (K.geometricWalkPath c) ∉ J := by
  apply SimpleGraph.Walk.exists_excluded_realized_cycle
    (fun x : K.vertices => (⟨x, K.vertices_subset_space x.property⟩ : K.space))
    (fun h => K.geometricEdgePath h) ?_ J w p houtside
  intro u v h
  rw [K.geometricEdgePath_symm h]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GraphWalkConcatenation
section
/-!
# Concatenate the original finite sequence of graph walks

The same dependent left fold as Path.concat retains every endpoint
label. Its realized based path class is the concatenation of the
actual step paths. See Stallings, section 2.A.2, p. 11, and Dehn
derivation 024, section 2, for the subdivided original rim intervals.
-/

set_option autoImplicit false

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {n : ℕ}

/-- Concatenate a literal finite sequence of walks with the given
matching endpoint labels. See Dehn 024, section 2. -/
def concatSequence (p : Fin (n + 1) → V)
    (w : (i : Fin n) → G.Walk (p i.castSucc) (p i.succ)) :
    G.Walk (p 0) (p (Fin.last n)) :=
  Fin.dfoldl n (fun i => G.Walk (p 0) (p i)) (fun i ih => ih.append (w i)) .nil

/-- The empty actual sequence is the empty walk at its retained
first vertex. See Dehn 024, section 2. -/
theorem concatSequence_zero (p : Fin 1 → V)
    (w : (i : Fin 0) → G.Walk (p i.castSucc) (p i.succ)) :
    concatSequence p w = .nil := by
  rw [concatSequence, Fin.dfoldl_zero]

/-- Appending the last actual interval gives the same literal
finite walk sequence. See Dehn 024, section 2. -/
theorem concatSequence_succ (p : Fin (n + 2) → V)
    (w : (i : Fin (n + 1)) → G.Walk (p i.castSucc) (p i.succ)) :
    concatSequence p w =
      (concatSequence (p ∘ Fin.castSucc) (fun i => w i.castSucc)).append (w (Fin.last n)) := by
  rw [concatSequence, Fin.dfoldl_succ_last]
  rfl

/-- Realizing the actual walk sequence gives the class of the
corresponding finite path concatenation, with both endpoint
labels unchanged. See Dehn 024, section 2. -/
theorem realizePath_concatSequence {X : Type*} [TopologicalSpace X]
    (a : V → X) (edge : ∀ {u v : V}, G.Adj u v → _root_.Path (a u) (a v))
    (p : Fin (n + 1) → V)
    (w : (i : Fin n) → G.Walk (p i.castSucc) (p i.succ)) :
    Path.Homotopic.Quotient.mk (realizePath a edge (concatSequence p w)) =
      Path.Homotopic.Quotient.mk
        (_root_.Path.concat (a ∘ p) (fun i => realizePath a edge (w i))) := by
  induction n with
  | zero => rw [concatSequence_zero, Path.concat_zero]; rfl
  | succ n ih =>
    erw [concatSequence_succ,
      realizePath_append a edge
        (concatSequence (p ∘ Fin.castSucc) (fun i => w i.castSucc)) (w (Fin.last n)),
      Path.concat_succ,
      Path.Homotopic.Quotient.mk_trans, ih]
    rfl

end SimpleGraph.Walk
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Affine.Mathlib.AffineGraphWalkPaths
section
/-!
# The actual affine rim interval is an original geometric walk

Split each nonconstant affine interval at the original graph vertices
and concatenate its actual directed edges. Both paths remain in the
same full affine segment, so the comparison fixes their endpoints in
the original carrier. A constant interval gives the empty walk.
See Stallings, section 2.A.2, p. 11, and Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

private theorem concat_range_subset {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p : Fin (n + 1) → X)
    (F : (i : Fin n) → Path (p i.castSucc) (p i.succ)) {S : Set X}
    (hzero : p 0 ∈ S) (hF : ∀ i, range (F i) ⊆ S) :
    range (Path.concat p F) ⊆ S := by
  induction n with
  | zero =>
    rw [Path.concat_zero, Path.refl_range]
    exact singleton_subset_iff.mpr hzero
  | succ n ih =>
    erw [Path.concat_succ, Path.trans_range]
    exact union_subset
      (ih (p ∘ Fin.castSucc) (fun i => F i.castSucc) hzero (fun i => hF i.castSucc))
      (hF (Fin.last n))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- An original affine interval in a finite graph gives an actual
walk with the same endpoint-fixed path class. The comparison stays
in that entire affine segment, including the constant case.
See Stallings p. 11 and Dehn 024, section 2. -/
theorem exists_geometric_walk_homotopic_of_affine
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (A : ℝ →ᴬ[ℝ] E) {l u : ℝ} (hlu : l < u)
    (hA : MapsTo A (Icc l u) K.space)
    {a b : K.vertices} (ha : (a : E) = A l) (hb : (b : E) = A u)
    (p : Path (⟨a, K.vertices_subset_space a.property⟩ : K.space)
      ⟨b, K.vertices_subset_space b.property⟩)
    (hp : ∀ z, (p z : E) ∈ segment ℝ (A l) (A u)) :
    ∃ w : K.vertexAbstractComplex.edgeGraph.Walk a b,
      (K.geometricWalkPath w).Homotopic p := by
  have himage : A '' Icc l u = segment ℝ (A l) (A u) := by
    rw [← segment_eq_Icc hlu.le]
    exact image_segment ℝ A.toAffineMap _ _
  have hseg : segment ℝ (A l) (A u) ⊆ K.space := by
    rw [← himage]
    exact image_subset_iff.mpr hA
  rcases A.injective_or_const_real with hinj | hconst
  · obtain ⟨n, t, ht, ht0, ht1, hvertices, hfaces⟩ :=
      K.exists_affine_graph_partition hK hdim A hinj hlu hA
        (ha ▸ a.property) (hb ▸ b.property)
    let r : Fin (n + 2) → K.vertices := fun i => ⟨A (t i), hvertices i⟩
    have hr0 : r 0 = a := Subtype.ext ((congrArg A ht0).trans ha.symm)
    have hr1 : r (Fin.last (n + 1)) = b :=
      Subtype.ext ((congrArg A ht1).trans hb.symm)
    subst a
    subst b
    have hparam (i : Fin (n + 2)) : t i ∈ Icc l u := by
      constructor
      · rw [← ht0]
        exact ht.monotone (Fin.zero_le i)
      · rw [← ht1]
        exact ht.monotone (Fin.le_last i)
    have hr (i : Fin (n + 2)) : (r i : E) ∈ segment ℝ (A l) (A u) :=
      himage.subset (mem_image_of_mem A (hparam i))
    have hedge (i : Fin (n + 1)) :
        K.vertexAbstractComplex.edgeGraph.Adj (r i.castSucc) (r i.succ) := by
      constructor
      · intro he
        exact (ne_of_lt (ht Fin.castSucc_lt_succ)) (hinj (congrArg Subtype.val he))
      · change ({r i.castSucc, r i.succ} : Finset K.vertices).map
          (Function.Embedding.subtype _) ∈ K.faces
        simpa only [r, Finset.map_insert, Finset.map_singleton,
          Function.Embedding.coe_subtype] using hfaces i
    let w : (i : Fin (n + 1)) →
        K.vertexAbstractComplex.edgeGraph.Walk (r i.castSucc) (r i.succ) :=
      fun i => .cons (hedge i) .nil
    let j : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
    have hstep (i : Fin (n + 1)) : range (K.geometricWalkPath (w i)) ⊆
        Subtype.val ⁻¹' segment ℝ (A l) (A u) := by
      change range ((K.geometricEdgePath (hedge i)).trans (Path.refl (j (r i.succ)))) ⊆ _
      rw [Path.trans_range, Path.refl_range]
      refine union_subset ?_ (singleton_subset_iff.mpr (hr i.succ))
      rintro _ ⟨z, rfl⟩
      exact (convex_segment (A l) (A u)).lineMap_mem (hr i.castSucc) (hr i.succ) z.property
    have hconcat := concat_range_subset (j ∘ r)
      (fun i => K.geometricWalkPath (w i)) (hr 0) hstep
    refine ⟨SimpleGraph.Walk.concatSequence r w, ?_⟩
    have hreal : (K.geometricWalkPath (SimpleGraph.Walk.concatSequence r w)).Homotopic
        (Path.concat (j ∘ r) (fun i => K.geometricWalkPath (w i))) :=
      Path.Homotopic.Quotient.eq.mp
        (SimpleGraph.Walk.realizePath_concatSequence j (fun h => K.geometricEdgePath h) r w)
    exact hreal.trans (Path.homotopic_of_convex_range (convex_segment _ _) hseg
      _ p (fun z => hconcat (mem_range_self z)) hp)
  · have hab : a = b := Subtype.ext
      (ha.trans ((hconst l).trans ((hconst u).symm.trans hb.symm)))
    subst b
    refine ⟨.nil, ?_⟩
    apply Path.homotopic_of_convex_range (convex_segment _ _) hseg _ p _ hp
    intro z
    change (a : E) ∈ segment ℝ (A l) (A u)
    rw [ha]
    exact left_mem_segment ℝ _ _

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.PartitionedGraphWalkPaths
section
/-!
# Join the actual affine pieces of the original rim map

The original scalar partition retains all of its breakpoint images
as graph vertices. Each full affine piece supplies its own walk,
including collapsed pieces. Their concatenation is homotopic to the
literal original interval map with both endpoint values fixed.
See Stallings, section 2.A.2, p. 11, and Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set
open scoped unitInterval

namespace Path

variable {E : Type*} [TopologicalSpace E]

/-- Regard the exact continuous interval formula as a path in its
given carrier, retaining its two literal endpoint values.
See Dehn 024, section 2. -/
def intervalIn (s : Set E) (f : ℝ → E)
    (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hm : MapsTo f (Icc (0 : ℝ) 1) s) :
    Path (⟨f 0, hm ⟨le_rfl, zero_le_one⟩⟩ : s)
      ⟨f 1, hm ⟨zero_le_one, le_rfl⟩⟩ where
  toFun t := ⟨f t, hm t.property⟩
  continuous_toFun :=
    (hc.comp_continuous continuous_subtype_val (fun t => t.property)).subtype_mk _
  source' := rfl
  target' := rfl

end Path

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

private theorem geometricWalkPath_copy {a b c d : K.vertices}
    (w : K.vertexAbstractComplex.edgeGraph.Walk a b) (ha : a = c) (hb : b = d) :
    K.geometricWalkPath (w.copy ha hb) =
      (K.geometricWalkPath w).cast
        (congrArg (fun x : K.vertices =>
          (⟨x, K.vertices_subset_space x.property⟩ : K.space)) ha.symm)
        (congrArg (fun x : K.vertices =>
          (⟨x, K.vertices_subset_space x.property⟩ : K.space)) hb.symm) := by
  subst c
  subst d
  rfl

/-- Concatenating the walks produced by the actual original affine
pieces retains the entire based interval path class. Every break
image is an original graph vertex; no injectivity of the full map
is required. See Stallings p. 11 and Dehn 024, section 2. -/
theorem exists_partitioned_geometric_walk
    (hK : K.faces.Finite) (hdim : ∀ s ∈ K.faces, s.card ≤ 2)
    (f : ℝ → E) (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hm : MapsTo f (Icc (0 : ℝ) 1) K.space)
    (hzero : f 0 ∈ K.vertices) (hone : f 1 ∈ K.vertices)
    {n : ℕ} (t : Fin (n + 2) → ℝ) (ht : StrictMono t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (n + 1)) = 1)
    (hv : ∀ i, f (t i) ∈ K.vertices)
    (hformula : ∀ i : Fin (n + 1), ∃ A : ℝ →ᴬ[ℝ] E,
      EqOn f A (Icc (t i.castSucc) (t i.succ))) :
    ∃ w : K.vertexAbstractComplex.edgeGraph.Walk ⟨f 0, hzero⟩ ⟨f 1, hone⟩,
      (K.geometricWalkPath w).Homotopic (Path.intervalIn K.space f hc hm) := by
  classical
  have hparam (i : Fin (n + 2)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le i)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last i)
  let τ : Fin (n + 2) → unitInterval := fun i => ⟨t i, hparam i⟩
  let r : Fin (n + 2) → K.vertices := fun i => ⟨f (t i), hv i⟩
  let j : K.vertices → K.space := fun x => ⟨x, K.vertices_subset_space x.property⟩
  let p := Path.intervalIn K.space f hc hm
  have hpiece (i : Fin (n + 1)) :
      ∃ w : K.vertexAbstractComplex.edgeGraph.Walk (r i.castSucc) (r i.succ),
        (K.geometricWalkPath w).Homotopic (p.subpath (τ i.castSucc) (τ i.succ)) := by
    obtain ⟨A, hA⟩ := hformula i
    have hlt : t i.castSucc < t i.succ := ht Fin.castSucc_lt_succ
    have hlocal : Icc (t i.castSucc) (t i.succ) ⊆ Icc (0 : ℝ) 1 := fun x hx =>
      ⟨(hparam _).1.trans hx.1, hx.2.trans (hparam _).2⟩
    have hAm : MapsTo A (Icc (t i.castSucc) (t i.succ)) K.space := fun x hx =>
      hA hx ▸ hm (hlocal hx)
    apply K.exists_geometric_walk_homotopic_of_affine hK hdim A hlt hAm
      (a := r i.castSucc) (b := r i.succ)
      (hA (left_mem_Icc.mpr hlt.le)) (hA (right_mem_Icc.mpr hlt.le))
      (p.subpath (τ i.castSucc) (τ i.succ))
    intro z
    have hz : ((Icc.convexComb (τ i.castSucc) (τ i.succ) z : unitInterval) : ℝ) ∈
        Icc (t i.castSucc) (t i.succ) :=
      (convex_Icc (t i.castSucc) (t i.succ))
        (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)
        (sub_nonneg.mpr z.property.2) z.property.1 (sub_add_cancel _ _)
    change f (Icc.convexComb (τ i.castSucc) (τ i.succ) z : ℝ) ∈ _
    rw [hA hz]
    have himage := image_segment ℝ A.toAffineMap (t i.castSucc) (t i.succ)
    rw [segment_eq_Icc hlt.le] at himage
    exact himage.subset (mem_image_of_mem A hz)
  choose w hw using hpiece
  let W := SimpleGraph.Walk.concatSequence r w
  have hreal : (K.geometricWalkPath W).Homotopic
      (Path.concat (j ∘ r) (fun i => K.geometricWalkPath (w i))) :=
    Path.Homotopic.Quotient.eq.mp
      (SimpleGraph.Walk.realizePath_concatSequence j (fun h => K.geometricEdgePath h) r w)
  have hsteps := Path.Homotopic.concat_hcomp (p ∘ τ)
    (fun i => K.geometricWalkPath (w i))
    (fun i => p.subpath (τ i.castSucc) (τ i.succ)) hw
  have hjoined : (K.geometricWalkPath W).Homotopic
      (p.subpath (τ 0) (τ (Fin.last (n + 1)))) :=
    hreal.trans (hsteps.trans (Path.Homotopic.concat_subpath p τ))
  have hr0 : r 0 = ⟨f 0, hzero⟩ := Subtype.ext (congrArg f ht0)
  have hr1 : r (Fin.last (n + 1)) = ⟨f 1, hone⟩ := Subtype.ext (congrArg f ht1)
  refine ⟨W.copy hr0 hr1, ?_⟩
  rw [K.geometricWalkPath_copy W hr0 hr1]
  have hfinal := hjoined.pathCast (congrArg j hr0.symm) (congrArg j hr1.symm)
  have heq : (p.subpath (τ 0) (τ (Fin.last (n + 1)))).cast
      (congrArg j hr0.symm) (congrArg j hr1.symm) = p := by
    apply Path.ext
    funext z
    change p (Icc.convexComb (τ 0) (τ (Fin.last (n + 1))) z) = p z
    have hτ0 : τ 0 = 0 := Subtype.ext ht0
    have hτ1 : τ (Fin.last (n + 1)) = 1 := Subtype.ext ht1
    rw [hτ0, hτ1]
    simp
  erw [heq] at hfinal
  exact hfinal

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.FinitePLIntervalImageGraph
section
/-!
# The exact finite graph image of a possibly singular PL interval

The image triangulation retains the original one-dimensional face
bound even when intervals collapse or overlap. A genuine subdivision
then inserts every prescribed image point, including the basepoint
and original break values, without changing the carrier. See
Stallings, section 2.A.2, p. 11, and Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The whole actual PL interval image is a finite graph carrier
with all prescribed image points as vertices. Constant pieces and
repeated image values are allowed. See Dehn 024, section 2. -/
theorem FinitePiecewiseAffineOn.exists_interval_image_graph
    {f : ℝ → E} (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (P : Finset E) (hP : (P : Set E) ⊆ f '' Icc (0 : ℝ) 1) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = f '' Icc (0 : ℝ) 1 ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧ (P : Set E) ⊆ K.vertices := by
  classical
  obtain ⟨L, hL, hLI, hfL⟩ := hf
  have hdim (s : Finset ℝ) (hs : s ∈ L.faces) : s.card ≤ 2 := by
    have h := (L.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_self, Nat.reduceAdd] using h
  obtain ⟨J, hJ, hJs, hfaces⟩ := hfL.exists_finite_triangulation_image hL
  have himage : J.space = f '' Icc (0 : ℝ) 1 := hJs.trans (congrArg (f '' ·) hLI)
  have hJdim (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ 2 := by
    obtain ⟨t, ht, _, hcard⟩ := hfaces s hs
    exact hcard.trans (hdim t ht)
  obtain ⟨K, hK, hKJ, hPK⟩ := J.exists_finite_subdivision_with_vertices hJ P
    (fun x hx => himage.symm ▸ hP hx)
  refine ⟨K, hK, hKJ.space_eq.trans himage, ?_, hPK⟩
  intro s hs
  obtain ⟨t, ht, hst⟩ := hKJ.face_subset s hs
  have hspan : (s : Set E) ⊆ affineSpan ℝ (t : Set E) :=
    (subset_convexHull ℝ _).trans (hst.trans (convexHull_subset_affineSpan _))
  exact ((K.indep hs).card_le_card_of_subset_affineSpan hspan).trans (hJdim t ht)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLIntervalPartition
section
/-!
# Affine formulas between consecutive interval breakpoints

Vertices of a finite real triangulation separate its affine
formulas into closed subintervals. Apply finite PL composition
to obtain the same partition along affine segments. See Hudson
1969, pp. 15--16 and M76 derivation 138.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite PL function on a real closed interval has finitely
many breakpoints. Every closed subinterval with no breakpoint
in its interior has one continuous affine formula, including at
its endpoints. See Hudson pp. 15--16 and M76 derivation 138. -/
theorem FinitePiecewiseAffineOn.exists_interval_breakpoints {f : ℝ → F} {l u : ℝ}
    (hf : FinitePiecewiseAffineOn f (Icc l u)) (hlu : l ≤ u) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc l u ∧ l ∈ T ∧ u ∈ T ∧
      ∀ x y : ℝ, l ≤ x → y ≤ u → x < y → Disjoint (Ioo x y) (T : Set ℝ) →
        ∃ A : ℝ →ᴬ[ℝ] F, EqOn f A (Icc x y) := by
  classical
  obtain ⟨K, hK, hspace, hfaces⟩ := hf
  let T := hK.toFinset.biUnion id ∪ {l, u}
  have hverts {t : Finset ℝ} (ht : t ∈ K.faces) {v : ℝ} (hv : v ∈ t) : v ∈ T :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, hK.mem_toFinset.mpr ht, hv⟩)
  refine ⟨T, ?_, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hv
      exact hspace ▸ K.subset_space (hK.mem_toFinset.mp ht) hv
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨le_rfl, hlu⟩
      · rw [Finset.mem_singleton.mp hv]
        exact ⟨hlu, le_rfl⟩
  · intro x y hlx hyu hxy hdisj
    have hm : (x + y) / 2 ∈ K.space := by
      rw [hspace]
      constructor <;> linarith
    obtain ⟨t, ht, hmt⟩ := SimplicialComplex.mem_space_iff.mp hm
    have htne := K.nonempty_of_mem_faces ht
    have hmin := Finset.min'_mem t htne
    have hmax := Finset.max'_mem t htne
    have hbounds : convexHull ℝ (t : Set ℝ) ⊆ Icc (t.min' htne) (t.max' htne) :=
      convexHull_min (fun z hz => ⟨Finset.min'_le t z hz, Finset.le_max' t z hz⟩)
        (convex_Icc _ _)
    have hmb := hbounds hmt
    have hleft : t.min' htne ≤ x := by
      by_contra h
      exact Set.disjoint_left.mp hdisj ⟨lt_of_not_ge h, by linarith [hmb.1]⟩ (hverts ht hmin)
    have hright : y ≤ t.max' htne := by
      by_contra h
      exact Set.disjoint_left.mp hdisj ⟨by linarith [hmb.2], lt_of_not_ge h⟩ (hverts ht hmax)
    have hsegment := (convex_convexHull ℝ (t : Set ℝ)).segment_subset
      (subset_convexHull ℝ _ hmin) (subset_convexHull ℝ _ hmax)
    rw [segment_eq_Icc (Finset.min'_le t _ hmax)] at hsegment
    obtain ⟨A, hA⟩ := hfaces t ht
    exact ⟨A, hA.mono (fun z hz => hsegment ⟨hleft.trans hz.1, hz.2.trans hright⟩)⟩

/-- Restricting a finite PL map to an affine segment has finitely
many scalar breakpoints and affine formulas on all consecutive
closed parameter intervals. Constant segments are allowed.
See Hudson pp. 15--16 and M76 derivation 138. -/
theorem FinitePiecewiseAffineOn.exists_affine_segment_breakpoints [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : FinitePiecewiseAffineOn f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x < y → Disjoint (Ioo x y) (T : Set ℝ) →
        ∃ A : ℝ →ᴬ[ℝ] F, EqOn (f ∘ a) A (Icc x y) := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {-(AffineMap.id ℝ ℝ), AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1}
  have hrep : Icc (0 : ℝ) 1 = {t | ∀ B ∈ H, B t ≤ 0} := by
    ext t
    simp [H]
  obtain ⟨K, hK, hspace⟩ := isCompact_Icc.exists_finite_triangulation_of_halfspaces H hrep
  have haf : FinitePiecewiseAffineOn a (Icc (0 : ℝ) 1) :=
    ⟨K, hK, hspace, K.affineOnFaces_affine a⟩
  exact (hf.comp haf ha).exists_interval_breakpoints zero_le_one

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLIntervals
section
/-!
# Finite PL interval pairs and their affine images

Two halfspaces triangulate a closed real interval. Injective
affine maps preserve its full endpoint boundary. See Hudson
1969, pp. 12--19 and M76 derivation 214.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

/-- A nondegenerate closed real interval is a finite PL ball
with its two endpoints as boundary. See M76 derivation 214. -/
theorem isFinitePLBallPair_Icc {a b : ℝ} (hab : a < b) :
    IsFinitePLBallPair ℝ (Icc a b) {a, b} := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {AffineMap.const ℝ ℝ a - AffineMap.id ℝ ℝ,
      AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b}
  have hrep : Icc a b = {x | ∀ A ∈ H, A x ≤ 0} := by
    ext x
    simp [H]
  obtain ⟨K, hK, hKs⟩ := isCompact_Icc.exists_finite_triangulation_of_halfspaces H hrep
  rw [← frontier_Icc hab.le]
  exact isFinitePLBallPair_of_compact_convex isCompact_Icc (convex_Icc a b)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hab) K hK hKs

/-- A nonconstant continuous affine image of a closed real
interval is a finite PL interval with the two actual endpoint
images as boundary. See Hudson pp. 15--19 and derivation 214. -/
theorem isFinitePLBallPair_affine_interval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (f : ℝ →ᴬ[ℝ] E) (hf : InjOn f (Icc a b)) :
    IsFinitePLBallPair ℝ (f '' Icc a b) {f a, f b} := by
  simpa only [image_pair] using (isFinitePLBallPair_Icc hab).affine_image f hf

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLMarkedInterval
section
/-!
# Finite PL interval charts with prescribed endpoint order

Extend the actual two-point affine boundary map from the
standard interval to a finite PL interval pair. Both endpoint
labels are retained exactly. See Hudson 1969, pp. 15--19,
Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite PL interval with two distinct named boundary
points has a standard interval chart sending zero to the
first and one to the second. See Hudson pp. 15--19 and
M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_unitInterval_chart_with_endpoints
    {s : Set E} {a b : E} (hs : IsFinitePLBallPair ℝ s {a, b}) (hab : a ≠ b) :
    ∃ e : Icc (0 : ℝ) 1 ≃ₜ s, e.IsFinitePL ∧
      (e ⟨0, ⟨le_rfl, zero_le_one⟩⟩ : E) = a ∧
      (e ⟨1, ⟨zero_le_one, le_rfl⟩⟩ : E) = b := by
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have hcopy := hI
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ := hcopy
  let J := K.frontierSubcomplex (Icc (0 : ℝ) 1)
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite _ hK
  have hJs : J.space = ({0, 1} : Set ℝ) := by
    rw [K.frontierSubcomplex_space isClosed_Icc (convex_Icc _ _)
      (by rw [interior_Icc]; exact nonempty_Ioo.mpr zero_lt_one) hKI,
      frontier_Icc zero_le_one]
  let f : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap a b
  have hf : FinitePiecewiseAffineOn f ({0, 1} : Set ℝ) :=
    ⟨J, hJ, hJs, J.affineOnFaces_affine f⟩
  have hfinj : InjOn f ({0, 1} : Set ℝ) := (AffineMap.lineMap_injective ℝ hab).injOn
  have himage : f '' ({0, 1} : Set ℝ) = {a, b} := by
    have hzero : f (0 : ℝ) = a := by
      dsimp only [f]
      change AffineMap.lineMap (k := ℝ) a b (0 : ℝ) = a
      exact AffineMap.lineMap_apply_zero a b
    have hone : f (1 : ℝ) = b := by
      dsimp only [f]
      change AffineMap.lineMap (k := ℝ) a b (1 : ℝ) = b
      exact AffineMap.lineMap_apply_one a b
    simp only [image_pair, hzero, hone]
  obtain ⟨F, hF, hFval⟩ := hf.exists_homeomorph_image hfinj
  let d := F.trans (Homeomorph.setCongr himage)
  have hd : d.IsFinitePL := ⟨f, hf, fun x => hFval x⟩
  obtain ⟨e, he, hboundary, _⟩ := hI.exists_extension hs d hd
  refine ⟨e, he, ?_, ?_⟩
  · have h := congrArg Subtype.val (hboundary ⟨0, by simp⟩)
    change (e ⟨0, _⟩ : E) = (F ⟨0, _⟩ : E) at h
    exact h.trans ((hFval ⟨0, by simp⟩).trans (AffineMap.lineMap_apply_zero a b))
  · have h := congrArg Subtype.val (hboundary ⟨1, by simp⟩)
    change (e ⟨1, _⟩ : E) = (F ⟨1, _⟩ : E) at h
    exact h.trans ((hFval ⟨1, by simp⟩).trans (AffineMap.lineMap_apply_one a b))

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CyclicEdgeSums
section
/-!
# Splitting cyclic edge sums

Concatenating two nonempty vertex strings gives two smaller
cycles whose added edges cancel whenever their weights sum
to zero. See Erickson, Simple Polygons, pp. 8--9 and M76
derivation 103.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Fin

variable {E G : Type*} [AddCommMonoid G] {m n : ℕ}

/-- Sum an edge weight around a finite cyclic vertex string,
including the closing edge. See M76 derivation 103. -/
def cyclicEdgeSum (w : E → E → G) (v : Fin n → E) : G :=
  ∑ i, w (v i) (v (finRotate n i))

private theorem rotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt

/-- A cycle with an appended last vertex consists of the forward
path sum and the final closing edge. See M76 derivation 103. -/
theorem cyclicEdgeSum_snoc (w : E → E → G) (u : Fin (n + 1) → E) (z : E) :
    cyclicEdgeSum w (snoc u z) =
      (∑ i, w (u i) (snoc (α := fun _ => E) u z i.succ)) + w z (u 0) := by
  unfold cyclicEdgeSum
  rw [sum_univ_castSucc]
  simp only [rotate_castSucc, snoc_castSucc, finRotate_last, snoc_last, snoc_apply_zero]

/-- The successor of a vertex in the first string follows that
string or reaches the first vertex of the second string.
See M76 derivation 103. -/
theorem append_finRotate_castAdd (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    append u v (finRotate ((m + 1) + (n + 1)) (i.castAdd (n + 1))) =
      snoc (α := fun _ => E) u (v 0) i.succ := by
  have hrot (j : Fin (m + 1)) :
      finRotate ((m + 1) + (n + 1)) (j.castAdd (n + 1)) =
        ⟨j.val + 1, by omega⟩ :=
    finRotate_of_lt (n := (m + 1) + n) (show j.val < (m + 1) + n by omega)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [hrot]
    change append u v (Fin.natAdd (m + 1) 0) =
      snoc (α := fun _ => E) u (v 0) (Fin.last (m + 1))
    rw [append_right, snoc_last]
  · rw [hrot]
    change append u v (j.succ.castAdd (n + 1)) =
      snoc (α := fun _ => E) u (v 0) j.succ.castSucc
    rw [append_left, snoc_castSucc]

/-- The successor of a vertex in the second string follows that
string or closes the cycle at the first vertex of the first string.
See M76 derivation 103. -/
theorem append_finRotate_natAdd (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    append u v (finRotate ((m + 1) + (n + 1)) (Fin.natAdd (m + 1) i)) =
      snoc (α := fun _ => E) v (u 0) i.succ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.natAdd_last]
    change append u v (finRotate (((m + 1) + n) + 1) (Fin.last ((m + 1) + n))) =
      snoc (α := fun _ => E) v (u 0) (Fin.last (n + 1))
    rw [finRotate_last]
    change append u v ((0 : Fin (m + 1)).castAdd (n + 1)) =
      snoc (α := fun _ => E) v (u 0) (Fin.last (n + 1))
    rw [append_left, snoc_last]
  · have hrot : finRotate ((m + 1) + (n + 1)) (Fin.natAdd (m + 1) j.castSucc) =
        Fin.natAdd (m + 1) j.succ :=
      finRotate_of_lt (Nat.add_lt_add_left j.isLt (m + 1))
    rw [hrot]
    change append u v (Fin.natAdd (m + 1) j.succ) =
      snoc (α := fun _ => E) v (u 0) j.succ.castSucc
    rw [append_right, snoc_castSucc]

/-- The cyclic sum of concatenated nonempty strings splits into
the two forward path sums with their original joining edges.
See Erickson pp. 8--9 and M76 derivation 103. -/
theorem cyclicEdgeSum_append (w : E → E → G)
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    cyclicEdgeSum w (append u v) =
      (∑ i, w (u i) (snoc (α := fun _ => E) u (v 0) i.succ)) +
        ∑ i, w (v i) (snoc (α := fun _ => E) v (u 0) i.succ) := by
  unfold cyclicEdgeSum
  rw [sum_univ_add]
  simp only [append_left, append_right, append_finRotate_castAdd, append_finRotate_natAdd]

/-- Adding oppositely cancelling diagonal edges splits one cyclic
edge sum into two cyclic edge sums. Only cancellation of the two
specified edges is required. See Erickson pp. 8--9 and derivation 103. -/
theorem cyclicEdgeSum_append_split (w : E → E → G)
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hcancel : w (u 0) (v 0) + w (v 0) (u 0) = 0) :
    cyclicEdgeSum w (append u v) =
      cyclicEdgeSum w (snoc u (v 0)) + cyclicEdgeSum w (snoc v (u 0)) := by
  rw [cyclicEdgeSum_append, cyclicEdgeSum_snoc, cyclicEdgeSum_snoc,
    add_add_add_comm, add_comm (w (v 0) (u 0)), hcancel, add_zero]

end Fin
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PathEdgeSums
section
/-!
# Directed sums on finite paths

Reversing a finite path negates an antisymmetric edge sum.
Three paths with the same endpoint pair consequently give
an exact identity between their three literal cyclic sums.
This is the shared-arc cancellation used in a polygonal
disk cut. See Erickson, Simple Polygons, pp. 4--9,
Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Fin

variable {E G : Type*} [AddCommGroup G] {m n k : ℕ}

/-- Sum an edge weight along a path with both endpoints
included. A zero-edge path has sum zero. See Erickson
pp. 4--6 and M76 derivation 248. -/
def pathEdgeSum (w : E → E → G) (u : Fin (n + 1) → E) : G :=
  ∑ i : Fin n, w (u i.castSucc) (u i.succ)

/-- Reversing the complete vertex path negates every
antisymmetric directed edge sum. No injectivity or
nondegeneracy is assumed. See M76 derivation 248. -/
theorem pathEdgeSum_reverse (w : E → E → G)
    (hw : ∀ a b, w b a = -w a b) (u : Fin (n + 1) → E) :
    pathEdgeSum w (fun i => u i.rev) = -pathEdgeSum w u := by
  unfold pathEdgeSum
  calc
    (∑ i : Fin n, w (u i.castSucc.rev) (u i.succ.rev)) =
        ∑ i : Fin n, -w (u i.rev.castSucc) (u i.rev.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rev_castSucc, rev_succ]
      exact hw _ _
    _ = -(∑ i : Fin n, w (u i.rev.castSucc) (u i.rev.succ)) :=
      Finset.sum_neg_distrib _
    _ = -(∑ i : Fin n, w (u i.castSucc) (u i.succ)) :=
      congrArg Neg.neg (Equiv.sum_comp revPerm
        (fun i : Fin n => w (u i.castSucc) (u i.succ)))

/-- Two paths joined at their endpoints give the sum of
their actual forward edge sums. Omitting each terminal
endpoint avoids duplicate joining vertices. See Erickson
pp. 8--9 and M76 derivation 248. -/
theorem cyclicEdgeSum_init_append (w : E → E → G)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (last (m + 1)) = v 0)
    (hvu : v (last (n + 1)) = u 0) :
    cyclicEdgeSum w (append (init u) (init v)) =
      pathEdgeSum w u + pathEdgeSum w v := by
  rw [cyclicEdgeSum_append]
  have hu : snoc (init u) (init v 0) = u := by
    change snoc (init u) (v 0) = u
    rw [← huv, snoc_init_self]
  have hv : snoc (init v) (init u 0) = v := by
    change snoc (init v) (u 0) = v
    rw [← hvu, snoc_init_self]
  rw [hu, hv]
  rfl

/-- Inserting a third path into an endpoint-matched cycle
gives two cycles whose common path cancels exactly. This
identity includes repeated vertices and a single edge in
any path; the proper-arc geometry is imposed separately.
See Erickson pp. 8--9 and M76 derivation 248. -/
theorem cyclicEdgeSum_three_paths (w : E → E → G)
    (hw : ∀ a b, w b a = -w a b)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E) (p : Fin (k + 2) → E)
    (huv : u (last (m + 1)) = v 0)
    (hvu : v (last (n + 1)) = u 0)
    (hpu : p 0 = u 0) (hpv : p (last (k + 1)) = v 0) :
    cyclicEdgeSum w (append (init u) (init v)) =
      cyclicEdgeSum w (append (init u) (init (fun i => p i.rev))) +
        cyclicEdgeSum w (append (init p) (init v)) := by
  have huP : u (last (m + 1)) = (fun i : Fin (k + 2) => p i.rev) 0 := by
    simpa only [rev_zero] using huv.trans hpv.symm
  have hPu : (fun i => p i.rev) (last (k + 1)) = u 0 := by
    simpa only [rev_last] using hpu
  rw [cyclicEdgeSum_init_append w u v huv hvu,
    cyclicEdgeSum_init_append w u (fun i => p i.rev) huP hPu,
    cyclicEdgeSum_init_append w p v hpv (hvu.trans hpu.symm),
    pathEdgeSum_reverse w hw p]
  simp only [add_assoc, neg_add_cancel_left]

end Fin
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.PolygonPathCycles
section
/-!
# Literal polygon cycles made from two finite paths

Omit the two terminal endpoints when joining the paths.
The resulting cycle has exactly their segment union as its
boundary. Endpoint-only intersections and simplicial path
edges give the actual simple polygon used in a proper-arc
disk cut. See Erickson, Simple Polygons, pp. 8--9,
Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

variable {E : Type*} {m n : ℕ}

/-- Join two finite paths, omitting each terminal endpoint.
The geometric cycle assertions require the endpoints to
match in the opposite order. See M76 derivation 248. -/
def ofPaths (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) : Polygon E (m + n) :=
  mk (Fin.append (Fin.init u) (Fin.init v))

/-- Endpoint-matched injective paths meeting only at their
endpoints give an injective literal polygon vertex list.
No repeated joining vertices remain. See M76 derivation 248. -/
theorem injective_ofPaths (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hinter : range u ∩ range v ⊆ {u 0, v 0}) :
    Function.Injective (ofPaths u v) := by
  apply Fin.append_injective_iff.mpr
  refine ⟨hu.comp (Fin.castSucc_injective _), hv.comp (Fin.castSucc_injective _), ?_⟩
  intro i j hij
  have hi : u i.castSucc ∈ range u ∩ range v :=
    ⟨mem_range_self _, ⟨j.castSucc, hij.symm⟩⟩
  rcases hinter hi with ha | hb
  · have hj : v j.castSucc = v (Fin.last (n + 1)) :=
      hij.symm.trans (ha.trans hvu.symm)
    exact (Fin.castSucc_ne_last j) (hv hj)
  · have hi' : u i.castSucc = u (Fin.last (m + 1)) := hb.trans huv.symm
    exact (Fin.castSucc_ne_last i) (hu hi')

variable [AddCommGroup E] [Module ℝ E]

/-- The complete carrier of the consecutive segments of a
finite vertex path, with both endpoints retained when an
edge is present. A zero-edge path has empty carrier.
See Erickson pp. 8--9 and M76 derivation 248. -/
def pathCarrier (u : Fin (n + 1) → E) : Set E :=
  ⋃ i : Fin n, segment ℝ (u i.castSucc) (u i.succ)

/-- Every vertex of a path having an edge belongs to its
complete segment carrier. See M76 derivation 248. -/
theorem vertex_mem_pathCarrier (u : Fin (n + 2) → E) (i : Fin (n + 2)) :
    u i ∈ pathCarrier u := by
  induction i using Fin.lastCases with
  | last =>
    exact mem_iUnion.mpr ⟨Fin.last n, right_mem_segment ℝ _ _⟩
  | cast i => exact mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩

/-- Reversing the full vertex path leaves its complete
segment carrier unchanged, including zero-edge paths.
See Erickson pp. 8--9 and M76 derivation 248. -/
theorem pathCarrier_reverse (u : Fin (n + 1) → E) :
    pathCarrier (fun i => u i.rev) = pathCarrier u := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    simp only [Fin.rev_castSucc, Fin.rev_succ] at hi
    exact mem_iUnion.mpr ⟨i.rev, by rw [segment_symm]; exact hi⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    refine ⟨i.rev, ?_⟩
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, segment_symm] using hi

omit [AddCommGroup E] [Module ℝ E] in
/-- An edge in the first block of the joined cycle is the
same actual edge in the first path. See M76 derivation 248. -/
theorem edgeVertices_ofPaths_left [DecidableEq E]
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0) (i : Fin (m + 1)) :
    (ofPaths u v).edgeVertices (i.castAdd (n + 1)) = {u i.castSucc, u i.succ} := by
  classical
  simp only [ofPaths, edgeVertices, Fin.append_left, Fin.append_finRotate_castAdd]
  rw [show Fin.init v 0 = u (Fin.last (m + 1)) from huv.symm, Fin.snoc_init_self]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.init]

omit [AddCommGroup E] [Module ℝ E] in
/-- An edge in the second block of the joined cycle is the
same actual edge in the second path. See M76 derivation 248. -/
theorem edgeVertices_ofPaths_right [DecidableEq E]
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (hvu : v (Fin.last (n + 1)) = u 0) (i : Fin (n + 1)) :
    (ofPaths u v).edgeVertices (Fin.natAdd (m + 1) i) = {v i.castSucc, v i.succ} := by
  classical
  simp only [ofPaths, edgeVertices, Fin.append_right, Fin.append_finRotate_natAdd]
  rw [show Fin.init u 0 = v (Fin.last (n + 1)) from hvu.symm, Fin.snoc_init_self]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.init]

/-- The joined polygon boundary is the exact union of its
two path carriers. No simplicity is needed for this identity.
See Erickson pp. 8--9 and M76 derivation 248. -/
theorem boundary_ofPaths (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0) :
    (ofPaths u v).boundary ℝ = pathCarrier u ∪ pathCarrier v := by
  classical
  have hleft (i : Fin (m + 1)) :
      (ofPaths u v).edgeSet ℝ (i.castAdd (n + 1)) =
        segment ℝ (u i.castSucc) (u i.succ) := by
    rw [edgeSet_eq_convexHull, edgeVertices_ofPaths_left u v huv,
      Finset.coe_pair, convexHull_pair]
  have hright (i : Fin (n + 1)) :
      (ofPaths u v).edgeSet ℝ (Fin.natAdd (m + 1) i) =
        segment ℝ (v i.castSucc) (v i.succ) := by
    rw [edgeSet_eq_convexHull, edgeVertices_ofPaths_right u v hvu,
      Finset.coe_pair, convexHull_pair]
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    induction i using Fin.addCases with
    | left i => exact Or.inl (mem_iUnion.mpr ⟨i, hleft i ▸ hi⟩)
    | right i => exact Or.inr (mem_iUnion.mpr ⟨i, hright i ▸ hi⟩)
  · rintro (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i.castAdd (n + 1), (hleft i).symm ▸ hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Fin.natAdd (m + 1) i, (hright i).symm ▸ hi⟩

/-- Two paths whose actual edges belong to one geometric
complex give a polygon satisfying the simplicial edge law.
Finiteness and path injectivity are unnecessary here.
See Alexander p. 6 and M76 derivation 248. -/
theorem hasSimplicialEdges_ofPaths [DecidableEq E]
    (K : SimplicialComplex ℝ E)
    (u : Fin (m + 2) → E) (v : Fin (n + 2) → E)
    (huv : u (Fin.last (m + 1)) = v 0)
    (hvu : v (Fin.last (n + 1)) = u 0)
    (hu : ∀ i : Fin (m + 1), ({u i.castSucc, u i.succ} : Finset E) ∈ K.faces)
    (hv : ∀ i : Fin (n + 1), ({v i.castSucc, v i.succ} : Finset E) ∈ K.faces) :
    (ofPaths u v).HasSimplicialEdges := by
  have hface (i : Fin ((m + 1) + (n + 1))) : (ofPaths u v).edgeVertices i ∈ K.faces := by
    induction i using Fin.addCases with
    | left i => rw [edgeVertices_ofPaths_left u v huv]; exact hu i
    | right i => rw [edgeVertices_ofPaths_right u v hvu]; exact hv i
  intro i j
  rw [edgeSet_eq_convexHull, edgeSet_eq_convexHull]
  exact K.inter_subset_convexHull (hface i) (hface j)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Arcs.FinitePLIntervalPaths
section
/-!
# Actual simplicial paths from finite PL interval charts

Insert four fixed parameters into the actual finite affine
breakpoint set. The increasing image vertices give a path
with at least three edges, the complete original carrier,
and exact edge and vertex incidence. See Hudson 1969,
pp. 15--19, Alexander 1924, pp. 6--7 and M76 derivation 248.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite PL interval formula admits an increasing affine
partition with at least four vertices. No injectivity is
required at this scalar stage. See Hudson pp. 15--16 and
M76 derivation 248. -/
theorem FinitePiecewiseAffineOn.exists_interval_partition_four
    {f : ℝ → E} (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1)) :
    ∃ (n : ℕ) (t : Fin (n + 4) → ℝ), StrictMono t ∧ t 0 = 0 ∧
      t (Fin.last (n + 3)) = 1 ∧
      ∀ i : Fin (n + 3), ∃ A : ℝ →ᴬ[ℝ] E,
        EqOn f A (Icc (t i.castSucc) (t i.succ)) := by
  classical
  obtain ⟨B, hB, hB0, hB1, hformula⟩ := hf.exists_interval_breakpoints zero_le_one
  let Q : Finset ℝ := {0, 1 / 3, 2 / 3, 1}
  let T := B ∪ Q
  have hQT : Q ⊆ T := Finset.subset_union_right
  have hQcard : Q.card = 4 := by norm_num [Q]
  have hcard : 4 ≤ T.card := by
    rw [← hQcard]
    exact Finset.card_le_card hQT
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 4 := ⟨T.card - 4, by omega⟩
  let t := T.orderEmbOfFin hn
  have ht : StrictMono t := t.strictMono
  have hrange : range t = T := T.range_orderEmbOfFin hn
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hB hx
    · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
  have hmem (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 :=
    hT (T.orderEmbOfFin_mem hn i)
  have ht0 : t 0 = 0 := by
    have hzero : (0 : ℝ) ∈ T := Finset.mem_union_left _ hB0
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show (0 : ℝ) ∈ (T : Set ℝ) from hzero)
    exact le_antisymm (hi ▸ ht.monotone (Fin.zero_le i)) (hmem 0).1
  have ht1 : t (Fin.last (n + 3)) = 1 := by
    have hone : (1 : ℝ) ∈ T := Finset.mem_union_left _ hB1
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show (1 : ℝ) ∈ (T : Set ℝ) from hone)
    exact le_antisymm (hmem _).2 (hi ▸ ht.monotone (Fin.le_last i))
  refine ⟨n, t, ht, ht0, ht1, fun i => ?_⟩
  apply hformula _ _ (hmem _).1 (hmem _).2 (ht Fin.castSucc_lt_succ)
  apply Set.disjoint_left.mpr
  intro x hx hxB
  have hxT : x ∈ T := Finset.mem_union_left _ hxB
  obtain ⟨j, rfl⟩ := hrange.symm ▸ (show x ∈ (T : Set ℝ) from hxT)
  have hleft := ht.lt_iff_lt.mp hx.1
  have hright := ht.lt_iff_lt.mp hx.2
  have hleft' : i.val < j.val := hleft
  have hright' : j.val < i.val + 1 := hright
  omega

/-- An injective finite PL interval map produces an actual
finite path with exact image carrier and simplicial incidence.
The first and last vertices retain the original endpoint
values. See Hudson pp. 15--19 and M76 derivation 248. -/
theorem FinitePiecewiseAffineOn.exists_simplicial_interval_path
    {f : ℝ → E} (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1))
    (hfi : InjOn f (Icc (0 : ℝ) 1)) :
    ∃ (n : ℕ) (p : Fin (n + 4) → E), Function.Injective p ∧
      p 0 = f 0 ∧ p (Fin.last (n + 3)) = f 1 ∧
      Polygon.pathCarrier p = f '' Icc (0 : ℝ) 1 ∧
      (∀ i j : Fin (n + 3),
        segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
          convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) ∧
      ∀ (i : Fin (n + 3)) (j : Fin (n + 4)),
        p j ∈ segment ℝ (p i.castSucc) (p i.succ) →
          p j = p i.castSucc ∨ p j = p i.succ := by
  obtain ⟨n, t, ht, ht0, ht1, hformula⟩ := hf.exists_interval_partition_four
  let p := f ∘ t
  have hparam (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le _)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last _)
  have hold (i : Fin (n + 3)) {x : ℝ}
      (hx : x ∈ Icc (t i.castSucc) (t i.succ)) : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(hparam _).1.trans hx.1, hx.2.trans (hparam _).2⟩
  have hedge (i : Fin (n + 3)) : segment ℝ (p i.castSucc) (p i.succ) =
      f '' Icc (t i.castSucc) (t i.succ) := by
    obtain ⟨A, hA⟩ := hformula i
    have hle : t i.castSucc ≤ t i.succ := (ht Fin.castSucc_lt_succ).le
    have hleft := hA (left_mem_Icc.mpr hle)
    have hright := hA (right_mem_Icc.mpr hle)
    have hseg : A '' affineSegment ℝ (t i.castSucc) (t i.succ) =
        affineSegment ℝ (A (t i.castSucc)) (A (t i.succ)) :=
      affineSegment_image A.toAffineMap _ _
    rw [affineSegment_eq_segment, affineSegment_eq_segment, segment_eq_Icc hle] at hseg
    change segment ℝ (f (t i.castSucc)) (f (t i.succ)) = _
    rw [hleft, hright, ← hseg]
    exact hA.image_eq.symm
  have hpi : Function.Injective p := by
    intro i j hij
    exact ht.injective (hfi (hparam i) (hparam j) hij)
  have hcarrier : Polygon.pathCarrier p = f '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hyx⟩ := (hedge i) ▸ hi
      exact ⟨y, hold i hy, hyx⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Icc (t 0) (t (Fin.last (n + 3))) := by rwa [ht0, ht1]
      obtain ⟨i, hi⟩ := ht.monotone.exists_mem_consecutive_Icc hy'
      exact mem_iUnion.mpr ⟨i, (hedge i).symm ▸ mem_image_of_mem f hi⟩
  have hend (i : Fin (n + 3)) (x : ℝ)
      (hx : x = t i.castSucc ∨ x = t i.succ) :
      f x ∈ ({p i.castSucc, p i.succ} : Set E) := by
    rcases hx with rfl | rfl <;> simp only [p, Function.comp_apply, mem_insert_iff,
      mem_singleton_iff, true_or, or_true]
  refine ⟨n, p, hpi, congrArg f ht0, congrArg f ht1, hcarrier, ?_, ?_⟩
  · intro i j x hx
    by_cases hij : i = j
    · subst j
      simpa only [inter_self, convexHull_pair] using hx.1
    · obtain ⟨a, ha, hax⟩ := (hedge i) ▸ hx.1
      obtain ⟨b, hb, hbx⟩ := (hedge j) ▸ hx.2
      have hba : b = a := hfi (hold j hb) (hold i ha) (hbx.trans hax.symm)
      subst b
      obtain ⟨hi, hj⟩ := ht.eq_endpoints_of_mem_consecutive_Icc hij ha hb
      exact hax ▸ subset_convexHull ℝ _ ⟨hend i a hi, hend j a hj⟩
  · intro i j hj
    obtain ⟨x, hx, hxj⟩ := (hedge i) ▸ hj
    have hx' : x = t j := hfi (hold i hx) (hparam j) hxj
    subst x
    have hleft : i.castSucc ≤ j := ht.le_iff_le.mp hx.1
    have hright : j ≤ i.succ := ht.le_iff_le.mp hx.2
    have hleft' : i.val ≤ j.val := hleft
    have hright' : j.val ≤ i.val + 1 := hright
    have hj' : j = i.castSucc ∨ j = i.succ := by
      by_cases he : j.val = i.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (Fin.ext (by change j.val = i.val + 1; omega))
    exact hj'.imp (congrArg p) (congrArg p)

end Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every actual finite PL interval with distinct marked
endpoints has a simplicial path realization retaining both
marks and the complete carrier. See Hudson pp. 15--19 and
M76 derivation 248. -/
theorem IsFinitePLBallPair.exists_simplicial_path_with_endpoints
    {s : Set E} {a b : E} (hs : IsFinitePLBallPair ℝ s {a, b}) (hab : a ≠ b) :
    ∃ (n : ℕ) (p : Fin (n + 4) → E), Function.Injective p ∧
      p 0 = a ∧ p (Fin.last (n + 3)) = b ∧ Polygon.pathCarrier p = s ∧
      (∀ i j : Fin (n + 3),
        segment ℝ (p i.castSucc) (p i.succ) ∩ segment ℝ (p j.castSucc) (p j.succ) ⊆
          convexHull ℝ (({p i.castSucc, p i.succ} : Set E) ∩ {p j.castSucc, p j.succ})) ∧
      ∀ (i : Fin (n + 3)) (j : Fin (n + 4)),
        p j ∈ segment ℝ (p i.castSucc) (p i.succ) →
          p j = p i.castSucc ∨ p j = p i.succ := by
  obtain ⟨e, ⟨f, hf, hfe⟩, he0, he1⟩ := hs.exists_unitInterval_chart_with_endpoints hab
  have hfi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [hfe, hfe]
      exact hxy
    exact congrArg Subtype.val (e.injective he)
  have hfs : f '' Icc (0 : ℝ) 1 = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hfe ⟨y, hy⟩ ▸ (e ⟨y, hy⟩).property
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      exact ⟨y, y.property, (hfe y).symm.trans (congrArg Subtype.val hy)⟩
  obtain ⟨n, p, hp, hp0, hp1, hps, hinter, hvertex⟩ := hf.exists_simplicial_interval_path hfi
  refine ⟨n, p, hp, ?_, ?_, hps.trans hfs, hinter, hvertex⟩
  · exact hp0.trans ((hfe ⟨0, ⟨le_rfl, zero_le_one⟩⟩).symm.trans he0)
  · exact hp1.trans ((hfe ⟨1, ⟨zero_le_one, le_rfl⟩⟩).symm.trans he1)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FinitePLImageWalk
section
/-!
# The original finite PL interval supplies its entire image walk

Construct the actual affine partition first, then insert every one
of its breakpoint images into the exact finite image graph. The
preceding interval construction produces a walk homotopic to the
literal input map inside that same complete image, fixing both ends.
See Stallings, section 2.A.2, p. 11, and Dehn derivation 024, section 2.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- A possibly singular finite PL interval constructs its exact
finite image graph and an original edge walk with the same based
path class. All affine break values are inserted internally.
See Stallings p. 11 and Dehn 024, section 2. -/
theorem FinitePiecewiseAffineOn.exists_image_graph_walk
    {f : ℝ → E} (hf : FinitePiecewiseAffineOn f (Icc (0 : ℝ) 1)) :
    ∃ (K : SimplicialComplex ℝ E) (hzero : f 0 ∈ K.vertices) (hone : f 1 ∈ K.vertices)
      (hm : MapsTo f (Icc (0 : ℝ) 1) K.space),
      K.faces.Finite ∧ K.space = f '' Icc (0 : ℝ) 1 ∧
      (∀ s ∈ K.faces, s.card ≤ 2) ∧
      ∃ w : K.vertexAbstractComplex.edgeGraph.Walk ⟨f 0, hzero⟩ ⟨f 1, hone⟩,
        (K.geometricWalkPath w).Homotopic
          (Path.intervalIn K.space f hf.continuousOn hm) := by
  classical
  obtain ⟨n, t, ht, ht0, ht1, hformula⟩ := hf.exists_interval_partition_four
  have hparam (i : Fin (n + 4)) : t i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← ht0]
      exact ht.monotone (Fin.zero_le i)
    · rw [← ht1]
      exact ht.monotone (Fin.le_last i)
  let P : Finset E := Finset.univ.image (fun i => f (t i))
  have hP : (P : Set E) ⊆ f '' Icc (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem_image_of_mem f (hparam i)
  obtain ⟨K, hK, hspace, hdim, hvertices⟩ := hf.exists_interval_image_graph P hP
  have hv (i : Fin (n + 4)) : f (t i) ∈ K.vertices :=
    hvertices (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hzero : f 0 ∈ K.vertices := congrArg f ht0 ▸ hv 0
  have hone : f 1 ∈ K.vertices := congrArg f ht1 ▸ hv (Fin.last (n + 3))
  have hm : MapsTo f (Icc (0 : ℝ) 1) K.space := fun x hx =>
    hspace.symm.subset (mem_image_of_mem f hx)
  refine ⟨K, hzero, hone, hm, hK, hspace, hdim, ?_⟩
  exact K.exists_partitioned_geometric_walk hK hdim f hf.continuousOn hm hzero hone
    (n := n + 2) t ht ht0 ht1 hv hformula

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Graphs.Mathlib.GeometricCyclePolygon
section
/-!
# The selected original cycle is its literal geometric polygon

The cyclic labels are the selected walk's getVert values, with
only the repeated final vertex removed. Original face intersections
give the complete simplicial edge condition, and every polygon
edge remains inside the unchanged carrier. See Stallings, section
2.A.2, p. 11, and Dehn derivation 024, section 4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E)

/-- Keep the selected cycle's exact based cyclic order in a simple
polygon. The output retains every original getVert value and all
whole edge faces. See Stallings p. 11 and Dehn 024, section 4. -/
theorem exists_polygon_of_geometric_cycle {v : K.vertices}
    (w : K.vertexAbstractComplex.edgeGraph.Walk v v) (hw : w.IsCycle) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), n + 3 = w.length ∧
      (∀ i : Fin (n + 3), P i = (w.getVert i.val : E)) ∧
      P 0 = (v : E) ∧ Function.Injective P ∧ P.HasSimplicialEdges ∧
      (∀ i, P.edgeVertices i ∈ K.faces) ∧ P.boundary ℝ ⊆ K.space := by
  let n := w.length - 3
  have hlength : n + 3 = w.length := Nat.sub_add_cancel hw.three_le_length
  let P : Polygon E (n + 3) := ⟨fun i => (w.getVert i.val : E)⟩
  have hnext (i : Fin (n + 3)) : w.getVert (i + 1).val = w.getVert (i.val + 1) := by
    by_cases hi : i.val + 1 < n + 3
    · rw [Fin.val_add_one_of_lt' hi]
    · have he : i.val + 1 = w.length := by omega
      have hzero : i + 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
        rw [he, ← hlength, Nat.mod_self]
      rw [hzero, he, SimpleGraph.Walk.getVert_length]
      exact w.getVert_zero
  have hinj : Function.Injective P := by
    intro i j hij
    apply Fin.ext
    apply hw.getVert_injOn' (by change i.val ≤ w.length - 1; omega)
      (by change j.val ≤ w.length - 1; omega)
    exact Subtype.ext hij
  have hface (i : Fin (n + 3)) : P.edgeVertices i ∈ K.faces := by
    have hadj := w.adj_getVert_succ (show i.val < w.length by omega)
    have h := hadj.2
    change ({w.getVert i.val, w.getVert (i.val + 1)} : Finset K.vertices).map
      (Function.Embedding.subtype _) ∈ K.faces at h
    have heq : P.edgeVertices i =
        ({(w.getVert i.val : E), (w.getVert (i.val + 1) : E)} : Finset E) := by
      ext x
      simp only [Polygon.edgeVertices, P, finRotate_apply, hnext,
        Finset.mem_insert, Finset.mem_singleton]
    rw [heq]
    simpa only [Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using h
  have hP : P.HasSimplicialEdges := by
    intro i j
    rw [P.edgeSet_eq_convexHull, P.edgeSet_eq_convexHull]
    exact K.inter_subset_convexHull (hface i) (hface j)
  refine ⟨n, P, hlength, fun _ => rfl, ?_, hinj, hP, hface, ?_⟩
  · exact congrArg Subtype.val w.getVert_zero
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [P.edgeSet_eq_convexHull] at hi
    exact K.convexHull_subset_space (hface i) hi

end Geometry.SimplicialComplex
end
