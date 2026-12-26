-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.CompactPLGraphCoordinates
section
/-!
# Compactly supported local PL graph coordinates

Nested finite polyhedral neighborhoods of a compact chart core
give a globally continuous, locally PL graph block, zero off
a compact carrier in the chart target. See Hamilton 1976,
p. 69, Hudson 1969, pp. 15--19 and M76 derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A compact subset of an open coordinate domain has a graph
block supported in a finite carrier inside that domain. It is
continuous and locally PL everywhere, and its unit level
recovers the source coordinate. See Hudson pp. 15--19,
Hamilton p. 69 and M76 derivation 258. -/
theorem exists_locallyPL_supported_graph_extension {Q U : Set E}
    (hQ : IsCompact Q) (hU : IsOpen U) (hQU : Q ⊆ U) :
    ∃ (g : E → ℝ × E) (K : SimplicialComplex ℝ E),
      K.faces.Finite ∧ K.space ⊆ U ∧ FinitePiecewiseAffineOn g K.space ∧
      EqOn g (fun x => (1, x)) Q ∧ (∀ x, x ∉ K.space → g x = 0) ∧
      Continuous g ∧ LocallyPiecewiseAffineOn g univ ∧
      (∀ x, 0 ≤ (g x).1 ∧ (g x).1 ≤ 1) ∧
      (∀ x, (g x).1 = 1 → (g x).2 = x) := by
  classical
  obtain ⟨J, hJ, hQJ, hJU⟩ := exists_finite_neighborhood_subset_normed hQ hU hQU
  obtain ⟨K, hK, hJK, hKU⟩ := exists_finite_neighborhood_subset_normed
    (J.isCompact_space_of_finite hJ) hU hJU
  obtain ⟨g, hg, heq, hzero, hoff, hbound, hrecover⟩ :=
    exists_supported_graph_extension J K hJ hK
      (hJK.trans interior_subset) isOpen_interior hJK
  have hclosed : IsClosed K.space := (K.isCompact_space_of_finite hK).isClosed
  have hcont : Continuous g := by
    have hind : Continuous (K.space.indicator g) := continuous_indicator
      (fun x hx => hzero x hx.2) (by
        rw [hclosed.closure_eq]
        exact hg.continuousOn)
    apply hind.congr
    intro x
    by_cases hx : x ∈ K.space
    · exact indicator_of_mem hx g
    · exact (indicator_of_notMem hx g).trans (hoff x hx).symm
  refine ⟨g, K, hK, hKU, hg, heq.mono (hQJ.trans interior_subset),
    hoff, hcont, ?_, hbound, hrecover⟩
  intro x _
  obtain ⟨L, hL, hxL, _⟩ := exists_finite_neighborhood_subset_normed
    (isCompact_singleton (x := x)) isOpen_univ (subset_univ _)
  obtain ⟨R, hR, hRL, hgR⟩ := hg.on_finite_polyhedron_of_eq_affine_off hcont
    (ContinuousAffineMap.const ℝ E (0 : ℝ × E)) hoff L hL
  refine ⟨R, hR, ?_, subset_univ _, hgR⟩
  rw [hRL]
  exact hxL (mem_singleton x)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.HamiltonPLGraphBlock
section
/-!
# Supported graph blocks in a PL chart

Extend a compactly supported graph coordinate by zero through
the rest of the manifold. The same block is continuous and
locally PL in every compatible chart. See Hamilton 1976,
p. 69, Hudson 1969, pp. 15--19 and M76 derivation 258.
-/

set_option autoImplicit false

open Set Geometry Filter
open scoped Topology

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact chart core has a continuous global graph block
supported inside the same chart. Its unit first coordinate
recognizes the chart source and recovers the chart value, and
the block is locally PL in every compatible chart. See
Hamilton p. 69, Hudson pp. 15--19 and M76 derivation 258. -/
theorem exists_compactly_supported_PL_graph_block
    (e : OpenPartialHomeomorph M E) {A : Set M}
    (hA : IsCompact A) (hAe : A ⊆ e.source) :
    ∃ (f : M → ℝ × E) (C : Set M), IsCompact C ∧ C ⊆ e.source ∧
      Continuous f ∧ (∀ x, x ∉ C → f x = 0) ∧
      EqOn f (fun x => (1, e x)) A ∧
      (∀ x, 0 ≤ (f x).1 ∧ (f x).1 ≤ 1) ∧
      (∀ x, (f x).1 = 1 → x ∈ e.source ∧ (f x).2 = e x) ∧
      (∀ d : OpenPartialHomeomorph M E, d.symm.trans e ∈ piecewiseAffineGroupoid E →
        LocallyPiecewiseAffineOn (f ∘ d.symm) d.target) := by
  classical
  have hQ : IsCompact (e '' A) :=
    hA.image_of_continuousOn (e.continuousOn.mono hAe)
  have hQt : e '' A ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.mapsTo (hAe hx)
  obtain ⟨g, K, hK, hKt, _, hgeq, hgoff, hgcont, hgPL, hgbound, hgrecover⟩ :=
    SimplicialComplex.exists_locallyPL_supported_graph_extension hQ e.open_target hQt
  let C : Set M := e.symm '' K.space
  have hC : IsCompact C := (K.isCompact_space_of_finite hK).image_of_continuousOn
    (e.symm.continuousOn.mono hKt)
  have hCe : C ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.symm.mapsTo (hKt hy)
  let f : M → ℝ × E := e.source.indicator (fun x => g (e x))
  have hfon (x : M) (hx : x ∈ e.source) : f x = g (e x) := indicator_of_mem hx _
  have hfoff (x : M) (hx : x ∉ e.source) : f x = 0 := indicator_of_notMem hx _
  have hfzero (x : M) (hx : x ∉ C) : f x = 0 := by
    by_cases hxe : x ∈ e.source
    · rw [hfon x hxe]
      apply hgoff
      intro hxK
      exact hx ⟨e x, hxK, e.left_inv hxe⟩
    · exact hfoff x hxe
  have hfcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxe : x ∈ e.source
    · apply (hgcont.continuousAt.comp (e.continuousAt hxe)).congr
      filter_upwards [e.open_source.mem_nhds hxe] with y hye
      exact (hfon y hye).symm
    · have hxC : x ∉ C := fun hx => hxe (hCe hx)
      apply (continuousAt_const : ContinuousAt (fun _ : M => (0 : ℝ × E)) x).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hyC
      exact hfzero y hyC
  refine ⟨f, C, hC, hCe, hfcont, hfzero, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hfon x (hAe hx)]
    exact hgeq ⟨x, hx, rfl⟩
  · intro x
    by_cases hx : x ∈ e.source
    · rw [hfon x hx]
      exact hgbound (e x)
    · simp [hfoff x hx]
  · intro x hxone
    by_cases hx : x ∈ e.source
    · refine ⟨hx, ?_⟩
      rw [hfon x hx] at hxone ⊢
      exact hgrecover (e x) hxone
    · simp [hfoff x hx] at hxone
  · intro d hde
    let t := d.symm.trans e
    have htPL : LocallyPiecewiseAffineOn (t : E → E) t.source :=
      ((mem_piecewiseAffineGroupoid_iff E t).mp hde).1
    have hcomp : LocallyPiecewiseAffineOn (g ∘ t) t.source := by
      simpa only [preimage_univ, inter_univ] using hgPL.comp htPL
    have hlocal : LocallyPiecewiseAffineOn (f ∘ d.symm) t.source := by
      apply hcomp.congr
      intro y hy
      exact (hfon (d.symm y) hy.2).symm
    let W : Set E := d.target ∩ d.symm ⁻¹' Cᶜ
    have hW : IsOpen W := d.symm.continuousOn.isOpen_inter_preimage
      d.open_target hC.isClosed.isOpen_compl
    have hWPL : LocallyPiecewiseAffineOn (f ∘ d.symm) W := by
      apply (locallyPiecewiseAffineOn_affine
        (ContinuousAffineMap.const ℝ E (0 : ℝ × E)) hW).congr
      intro y hy
      exact (hfzero (d.symm y) hy.2).symm
    apply LocallyPiecewiseAffineOn.locality
    intro y hy
    by_cases hye : d.symm y ∈ e.source
    · exact ⟨t.source, ⟨hy, hye⟩,
        hlocal.mono (d.open_target.inter t.open_source) inter_subset_right⟩
    · refine ⟨W, ⟨hy, ?_⟩,
        hWPL.mono (d.open_target.inter hW) inter_subset_right⟩
      exact fun hyC => hye (hCe hyC)

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.CompactPLCoreCutoffs
section
/-!
# Compact core cutoffs in an actual PL atlas

Restricted chart graph blocks and finite maxima give one
continuous PL cutoff equal to one near a prescribed compact
core, with compact support inside any prescribed open
neighborhood. Positive superlevels are compact neighborhoods.
No level regularity or boundary surface is inferred. See
Hamilton 1976, Lemma 2, pp. 64--66, Hudson 1969, pp. 15--19,
and M76 derivations 258 and 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every compact core in an actual compatible chart cover
has a continuous scalar cutoff which is PL in every supplied
chart, equals one on an open neighborhood of the core, and
vanishes outside one compact set in the prescribed open set.
See Hamilton Lemma 2, Hudson pp. 15--19 and derivation 270. -/
theorem exists_compactly_supported_PL_core_cutoff
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : IsCompact A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (w : M → ℝ) (C V : Set M),
      IsCompact C ∧ C ⊆ W ∧ IsOpen V ∧ A ⊆ V ∧ Continuous w ∧
      (∀ x, w x ∈ Icc 0 1) ∧ EqOn w (fun _ => 1) V ∧
      (∀ x, x ∉ C → w x = 0) ∧
      ∀ i, LocallyPiecewiseAffineOn (w ∘ (e i).symm) (e i).target := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (Q : Set M),
      IsCompact Q ∧ (x : M) ∈ interior Q ∧ Q ⊆ (e i).source ∩ W := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨Q, hQ, hxQ, hQi⟩ := exists_compact_subset
      ((e i).open_source.inter hW) ⟨hxi, hAW x.property⟩
    exact ⟨i, Q, hQ, hxQ, hQi⟩
  choose i Q hQ hxQ hQi using hchoose
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => interior (Q x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxQ ⟨x, hx⟩⟩)
  have hblock (a : A) : ∃ (w : M → ℝ) (C : Set M),
      IsCompact C ∧ C ⊆ W ∧ Continuous w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      EqOn w (fun _ => 1) (Q a) ∧ (∀ x, x ∉ C → w x = 0) ∧
      ∀ j, LocallyPiecewiseAffineOn (w ∘ (e j).symm) (e j).target := by
    let d := (e (i a)).restr W
    have hQd : Q a ⊆ d.source := by
      simpa only [d, restr_source' _ _ hW] using hQi a
    obtain ⟨f, C, hC, hCd, hfc, hfzero, hfone, hfunit, _, hfPL⟩ :=
      d.exists_compactly_supported_PL_graph_block (hQ a) hQd
    refine ⟨fun x => (f x).1, C, hC, ?_, hfc.fst, hfunit,
      fun x hx => congrArg Prod.fst (hfone hx), ?_, ?_⟩
    · intro x hx
      have hxd := hCd hx
      rw [show d.source = (e (i a)).source ∩ W from restr_source' _ _ hW] at hxd
      exact hxd.2
    · intro x hx
      simp [hfzero x hx]
    · intro j
      have hjd : (e j).symm.trans d ∈ piecewiseAffineGroupoid E := by
        apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
        have hji := ((mem_piecewiseAffineGroupoid_iff E _).mp (hcompat j (i a))).1
        apply hji.mono ((e j).symm.trans d).open_source
        intro x hx
        refine ⟨hx.1, ?_⟩
        have hx' : (e j).symm x ∈ d.source := hx.2
        rw [show d.source = (e (i a)).source ∩ W from restr_source' _ _ hW] at hx'
        exact hx'.1
      have hfst := locallyPiecewiseAffineOn_affine
        (ContinuousLinearMap.fst ℝ ℝ E).toContinuousAffineMap isOpen_univ
      have hcomp := hfst.comp (hfPL (e j) hjd)
      rw [preimage_univ, inter_univ] at hcomp
      exact hcomp.congr (fun _ _ => rfl)
  choose g C hC hCW hgc hgu hgone hgzero hgPL using hblock
  have hfinite (t : Finset A) : ∃ (w : M → ℝ) (D : Set M),
      IsCompact D ∧ D ⊆ W ∧ Continuous w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      (∀ a ∈ t, EqOn w (fun _ => 1) (Q a)) ∧
      (∀ x, x ∉ D → w x = 0) ∧
      ∀ j, LocallyPiecewiseAffineOn (w ∘ (e j).symm) (e j).target := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 0, ∅, isCompact_empty, empty_subset _, continuous_const,
        fun _ => ⟨le_rfl, by norm_num⟩, ?_, fun _ _ => rfl, ?_⟩
      · simp
      · intro j
        exact locallyPiecewiseAffineOn_affine (ContinuousAffineMap.const ℝ E 0)
          (e j).open_target
    | @insert a t _ ih =>
      obtain ⟨w, D, hD, hDW, hwc, hwu, hwone, hwzero, hwPL⟩ := ih
      refine ⟨fun x => max (g a x) (w x), C a ∪ D, (hC a).union hD,
        union_subset (hCW a) hDW, (hgc a).max hwc, ?_, ?_, ?_, ?_⟩
      · intro x
        exact ⟨(hgu a x).1.trans (le_max_left _ _), max_le (hgu a x).2 (hwu x).2⟩
      · intro b hb x hx
        change max (g a x) (w x) = 1
        rcases Finset.mem_insert.mp hb with hba | hbt
        · subst b
          rw [hgone a hx]
          exact max_eq_left (hwu x).2
        · rw [hwone b hbt hx]
          exact max_eq_right (hgu a x).2
      · intro x hx
        change max (g a x) (w x) = 0
        rw [hgzero a x (fun h => hx (Or.inl h)), hwzero x (fun h => hx (Or.inr h)),
          max_self]
      · intro j
        exact (hgPL a j).max (hwPL j)
  obtain ⟨w, D, hD, hDW, hwc, hwu, hwone, hwzero, hwPL⟩ := hfinite s
  refine ⟨w, D, ⋃ a ∈ s, interior (Q a), hD, hDW,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior,
    hs, hwc, hwu, ?_, hwzero, hwPL⟩
  intro x hx
  obtain ⟨a, has, hxQ⟩ := mem_iUnion₂.mp hx
  exact hwone a has (interior_subset hxQ)

omit [LocallyCompactSpace M] in
/-- Every strictly intermediate superlevel of an actual
compactly supported core cutoff is a compact neighborhood
of that core. This supplies no regularity of its boundary.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem isCompact_core_cutoff_superlevel
    {w : M → ℝ} {A C W : Set M} (hw : Continuous w)
    (hC : IsCompact C) (hCW : C ⊆ W)
    (hzero : ∀ x, x ∉ C → w x = 0) (hone : EqOn w (fun _ => 1) A)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsCompact {x | t ≤ w x} ∧ A ⊆ interior {x | t ≤ w x} ∧
      {x | t ≤ w x} ⊆ W := by
  have hKC : {x | t ≤ w x} ⊆ C := by
    intro x hx
    by_contra hxc
    have hx' : t ≤ w x := hx
    rw [hzero x hxc] at hx'
    exact (not_le_of_gt ht0) hx'
  refine ⟨hC.of_isClosed_subset (isClosed_le continuous_const hw) hKC, ?_, hKC.trans hCW⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((isOpen_lt continuous_const hw).mem_nhds ?_)
    (show {y | t < w y} ⊆ {y | t ≤ w y} from
      fun y hy => (show t < w y from hy).le)
  change t < w x
  rw [hone hx]
  exact ht1

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineHyperplaneCoordinates
section
/-!
# Continuous affine coordinates on a hyperplane

A nonconstant real affine functional has a zero level parametrized
by any real normed space of the appropriate dimension, with an
ambient affine retraction. This supplies Alexander's slicing-plane
coordinates, printed pp. 6--7. See M76 derivation 124.
-/

set_option autoImplicit false

open Set

namespace AffineMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A nonconstant affine functional admits affine coordinates on
its complete zero level and a continuous affine retraction from
the ambient space. See Alexander pp. 6--7 and derivation 124. -/
theorem exists_zeroLevel_coordinates (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    ∃ (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F),
      Function.LeftInverse r a ∧ LeftInvOn a r {x | A x = 0} ∧
      ∀ y, A (a y) = 0 := by
  classical
  obtain ⟨p, hp⟩ := (A.linear_surjective_iff.mp (LinearMap.surjective hA)) 0
  have hker : Module.finrank ℝ F = Module.finrank ℝ A.linear.ker := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero hA
    omega
  let e : F ≃ₗ[ℝ] A.linear.ker := LinearEquiv.ofFinrankEq _ _ hker
  let i : F →ₗ[ℝ] E := A.linear.ker.subtype.comp e.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  obtain ⟨R, hR⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have hRi (y : F) : R (i y) = y := LinearMap.congr_fun hR y
  let a₀ : F →ᵃ[ℝ] E := i.toAffineMap + AffineMap.const ℝ F p
  let r₀ : E →ᵃ[ℝ] F := R.toAffineMap - AffineMap.const ℝ E (R p)
  let a : F →ᴬ[ℝ] E := ⟨a₀, a₀.continuous_of_finiteDimensional⟩
  let r : E →ᴬ[ℝ] F := ⟨r₀, r₀.continuous_of_finiteDimensional⟩
  have hleft : Function.LeftInverse r a := by
    intro y
    change R (i y + p) - R p = y
    simp [map_add, hRi]
  refine ⟨a, r, hleft, ?_, ?_⟩
  · intro x hx
    change A x = 0 at hx
    have hxker : x - p ∈ A.linear.ker := by
      change A.linear (x - p) = 0
      simpa only [vsub_eq_sub, hx, hp, sub_self] using A.linearMap_vsub x p
    let z : A.linear.ker := ⟨x - p, hxker⟩
    have hximage : a (e.symm z) = x := by
      change (e (e.symm z) : E) + p = x
      simp [z]
    rw [← hximage, hleft]
  · intro y
    change A ((e y : E) + p) = 0
    have hy : A.linear (e y : E) = 0 := (e y).property
    simpa only [vadd_eq_add, hy, hp, add_zero] using A.map_vadd p (e y : E)

end AffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineHypersurfaceCharts
section
/-!
# Actual charts on an affine hypersurface preimage

An exact ambient chart image in an affine hyperplane gives
charts on the actual subtype with literal affine restriction
formulas. Ordered transitions are affine restrictions of the
ambient transitions. See Hamilton 1976, Lemma 2, pp. 64--66,
Hudson 1969, pp. 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An actual nonconstant affine halfspace chart identifies
the full local frontier with the exact zero hyperplane.
See Hamilton Lemma 2 and M76 derivation 270. -/
theorem isImage_frontier_of_affine_nonneg (H : OpenPartialHomeomorph X E)
    {K : Set X} (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (hhalf : ∀ x ∈ H.source, x ∈ K ↔ 0 ≤ ell (H x)) :
    H.IsImage (frontier K) {z | ell z = 0} := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hfront : frontier {z | 0 ≤ ell z} = {z | ell z = 0} := by
    change frontier ((ell : E → ℝ) ⁻¹' Ici 0) = (ell : E → ℝ) ⁻¹' {0}
    rw [← hopen.preimage_frontier_eq_frontier_preimage ell.continuous, frontier_Ici]
  have himage : H.IsImage K {z | 0 ≤ ell z} := fun {x} hx => (hhalf x hx).symm
  simpa only [hfront] using himage.frontier

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Affine coordinates on an exact hyperplane image restrict
an actual ambient chart to the original hypersurface subtype.
The inverse formula is asserted only on its exact target;
outside that target the inverse is totalized by the given
subtype point. See Hudson pp. 15--19 and derivation 270. -/
theorem exists_affine_hypersurface_chart (H : OpenPartialHomeomorph X E)
    {B : Set X} (ell : E →ᴬ[ℝ] ℝ) (himage : H.IsImage B {z | ell z = 0})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hra : Function.LeftInverse r a) (har : LeftInvOn a r {z | ell z = 0})
    (haz : ∀ z, ell (a z) = 0) (b : B) :
    ∃ q : OpenPartialHomeomorph B F,
      q.source = Subtype.val ⁻¹' H.source ∧ q.target = a ⁻¹' H.target ∧
      (∀ x : B, q x = r (H x)) ∧
      ∀ z ∈ q.target, (q.symm z : X) = H.symm (a z) := by
  classical
  let f : B → F := fun x => r (H x)
  let g : F → B := fun z => if hz : a z ∈ H.target then
    ⟨H.symm (a z), (himage.symm_apply_mem_iff hz).mpr (haz z)⟩ else b
  have hg (z : F) (hz : a z ∈ H.target) : (g z : X) = H.symm (a z) := by
    simp only [g, dif_pos hz]
  have hmap : MapsTo f (Subtype.val ⁻¹' H.source) (a ⁻¹' H.target) := by
    intro x hx
    change a (r (H x)) ∈ H.target
    rw [har ((himage.apply_mem_iff hx).mpr x.property)]
    exact H.map_source hx
  have hinvmap : MapsTo g (a ⁻¹' H.target) (Subtype.val ⁻¹' H.source) := by
    intro z hz
    change (g z : X) ∈ H.source
    rw [hg z hz]
    exact H.map_target hz
  have hleft : LeftInvOn g f (Subtype.val ⁻¹' H.source) := by
    intro x hx
    apply Subtype.ext
    rw [hg (f x) (hmap hx)]
    change H.symm (a (r (H x))) = (x : X)
    rw [har ((himage.apply_mem_iff hx).mpr x.property), H.left_inv hx]
  have hright : LeftInvOn f g (a ⁻¹' H.target) := by
    intro z hz
    change r (H (g z : X)) = z
    rw [hg z hz, H.right_inv hz, hra z]
  have hf : ContinuousOn f (Subtype.val ⁻¹' H.source) :=
    r.continuous.comp_continuousOn
      (H.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx))
  have hgc : ContinuousOn g (a ⁻¹' H.target) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (H.continuousOn_invFun.comp a.continuous.continuousOn (fun _ hz => hz)).congr
      (fun z hz => hg z hz)
  let q : OpenPartialHomeomorph B F :=
    { toFun := f
      invFun := g
      source := Subtype.val ⁻¹' H.source
      target := a ⁻¹' H.target
      map_source' := hmap
      map_target' := hinvmap
      left_inv' := hleft
      right_inv' := hright
      open_source := H.open_source.preimage continuous_subtype_val
      open_target := H.open_target.preimage a.continuous
      continuousOn_toFun := hf
      continuousOn_invFun := hgc }
  exact ⟨q, rfl, rfl, fun _ => rfl, hg⟩

/-- Two actual affine hypersurface restriction charts have
a PL transition whenever the corresponding ambient ordered
transition is PL. Every inverse is evaluated on its certified
target. See Hudson pp. 15--19 and M76 derivation 270. -/
theorem affine_hypersurface_transition_mem
    {B : Set X} (H H' : OpenPartialHomeomorph X E)
    (q q' : OpenPartialHomeomorph B F) (a : F →ᴬ[ℝ] E) (r' : E →ᴬ[ℝ] F)
    (hsource : q'.source = Subtype.val ⁻¹' H'.source)
    (htarget : q.target = a ⁻¹' H.target)
    (hforward : ∀ x : B, q' x = r' (H' x))
    (hinverse : ∀ z ∈ q.target, (q.symm z : X) = H.symm (a z))
    (hPL : H.symm.trans H' ∈ piecewiseAffineGroupoid E) :
    q.symm.trans q' ∈ piecewiseAffineGroupoid F := by
  let T := H.symm.trans H'
  let D := (q.symm.trans q').source
  have hD : IsOpen D := (q.symm.trans q').open_source
  have hsub : D ⊆ univ ∩ a ⁻¹' T.source := by
    intro z hz
    have ht : a z ∈ H.target := by
      change z ∈ a ⁻¹' H.target
      rw [← htarget]
      exact hz.1
    have hs : (q.symm z : X) ∈ H'.source := by
      change q.symm z ∈ Subtype.val ⁻¹' H'.source
      rw [← hsource]
      exact hz.2
    rw [hinverse z hz.1] at hs
    exact ⟨mem_univ z, ht, hs⟩
  have hT : LocallyPiecewiseAffineOn T T.source :=
    ((mem_piecewiseAffineGroupoid_iff E _).mp hPL).1
  have hbase := (hT.comp (locallyPiecewiseAffineOn_affine a isOpen_univ)).mono hD hsub
  have hcomp := ((locallyPiecewiseAffineOn_affine r' isOpen_univ).comp hbase).mono hD
    (fun z hz => ⟨hz, mem_univ _⟩)
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  apply hcomp.congr
  intro z hz
  change r' (H' (H.symm (a z))) = q' (q.symm z)
  rw [hforward (q.symm z), hinverse z hz.1]

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Coordinates.Mathlib.SupportedSignedPLChart
section
/-!
# Signed PL blocks from actual halfspace charts

Clip the original affine boundary coordinate by a compactly supported
PL scalar, then extend by zero. Its sign is consistent with the whole
original region and is strict near the chosen point. See Hudson 1969,
pp. 12--17, and M76 Dehn derivation 006.
-/

set_option autoImplicit false

open Set Geometry Filter
open scoped Topology

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual nonconstant halfspace chart produces a global supported
PL scalar with the original region's sign and full frontier zero set.
The sign is strict on both sides near the prescribed point. No product
of PL scalars is used. See Dehn derivation 006. -/
theorem exists_supported_signed_PL_boundary_block
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R : Set M} (B : OpenPartialHomeomorph M E) (ell : E →ᴬ[ℝ] ℝ)
    (v : E) (hnorm : ell.contLinear v = 1)
    (hBPL : ∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E)
    (hBR : ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))
    {x : M} (hxB : x ∈ B.source) :
    ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ x ∈ V ∧ Continuous g ∧
      (∀ i, LocallyPiecewiseAffineOn (g ∘ (e i).symm) (e i).target) ∧
      (∀ y ∈ R, 0 ≤ g y) ∧ (∀ y, y ∉ R → g y ≤ 0) ∧
      (∀ y ∈ frontier R, g y = 0) ∧
      (∀ y ∈ V, y ∈ interior R → 0 < g y) ∧
      ∀ y ∈ V, y ∉ R → g y < 0 := by
  classical
  obtain ⟨w, C, V, hC, hCB, hV, hxV, hwc, hwu, hwone, hwzero, hwPL⟩ :=
    exists_compactly_supported_PL_core_cutoff e hcompat hcover
      isCompact_singleton B.open_source (singleton_subset_iff.mpr hxB)
  let g : M → ℝ := B.source.indicator
    (fun y => max (-w y) (min (w y) (ell (B y))))
  have hgon (y : M) (hy : y ∈ B.source) :
      g y = max (-w y) (min (w y) (ell (B y))) := indicator_of_mem hy _
  have hgoff (y : M) (hy : y ∉ B.source) : g y = 0 := indicator_of_notMem hy _
  have hgzero (y : M) (hy : y ∉ C) : g y = 0 := by
    by_cases hyB : y ∈ B.source
    · rw [hgon y hyB, hwzero y hy, neg_zero]
      exact max_eq_left (min_le_left _ _)
    · exact hgoff y hyB
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hyB : y ∈ B.source
    · have hformula : ContinuousAt
          (fun z => max (-w z) (min (w z) (ell (B z)))) y :=
        hwc.continuousAt.neg.max (hwc.continuousAt.min
          (ell.continuous.continuousAt.comp (B.continuousAt hyB)))
      apply ContinuousAt.congr hformula
      filter_upwards [B.open_source.mem_nhds hyB] with z hz
      exact (hgon z hz).symm
    · apply (continuousAt_const : ContinuousAt (fun _ : M => (0 : ℝ)) y).congr_of_eventuallyEq
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds
        (show y ∉ C from fun hy => hyB (hCB hy))] with z hz
      exact hgzero z hz
  have hgPL (i : ι) : LocallyPiecewiseAffineOn (g ∘ (e i).symm) (e i).target := by
    let T := (e i).symm.trans B
    have hT : LocallyPiecewiseAffineOn (T : E → E) T.source :=
      ((mem_piecewiseAffineGroupoid_iff E T).mp (hBPL i)).1
    have hell : LocallyPiecewiseAffineOn (ell ∘ T) T.source := by
      simpa only [preimage_univ, inter_univ] using
        (locallyPiecewiseAffineOn_affine ell isOpen_univ).comp hT
    have hwT := (hwPL i).mono T.open_source (fun _ hy => hy.1)
    have hlocal : LocallyPiecewiseAffineOn (g ∘ (e i).symm) T.source := by
      apply (hwT.neg.max (hwT.min hell)).congr
      intro y hy
      exact (hgon ((e i).symm y) hy.2).symm
    let W : Set E := (e i).target ∩ (e i).symm ⁻¹' Cᶜ
    have hW : IsOpen W := (e i).symm.continuousOn.isOpen_inter_preimage
      (e i).open_target hC.isClosed.isOpen_compl
    have hWPL : LocallyPiecewiseAffineOn (g ∘ (e i).symm) W := by
      apply (locallyPiecewiseAffineOn_affine (ContinuousAffineMap.const ℝ E (0 : ℝ)) hW).congr
      intro y hy
      exact (hgzero ((e i).symm y) hy.2).symm
    apply LocallyPiecewiseAffineOn.locality
    intro y hy
    by_cases hyB : (e i).symm y ∈ B.source
    · exact ⟨T.source, ⟨hy, hyB⟩,
        hlocal.mono ((e i).open_target.inter T.open_source) inter_subset_right⟩
    · exact ⟨W, ⟨hy, fun hz => hyB (hCB hz)⟩,
        hWPL.mono ((e i).open_target.inter hW) inter_subset_right⟩
  have hlin : ell.toAffineMap.linear ≠ 0 := by
    intro hzero
    have hv : ell.toAffineMap.linear v = 1 := hnorm
    rw [hzero, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  have hfront := B.isImage_frontier_of_affine_nonneg ell hlin hBR
  have hVB : V ⊆ B.source := by
    intro y hy
    apply hCB
    by_contra hyC
    exact one_ne_zero ((hwone hy).symm.trans (hwzero y hyC))
  refine ⟨g, V, hV, hxV (mem_singleton x), hgc, hgPL, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [hgon y hyB]
      exact (le_min (hwu y).1 ((hBR y hyB).mp hyR)).trans (le_max_right _ _)
    · exact (hgoff y hyB).symm.le
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [hgon y hyB]
      have hellneg : ell (B y) < 0 := lt_of_not_ge (fun h => hyR ((hBR y hyB).mpr h))
      exact max_le (neg_nonpos.mpr (hwu y).1) ((min_le_right _ _).trans hellneg.le)
    · exact (hgoff y hyB).le
  · intro y hyR
    by_cases hyB : y ∈ B.source
    · rw [hgon y hyB, (hfront.apply_mem_iff hyB).mpr hyR,
        min_eq_right (hwu y).1, max_eq_right (neg_nonpos.mpr (hwu y).1)]
    · exact hgoff y hyB
  · intro y hyV hyR
    have hyB := hVB hyV
    have hnonneg := (hBR y hyB).mp (interior_subset hyR)
    have hne : ell (B y) ≠ 0 := by
      intro hzero
      exact disjoint_left.mp disjoint_interior_frontier hyR
        ((hfront.apply_mem_iff hyB).mp hzero)
    rw [hgon y hyB]
    have hwpos : 0 < w y := by rw [hwone hyV]; norm_num
    exact (lt_min hwpos (lt_of_le_of_ne hnonneg hne.symm)).trans_le (le_max_right _ _)
  · intro y hyV hyR
    have hyB := hVB hyV
    have hellneg : ell (B y) < 0 := lt_of_not_ge (fun h => hyR ((hBR y hyB).mpr h))
    rw [hgon y hyB]
    apply max_lt
    · rw [hwone hyV]
      norm_num
    · exact (min_le_right _ _).trans_lt hellneg

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.OriginalBoundaryDefiningCut
section
/-!
# A defining PL cut around the complete original compact image

The original halfspace charts and actual compact PL cutoffs construct
one global scalar. On one open neighborhood of the entire compact
image, its three sign loci are exactly the original region, frontier
and interior. See Hudson 1969, pp. 12--17, Hatcher's 3-manifold notes,
Theorem 3.1, pp. 45--46, and M76 Dehn derivation 006.
-/

set_option autoImplicit false

open Set Geometry
open scoped BigOperators

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The constructed defining cut retains its signs on the entire original
region and its complement, and vanishes on the entire original frontier.
The three exact sign-locus equivalences hold near the compact subset.
See Dehn derivation 006 and Hatcher Theorem 3.1, pp. 45--46. -/
theorem exists_PL_defining_cut_near_compact_with_signs
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R A : Set M} (hA : IsCompact A) (hAR : A ⊆ R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M), IsOpen W ∧ A ⊆ W ∧ Continuous r ∧
      (∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) ∧
      (∀ y ∈ R, 0 ≤ r y) ∧ (∀ y, y ∉ R → r y ≤ 0) ∧
      (∀ y ∈ frontier R, r y = 0) ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  classical
  have hblock (x : A) :
      ∃ (g : M → ℝ) (V : Set M), IsOpen V ∧ (x : M) ∈ V ∧ Continuous g ∧
        (∀ i, LocallyPiecewiseAffineOn (g ∘ (e i).symm) (e i).target) ∧
        (∀ y ∈ R, 0 ≤ g y) ∧ (∀ y, y ∉ R → g y ≤ 0) ∧
        (∀ y ∈ frontier R, g y = 0) ∧
        (∀ y ∈ V, y ∈ interior R → 0 < g y) ∧
        ∀ y ∈ V, y ∉ R → g y < 0 := by
    by_cases hx : (x : M) ∈ interior R
    · obtain ⟨w, C, V, _, hCR, hV, hxV, hwc, hwu, hwone, hwzero, hwPL⟩ :=
        exists_compactly_supported_PL_core_cutoff e hcompat hcover
          isCompact_singleton isOpen_interior (singleton_subset_iff.mpr hx)
      have hVC : V ⊆ C := by
        intro y hy
        by_contra hyC
        exact one_ne_zero ((hwone hy).symm.trans (hwzero y hyC))
      refine ⟨w, V, hV, hxV (mem_singleton (x : M)), hwc, hwPL,
        fun y _ => (hwu y).1, ?_, ?_, ?_, ?_⟩
      · intro y hyR
        exact (hwzero y (fun hyC => hyR (interior_subset (hCR hyC)))).le
      · intro y hyR
        exact hwzero y (fun hyC =>
          disjoint_left.mp disjoint_interior_frontier (hCR hyC) hyR)
      · intro y hyV _
        rw [hwone hyV]
        norm_num
      · intro y hyV hyR
        exact (hyR (interior_subset (hCR (hVC hyV)))).elim
    · have hxfront : (x : M) ∈ frontier R :=
        (mem_frontier_iff_notMem_interior (hAR x.property)).mpr hx
      obtain ⟨ell, v, B, hnorm, hxB, _, hBPL, hBR⟩ := hboundary x hxfront
      exact exists_supported_signed_PL_boundary_block e hcompat hcover B ell v hnorm
        hBPL hBR hxB
  choose g V hV hxV hgc hgPL hnonneg hnonpos hzero hpos hneg using hblock
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let W : Set M := ⋃ a ∈ s, V a
  let r : M → ℝ := fun y => ∑ a ∈ s, g a y
  have hrnonneg (y : M) (hy : y ∈ R) : 0 ≤ r y :=
    Finset.sum_nonneg (fun a _ => hnonneg a y hy)
  have hrnonpos (y : M) (hy : y ∉ R) : r y ≤ 0 :=
    Finset.sum_nonpos (fun a _ => hnonpos a y hy)
  have hrzero (y : M) (hy : y ∈ frontier R) : r y = 0 :=
    Finset.sum_eq_zero (fun a _ => hzero a y hy)
  have hrpos (y : M) (hyW : y ∈ W) (hyR : y ∈ interior R) : 0 < r y := by
    obtain ⟨a, ha, hyV⟩ := mem_iUnion₂.mp hyW
    have h := Finset.sum_lt_sum (fun b (_ : b ∈ s) => hnonneg b y (interior_subset hyR))
      ⟨a, ha, hpos a y hyV hyR⟩
    simpa only [Finset.sum_const_zero] using h
  have hrneg (y : M) (hyW : y ∈ W) (hyR : y ∉ R) : r y < 0 := by
    obtain ⟨a, ha, hyV⟩ := mem_iUnion₂.mp hyW
    have h := Finset.sum_lt_sum (fun b (_ : b ∈ s) => hnonpos b y hyR)
      ⟨a, ha, hneg a y hyV hyR⟩
    simpa only [Finset.sum_const_zero] using h
  refine ⟨r, W, isOpen_iUnion (fun a => isOpen_iUnion (fun _ => hV a)), hs,
    continuous_finsetSum s (fun a _ => hgc a), ?_, hrnonneg, hrnonpos, hrzero, ?_⟩
  · intro i
    exact locallyPiecewiseAffineOn_finset_sum s (e i).open_target
      (fun a => g a ∘ (e i).symm) (fun a _ => hgPL a i)
  · intro y hyW
    have hcut : y ∈ R ↔ 0 ≤ r y := by
      refine ⟨hrnonneg y, ?_⟩
      intro hy
      by_contra hyR
      exact (not_le_of_gt (hrneg y hyW hyR)) hy
    refine ⟨hcut, ⟨hrzero y, ?_⟩, ⟨hrpos y hyW, ?_⟩⟩
    · intro hyzero
      have hyR := hcut.mpr hyzero.symm.le
      apply (mem_frontier_iff_notMem_interior hyR).mpr
      intro hyint
      exact (ne_of_gt (hrpos y hyW hyint)) hyzero
    · intro hypos
      have hyR := hcut.mpr hypos.le
      apply (mem_interior_iff_notMem_frontier hyR).mpr
      intro hyfront
      exact (ne_of_gt hypos) (hrzero y hyfront)

/-- A compact subset of the original halfspace region has an actual
global chartwise PL defining function on an open neighborhood of the
entire subset. All three sign loci retain the original sets exactly;
no affine boundary function or cut supplier is assumed.
See Dehn derivation 006 and Hatcher Theorem 3.1, pp. 45--46. -/
theorem exists_PL_defining_cut_near_compact
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ y : M, ∃ i, y ∈ (e i).source)
    {R A : Set M} (hA : IsCompact A) (hAR : A ⊆ R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (W : Set M), IsOpen W ∧ A ⊆ W ∧ Continuous r ∧
      (∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target) ∧
      ∀ y ∈ W, (y ∈ R ↔ 0 ≤ r y) ∧
        (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y) := by
  obtain ⟨r, W, hW, hAW, hr, hrPL, _, _, _, hsign⟩ :=
    exists_PL_defining_cut_near_compact_with_signs e hcompat hcover hA hAR hboundary
  exact ⟨r, W, hW, hAW, hr, hrPL, hsign⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineHalfspaceSubcomplex
section
/-!
# Subcomplexes in finite affine halfspace intersections

In an aligned complex, the faces whose vertices satisfy all the
inequalities give the exact intersection carrier. See Hudson
1969, pp. 12--14 and M76 derivation 126.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Retain all faces with vertices in a finite intersection of
closed affine halfspaces. See Hudson pp. 12--14 and derivation 126. -/
def affineHalfspaceSubcomplex (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ v ∈ s, ∀ A ∈ H, A v ≤ 0}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun v hv => hs.2 v (hts hv)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- The halfspace subcomplex is finite when its parent is finite.
See Hudson pp. 12--14 and M76 derivation 126. -/
theorem affineHalfspaceSubcomplex_finite (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hK : K.faces.Finite) :
    (K.affineHalfspaceSubcomplex H).faces.Finite := hK.subset (fun _ hs => hs.1)

/-- Alignment with every bounding hyperplane identifies the
halfspace subcomplex carrier with the complete intersection.
See Hudson pp. 12--14 and M76 derivation 126. -/
theorem affineHalfspaceSubcomplex_space (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hH : ∀ A ∈ H, K.RespectsAffineHyperplane A) :
    (K.affineHalfspaceSubcomplex H).space = K.space ∩ {x | ∀ A ∈ H, A x ≤ 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    refine ⟨K.convexHull_subset_space hs.1 hxs, fun A hA => ?_⟩
    exact convexHull_min (fun v hv => hs.2 v hv A hA)
      ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
  · rintro ⟨hxK, hxH⟩
    obtain ⟨s, hs, hxs, hverts⟩ := K.exists_face_in_halfspaces H hH hxK hxH
    exact mem_space_iff.mpr ⟨s, ⟨hs, hverts⟩, hxs⟩

/-- A finite polyhedron intersected with finitely many closed
affine halfspaces has a finite triangulation with exact carrier.
See Hudson pp. 12--14 and M76 derivation 126. -/
theorem exists_finite_triangulation_inter_halfspaces [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = K.space ∩ {x | ∀ A ∈ H, A x ≤ 0} := by
  classical
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRK, _, hRH⟩ := K.exists_subdivision_respectsAffineHyperplanes hK hN H
  exact ⟨R.affineHalfspaceSubcomplex H, R.affineHalfspaceSubcomplex_finite H hR,
    (R.affineHalfspaceSubcomplex_space H hRH).trans (by rw [hRK.space_eq])⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ScalarPairSubcomplex
section
/-!
# The whole nonnegative and zero loci in one finite pair

One actual common subdivision respects both signs of the affine
scalar. Its retained halfspace and zero faces give a genuine
subcomplex pair with exact entire carriers. See Hudson, pp. 12--14,
and Dehn derivations 022 section 3 and 023 section 4.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual finite subdivision constructs the full nonnegative
carrier and its entire zero subcomplex for any affine scalar,
including a constant scalar. See Dehn derivation 023, section 4. -/
theorem exists_finite_nonnegative_zero_pair
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (ell : E →ᵃ[ℝ] ℝ) :
    ∃ P Z : SimplicialComplex ℝ E, P.faces.Finite ∧ Z ≤ P ∧
      P.space = K.space ∩ {x | 0 ≤ ell x} ∧
      Z.space = K.space ∩ {x | ell x = 0} := by
  classical
  let cuts : Finset (E →ᵃ[ℝ] ℝ) := {ell, -ell}
  let n := hK.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨L, hL, hLK, _, hcuts⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hK hn cuts
  let P := L.affineHalfspaceSubcomplex {-ell}
  let Z := L.affineHalfspaceSubcomplex cuts
  have hZP : Z ≤ P := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro v hv a ha
    rcases Finset.mem_singleton.mp ha with rfl
    exact hs.2 v hv (-ell) (by simp [cuts])
  refine ⟨P, Z, L.affineHalfspaceSubcomplex_finite {-ell} hL, hZP, ?_, ?_⟩
  · rw [L.affineHalfspaceSubcomplex_space {-ell} (by
      intro a ha
      rcases Finset.mem_singleton.mp ha with rfl
      exact hcuts (-ell) (by simp [cuts])), hLK.space_eq]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    change (x ∈ K.space ∧ -ell x ≤ 0) ↔ (x ∈ K.space ∧ 0 ≤ ell x)
    rw [neg_nonpos]
  · rw [L.affineHalfspaceSubcomplex_space cuts hcuts, hLK.space_eq]
    ext x
    simp only [cuts, mem_inter_iff, mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    change (x ∈ K.space ∧ ell x ≤ 0 ∧ -ell x ≤ 0) ↔
      (x ∈ K.space ∧ ell x = 0)
    rw [neg_nonpos]
    exact and_congr_right fun _ =>
      ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.FinitePLProduct
section
/-!
# Finite products of PL coordinate maps

A finite family of face-affine maps on one finite carrier admits
one common source subdivision and a face-affine product map. See
Hudson 1969, pp. 12--19, Hamilton 1976, p. 69 and M76 derivation
258. The starting carrier is retained so empty index families
remain meaningful.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite dependent family of finite PL maps on one carrier
has a finite PL product after a common simplicial refinement.
The theorem is stated with an explicit starting complex so it
also covers an empty family. See Hudson pp. 12--19 and M76
derivation 258. -/
theorem FinitePiecewiseAffineOn.pi_on_complex
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : ∀ i, E → F i}
    (hf : ∀ i, FinitePiecewiseAffineOn (f i) K.space) :
    FinitePiecewiseAffineOn (fun x i => f i x) K.space := by
  classical
  have hstep : ∀ t : Finset ι, ∃ L : SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.space = K.space ∧
      ∀ i ∈ t, L.AffineOnFaces (f i) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        exact ⟨K, hK, rfl, by simp⟩
    | @insert i t hi ih =>
        obtain ⟨L, hL, hLK, hprev⟩ := ih
        obtain ⟨Ki, hKi, hKiK, hfi⟩ := hf i
        obtain ⟨R, hR, hRL, hRi⟩ :=
          SimplicialComplex.exists_common_finite_subdivision L Ki hL hKi
            (hLK.trans hKiK.symm)
        refine ⟨R, hR, hRL.space_eq.trans hLK, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hRi.affineOnFaces hfi
        · exact hRL.affineOnFaces (hprev j hj)
  obtain ⟨L, hL, hLK, hall⟩ := hstep Finset.univ
  refine ⟨L, hL, hLK, ?_⟩
  intro s hs
  choose a ha using fun i => hall i (Finset.mem_univ i) s hs
  let b : E →ᴬ[ℝ] (∀ i, F i) :=
    ⟨AffineMap.pi (fun i => (a i).toAffineMap), continuous_pi (fun i => (a i).continuous)⟩
  refine ⟨b, ?_⟩
  intro x hx
  funext i
  exact ha i hx

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.LocallyPLProduct
section
/-!
# Finite products of local PL formulas

Intersect the finitely many coordinate neighborhoods and pass
to one finite carrier before forming a common source subdivision.
See Hudson 1969, pp. 12--19, Hamilton 1976, p. 69 and M76
derivation 258.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite product of locally PL maps is locally PL on their
common open source. Openness is explicit because an empty
coordinate family supplies no source information. See Hudson
pp. 12--19 and M76 derivation 258. -/
theorem LocallyPiecewiseAffineOn.pi
    {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] {f : ∀ i, E → F i} {U : Set E}
    (hU : IsOpen U) (hf : ∀ i, LocallyPiecewiseAffineOn (f i) U) :
    LocallyPiecewiseAffineOn (fun x i => f i x) U := by
  classical
  intro x hx
  choose K hK hxK hKU hfK using fun i => hf i x hx
  let V : Set E := U ∩ ⋂ i, interior (K i).space
  have hV : IsOpen V := hU.inter (isOpen_iInter_of_finite fun _ => isOpen_interior)
  have hxV : x ∈ V := ⟨hx, mem_iInter.mpr hxK⟩
  obtain ⟨L, hL, hxL, hLV⟩ :=
    SimplicialComplex.exists_finite_neighborhood_subset_normed
      isCompact_singleton hV (singleton_subset_iff.mpr hxV)
  have hfi (i : ι) : FinitePiecewiseAffineOn (f i) L.space :=
    (hfK i).finitePiecewiseAffineOn (hK i) |>.restrict L hL
      (fun _ hy => interior_subset (mem_iInter.mp (hLV hy).2 i))
  obtain ⟨R, hR, hRL, hfR⟩ := FinitePiecewiseAffineOn.pi_on_complex L hL hfi
  refine ⟨R, hR, ?_, ?_, hfR⟩
  · rw [hRL]
    exact hxL (mem_singleton x)
  · rw [hRL]
    exact fun _ hy => (hLV hy).1

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Graphs.CompactPLCoreGraph
section
/-!
# Finite PL graph coordinates around a compact core

Finitely many actual chart graph blocks separate the entire
compact core union from every other point of the original
space. The blocks retain their original chart coordinates on
open neighborhoods covering the prescribed compact set.
See Hamilton 1976, p. 69, Hudson 1969, pp. 15--19 and
M76 derivation 270. The ambient space need not be compact.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A compact set in an actual PL atlas has finitely many
compact chart cores inside its prescribed open neighborhood
and one global locally PL graph map separating every point
of their union from all other points of the original space.
See Hamilton p. 69, Hudson pp. 15--19 and derivation 270. -/
theorem exists_locallyPL_graph_separating_compact_core
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : IsCompact A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (c : s → ι) (Q : s → Set M) (F : M → (s → ℝ × E)),
      (∀ i, IsCompact (Q i)) ∧ (∀ i, Q i ⊆ (e (c i)).source ∩ W) ∧
      A ⊆ ⋃ i, interior (Q i) ∧ Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ i, EqOn (fun x => F x i) (fun x => (1, e (c i) x)) (Q i)) ∧
      ∀ x ∈ ⋃ i, Q i, ∀ y : M, F x = F y → x = y := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (Q : Set M),
      IsCompact Q ∧ (x : M) ∈ interior Q ∧ Q ⊆ (e i).source ∩ W := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨Q, hQ, hxQ, hQi⟩ := exists_compact_subset
      ((e i).open_source.inter hW) ⟨hxi, hAW x.property⟩
    exact ⟨i, Q, hQ, hxQ, hQi⟩
  choose i Q hQ hxQ hQi using hchoose
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover (fun x : A => interior (Q x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxQ ⟨x, hx⟩⟩)
  let c : s → ι := fun a => i a
  let Q' : s → Set M := fun a => Q a
  choose f C hC hCe hfcont hfzero hfeq hfbound hfrecover hfPL using
    fun a : s => (e (c a)).exists_compactly_supported_PL_graph_block
      (hQ a) (fun _ hx => (hQi a hx).1)
  let F : M → (s → ℝ × E) := fun x a => f a x
  refine ⟨s, c, Q', F, fun a => hQ a, fun a => hQi a, ?_,
    continuous_pi hfcont, ?_, hfeq, ?_⟩
  · intro x hx
    obtain ⟨a, has, hxQ'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨a, has⟩, hxQ'⟩
  · intro j
    exact LocallyPiecewiseAffineOn.pi (e j).open_target
      (fun a => hfPL a (e j) (hcompat j (c a)))
  · intro x hx y hxy
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    have hblock : f a x = f a y := congrFun hxy a
    have hfx : f a x = (1, e (c a) x) := hfeq a hxa
    have hfy : (f a y).1 = 1 := by rw [← hblock, hfx]
    obtain ⟨hye, hycoord⟩ := hfrecover a y hfy
    apply (e (c a)).injOn (hQi a hxa).1 hye
    have hcoord := congrArg Prod.snd hblock
    simpa only [hfx, hycoord] using hcoord

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactLocallyPLImage
section
/-!
# The finite geometric image of a compact locally PL injection

Construct local embedded finite complexes from actual chartwise
PL witnesses, select a finite cover, and triangulate their exact
union. See Hudson 1969, pp. 12--19, Hamilton 1976, p. 69 and
M76 derivation 258. The image patches are produced internally.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E V : Type*} [TopologicalSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A chartwise locally PL injection from a compact space has
an actual finite geometric triangulation of its entire range.
No finite image cover is assumed. See Hudson pp. 12--19,
Hamilton p. 69 and M76 derivation 258. -/
theorem exists_finite_triangulation_range_of_locallyPL
    {ι : Type*} (e : ι → OpenPartialHomeomorph M E) (F : M → V)
    (hFinj : Function.Injective F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) :
    ∃ K : SimplicialComplex ℝ V, K.faces.Finite ∧ K.space = range F := by
  classical
  choose c hc using hcover
  choose L hL hxL hLt hFL using fun x =>
    hFPL (c x) (e (c x) x) ((e (c x)).mapsTo (hc x))
  have hlocalinj (x : M) : InjOn (F ∘ (e (c x)).symm) (L x).space := by
    intro y hy z hz hyz
    exact (e (c x)).symm.injOn (hLt x hy) (hLt x hz) (hFinj hyz)
  let J : M → SimplicialComplex ℝ V :=
    fun x => (hFL x).embeddedImage (hlocalinj x)
  have hJ (x : M) : (J x).faces.Finite :=
    (hFL x).embeddedImage_finite (hlocalinj x) (hL x)
  have hJs (x : M) : (J x).space = (F ∘ (e (c x)).symm) '' (L x).space :=
    (hFL x).embeddedImage_space (hlocalinj x)
  let U : M → Set M :=
    fun x => (e (c x)).source ∩ (e (c x)) ⁻¹' interior (L x).space
  have hU (x : M) : IsOpen (U x) :=
    (e (c x)).continuousOn.isOpen_inter_preimage (e (c x)).open_source isOpen_interior
  have hxU (x : M) : x ∈ U x := ⟨hc x, hxL x⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
  obtain ⟨K, hK, hKs, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion
    (fun x : t => J x) (fun x => hJ x)
  refine ⟨K, hK, hKs.trans ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    rw [hJs x] at hx
    obtain ⟨y, _, hy⟩ := hx
    exact ⟨(e (c x)).symm y, hy⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    apply mem_iUnion.mpr
    refine ⟨⟨x, hxt⟩, ?_⟩
    rw [hJs x]
    refine ⟨e (c x) y, interior_subset hyU.2, ?_⟩
    change F ((e (c x)).symm (e (c x) y)) = F y
    rw [(e (c x)).left_inv hyU.1]

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactPLImageNeighborhood
section
/-!
# Finite polyhedral images of compact PL neighborhoods

An actual locally PL map injective near a compact set embeds
a smaller compact neighborhood as a finite geometric carrier.
Every chart piece is constructed inside the same prescribed
open injectivity domain. See Hamilton 1976, p. 69, Hudson 1969,
pp. 12--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E G ι : Type*} [TopologicalSpace M] [T2Space M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A continuous chartwise locally PL map injective on an
open set identifies a smaller compact neighborhood of any
compact subset with an actual finite polyhedron. The entire
original map is retained on that neighborhood. See Hamilton
p. 69, Hudson pp. 12--19 and M76 derivation 270. -/
theorem exists_compact_finitePL_image_neighborhood
    (e : ι → OpenPartialHomeomorph M E) (F : M → G) (hF : Continuous F)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    (hFPL : ∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target)
    {A U : Set M} (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U)
    (hinj : InjOn F U) :
    ∃ (C : Set M) (K : SimplicialComplex ℝ G) (H : C ≃ₜ K.space),
      IsCompact C ∧ A ⊆ interior C ∧ C ⊆ U ∧ K.faces.Finite ∧
      K.space = F '' C ∧ ∀ x : C, (H x : G) = F x := by
  classical
  have hchoose (x : A) : ∃ (i : ι) (L : SimplicialComplex ℝ E),
      (x : M) ∈ (e i).source ∧ L.faces.Finite ∧
      e i x ∈ interior L.space ∧ L.space ⊆ (e i).target ∧
      MapsTo (e i).symm L.space U ∧ L.AffineOnFaces (F ∘ (e i).symm) := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨J, hJ, hxJ, _, hFJ⟩ := hFPL i (e i x) ((e i).mapsTo hxi)
    let V : Set E := (e i).target ∩ (e i).symm ⁻¹' U
    have hV : IsOpen V :=
      (e i).symm.continuousOn.isOpen_inter_preimage (e i).open_target hU
    have hxV : e i x ∈ V := by
      refine ⟨(e i).mapsTo hxi, ?_⟩
      change (e i).symm (e i x) ∈ U
      rw [(e i).left_inv hxi]
      exact hAU x.property
    obtain ⟨L, hL, hxL, hLV, hFL⟩ :=
      hFJ.exists_finite_neighborhood hJ (isCompact_singleton (x := e i x)) hV
        (singleton_subset_iff.mpr ⟨hxJ, hxV⟩)
    exact ⟨i, L, hxi, hL, hxL (mem_singleton _),
      fun y hy => (hLV hy).2.1, fun y hy => (hLV hy).2.2, hFL⟩
  choose c L hc hL hxL hLt hLU hFL using hchoose
  have hlocalinj (x : A) : InjOn (F ∘ (e (c x)).symm) (L x).space := by
    intro y hy z hz hyz
    exact (e (c x)).symm.injOn (hLt x hy) (hLt x hz)
      (hinj (hLU x hy) (hLU x hz) hyz)
  let J : A → SimplicialComplex ℝ G := fun x => (hFL x).embeddedImage (hlocalinj x)
  have hJ (x : A) : (J x).faces.Finite :=
    (hFL x).embeddedImage_finite (hlocalinj x) (hL x)
  have hJs (x : A) : (J x).space = (F ∘ (e (c x)).symm) '' (L x).space :=
    (hFL x).embeddedImage_space (hlocalinj x)
  let D : A → Set M := fun x => (e (c x)).symm '' (L x).space
  have hD (x : A) : IsCompact (D x) :=
    ((L x).isCompact_space_of_finite (hL x)).image_of_continuousOn
      ((e (c x)).symm.continuousOn.mono (hLt x))
  have hDU (x : A) : D x ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hLU x hy
  let B : A → Set M := fun x =>
    (e (c x)).source ∩ (e (c x)) ⁻¹' interior (L x).space
  have hB (x : A) : IsOpen (B x) :=
    (e (c x)).continuousOn.isOpen_inter_preimage (e (c x)).open_source isOpen_interior
  have hxB (x : A) : (x : M) ∈ B x := ⟨hc x, hxL x⟩
  have hBD (x : A) : B x ⊆ D x := by
    intro y hy
    exact ⟨e (c x) y, interior_subset hy.2, (e (c x)).left_inv hy.1⟩
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover B hB
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
  let C : Set M := ⋃ x : s, D x
  have hC : IsCompact C := isCompact_iUnion (fun x : s => hD x)
  have hCU : C ⊆ U := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp hx
    exact hDU a hxa
  have hAC : A ⊆ interior C := by
    intro x hx
    obtain ⟨a, has, hxa⟩ := mem_iUnion₂.mp (hs hx)
    have hBaC : B a ⊆ C := fun y hy => mem_iUnion.mpr ⟨⟨a, has⟩, hBD a hy⟩
    exact interior_maximal hBaC (hB a) hxa
  obtain ⟨K, hK, hKs, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion
    (fun x : s => J x) (fun x => hJ x)
  have hKC : K.space = F '' C := by
    rw [hKs]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx⟩ := mem_iUnion.mp hz
      rw [hJs x] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨(e (c x)).symm y,
        mem_iUnion.mpr ⟨x, ⟨y, hy, rfl⟩⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      obtain ⟨y, hy, hyx⟩ := ha
      apply mem_iUnion.mpr
      refine ⟨a, ?_⟩
      rw [hJs a]
      exact ⟨y, hy, congrArg F hyx⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let H0 : C ≃ₜ F '' C := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn F C (hinj.mono hCU))
    ((hF.continuousOn : ContinuousOn F C).domRestrict.subtype_mk _)
  let H := H0.trans (Homeomorph.setCongr hKC.symm)
  exact ⟨C, K, H, hC, hAC, hCU, hK, hKC, fun _ => rfl⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactPLNeighborhoodModel
section
/-!
# A finite geometric model around a compact PL core

Compact graph blocks and actual local image triangulations
model a neighborhood of the original compact set inside its
prescribed open region. Original chart coordinates near every
modelled point are ambient linear projections of the same map.
See Hamilton 1976, p. 69, Hudson 1969, pp. 12--19 and M76
derivation 270. No global triangulation or disk embedding is
assumed or concluded.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every compact set in an actual PL atlas has a compact
finite-polyhedron neighborhood model inside a prescribed open
region. The same map is locally PL in all supplied charts,
and original chart coordinates around every modelled point
are retained as actual ambient affine projections. See
Hamilton p. 69, Hudson pp. 12--19 and M76 derivation 270. -/
theorem exists_compact_PL_neighborhood_model
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {A W : Set M} (hA : IsCompact A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (F : M → (s → ℝ × E)) (C : Set M)
      (K : SimplicialComplex ℝ (s → ℝ × E)) (H : C ≃ₜ K.space),
      IsCompact C ∧ A ⊆ interior C ∧ C ⊆ W ∧ K.faces.Finite ∧
      Continuous F ∧ (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ x : C, (H x : s → ℝ × E) = F x) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set M) (a : (s → ℝ × E) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  classical
  obtain ⟨s, c, Q, F, _, hQe, hAQ, hFc, hFPL, hproj, hsep⟩ :=
    exists_locallyPL_graph_separating_compact_core e hcompat hcover hA hW hAW
  let V : Set M := ⋃ i, interior (Q i)
  have hV : IsOpen V := isOpen_iUnion (fun _ => isOpen_interior)
  have hVQ : V ⊆ ⋃ i, Q i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, interior_subset hxi⟩
  have hVW : V ⊆ W := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hVQ hx)
    exact (hQe i hxi).2
  have hinj : InjOn F V := fun x hx _ _ hxy => hsep x (hVQ hx) _ hxy
  obtain ⟨C, K, H, hC, hAC, hCV, hK, _, hHF⟩ :=
    exists_compact_finitePL_image_neighborhood e F hFc hcover hFPL hA hV hAQ hinj
  refine ⟨s, F, C, K, H, hC, hAC, hCV.trans hVW, hK, hFc, hFPL, hHF, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hCV hx)
  let a : (s → ℝ × E) →ᴬ[ℝ] E :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.proj i)).toContinuousAffineMap
  refine ⟨c i, interior (Q i), a, isOpen_interior, hxi,
    fun y hy => (hQe i (interior_subset hy)).1, ?_⟩
  intro y hy
  exact congrArg Prod.snd (hproj i (interior_subset hy))

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.CompactPLScalarNeighborhoodModel
section
/-!

# A compact original graph model retaining its cutting scalar

Append an actual original PL scalar to the existing compact
graph coordinates, then take a smaller finite image model.
The same scalar is literally the last affine coordinate, and
all original local chart projections are retained through
the first projection. See Hatcher, Theorem 3.1, pp. 45--46,
Hamilton 1976, p. 69 and M76 derivation 270.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

/-- A compact original PL neighborhood has a finite graph
model whose last coordinate is the entire supplied scalar.
The same graph map retains original chart-coordinate
projections around every modelled point. No sign or frontier
claim is made for an arbitrary scalar. See Hatcher Theorem
3.1, pp. 45--46, Hamilton p. 69 and M76 derivation 270. -/
theorem exists_compact_PL_scalar_neighborhood_model
    {M E ι : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {r : M → ℝ} (hr : Continuous r)
    (hrPL : ∀ i, LocallyPiecewiseAffineOn (r ∘ (e i).symm) (e i).target)
    {A W : Set M} (hA : IsCompact A) (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ (s : Finset A) (G : M → (s → ℝ × E) × ℝ) (D : Set M)
      (K : SimplicialComplex ℝ ((s → ℝ × E) × ℝ)) (H : D ≃ₜ K.space),
      IsCompact D ∧ A ⊆ interior D ∧ D ⊆ W ∧ K.faces.Finite ∧
      Continuous G ∧ (∀ i, LocallyPiecewiseAffineOn (G ∘ (e i).symm) (e i).target) ∧
      (∀ x : M, (G x).2 = r x) ∧ K.space = G '' D ∧
      (∀ x : D, (H x : (s → ℝ × E) × ℝ) = G x) ∧
      ∀ x ∈ D, ∃ (i : ι) (V : Set M) (a : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ G) (e i) V := by
  classical
  obtain ⟨s, F, C, J, H, hC, hAC, hCW, hJ, hF, hFPL, hHF, hproj⟩ :=
    exists_compact_PL_neighborhood_model e hcompat hcover hA hW hAW
  have hFinj : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  let G : M → (s → ℝ × E) × ℝ := fun x => (F x, r x)
  have hG : Continuous G := hF.prodMk hr
  have hGPL (i : ι) : LocallyPiecewiseAffineOn (G ∘ (e i).symm) (e i).target :=
    (hFPL i).prod_mk (hrPL i)
  have hGinj : InjOn G (interior C) := by
    intro x hx y hy hxy
    exact hFinj (interior_subset hx) (interior_subset hy) (congrArg Prod.fst hxy)
  obtain ⟨D, K, H', hD, hAD, hDC, hK, hKG, hHG⟩ :=
    exists_compact_finitePL_image_neighborhood e G hG hcover hGPL
      hA isOpen_interior hAC hGinj
  refine ⟨s, G, D, K, H', hD, hAD, hDC.trans (interior_subset.trans hCW),
    hK, hG, hGPL, fun _ => rfl, hKG, hHG, ?_⟩
  intro x hx
  obtain ⟨i, V, a, hV, hxV, hVe, hVa⟩ := hproj x (interior_subset (hDC hx))
  let b : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E :=
    a.comp (ContinuousLinearMap.fst ℝ (s → ℝ × E) ℝ).toContinuousAffineMap
  exact ⟨i, V, b, hV, hxV, hVe, fun _ hy => hVa hy⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Topology.OriginalCompactPairModel
section
/-!
# A finite pair around the original continuous compact image

The original defining cut and scalar graph model construct a finite
pair for the original region and its entire old boundary near the
compact image. The same graph map, its actual inverse and all local
affine projections to the original charts are retained.
See Hatcher, Theorem 3.1, p. 45, and Dehn derivations 022 section 3
and 023 section 4.
-/

set_option autoImplicit false

open Set Geometry

namespace OpenPartialHomeomorph

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The original atlas and compact image construct one actual finite
region/boundary pair. Both carriers and the original inverse are
literal, including all original boundary points in the compact model.
See Dehn derivation 023, section 4. -/
theorem exists_compact_original_PL_pair_model
    (e : ι → OpenPartialHomeomorph M E)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {R A : Set M} (hR : IsClosed R) (hA : IsCompact A) (hAR : A ⊆ R)
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (s : Finset A) (G : M → (s → ℝ × E) × ℝ) (C : Set M)
      (P Z : SimplicialComplex ℝ ((s → ℝ × E) × ℝ))
      (H : (C ∩ R : Set M) ≃ₜ P.space),
      IsCompact C ∧ A ⊆ interior C ∧ P.faces.Finite ∧ Z ≤ P ∧
      Continuous G ∧
      (∀ i, LocallyPiecewiseAffineOn (G ∘ (e i).symm) (e i).target) ∧
      P.space = G '' (C ∩ R) ∧ Z.space = G '' (C ∩ frontier R) ∧
      (∀ x : (C ∩ R : Set M), (H x : (s → ℝ × E) × ℝ) = G x) ∧
      (∀ x : (C ∩ R : Set M), (H x : (s → ℝ × E) × ℝ) ∈ Z.space ↔
        (x : M) ∈ frontier R) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set M) (a : ((s → ℝ × E) × ℝ) →ᴬ[ℝ] E),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ G) (e i) V := by
  classical
  obtain ⟨r, W, hW, hAW, hr, hrPL, hcut⟩ :=
    exists_PL_defining_cut_near_compact e hcompat hcover hA hAR hboundary
  obtain ⟨s, G, C, K, H₀, hC, hAC, hCW, hK, hG, hGPL, hscalar,
      hKG, hHG, hcharts⟩ :=
    exists_compact_PL_scalar_neighborhood_model e hcompat hcover hr hrPL hA hW hAW
  let ell : ((s → ℝ × E) × ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.snd ℝ (s → ℝ × E) ℝ).toAffineMap
  have hell (x : M) : ell (G x) = r x := hscalar x
  obtain ⟨P, Z, hP, hZP, hPs, hZs⟩ := K.exists_finite_nonnegative_zero_pair hK ell
  have hPi : P.space = G '' (C ∩ R) := by
    rw [hPs, hKG]
    ext z
    constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hx⟩
      change 0 ≤ ell (G x) at hx
      rw [hell] at hx
      have hxR : x ∈ R := (hcut x (hCW hxC)).1.mpr hx
      exact ⟨x, ⟨hxC, hxR⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, hxR⟩, rfl⟩
      refine ⟨mem_image_of_mem G hxC, ?_⟩
      change 0 ≤ ell (G x)
      rw [hell]
      exact (hcut x (hCW hxC)).1.mp hxR
  have hZi : Z.space = G '' (C ∩ frontier R) := by
    rw [hZs, hKG]
    ext z
    constructor
    · rintro ⟨⟨x, hxC, rfl⟩, hx⟩
      change ell (G x) = 0 at hx
      rw [hell] at hx
      have hxR : x ∈ frontier R := (hcut x (hCW hxC)).2.1.mpr hx
      exact ⟨x, ⟨hxC, hxR⟩, rfl⟩
    · rintro ⟨x, ⟨hxC, hxR⟩, rfl⟩
      refine ⟨mem_image_of_mem G hxC, ?_⟩
      change ell (G x) = 0
      rw [hell]
      exact (hcut x (hCW hxC)).2.1.mp hxR
  have hGinj : InjOn G C := by
    intro x hx y hy hxy
    have he : H₀ ⟨x, hx⟩ = H₀ ⟨y, hy⟩ := Subtype.ext
      ((hHG ⟨x, hx⟩).trans (hxy.trans (hHG ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H₀.injective he)
  let : CompactSpace (C ∩ R : Set M) := isCompact_iff_compactSpace.mp (hC.inter_right hR)
  let H₁ : (C ∩ R : Set M) ≃ₜ G '' (C ∩ R) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn G (C ∩ R) (hGinj.mono inter_subset_left))
    ((hG.comp continuous_subtype_val).subtype_mk _)
  let H : (C ∩ R : Set M) ≃ₜ P.space := H₁.trans (Homeomorph.setCongr hPi.symm)
  have hH (x : (C ∩ R : Set M)) : (H x : (s → ℝ × E) × ℝ) = G x := rfl
  refine ⟨s, G, C, P, Z, H, hC, hAC, hP, hZP, hG, hGPL, hPi, hZi,
    hH, ?_, hcharts⟩
  intro x
  rw [hH, hZi]
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact hGinj hy.1 x.property.1 hyx ▸ hy.2
  · exact fun hx => ⟨x, ⟨x.property.1, hx⟩, rfl⟩

end OpenPartialHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.ContractibleBallExtension
section
/-!
# Extending sphere maps into contractible targets

A nullhomotopy descends through radial sphere coordinates to the
closed ball. Thus every continuous sphere map into a contractible
space extends over the ball, including dimension zero. See Cairns
1940, Section 8, p. 804, and M76 derivation 43.
-/

set_option autoImplicit false

open Set Metric unitInterval NormedSpace

namespace ContinuousMap

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Y]

/-- A nullhomotopic sphere map extends continuously over the
closed unit ball, with exact agreement on the whole sphere.
See Cairns p. 804 and M76 derivation 43. -/
theorem Nullhomotopic.exists_closedBall_extension (f : C(sphere (0 : E) 1, Y))
    (hf : f.Nullhomotopic) :
    ∃ g : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, g ⟨x, sphere_subset_closedBall x.property⟩ = f x := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  rcases subsingleton_or_nontrivial E with hE | hE
  · let := hE
    refine ⟨ContinuousMap.const _ y, ?_⟩
    intro x
    have hn := norm_eq_of_mem_sphere x
    rw [Subsingleton.elim (x : E) 0, norm_zero] at hn
    exact (zero_ne_one hn).elim
  · let := hE
    let q := unitSphereRadialMap E
    have hq : Topology.IsQuotientMap q := isQuotientMap_unitSphereRadialMap E
    have hfactor : Function.FactorsThrough H.symm.toContinuousMap q := by
      intro z w hzw
      obtain ⟨ht, hz | hu⟩ := (unitSphereRadialMap_eq_iff E z w).mp hzw
      · have hw : w.1 = 0 := ht.symm.trans hz
        change H.symm (z.1, z.2) = H.symm (w.1, w.2)
        rw [hz, hw, H.symm.apply_zero, H.symm.apply_zero]
        rfl
      · exact congrArg H.symm.toContinuousMap (Prod.ext ht hu)
    let g := hq.lift H.symm.toContinuousMap hfactor
    refine ⟨g, ?_⟩
    intro x
    have hqx : q (1, x) = ⟨x, sphere_subset_closedBall x.property⟩ :=
      Subtype.ext (one_smul ℝ (x : E))
    rw [← hqx]
    exact (congrArg (fun k : C(I × sphere (0 : E) 1, Y) => k (1, x))
      (hq.lift_comp H.symm.toContinuousMap hfactor)).trans (H.symm.apply_one x)

variable [ContractibleSpace Y]

/-- Every sphere map into a contractible target has a continuous
closed-ball extension. Target compactness and separation are not
required. See Cairns p. 804 and M76 derivation 43. -/
theorem exists_closedBall_extension_of_contractible (f : C(sphere (0 : E) 1, Y)) :
    ∃ g : C(closedBall (0 : E) 1, Y),
      ∀ x : sphere (0 : E) 1, g ⟨x, sphere_subset_closedBall x.property⟩ = f x := by
  have hf : f.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic Y).comp_left f
  exact hf.exists_closedBall_extension f

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ContractibleConvexExtension
section
/-!
# Extending frontier maps across convex cores

Gauge coordinates carry a bounded convex body's closure and frontier
to the closed ball and sphere. Thus maps into a contractible target
extend across the body with exact boundary agreement. See Cairns
1940, Section 8, p. 804, and M76 derivation 43.
-/

set_option autoImplicit false

open Set Metric

namespace ContinuousMap

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Y] [ContractibleSpace Y]

/-- Every continuous frontier map of a closed bounded convex
body with nonempty interior extends across the body into the same
contractible target. Apply this in a core's affine span.
See Cairns p. 804 and M76 derivation 43. -/
theorem exists_convexBody_extension_of_contractible {s : Set E}
    (hs : IsClosed s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    (hb : Bornology.IsBounded s) (f : C(frontier s, Y)) :
    ∃ g : C(s, Y), ∀ x : frontier s, g ⟨x, hs.frontier_subset x.property⟩ = f x := by
  obtain ⟨e, _, heclosure, hefrontier⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  have hes : e '' s = closedBall (0 : E) 1 := by
    simpa only [hs.closure_eq] using heclosure
  let a : frontier s ≃ₜ sphere (0 : E) 1 :=
    (e.image (frontier s)).trans (Homeomorph.setCongr hefrontier)
  let b : s ≃ₜ closedBall (0 : E) 1 :=
    (e.image s).trans (Homeomorph.setCongr hes)
  obtain ⟨g, hg⟩ := (f.comp ⟨a.symm, a.symm.continuous⟩).exists_closedBall_extension_of_contractible
  refine ⟨g.comp ⟨b, b.continuous⟩, ?_⟩
  intro x
  have hcomm : b ⟨x, hs.frontier_subset x.property⟩ =
      ⟨a x, sphere_subset_closedBall (a x).property⟩ := Subtype.ext rfl
  change g (b ⟨x, hs.frontier_subset x.property⟩) = f x
  rw [hcomm, hg]
  exact congrArg f (a.symm_apply_apply x)

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.ContractibleIntrinsicExtension
section
/-!
# Extending maps from the intrinsic frontier of a convex core

Work in the direction space of the core's affine span. Intrinsic
frontier becomes ordinary frontier there, and the convex-body
extension applies without an ambient-interior assumption. See
Cairns 1940, Section 8, p. 804, and M76 derivation 43.
-/

set_option autoImplicit false

open Set

namespace ContinuousMap

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace Y] [ContractibleSpace Y]

/-- A map from the entire intrinsic frontier of a nonempty
compact convex set into a contractible target extends over the set.
This includes lower-dimensional cores in a larger ambient space.
See Cairns p. 804 and M76 derivation 43. -/
theorem exists_intrinsicFrontier_extension_of_contractible {s : Set E}
    (hs : IsCompact s) (hc : Convex ℝ s) (hne : s.Nonempty)
    (f : C(intrinsicFrontier ℝ s, Y)) :
    ∃ g : C(s, Y), ∀ x : intrinsicFrontier ℝ s,
      g ⟨x, intrinsicFrontier_subset hs.isClosed x.property⟩ = f x := by
  obtain ⟨p, hp⟩ := hne
  let A := affineSpan ℝ s
  let pA : A := ⟨p, subset_affineSpan ℝ s hp⟩
  let : Nonempty A := ⟨pA⟩
  let e : A.direction ≃ᵃⁱ[ℝ] A := AffineIsometryEquiv.vaddConst ℝ pA
  let a : A.direction →ᵃⁱ[ℝ] E := A.subtypeₐᵢ.comp e.toAffineIsometry
  let C : Set A.direction := a ⁻¹' s
  let B : Set A := Subtype.val ⁻¹' s
  have hrange : s ⊆ range a := by
    intro x hx
    refine ⟨e.symm ⟨x, subset_affineSpan ℝ s hx⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, subset_affineSpan ℝ s hx⟩)
  have hCcompact : IsCompact C := a.isometry.isEmbedding.isInducing.isCompact_preimage' hs hrange
  have hCconvex : Convex ℝ C := hc.affine_preimage a.toAffineMap
  have hCinterior : (interior C).Nonempty := by
    obtain ⟨_, q, hq, rfl⟩ := Set.Nonempty.intrinsicInterior hc ⟨p, hp⟩
    change (interior (e.toHomeomorph ⁻¹' B)).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    refine ⟨e.symm q, ?_⟩
    change e (e.symm q) ∈ interior B
    rwa [e.apply_symm_apply]
  have hfrontier : a '' frontier C = intrinsicFrontier ℝ s := by
    change (Subtype.val ∘ e.toHomeomorph) '' frontier (e.toHomeomorph ⁻¹' B) =
      Subtype.val '' frontier B
    rw [← e.toHomeomorph.preimage_frontier]
    calc
      (Subtype.val ∘ e.toHomeomorph) '' (e.toHomeomorph ⁻¹' frontier B) =
          Subtype.val '' (e.toHomeomorph '' (e.toHomeomorph ⁻¹' frontier B)) := by
        rw [image_image]
        rfl
      _ = Subtype.val '' frontier B := by
        rw [e.toHomeomorph.surjective.image_preimage]
  let b : C ≃ₜ s := a.isometry.isEmbedding.homeomorphOfSubsetRange hrange
  let d : frontier C ≃ₜ intrinsicFrontier ℝ s :=
    (a.isometry.isEmbedding.homeomorphImage (frontier C)).trans (Homeomorph.setCongr hfrontier)
  obtain ⟨g, hg⟩ := exists_convexBody_extension_of_contractible hCcompact.isClosed hCconvex
    hCinterior hCcompact.isBounded (f.comp ⟨d, d.continuous⟩)
  refine ⟨g.comp ⟨b.symm, b.symm.continuous⟩, ?_⟩
  intro x
  let z := d.symm x
  have hdz : a z = (x : E) := congrArg Subtype.val (d.apply_symm_apply x)
  have hcomm : b.symm ⟨x, intrinsicFrontier_subset hs.isClosed x.property⟩ =
      ⟨z, hCcompact.isClosed.frontier_subset z.property⟩ := by
    apply b.injective
    rw [b.apply_symm_apply]
    exact Subtype.ext hdz.symm
  change g (b.symm ⟨x, intrinsicFrontier_subset hs.isClosed x.property⟩) = f x
  rw [hcomm, hg]
  exact congrArg f (d.apply_symm_apply x)

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.StdSimplexCore
section
/-!
# Closed barycentric cores

The closed core of a simplex has all barycentric coordinates at
least the fixed threshold. It is compact, convex and nonempty below
the reciprocal vertex-count bound, so maps from its intrinsic
frontier into contractible targets extend across it. See Cairns
1940, Section 7(A), pp. 802--803, Section 8, p. 804, and M76
derivation 44.
-/

set_option autoImplicit false

open Set

variable (ι : Type*) [Fintype ι]

/-- The closed core, including its boundary, of the standard
simplex. See Cairns pp. 802--803 and M76 derivation 44. -/
def stdSimplexCore (η : ℝ) : Set (ι → ℝ) :=
  {q | (∀ i, η ≤ q i) ∧ ∑ i, q i = 1}

/-- All defining conditions of a barycentric core are closed.
See Cairns pp. 802--803 and M76 derivation 44. -/
theorem isClosed_stdSimplexCore (η : ℝ) : IsClosed (stdSimplexCore ι η) := by
  have he : stdSimplexCore ι η =
      (⋂ i, {q : ι → ℝ | η ≤ q i}) ∩ {q | ∑ i, q i = 1} := by
    ext q
    simp [stdSimplexCore]
  rw [he]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

/-- A barycentric core is convex, including at degenerate
thresholds. See Cairns pp. 802--803 and M76 derivation 44. -/
theorem convex_stdSimplexCore (η : ℝ) : Convex ℝ (stdSimplexCore ι η) := by
  intro q hq r hr a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · change η ≤ a * q i + b * r i
    calc
      η = a * η + b * η := by rw [← add_mul, hab, one_mul]
      _ ≤ a * q i + b * r i := add_le_add
        (mul_le_mul_of_nonneg_left (hq.1 i) ha) (mul_le_mul_of_nonneg_left (hr.1 i) hb)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hq.2, hr.2, mul_one, hab]

/-- At a nonnegative threshold the closed core is a subset of
the original simplex. See Cairns pp. 802--803 and M76 derivation 44. -/
theorem stdSimplexCore_subset_stdSimplex {η : ℝ} (hη : 0 ≤ η) :
    stdSimplexCore ι η ⊆ stdSimplex ℝ ι :=
  fun _ hq => ⟨fun i => hη.trans (hq.1 i), hq.2⟩

/-- A closed core is compact as a closed subset of its simplex.
See Cairns pp. 802--803 and M76 derivation 44. -/
theorem isCompact_stdSimplexCore {η : ℝ} (hη : 0 ≤ η) :
    IsCompact (stdSimplexCore ι η) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_stdSimplexCore ι η)
    (stdSimplexCore_subset_stdSimplex ι hη)

variable [Nonempty ι]

/-- The barycenter belongs to the closed core below the reciprocal
vertex-count threshold. See Cairns pp. 802--803 and M76 derivation 44. -/
theorem nonempty_stdSimplexCore {η : ℝ} (hη : (Fintype.card ι : ℝ) * η < 1) :
    (stdSimplexCore ι η).Nonempty := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun _ => (Fintype.card ι : ℝ)⁻¹, fun i => ?_, ?_⟩
  · rw [inv_eq_one_div, le_div_iff₀ hn]
    nlinarith [hη]
  · simp

namespace ContinuousMap

variable {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]

/-- Exact extension from the whole boundary of a closed simplex
core into any contractible target. The frontier is intrinsic to
the affine hyperplane of barycentric coordinates.
See Cairns p. 804 and M76 derivations 43--44. -/
theorem exists_stdSimplexCore_extension {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1)
    (f : C(intrinsicFrontier ℝ (stdSimplexCore ι η), Y)) :
    ∃ g : C(stdSimplexCore ι η, Y),
      ∀ x : intrinsicFrontier ℝ (stdSimplexCore ι η),
        g ⟨x, intrinsicFrontier_subset (isClosed_stdSimplexCore ι η) x.property⟩ = f x :=
  exists_intrinsicFrontier_extension_of_contractible (isCompact_stdSimplexCore ι hη)
    (convex_stdSimplexCore ι η) (nonempty_stdSimplexCore ι hbound) f

end ContinuousMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexCoreBox
section
/-!
# Barycentric boxes around simplex cores

For a partition of the simplex's vertices into a face and its
complement, the core neighborhood has large face coordinates and
small complementary coordinates. The positive radial factor gives
explicit coordinates by a core point and a complementary cube.
See Cairns 1940, Section 7(A), pp. 802--803, and M76 derivation 44.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable (ι κ : Type*) [Fintype ι] [Fintype κ]

/-- The closed box neighborhood of a face core, in barycentric
coordinates partitioned into face and complementary vertices.
See Cairns (7.1)--(7.3), pp. 802--803 and M76 derivation 44. -/
def boxRegion (η : ℝ) : Set ((ι → ℝ) × (κ → ℝ)) :=
  {z | (∀ i, η ≤ z.1 i) ∧ z.2 ∈ Icc 0 (fun _ => η) ∧
    (∑ i, z.1 i) + ∑ j, z.2 j = 1}

variable {κ}

/-- The radial factor of the face coordinates after the outside
barycentric mass is assigned. See Cairns p. 803 and M76 derivation 44. -/
noncomputable def boxScale (η : ℝ) (v : κ → ℝ) : ℝ :=
  1 - (∑ j, v j) / (1 - (Fintype.card ι : ℝ) * η)

variable {ι}

/-- The full vertex-count bound keeps the face denominator
positive. See Cairns p. 803 and M76 derivation 44. -/
theorem boxDenominator_pos {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1) :
    0 < 1 - (Fintype.card ι : ℝ) * η := by
  have hκ : 0 ≤ (Fintype.card κ : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
  nlinarith [hbound]

/-- The radial factor stays strictly positive on the entire
closed complementary cube. See Cairns p. 803 and M76 derivation 44. -/
theorem boxScale_pos {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1)
    {v : κ → ℝ} (hv : v ∈ Icc 0 (fun _ => η)) : 0 < boxScale ι η v := by
  have hden := boxDenominator_pos hη hbound
  have hsum : (∑ j, v j) ≤ (Fintype.card κ : ℝ) * η := by
    calc
      (∑ j, v j) ≤ ∑ _j : κ, η := Finset.sum_le_sum (fun j _ => hv.2 j)
      _ = (Fintype.card κ : ℝ) * η := by simp
  rw [boxScale, sub_pos, div_lt_one hden]
  nlinarith [hbound, hsum]

/-- The radial factor accounts exactly for the complementary
barycentric mass. See Cairns p. 803 and M76 derivation 44. -/
theorem boxScale_mul {η : ℝ} (hden : 1 - (Fintype.card ι : ℝ) * η ≠ 0)
    (v : κ → ℝ) :
    boxScale ι η v * (1 - (Fintype.card ι : ℝ) * η) =
      1 - (Fintype.card ι : ℝ) * η - ∑ j, v j := by
  rw [boxScale, sub_mul, one_mul, div_mul_cancel₀ _ hden]

/-- The radial factor depends continuously on the outside
coordinates, with a fixed threshold. See Cairns p. 803 and M76 derivation 44. -/
theorem continuous_boxScale (ι : Type*) [Fintype ι] (η : ℝ) :
    Continuous (boxScale ι η : (κ → ℝ) → ℝ) := by
  unfold boxScale
  fun_prop

variable (ι κ)

/-- The point on the box over a core point with prescribed
outside coordinates. See Cairns p. 803 and M76 derivation 44. -/
noncomputable def boxPoint (η : ℝ) (q : ι → ℝ) (v : κ → ℝ) :
    (ι → ℝ) × (κ → ℝ) :=
  (fun i => η + boxScale ι η v * (q i - η), v)

/-- The core point under a box-neighborhood point. Its geometric
use is restricted to the positive-factor region.
See Cairns p. 803 and M76 derivation 44. -/
noncomputable def boxBase (η : ℝ) (z : (ι → ℝ) × (κ → ℝ)) : ι → ℝ :=
  fun i => η + (z.1 i - η) / boxScale ι η z.2

variable {ι κ}

/-- A core point and complementary cube coordinate give a point
of the closed core neighborhood. See Cairns p. 803 and M76 derivation 44. -/
theorem boxPoint_mem {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1)
    {q : ι → ℝ} (hq : q ∈ stdSimplexCore ι η)
    {v : κ → ℝ} (hv : v ∈ Icc 0 (fun _ => η)) :
    boxPoint ι κ η q v ∈ boxRegion ι κ η := by
  have ha := boxScale_pos hη hbound hv
  refine ⟨fun i => ?_, hv, ?_⟩
  · change η ≤ η + boxScale ι η v * (q i - η)
    exact le_add_of_nonneg_right (mul_nonneg ha.le (sub_nonneg.mpr (hq.1 i)))
  · change (∑ i, (η + boxScale ι η v * (q i - η))) + ∑ j, v j = 1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hq.2]
    rw [boxScale_mul (boxDenominator_pos hη hbound).ne']
    ring

/-- The inverse formula stays in the core, with barycentric sum
exactly one. See Cairns p. 803 and M76 derivation 44. -/
theorem boxBase_mem {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1)
    {z : (ι → ℝ) × (κ → ℝ)} (hz : z ∈ boxRegion ι κ η) :
    boxBase ι κ η z ∈ stdSimplexCore ι η := by
  have ha := boxScale_pos hη hbound hz.2.1
  have hsum : (∑ i, z.1 i) - (Fintype.card ι : ℝ) * η =
      boxScale ι η z.2 * (1 - (Fintype.card ι : ℝ) * η) := by
    rw [boxScale_mul (boxDenominator_pos hη hbound).ne']
    linarith [hz.2.2]
  refine ⟨fun i => ?_, ?_⟩
  · change η ≤ η + (z.1 i - η) / boxScale ι η z.2
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (hz.1 i)) ha.le)
  · change (∑ i, (η + (z.1 i - η) / boxScale ι η z.2)) = 1
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ ha.ne']
    ring

/-- Recover the core point from its box coordinates wherever
the radial factor is nonzero. See Cairns p. 803 and M76 derivation 44. -/
theorem boxBase_boxPoint (η : ℝ) (q : ι → ℝ) (v : κ → ℝ)
    (ha : boxScale ι η v ≠ 0) :
    boxBase ι κ η (boxPoint ι κ η q v) = q := by
  funext i
  simp only [boxBase, boxPoint, add_sub_cancel_left]
  rw [mul_div_cancel_left₀ _ ha]
  ring

/-- Recover a box point from its core base and outside
coordinates. See Cairns p. 803 and M76 derivation 44. -/
theorem boxPoint_boxBase (η : ℝ) (z : (ι → ℝ) × (κ → ℝ))
    (ha : boxScale ι η z.2 ≠ 0) :
    boxPoint ι κ η (boxBase ι κ η z) z.2 = z := by
  apply Prod.ext
  · funext i
    simp only [boxPoint, boxBase, add_sub_cancel_left]
    rw [mul_div_cancel₀ _ ha]
    ring
  · rfl

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CoreProjectionAlgebra
section
/-!
# Nested barycentric core projections

Core projections are rational barycentric formulas. Their residual
masses transform by a scalar, so projections onto nested faces
compose exactly wherever the required denominators are nonzero.
See Cairns 1940, Section 7(B), p. 803, Section 8, pp. 804--805,
and M76 derivation 45.
-/

set_option autoImplicit false

namespace StdSimplexCore

variable {ι : Type*} [DecidableEq ι]

/-- The barycentric mass above the threshold on a finite face.
See Cairns pp. 803--804 and M76 derivation 45. -/
noncomputable def residualMass (s : Finset ι) (η : ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (q i - η)

/-- The totalized core projection formula. Its geometric use
requires positive residual mass and a positive core-size factor.
See Cairns pp. 803--804 and M76 derivation 45. -/
noncomputable def projectToFace (s : Finset ι) (η : ℝ) (q : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ s then
    η + (q i - η) * (1 - (s.card : ℝ) * η) / residualMass s η q else 0

/-- A core projection has barycentric sum one on its face
whenever the residual mass is nonzero.
See Cairns p. 803 and M76 derivation 45. -/
theorem sum_projectToFace (s : Finset ι) (η : ℝ) (q : ι → ℝ)
    (hm : residualMass s η q ≠ 0) : ∑ i ∈ s, projectToFace s η q i = 1 := by
  have he : (∑ i ∈ s, projectToFace s η q i) =
      ∑ i ∈ s, (η + (q i - η) * (1 - (s.card : ℝ) * η) / residualMass s η q) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [projectToFace, if_pos hi]
  rw [he, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  change (∑ _i ∈ s, η) + residualMass s η q * (1 - (s.card : ℝ) * η) /
    residualMass s η q = 1
  rw [mul_div_cancel_left₀ _ hm]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Already normalized coordinates supported on a face are
fixed by its core projection.
See Cairns p. 803 and M76 derivation 45. -/
theorem projectToFace_eq_self (s : Finset ι) (η : ℝ) (q : ι → ℝ)
    (hsum : ∑ i ∈ s, q i = 1) (hsupport : ∀ i ∉ s, q i = 0)
    (hden : 1 - (s.card : ℝ) * η ≠ 0) : projectToFace s η q = q := by
  have hm : residualMass s η q = 1 - (s.card : ℝ) * η := by
    simp only [residualMass, Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul]
  funext i
  by_cases hi : i ∈ s
  · simp only [projectToFace, if_pos hi, hm, mul_div_cancel_right₀ _ hden]
    ring
  · simp only [projectToFace, if_neg hi, hsupport i hi]

/-- A nested face's residual mass transforms by the outer
projection's scalar factor. This identity needs no cancellation
hypotheses. See Cairns pp. 803--805 and M76 derivation 45. -/
theorem residualMass_projectToFace {r s : Finset ι} (hrs : r ⊆ s)
    (η : ℝ) (q : ι → ℝ) :
    residualMass r η (projectToFace s η q) =
      residualMass r η q * (1 - (s.card : ℝ) * η) / residualMass s η q := by
  unfold residualMass
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [projectToFace, if_pos (hrs hi), add_sub_cancel_left, residualMass]

/-- Nested core projections compose exactly wherever all
denominators used in cancellation are nonzero.
See Cairns pp. 803--805 and M76 derivation 45. -/
theorem projectToFace_projectToFace {r s : Finset ι} (hrs : r ⊆ s)
    (η : ℝ) (q : ι → ℝ) (hden : 1 - (s.card : ℝ) * η ≠ 0)
    (hr : residualMass r η q ≠ 0) (hs : residualMass s η q ≠ 0) :
    projectToFace r η (projectToFace s η q) = projectToFace r η q := by
  funext i
  by_cases hi : i ∈ r
  · simp only [projectToFace, if_pos hi, if_pos (hrs hi), add_sub_cancel_left]
    rw [residualMass_projectToFace hrs]
    have hden' : 1 - η * (s.card : ℝ) ≠ 0 := by simpa only [mul_comm] using hden
    field_simp [hden', hr, hs]
  · simp only [projectToFace, if_neg hi]

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexCoreBoxCoordinates
section
/-!
# Product coordinates for closed core neighborhoods

The barycentric box maps are inverse homeomorphisms. Their formulas
are smooth on a neighborhood of the closed box region, so pulling
back a core field gives the required constancy along boxes. See
Cairns 1940, Section 7(A), p. 803, Section 8, p. 804, and M76
derivation 44.
-/

set_option autoImplicit false

open Set
open scoped ContDiff

namespace StdSimplexCore

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The radial factor is smooth as a function of the outside
coordinates. See Cairns pp. 803--804 and M76 derivation 44. -/
theorem contDiff_boxScale (ι : Type*) [Fintype ι] (η : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (boxScale ι η : (κ → ℝ) → ℝ) := by
  unfold boxScale
  fun_prop

/-- The box-point formula is smooth on the entire coordinate
vector space. See Cairns pp. 803--804 and M76 derivation 44. -/
theorem contDiff_boxPoint (ι κ : Type*) [Fintype ι] [Fintype κ] (η : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun z : (ι → ℝ) × (κ → ℝ) => boxPoint ι κ η z.1 z.2) := by
  unfold boxPoint
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    exact contDiff_const.add (((contDiff_boxScale ι η n).comp contDiff_snd).mul
      (((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).sub contDiff_const))
  · exact contDiff_snd

/-- The core-base formula is smooth wherever its radial factor
is nonzero. See Cairns pp. 803--804 and M76 derivation 44. -/
theorem contDiffAt_boxBase (η : ℝ) (n : ℕ∞ω) (z : (ι → ℝ) × (κ → ℝ))
    (hz : boxScale ι η z.2 ≠ 0) : ContDiffAt ℝ n (boxBase ι κ η) z := by
  apply contDiffAt_pi.mpr
  intro i
  exact contDiffAt_const.add
    ((((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).contDiffAt.sub contDiffAt_const).div
      ((contDiff_boxScale ι η n).comp contDiff_snd).contDiffAt hz)

/-- Each closed core neighborhood is the product of its core
with the complementary closed cube, including all common faces.
See Cairns p. 803 and M76 derivation 44. -/
noncomputable def boxHomeomorph {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1) :
    (stdSimplexCore ι η × Icc (0 : κ → ℝ) (fun _ => η)) ≃ₜ boxRegion ι κ η where
  toFun z := ⟨boxPoint ι κ η z.1 z.2, boxPoint_mem hη hbound z.1.property z.2.property⟩
  invFun z := (⟨boxBase ι κ η z, boxBase_mem hη hbound z.property⟩,
    ⟨z.val.2, z.property.2.1⟩)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change boxBase ι κ η (boxPoint ι κ η z.1.val z.2.val) = z.1.val
      exact boxBase_boxPoint η z.1.val z.2.val
        (boxScale_pos (ι := ι) hη hbound z.2.property).ne'
    · rfl
  right_inv z := by
    apply Subtype.ext
    change boxPoint ι κ η (boxBase ι κ η z.val) z.val.2 = z.val
    exact boxPoint_boxBase η z.val (boxScale_pos (ι := ι) hη hbound z.property.2.1).ne'
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (contDiff_boxPoint ι κ η 0).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      rw [continuous_iff_continuousAt]
      intro z
      exact (contDiffAt_boxBase η 0 z.val
        (boxScale_pos (ι := ι) hη hbound z.property.2.1).ne').continuousAt.comp
          continuous_subtype_val.continuousAt
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _

/-- Extending a core map constantly over each box is continuous.
The target has only its given topology.
See Cairns (8.1), p. 804 and M76 derivation 44. -/
noncomputable def boxExtension {Y : Type*} [TopologicalSpace Y] {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1)
    (f : C(stdSimplexCore ι η, Y)) : C(boxRegion ι κ η, Y) :=
  f.comp ⟨fun z => ((boxHomeomorph hη hbound).symm z).1,
    continuous_fst.comp (boxHomeomorph hη hbound).symm.continuous⟩

/-- The extended field has exactly its core value at every point
of the corresponding box. See Cairns (8.1), p. 804 and M76 derivation 44. -/
theorem boxExtension_boxPoint {Y : Type*} [TopologicalSpace Y] {η : ℝ} (hη : 0 ≤ η)
    (hbound : ((Fintype.card ι : ℝ) + Fintype.card κ) * η < 1)
    (f : C(stdSimplexCore ι η, Y)) (q : stdSimplexCore ι η)
    (v : Icc (0 : κ → ℝ) (fun _ => η)) :
    boxExtension hη hbound f ((boxHomeomorph hη hbound) (q, v)) = f q := by
  change f (((boxHomeomorph hη hbound).symm ((boxHomeomorph hη hbound) (q, v))).1) = f q
  rw [Homeomorph.symm_apply_apply]

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.StdSimplexCoreBoundary
section
/-!
# The intrinsic boundary of a barycentric core

Strict barycentric inequalities characterize the intrinsic interior.
The boundary consists exactly of the core points where some
coordinate reaches the threshold. This includes the empty boundary
of a one-vertex core. See Cairns 1940, Section 7(B), p. 803, and
M76 derivation 44.
-/

set_option autoImplicit false

open Set

variable {ι : Type*} [Fintype ι]

/-- The barycentric sum is one on the whole affine span of a
closed core. See Cairns p. 803 and M76 derivation 44. -/
theorem sum_eq_one_of_mem_affineSpan_stdSimplexCore {η : ℝ} {q : ι → ℝ}
    (hq : q ∈ affineSpan ℝ (stdSimplexCore ι η)) : ∑ i, q i = 1 := by
  refine affineSpan_induction hq (fun r hr => hr.2) (fun c u v w hu hv hw => ?_)
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hu, hv, hw, sub_self, mul_zero, zero_add]

variable [Nonempty ι]

/-- A core's intrinsic interior is given by strict barycentric
inequalities and the usual sum equation.
See Cairns pp. 802--803 and M76 derivation 44. -/
theorem mem_intrinsicInterior_stdSimplexCore_iff {η : ℝ}
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ} :
    q ∈ intrinsicInterior ℝ (stdSimplexCore ι η) ↔
      (∑ i, q i = 1) ∧ ∀ i, η < q i := by
  constructor
  · intro hq
    have hqc := intrinsicInterior_subset hq
    refine ⟨hqc.2, fun i => ?_⟩
    have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let p : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    have hpstrict : ∀ j, η < p j := by
      intro j
      change η < (Fintype.card ι : ℝ)⁻¹
      rw [inv_eq_one_div, lt_div_iff₀ hn]
      nlinarith [hbound]
    have hp : p ∈ stdSimplexCore ι η := ⟨fun j => (hpstrict j).le, by simp [p]⟩
    by_contra hnot
    have he : q i = η := le_antisymm (not_lt.mp hnot) (hqc.1 i)
    have hdir : q - p ∈ (affineSpan ℝ (stdSimplexCore ι η)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ hqc) (subset_affineSpan _ _ hp)
    obtain ⟨r, hr, hmem⟩ := Set.exists_pos_smul_add_mem_of_intrinsicInterior hq hdir
    have hlow := hmem.1 i
    change η ≤ r * (q i - p i) + q i at hlow
    rw [he] at hlow
    nlinarith [hpstrict i]
  · rintro ⟨hsum, hstrict⟩
    have hqc : q ∈ stdSimplexCore ι η := ⟨fun i => (hstrict i).le, hsum⟩
    let A := affineSpan ℝ (stdSimplexCore ι η)
    let qA : A := ⟨q, subset_affineSpan _ _ hqc⟩
    have hcont (i : ι) : Continuous (fun r : A => (r : ι → ℝ) i) :=
      (continuous_apply i).comp continuous_subtype_val
    have ho : IsOpen {r : A | ∀ i, η < (r : ι → ℝ) i} := by
      convert isOpen_iInter_of_finite (fun i : ι =>
        isOpen_lt (show Continuous (fun _ : A => η) from continuous_const) (hcont i)) using 1
      ext r
      simp
    refine mem_intrinsicInterior.mpr ⟨qA, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    have hmem : qA ∈ {r : A | ∀ i, η < (r : ι → ℝ) i} := hstrict
    apply Filter.mem_of_superset (ho.mem_nhds hmem)
    intro r hr
    exact ⟨fun i => (hr i).le, sum_eq_one_of_mem_affineSpan_stdSimplexCore r.property⟩

/-- The intrinsic frontier of a closed core is precisely where
at least one barycentric coordinate reaches the threshold.
See Cairns Section 7(B), p. 803 and M76 derivation 44. -/
theorem mem_intrinsicFrontier_stdSimplexCore_iff {η : ℝ}
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ} :
    q ∈ intrinsicFrontier ℝ (stdSimplexCore ι η) ↔
      q ∈ stdSimplexCore ι η ∧ ∃ i, q i = η := by
  rw [← closure_sdiff_intrinsicInterior (𝕜 := ℝ) (stdSimplexCore ι η),
    (isClosed_stdSimplexCore ι η).closure_eq]
  change (q ∈ stdSimplexCore ι η ∧ q ∉ intrinsicInterior ℝ (stdSimplexCore ι η)) ↔ _
  constructor
  · rintro ⟨hq, hn⟩
    have hnot : ¬∀ i, η < q i := fun hi =>
      hn ((mem_intrinsicInterior_stdSimplexCore_iff hbound).mpr ⟨hq.2, hi⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨hq, i, le_antisymm (not_lt.mp hi) (hq.1 i)⟩
  · rintro ⟨hq, i, hi⟩
    refine ⟨hq, fun hn => ?_⟩
    have h := ((mem_intrinsicInterior_stdSimplexCore_iff hbound).mp hn).2 i
    simp only [hi, lt_self_iff_false] at h
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexCoreRegions
section
/-!
# The closed core regions cover a simplex

Partitioning barycentric coordinates by a face gives the box
regions from Cairns' recurrence. They cover the simplex, and
overlaps with earlier faces attach at threshold coordinates.
See Cairns 1940, Section 7(A)--(B), pp. 802--803, and M76
derivation 44.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι]

/-- The closed core region associated with a face of a simplex,
using the full simplex's barycentric coordinates.
See Cairns (7.1)--(7.3), pp. 802--803 and M76 derivation 44. -/
def faceRegion (s : Finset ι) (η : ℝ) : Set (ι → ℝ) :=
  {q | q ∈ stdSimplex ℝ ι ∧ (∀ i ∈ s, η ≤ q i) ∧ ∀ i ∉ s, q i ≤ η}

/-- Every core region is closed, retaining all its attachment
faces. See Cairns p. 803 and M76 derivation 44. -/
theorem isClosed_faceRegion (s : Finset ι) (η : ℝ) : IsClosed (faceRegion s η) := by
  have he : faceRegion s η = stdSimplex ℝ ι ∩
      (⋂ i ∈ s, {q : ι → ℝ | η ≤ q i}) ∩ (⋂ i ∉ s, {q : ι → ℝ | q i ≤ η}) := by
    ext q
    simp only [faceRegion, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [he]
  exact ((isClosed_stdSimplex ℝ ι).inter (isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const)

/-- Core regions are compact subsets of their simplex.
See Cairns p. 803 and M76 derivation 44. -/
theorem isCompact_faceRegion (s : Finset ι) (η : ℝ) : IsCompact (faceRegion s η) :=
  (isCompact_stdSimplex ℝ ι).of_isClosed_subset (isClosed_faceRegion s η) (fun _ h => h.1)

/-- The closed regions cover the simplex. The chosen face is
nonempty and lies in the positive support of the point.
See Cairns p. 803 and M76 derivation 44. -/
theorem exists_mem_faceRegion {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ}
    (hq : q ∈ stdSimplex ℝ ι) :
    ∃ s : Finset ι, s.Nonempty ∧ (∀ i ∈ s, 0 < q i) ∧ q ∈ faceRegion s η := by
  classical
  let s := Finset.univ.filter (fun i => η < q i)
  have hs : s.Nonempty := by
    by_contra hn
    have hle : ∀ i, q i ≤ η := by
      intro i
      by_contra hi
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hi⟩⟩
    have hsum : (∑ i, q i) ≤ (Fintype.card ι : ℝ) * η := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
    linarith [hq.2]
  refine ⟨s, hs, ?_, hq, ?_, ?_⟩
  · intro i hi
    exact hη.trans_lt (Finset.mem_filter.mp hi).2
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.le
  · intro i hi
    exact le_of_not_gt (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))

/-- On two intersecting regions, a coordinate belonging to only
the first face must equal the threshold.
See Cairns Section 7(B), p. 803 and M76 derivation 44. -/
theorem coordinate_eq_of_mem_faceRegions {s t : Finset ι} {η : ℝ} {q : ι → ℝ}
    (hs : q ∈ faceRegion s η) (ht : q ∈ faceRegion t η)
    {i : ι} (hi : i ∈ s) (hit : i ∉ t) : q i = η :=
  le_antisymm (ht.2.2 i hit) (hs.2.1 i hi)

/-- Distinct regions of no larger face dimension meet only on
threshold coordinates of the first face.
See Cairns Section 7(B), p. 803 and M76 derivation 44. -/
theorem exists_threshold_of_mem_faceRegions {s t : Finset ι} {η : ℝ} {q : ι → ℝ}
    (hs : q ∈ faceRegion s η) (ht : q ∈ faceRegion t η)
    (hne : s ≠ t) (hcard : t.card ≤ s.card) : ∃ i ∈ s, i ∉ t ∧ q i = η := by
  have hnot : ¬s ⊆ t := fun h => hne (Finset.eq_of_subset_of_card_le h hcard)
  obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hnot
  exact ⟨i, hi, hit, coordinate_eq_of_mem_faceRegions hs ht hi hit⟩

variable [DecidableEq ι]

/-- Splitting the barycentric coordinates into a face and its
complement gives exactly the previously checked box region.
See Cairns p. 803 and M76 derivation 44. -/
noncomputable def faceRegionBoxHomeomorph (s : Finset ι) {η : ℝ} (hη : 0 ≤ η) :
    faceRegion s η ≃ₜ boxRegion s {i // i ∉ s} η := by
  classical
  let e := Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ s) (fun _ => ℝ)
  apply e.subtype
  intro q
  change q ∈ faceRegion s η ↔
    (∀ i : s, η ≤ q i) ∧ (fun i : {i // i ∉ s} => q i) ∈ Icc 0 (fun _ => η) ∧
      (∑ i : s, q i) + ∑ i : {i // i ∉ s}, q i = 1
  have hsum : (∑ i : s, q i) + ∑ i : {i // i ∉ s}, q i = ∑ i, q i := by
    convert Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) q using 1
    congr 1
    congr 1
    ext i
    simp
  rw [hsum]
  constructor
  · intro hq
    exact ⟨fun i => hq.2.1 i i.property,
      ⟨fun i => hq.1.1 i, fun i => hq.2.2 i i.property⟩, hq.1.2⟩
  · rintro ⟨hi, hv, hsum⟩
    refine ⟨⟨fun i => ?_, hsum⟩, fun i his => hi ⟨i, his⟩, fun i his => hv.2 ⟨i, his⟩⟩
    by_cases his : i ∈ s
    · exact hη.trans (hi ⟨i, his⟩)
    · exact hv.1 ⟨i, his⟩

/-- Every face region has product coordinates by its closed
core and complementary cube. See Cairns p. 803 and M76 derivation 44. -/
noncomputable def faceRegionProductHomeomorph (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) :
    (stdSimplexCore s η × Icc (0 : {i // i ∉ s} → ℝ) (fun _ => η)) ≃ₜ faceRegion s η := by
  classical
  have hc : (Fintype.card s : ℝ) + Fintype.card {i // i ∉ s} = Fintype.card ι := by
    simpa using Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) (fun _ => (1 : ℝ))
  exact (boxHomeomorph hη (hc ▸ hbound)).trans (faceRegionBoxHomeomorph s hη).symm

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.CoreRegionBoundary
section
/-!
# Boundary attachments between core regions

In product coordinates, any overlap with an earlier face region
lies above the intrinsic frontier of the core. This is the boundary
condition in Cairns' recurrence, Section 7(B), p. 803; see M76
derivation 44. Equality of the actual fields on these attachments
is a subsequent gluing obligation.
-/

set_option autoImplicit false

open Set

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι]

/-- The full simplex's threshold bound also holds for each
face. See Cairns pp. 802--803 and M76 derivation 44. -/
theorem face_threshold_bound (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) : (Fintype.card s : ℝ) * η < 1 := by
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hη) hbound
  rw [Fintype.card_coe]
  exact_mod_cast (show s.card ≤ Fintype.card ι from Finset.card_le_univ s)

variable [DecidableEq ι]

/-- A threshold coordinate of a region point places its core
base on the intrinsic frontier of the core.
See Cairns Section 7(B), p. 803 and M76 derivation 44. -/
theorem faceRegion_base_mem_intrinsicFrontier (s : Finset ι) (hs : s.Nonempty)
    {η : ℝ} (hη : 0 ≤ η) (hbound : (Fintype.card ι : ℝ) * η < 1)
    (q : faceRegion s η) {i : ι} (hi : i ∈ s) (he : q.val i = η) :
    (((faceRegionProductHomeomorph s hη hbound).symm q).1 : s → ℝ) ∈
      intrinsicFrontier ℝ (stdSimplexCore s η) := by
  have : Nonempty s := by
    obtain ⟨j, hj⟩ := hs
    exact ⟨⟨j, hj⟩⟩
  apply (mem_intrinsicFrontier_stdSimplexCore_iff (face_threshold_bound s hη hbound)).mpr
  refine ⟨((faceRegionProductHomeomorph s hη hbound).symm q).1.property, ⟨i, hi⟩, ?_⟩
  change η + (q.val i - η) / _ = η
  rw [he, sub_self, zero_div, add_zero]

/-- Every intersection with a distinct region of no larger face
dimension attaches over the intrinsic core boundary. All common
faces are retained. See Cairns Section 7(B), p. 803 and M76 derivation 44. -/
theorem faceRegion_base_mem_intrinsicFrontier_of_overlap (s t : Finset ι)
    (hs : s.Nonempty) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η)
    (ht : q.val ∈ faceRegion t η) (hne : s ≠ t) (hcard : t.card ≤ s.card) :
    (((faceRegionProductHomeomorph s hη hbound).symm q).1 : s → ℝ) ∈
      intrinsicFrontier ℝ (stdSimplexCore s η) := by
  obtain ⟨i, hi, _, he⟩ := exists_threshold_of_mem_faceRegions q.property ht hne hcard
  exact faceRegion_base_mem_intrinsicFrontier s hs hη hbound q hi he

end StdSimplexCore
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.CoreProjectionCoordinates
section
/-!
# Rational core projections are the geometric box bases

Region membership supplies positive residual mass. The rational
projection therefore agrees with the core base in the product
homeomorphism, preserves simplex coordinates, and is smooth near
every region point. See Cairns 1940, pp. 803--805, and M76
derivation 45.
-/

set_option autoImplicit false

open Set
open scoped ContDiff

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Residual mass on a face is the product of its core-size
factor and the box radial factor.
See Cairns p. 803 and M76 derivation 45. -/
theorem residualMass_eq_boxScale_mul (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η) :
    residualMass s η q.val = boxScale s η (fun j : {i // i ∉ s} => q.val j) *
      (1 - (Fintype.card s : ℝ) * η) := by
  have hsum : (∑ i : s, q.val i) + ∑ j : {i // i ∉ s}, q.val j = 1 :=
    ((faceRegionBoxHomeomorph s hη) q).property.2.2
  have hm : residualMass s η q.val = (∑ i : s, q.val i) - (Fintype.card s : ℝ) * η := by
    simp only [residualMass, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_coe_sort, Fintype.card_coe]
  rw [hm, boxScale_mul (sub_pos.mpr (face_threshold_bound s hη hbound)).ne']
  linarith

omit [DecidableEq ι] in
/-- A region point has strictly positive face residual mass,
including all its boundary attachments.
See Cairns pp. 803--804 and M76 derivation 45. -/
theorem residualMass_pos_of_mem_faceRegion (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η) :
    0 < residualMass s η q.val := by
  classical
  have hc : (Fintype.card s : ℝ) + Fintype.card {i // i ∉ s} = Fintype.card ι := by
    simpa using Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ s) (fun _ => (1 : ℝ))
  have ha := boxScale_pos (ι := s) hη (hc ▸ hbound)
    ((faceRegionBoxHomeomorph s hη) q).property.2.1
  rw [residualMass_eq_boxScale_mul s hη hbound q]
  exact mul_pos ha (sub_pos.mpr (face_threshold_bound s hη hbound))

/-- The rational projection restricted to its face is exactly
the geometric core base from the product homeomorphism.
See Cairns pp. 803--804 and M76 derivation 45. -/
theorem projectToFace_eq_boxBase (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η) :
    (fun i : s => projectToFace s η q.val i) =
      (((faceRegionProductHomeomorph s hη hbound).symm q).1 : s → ℝ) := by
  have hden : 1 - (s.card : ℝ) * η ≠ 0 := by
    simpa only [Fintype.card_coe] using (sub_pos.mpr (face_threshold_bound s hη hbound)).ne'
  funext i
  simp only [projectToFace, if_pos i.property]
  change η + (q.val i - η) * (1 - (s.card : ℝ) * η) / residualMass s η q.val =
    η + (q.val i - η) / boxScale s η (fun j : {i // i ∉ s} => q.val j)
  rw [residualMass_eq_boxScale_mul s hη hbound q, Fintype.card_coe,
    mul_div_mul_right _ _ hden]

/-- The projection of a region point lies in the actual closed
face core in barycentric coordinates.
See Cairns pp. 803--804 and M76 derivation 45. -/
theorem projectToFace_mem_core (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η) :
    (fun i : s => projectToFace s η q.val i) ∈ stdSimplexCore s η := by
  rw [projectToFace_eq_boxBase s hη hbound q]
  exact ((faceRegionProductHomeomorph s hη hbound).symm q).1.property

/-- The core projection remains in the original full simplex.
See Cairns pp. 803--804 and M76 derivation 45. -/
theorem projectToFace_mem_stdSimplex (s : Finset ι) {η : ℝ} (hη : 0 ≤ η)
    (hbound : (Fintype.card ι : ℝ) * η < 1) (q : faceRegion s η) :
    projectToFace s η q.val ∈ stdSimplex ℝ ι := by
  have hcore := projectToFace_mem_core s hη hbound q
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i ∈ s
    · exact hη.trans (hcore.1 ⟨i, hi⟩)
    · simp only [projectToFace, if_neg hi, le_refl]
  · have hsum : (∑ i, projectToFace s η q.val i) = ∑ i ∈ s, projectToFace s η q.val i := by
      symm
      apply Fintype.sum_subset
      intro i hi
      by_contra his
      exact hi (by simp only [projectToFace, if_neg his])
    rw [hsum]
    exact sum_projectToFace s η q.val (residualMass_pos_of_mem_faceRegion s hη hbound q).ne'

/-- The rational core projection is smooth wherever its
residual mass is nonzero. See Cairns pp. 804--805 and M76 derivation 45. -/
theorem contDiffAt_projectToFace (s : Finset ι) (η : ℝ) (n : ℕ∞ω) (q : ι → ℝ)
    (hq : residualMass s η q ≠ 0) : ContDiffAt ℝ n (projectToFace s η) q := by
  have hm : ContDiff ℝ n (residualMass s η) := by
    unfold residualMass
    fun_prop
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [projectToFace, if_pos hi]
    exact contDiffAt_const.add
      ((((contDiff_apply ℝ (fun _ => ℝ) i).contDiffAt.sub contDiffAt_const).mul contDiffAt_const).div
        hm.contDiffAt hq)
  · simpa only [projectToFace, if_neg hi] using
      (contDiffAt_const : ContDiffAt ℝ n (fun _ : ι → ℝ => (0 : ℝ)) q)

end StdSimplexCore
end
