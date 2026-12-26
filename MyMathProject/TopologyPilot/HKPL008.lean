-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UnitInterval
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonPLDomainMaps
section
/-!
# Actual PL maps between marked domains

The coordinate certificates use finite polyhedral neighborhoods in
the relative domain topology, including boundary points. Every patch
retains the original chart targets and the actual map formula. These
are definitions, with no approximation or rigidity theorem asserted.
See Hamilton 1976, pp. 64--67 and M76 derivation 320.
-/

set_option autoImplicit false

universe u v w z

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type w} {κ : Type z} {R : Set X} {T : Set Y}

/-- PL coordinate formulas for a continuous map on a relatively open
part of an actual domain. Complete finite source patches lie inside
that part and inside the original chart target. The coordinate map
agrees with the supplied map everywhere on each patch, not merely
on its interior. See Hamilton pp. 64--67 and derivation 320. -/
structure ChartwisePLOn (e : ι → OpenPartialHomeomorph X V3)
    (d : κ → OpenPartialHomeomorph Y V3) (f : C(R, T)) (U : Set R) : Prop where
  source_domain : PLDomain e R
  target_domain : PLDomain d T
  open_domain : IsOpen U
  coordinates : ∀ x : R, x ∈ U →
    ∃ (i : ι) (j : κ) (K : SimplicialComplex ℝ V3) (V : Set R) (F : V3 → V3),
      K.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      MapsTo (Subtype.val : R → X) V (e i).source ∧
      ((e i) ∘ (Subtype.val : R → X)) '' V ⊆ K.space ∧
      K.space ⊆ (e i).target ∧
      MapsTo (e i).symm K.space ((Subtype.val : R → X) '' U) ∧
      FinitePiecewiseAffineOn F K.space ∧
      ∀ y : R, (y : X) ∈ (e i).source → e i y ∈ K.space →
        (f y : Y) ∈ (d j).source ∧ F (e i y) = d j (f y)

/-- An actual continuous map is PL on the complete domain, with its
relative boundary included. See Hamilton pp. 64--67 and derivation 320. -/
def ChartwisePLMap (e : ι → OpenPartialHomeomorph X V3)
    (d : κ → OpenPartialHomeomorph Y V3) (f : C(R, T)) : Prop :=
  ChartwisePLOn e d f univ

/-- A genuine homeomorphism whose two actual maps satisfy the local
finite PL coordinate certificates. See Hamilton Lemma 3 and
M76 derivation 320. -/
def ChartwisePLHomeomorph (e : ι → OpenPartialHomeomorph X V3)
    (d : κ → OpenPartialHomeomorph Y V3) (h : R ≃ₜ T) : Prop :=
  ChartwisePLMap e d ⟨h, h.continuous⟩ ∧
    ChartwisePLMap d e ⟨h.symm, h.symm.continuous⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Handles.HamiltonRelativePLApproximation
section
/-!
# Relative boundary-proper PL approximation input

The input is the actual identity between two structures on one
compact marked domain. The output fixes its boundary throughout
the homotopy and has exactly that boundary as its boundary preimage.
No approximation theorem is proved here. See Hamilton 1976, p. 67
and M76 derivation 320.
-/

set_option autoImplicit false

universe u v w

open Set

namespace PoincareMT.M76

variable {X : Type u} [TopologicalSpace X]
  {ι : Type v} {κ : Type w}

/-- The approximation input needed before Hamilton Lemma 3. The
boundary-properness equation is retained in addition to the relative
homotopy; ordinary properness would not express it. See Hamilton
p. 67 and M76 derivation 320. -/
def HasRelativeBoundaryProperPLApproximation [T2Space X]
    (e : ι → OpenPartialHomeomorph X (Fin 3 → ℝ))
    (d : κ → OpenPartialHomeomorph X (Fin 3 → ℝ)) (R : Set X) : Prop :=
  IsCompact R → PLDomain e R → PLDomain d R →
    ∀ U : Set R, IsOpen U → (Subtype.val : R → X) ⁻¹' frontier R ⊆ U →
      ChartwisePLOn e d (ContinuousMap.id R) U →
        ∃ phi : C(R, R), ChartwisePLMap e d phi ∧
          phi ⁻¹' ((Subtype.val : R → X) ⁻¹' frontier R) =
            (Subtype.val : R → X) ⁻¹' frontier R ∧
          Nonempty ((ContinuousMap.id R).HomotopyRel phi
            ((Subtype.val : R → X) ⁻¹' frontier R))

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.RelativeApproximation.General.InteriorSourceModel
section
/-!
# An interior source model for the actual non-PL core

The compact complement of the given boundary neighborhood lies in the
original interior. Its finite graph model has its whole frontier in the
retained neighborhood. See Hudson Lemma4.2, pp.92--94 and M76
RelativeApproximation derivation001. No topological triangulation or
supported overlap straightening is used.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X}

/-- The actual ambient chart cover supplies local compactness.
See the PL space hypothesis in Hudson Lemma4.2 and derivation001. -/
theorem PLDomain.locallyCompactSpace (he : PLDomain e R) : LocallyCompactSpace X := by
  classical
  let : ChartedSpace V3 X := {
    atlas := range e
    chartAt := fun x => e (Classical.choose (he.cover x))
    mem_chart_source := fun x => Classical.choose_spec (he.cover x)
    chart_mem_atlas := fun x => mem_range_self (Classical.choose (he.cover x)) }
  exact ChartedSpace.locallyCompactSpace V3 X

/-- An actual finite PL source model contains every point outside U
in its interior, lies wholly inside the original domain interior, and
has its whole frontier in U. All original graph-coordinate formulas
are retained. See Hudson Lemma4.2 and derivation001. -/
theorem exists_interior_supported_PL_model [T2Space X]
    (hR : IsCompact R) (he : PLDomain e R)
    {U : Set R} (hU : IsOpen U)
    (hboundary : (Subtype.val : R → X) ⁻¹' frontier R ⊆ U) :
    ∃ (s : Finset ((Subtype.val : R → X) '' Uᶜ))
      (F : X → (s → ℝ × V3)) (C : Set X)
      (K : SimplicialComplex ℝ (s → ℝ × V3)) (H : C ≃ₜ K.space),
      IsCompact C ∧ (Subtype.val : R → X) '' Uᶜ ⊆ interior C ∧
      C ⊆ interior R ∧ frontier C ⊆ (Subtype.val : R → X) '' U ∧
      K.faces.Finite ∧ Continuous F ∧
      (∀ i, LocallyPiecewiseAffineOn (F ∘ (e i).symm) (e i).target) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V := by
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let : LocallyCompactSpace X := he.locallyCompactSpace
  have hA : IsCompact ((Subtype.val : R → X) '' Uᶜ) :=
    hU.isClosed_compl.isCompact.image continuous_subtype_val
  have hAR : (Subtype.val : R → X) '' Uᶜ ⊆ interior R := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hxint
    have hxfront : (x : X) ∈ frontier R := by
      rw [frontier, he.closed.closure_eq]
      exact ⟨x.property, hxint⟩
    exact hx (hboundary hxfront)
  obtain ⟨s, F, C, K, H, hC, hAC, hCR, hK, hF, hFPL, hHF, hcharts⟩ :=
    OpenPartialHomeomorph.exists_compact_PL_neighborhood_model
      e he.compatible he.cover hA isOpen_interior hAR
  refine ⟨s, F, C, K, H, hC, hAC, hCR, ?_, hK, hF, hFPL, hHF, hcharts⟩
  intro x hx
  have hxC : x ∈ C :=
    hC.isClosed.closure_subset (frontier_subset_closure hx)
  have hxR : x ∈ R := interior_subset (hCR hxC)
  refine ⟨⟨x, hxR⟩, ?_, rfl⟩
  by_contra hxU
  have hxint : x ∈ interior C := hAC ⟨⟨x, hxR⟩, hxU, rfl⟩
  exact hx.2 hxint

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.PLDomainMarkedApproximation
section
/-!
# Marked approximation from the unchanged original PL domain

The original chart cover supplies local compactness. A finite source
carrier then consumes the actual original-atlas pair construction,
without adding a geometric producer to the domain's hypotheses.
See Hatcher, Theorem 3.1, p. 45, and Dehn derivation 023, section 4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {U X ι : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [TopologicalSpace X] [T2Space X]

/-- The unchanged PL domain produces marked approximation on any
given finite source polyhedron. Local compactness and every target
model are constructed internally. See Dehn derivation 023, section 4. -/
theorem PLDomain.exists_marked_PL_approximation
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} (he : PLDomain e R)
    (D : Set U) (hD : ∃ S : SimplicialComplex ℝ U, S.faces.Finite ∧ S.space = D)
    (v₀ : D) (f : C(D, R)) (B : Set D) (hB : IsCompact B)
    (F : Set X) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (hBF : MapsTo (fun x : D => (f x : X)) B F) :
    ∃ (g : U → X) (a : C(D, R)), PolyhedralPLInCharts e g D ∧
      (∀ x : D, g x = (a x : X)) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : D), x ∈ B → (H (t, x) : X) ∈ F := by
  obtain ⟨S, hS, rfl⟩ := hD
  let : LocallyCompactSpace X := he.locallyCompactSpace
  exact OpenPartialHomeomorph.exists_original_marked_PL_approximation
    e he.compatible he.cover he.closed he.halfspace S hS v₀ f B hB F hF hFopen hBF

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.MarkedBoundaryPLLoopDisk
section
/-!
# The concrete output of the fixed marked-boundary PL loop theorem

This record retains one actual map, its entire marked rim, properness
against the whole original boundary and explicit basepoint transport.
It supplies no existence theorem. See Dehn derivation 020 and Hatcher,
Notes on Basic 3-Manifold Topology, pp. 45--48.
-/

set_option autoImplicit false

universe u v

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The actual output data, with the full frontier equation and one
transported rim class outside the original subgroup. This is never
an input supplier to the loop theorem. See Dehn derivation 020. -/
structure MarkedBoundaryPLLoopDisk
    (e : ι → OpenPartialHomeomorph X V3) (R F : Set X)
    (base : F) (J : Subgroup (FundamentalGroup F base)) where
  map : V2 → X
  rim : C(Q, F)
  piecewiseAffine : PolyhedralPLInCharts e map D
  embedding : Topology.IsEmbedding (fun x : D => map x.val)
  inside : MapsTo map D R
  boundary_values : ∀ x : Q, map x.val = (rim x : X)
  whole_boundary_iff : ∀ x : D, map x.val ∈ frontier R ↔ x.val ∈ Q
  basepath : Path base (rim squareRimBase)
  outside : FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      ((basepath.trans (squareRimLoop.map rim.continuous)).trans basepath.symm)) ∉ J

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Isotopy.Mathlib.HomotopyLoopWhisker
section
/-!
# Actual basepoint transport through the rim homotopy

The homotopy square identifies the initial loop with the final loop
whiskered by the literal basepoint trace. This identity is stated in
path order, avoiding any reversal by the fundamental group's product
convention. See Hatcher, Theorem 3.1, pp. 45--48, and Dehn derivations
022 section 3 and 023 section 4.
-/

set_option autoImplicit false

namespace ContinuousMap.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f g : C(X, Y)}

/-- The initial loop class equals the final loop class transported
by the actual basepoint path of the homotopy. Both concatenations
are in geometric path order. See Dehn derivation 023, section 4. -/
theorem loop_quotient_eq_whisker (H : f.Homotopy g) {x : X} (rho : Path x x) :
    Path.Homotopic.Quotient.mk (rho.map f.continuous) =
      Path.Homotopic.Quotient.mk
        (((H.evalAt x).trans (rho.map g.continuous)).trans (H.evalAt x).symm) := by
  have h := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H rho)
  have hright := congrArg
    (fun q : Path.Homotopic.Quotient (f x) (g x) =>
      q.trans (Path.Homotopic.Quotient.mk (H.evalAt x).symm)) h
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] using hright

end ContinuousMap.Homotopy
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineHalfspaceGeometry
section
/-!
# Interior, frontier and PL models of finite halfspace regions

Nonconstant affine forms identify interior by strict inequalities.
Compact finite halfspace regions have actual finite triangulations
and, when their interiors are nonempty, finite PL ball models.
See Hudson 1969, pp. 12--19 and M76 derivation 128.
-/

set_option autoImplicit false

open Set Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A nonconstant real affine functional identifies the interior
of its closed nonpositive halfspace with the negative halfspace.
See the halfspace model calculation in M76 derivation 128. -/
theorem AffineMap.interior_nonpos (A : E →ᵃ[ℝ] ℝ) (hA : A.linear ≠ 0) :
    interior {x | A x ≤ 0} = {x | A x < 0} := by
  have hopen := A.isOpenMap A.continuous_of_finiteDimensional
    (A.linear_surjective_iff.mp (LinearMap.surjective hA))
  simpa only [interior_Iic, preimage, mem_Iic, mem_Iio] using
    (hopen.preimage_interior_eq_interior_preimage A.continuous_of_finiteDimensional
      (Iic (0 : ℝ))).symm

/-- The interior of finitely many nonconstant affine halfspace
constraints is given by all strict inequalities. See the standard
attachment models in M76 derivation 128. -/
theorem interior_finite_affine_halfspaces {ι : Type*} [Finite ι]
    (A : ι → E →ᵃ[ℝ] ℝ) (hA : ∀ i, (A i).linear ≠ 0) :
    interior {x | ∀ i, A i x ≤ 0} = {x | ∀ i, A i x < 0} := by
  simp only [ofPred_forall, interior_iInter_of_finite]
  exact iInter_congr fun i => (A i).interior_nonpos (hA i)

/-- A finite affine halfspace region has frontier precisely
where all constraints hold weakly and at least one is an equality.
Each defining form is nonconstant. See M76 derivation 128. -/
theorem frontier_finite_affine_halfspaces {ι : Type*} [Finite ι]
    (A : ι → E →ᵃ[ℝ] ℝ) (hA : ∀ i, (A i).linear ≠ 0) :
    frontier {x | ∀ i, A i x ≤ 0} =
      {x | (∀ i, A i x ≤ 0) ∧ ∃ i, A i x = 0} := by
  classical
  have hclosed : IsClosed {x | ∀ i, A i x ≤ 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (A i).continuous_of_finiteDimensional
      continuous_const
  rw [frontier, hclosed.closure_eq, interior_finite_affine_halfspaces A hA]
  ext x
  change ((∀ i, A i x ≤ 0) ∧ ¬ ∀ i, A i x < 0) ↔
    ((∀ i, A i x ≤ 0) ∧ ∃ i, A i x = 0)
  constructor
  · rintro ⟨hx, hstrict⟩
    obtain ⟨i, hi⟩ := not_forall.mp hstrict
    exact ⟨hx, i, le_antisymm (hx i) (not_lt.mp hi)⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨hx, fun hstrict => ?_⟩
    have h := hstrict i
    rw [hi] at h
    exact lt_irrefl _ h

namespace Set

/-- Every compact finite affine halfspace intersection has a
finite geometric triangulation of its exact carrier, including
empty and lower-dimensional regions. See Hudson pp. 12--14
and M76 derivation 128. -/
theorem IsCompact.exists_finite_triangulation_of_halfspaces {s : Set E}
    (hs : IsCompact s) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hrep : s = {x | ∀ A ∈ H, A x ≤ 0}) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = s := by
  obtain ⟨K, hK, hSK, _⟩ := SimplicialComplex.exists_finite_neighborhood_subset_normed
    hs isOpen_univ (subset_univ _)
  obtain ⟨L, hL, hspace⟩ := K.exists_finite_triangulation_inter_halfspaces hK H
  rw [← hrep] at hspace
  exact ⟨L, hL, hspace.trans (inter_eq_right.mpr (fun _ hx => interior_subset (hSK hx)))⟩

/-- A compact finite halfspace region with nonempty interior
is a finite PL ball pair with its full ambient frontier.
See Hudson pp. 12--19 and M76 derivation 128. -/
theorem isFinitePLBallPair_of_affine_halfspaces {s : Set E}
    (hs : IsCompact s) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hrep : s = {x | ∀ A ∈ H, A x ≤ 0}) (hne : (interior s).Nonempty) :
    IsFinitePLBallPair E s (frontier s) := by
  obtain ⟨K, hK, hspace⟩ := hs.exists_finite_triangulation_of_halfspaces H hrep
  have hcv : Convex ℝ s := by
    rw [hrep]
    simp only [ofPred_forall]
    exact convex_iInter fun A => convex_iInter fun _ => (convex_Iic (0 : ℝ)).affine_preimage A
  exact isFinitePLBallPair_of_compact_convex hs hcv hne K hK hspace

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexRadialNormalization
section
/-!
# Radial points and supporting levels of convex polytopes

The gauge meets the frontier along each nonzero ray. Finite
homogeneous halfspaces identify a common supporting level for
vertices rescaled to that frontier. See Cairns 1940, pp. 801--802,
Hudson 1969, pp. 12--19 and M76 derivation 132.
-/

set_option autoImplicit false

open Set NormedSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive inverse gauge rescales every nonzero vector
onto a compact convex body's frontier. See Cairns pp. 801--802
and M76 derivation 132. -/
theorem IsCompact.gauge_inv_smul_mem_frontier {s : Set E} (hs : IsCompact s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E} (hx : x ≠ 0) :
    0 < (gauge s x)⁻¹ ∧ (gauge s x)⁻¹ • x ∈ frontier s := by
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hpos : 0 < gauge s x := (gauge_pos (absorbent_nhds_zero hnhds)
    (isVonNBounded_of_isBounded ℝ hs.isBounded)).mpr hx
  refine ⟨inv_pos.mpr hpos, (gauge_eq_one_iff_mem_frontier hcv hnhds).mp ?_⟩
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul,
    inv_mul_cancel₀ hpos.ne']

/-- The frontier of a compact convex neighborhood of zero
meets every nonzero ray in the normalized direction prescribed.
See Cairns pp. 801--802 and M76 derivation 132. -/
theorem IsCompact.exists_frontier_normalize_eq {s : Set E} (hs : IsCompact s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E} (hx : x ≠ 0) :
    ∃ y ∈ frontier s, normalize y = normalize x := by
  obtain ⟨hpos, hmem⟩ := hs.gauge_inv_smul_mem_frontier hcv hzero hx
  exact ⟨_, hmem, normalize_smul_of_pos hpos x⟩

variable [FiniteDimensional ℝ E]

/-- For a finite family of nonzero linear forms, the boundary
of their unit sublevel intersection is given by weak inequalities
and at least one active constraint. See Hudson pp. 12--14 and
M76 derivation 132. -/
theorem frontier_finite_linear_unit_halfspaces {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) :
    frontier {x | ∀ i, L i x ≤ 1} =
      {x | (∀ i, L i x ≤ 1) ∧ ∃ i, L i x = 1} := by
  let A : ι → E →ᵃ[ℝ] ℝ := fun i => (L i).toAffineMap - AffineMap.const ℝ E 1
  have hA : ∀ i, (A i).linear ≠ 0 := by
    intro i
    simpa [A] using hL i
  have h := frontier_finite_affine_halfspaces A hA
  simpa only [A, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply, sub_nonpos, sub_eq_zero] using h

/-- A maximizing linear form stays active after positive
rescaling onto a finite halfspace frontier. This handles ties
without any genericity condition. See M76 derivation 132. -/
theorem linear_maximum_eq_one_of_radial_frontier {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    {x : E} {r : ℝ} (hr : 0 < r) {i : ι} (hi : ∀ j, L j x ≤ L i x)
    (hfront : r • x ∈ frontier {y | ∀ j, L j y ≤ 1}) : L i (r • x) = 1 := by
  rw [frontier_finite_linear_unit_halfspaces L hL] at hfront
  obtain ⟨hle, j, hj⟩ := hfront
  apply le_antisymm (hle i)
  rw [← hj]
  simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hi j) hr.le
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.FiniteAffineMinimum
section
/-!
# Finite affine minima on subdivided polyhedra

Align all pairwise affine differences. A minimizing function at
the centroid minimizes on the whole simplex, giving finite PL
formulas for a lower envelope. See Hudson 1969, pp. 12--17 and
the standard attachment models in M76 derivation 128.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite complex has a finite subdivision on every face of
which one prescribed affine function is minimal throughout.
See Hudson pp. 12--14 and M76 derivation 128. -/
theorem exists_finite_subdivision_min_affine (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {ι : Type*} [Finite ι] [Nonempty ι]
    (A : ι → E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      ∀ s ∈ L.faces, ∃ i, ∀ x ∈ convexHull ℝ (s : Set E), ∀ j, A i x ≤ A j x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i => Finset.univ.image fun j => A i - A j
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L, hL, hLK, _, hLH⟩ := K.exists_subdivision_respectsAffineHyperplanes hK hN H
  refine ⟨L, hL, hLK, fun s hs => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image
    (fun i => A i (s.centroid ℝ id)) Finset.univ_nonempty
  refine ⟨i, fun x hx j => ?_⟩
  have hmem : A i - A j ∈ H := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hside := (hLH _ hmem s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have hcent : (A i - A j) (s.centroid ℝ id) ≤ 0 :=
    sub_nonpos.mpr (hi j (Finset.mem_univ j))
  exact sub_nonpos.mp (s.affine_nonpos_on_hull_of_centroid
    (L.nonempty_of_mem_faces hs) (A i - A j) hside hcent x hx)

/-- An attained minimum of finitely many affine functions is
finite piecewise-affine on any finite geometric carrier.
See Hudson pp. 12--17 and M76 derivation 128. -/
theorem finitePiecewiseAffineOn_of_affine_minimum [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ) {f : E → ℝ}
    (hf : ∀ x ∈ K.space, ∃ i, f x = A i x ∧ ∀ j, f x ≤ A j x) :
    FinitePiecewiseAffineOn f K.space := by
  obtain ⟨L, hL, hLK, hmin⟩ := K.exists_finite_subdivision_min_affine hK A
  refine ⟨L, hL, hLK.space_eq, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := hmin s hs
  refine ⟨⟨A i, (A i).continuous_of_finiteDimensional⟩, fun x hx => ?_⟩
  obtain ⟨j, hj, hall⟩ := hf x (hLK.space_eq ▸ L.convexHull_subset_space hs hx)
  exact le_antisymm (hall i) (hj ▸ hi x hx j)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.PrescribedSubdivisionVertices
section
/-!
# Finite subdivisions with prescribed carrier points as vertices

Align both signs of all coordinate hyperplanes through the
prescribed points. Exact halfspace faces then make those points
vertices. See Hudson 1969, pp. 12--14 and M76 derivation 136.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every finite set of carrier points becomes a set of actual
vertices in one finite subdivision. The carrier remains unchanged.
See Hudson pp. 12--14 and M76 derivation 136. -/
theorem exists_finite_subdivision_with_vertices (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (P : Finset E) (hP : (P : Set E) ⊆ K.space) :
    ∃ D : SimplicialComplex ℝ E, D.faces.Finite ∧ D.IsSubdivision K ∧
      (P : Set E) ⊆ D.vertices := by
  classical
  let n := Module.finrank ℝ E
  let c : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let A (p : E) (i : Fin n) : E →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj i).comp c.toLinearMap).toAffineMap - AffineMap.const ℝ E (c p i)
  let Hp (p : E) : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i : Fin n => {A p i, -A p i}
  let H := P.biUnion Hp
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨D, hD, hDK, _, hDH⟩ := K.exists_subdivision_respectsAffineHyperplanes hK hN H
  refine ⟨D, hD, hDK, fun p hp => ?_⟩
  have hHD (B : E →ᵃ[ℝ] ℝ) (hB : B ∈ Hp p) : D.RespectsAffineHyperplane B :=
    hDH B (Finset.mem_biUnion.mpr ⟨p, hp, hB⟩)
  have hpH (B : E →ᵃ[ℝ] ℝ) (hB : B ∈ Hp p) : B p ≤ 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
    rcases Finset.mem_insert.mp hi with rfl | hi
    · change c p i - c p i ≤ 0
      simp
    · have he := Finset.mem_singleton.mp hi
      rw [he]
      change -(c p i - c p i) ≤ 0
      simp
  obtain ⟨s, hs, _, hverts⟩ := D.exists_face_in_halfspaces (Hp p) hHD
    (hDK.space_eq.symm ▸ hP hp) hpH
  have hsingle (v : E) (hv : v ∈ s) : v = p := by
    apply c.injective
    funext i
    have hplus : A p i ∈ Hp p := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩
    have hminus : -A p i ∈ Hp p := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hpv := hverts v hv (A p i) hplus
    have hmv := hverts v hv (-A p i) hminus
    change c v i - c p i ≤ 0 at hpv
    change -(c v i - c p i) ≤ 0 at hmv
    linarith
  obtain ⟨v, hv⟩ := D.nonempty_of_mem_faces hs
  have hvD : v ∈ D.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs hv
  exact hsingle v hv ▸ hvD

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexFrontierPLNormalization
section
/-!
# Finite PL maps between convex polyhedral frontiers

Subdivide by maximal target constraints, move vertices radially,
and interpolate affinely. Exact radial coverage identifies the
whole target frontier. See Cairns 1940, Lemma 5.3, pp. 801--802,
Hudson 1969, pp. 12--19 and M76 derivation 132.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A convex-frontier PL normalization can retain the exact radial
images of any prescribed finite set of points. See Cairns pp. 801--802,
Hudson pp. 12--19 and M76 derivation 136. -/
theorem exists_finitePL_convex_frontier_halfspaces_marked (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s t : Set E} (hs : IsCompact s) (ht : IsCompact t)
    (hscv : Convex ℝ s) (htcv : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : E) ∈ interior t)
    (hspace : K.space = frontier s)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : t = {x | ∀ i, L i x ≤ 1})
    (P : Finset E) (hP : (P : Set E) ⊆ frontier s) :
    ∃ e : frontier s ≃ₜ frontier t, e.IsFinitePL ∧
      ∀ p : frontier s, (p : E) ∈ P → (e p : E) = (gauge t p)⁻¹ • (p : E) := by
  classical
  obtain ⟨J, hJ, hJK, hminJ⟩ := K.exists_finite_subdivision_min_affine hK
    (fun i => -(L i).toAffineMap)
  obtain ⟨D, hD, hDJ, hPv⟩ := J.exists_finite_subdivision_with_vertices hJ P
    (by simpa only [hJK.space_eq, hspace] using hP)
  have hDK := hDJ.trans hJK
  have hmin (u : Finset E) (hu : u ∈ D.faces) :
      ∃ i, ∀ x ∈ convexHull ℝ (u : Set E), ∀ j, -L i x ≤ -L j x := by
    obtain ⟨v, hv, huv⟩ := hDJ.face_subset u hu
    obtain ⟨i, hi⟩ := hminJ v hv
    exact ⟨i, fun x hx j => hi x (huv hx) j⟩
  have hDs : D.space = frontier s := hDK.space_eq.trans hspace
  have hlin := D.linearIndependent_faces_of_space_subset_frontier hscv hs0 hDs.subset
  have hinj : InjOn (normalize : E → E) D.space :=
    hscv.injOn_normalize_frontier hs0 |>.mono hDs.subset
  let r : E → ℝ := fun x => (gauge t x)⁻¹
  have hrad (x : E) (hx : x ∈ D.space) : 0 < r x ∧ r x • x ∈ frontier t := by
    apply ht.gauge_inv_smul_mem_frontier htcv ht0
    intro he
    have hxf : x ∈ frontier s := hDs ▸ hx
    exact hxf.2 (he ▸ hs0)
  have hr (x : E) (hx : x ∈ D.vertices) : 0 < r x :=
    (hrad x (D.vertices_subset_space hx)).1
  let R := D.radialRescale hlin hinj r hr
  have hRsub : R.space ⊆ frontier t := by
    intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hyu
    obtain ⟨i, hi⟩ := hmin u hu
    have hvertices (v : E) (hv : v ∈ u) : L i (r v • v) = 1 := by
      apply linear_maximum_eq_one_of_radial_frontier L hL
        (hr v (D.face_subset_vertices hu hv))
      · intro j
        have h := hi v (subset_convexHull ℝ _ hv) j
        change -L i v ≤ -L j v at h
        exact neg_le_neg_iff.mp h
      · rw [← hrep]
        exact (hrad v (D.subset_space hu hv)).2
    have hyT : y ∈ t := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact ht.isClosed.frontier_subset (hrad v (D.subset_space hu hv)).2) htcv hyu
    have hyi : L i y = 1 := (L i).eqOn_const_convexHull (by
      rintro _ ⟨v, hv, rfl⟩
      exact hvertices v hv) y hyu
    rw [hrep, frontier_finite_linear_unit_halfspaces L hL]
    exact ⟨by simpa only [hrep, mem_ofPred_eq] using hyT, i, hyi⟩
  have hRs : R.space = frontier t := by
    apply Subset.antisymm hRsub
    intro y hy
    have hy0 : y ≠ 0 := fun he => hy.2 (he ▸ ht0)
    obtain ⟨x, hx, hxy⟩ := hs.exists_frontier_normalize_eq hscv hs0 hy0
    have hxD : x ∈ D.space := hDs.symm ▸ hx
    have hnorm : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space := by
      rw [D.normalize_image_radialRescale_space hlin hinj r hr]
      exact ⟨x, hxD, hxy⟩
    obtain ⟨z, hz, hzy⟩ := hnorm
    exact (htcv.injOn_normalize_frontier ht0 (hRsub hz) hy hzy) ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    D.exists_radialRescale_homeomorph hD hlin hinj r hr
  have he : e.IsFinitePL := ⟨f, ⟨D, hD, rfl, hf⟩, hef⟩
  refine ⟨(Homeomorph.setCongr hDs.symm).trans (e.trans (Homeomorph.setCongr hRs)),
    he.setCongr hDs hRs, ?_⟩
  intro p hp
  change (e ⟨p, hDs.symm ▸ p.property⟩ : E) = (gauge t p)⁻¹ • (p : E)
  rw [hef]
  exact hfv (hPv hp)

/-- A finite triangulated convex frontier has a finite PL
homeomorphism to a compact convex homogeneous halfspace frontier
with an interior origin. The PL map is affine interpolation of
radially rescaled vertices. See M76 derivation 132. -/
theorem exists_finitePL_convex_frontier_halfspaces (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s t : Set E} (hs : IsCompact s) (ht : IsCompact t)
    (hscv : Convex ℝ s) (htcv : Convex ℝ t)
    (hs0 : (0 : E) ∈ interior s) (ht0 : (0 : E) ∈ interior t)
    (hspace : K.space = frontier s)
    {ι : Type*} [Finite ι] [Nonempty ι] (L : ι → E →ₗ[ℝ] ℝ)
    (hL : ∀ i, L i ≠ 0) (hrep : t = {x | ∀ i, L i x ≤ 1}) :
    ∃ e : frontier s ≃ₜ frontier t, e.IsFinitePL := by
  obtain ⟨e, he, _⟩ := K.exists_finitePL_convex_frontier_halfspaces_marked hK hs ht
    hscv htcv hs0 ht0 hspace L hL hrep ∅ (by simp)
  exact ⟨e, he⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexFrontierSubcomplex
section
/-!
# Boundary triangulations of convex polyhedra

The faces lying in a convex body's frontier form an exact
boundary triangulation. Supporting functionals prove coverage.
See Hudson 1969, pp. 5, 12--19 and M76 derivation 131.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Retain the faces whose entire hull lies in a specified
ambient frontier. See Hudson pp. 5, 12--14 and derivation 131. -/
def frontierSubcomplex (K : SimplicialComplex ℝ E) (s : Set E) :
    SimplicialComplex ℝ E where
  faces := {t | t ∈ K.faces ∧ convexHull ℝ (t : Set E) ⊆ frontier s}
  indep ht := K.indep ht.1
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨K.nonempty_of_mem_faces ht.1, ?_⟩
    intro r hrt hr
    exact ⟨K.down_closed ht.1 hrt hr, (convexHull_mono hrt).trans ht.2⟩
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1

/-- The boundary subcomplex of a finite complex is finite.
See Hudson pp. 5, 12--14 and M76 derivation 131. -/
theorem frontierSubcomplex_finite (K : SimplicialComplex ℝ E) (s : Set E)
    (hK : K.faces.Finite) : (K.frontierSubcomplex s).faces.Finite :=
  hK.subset (fun _ ht => ht.1)

/-- A triangulation of a closed convex body with nonempty
interior restricts to an exact triangulation of its frontier.
See Hudson pp. 5, 12--14 and M76 derivation 131. -/
theorem frontierSubcomplex_space (K : SimplicialComplex ℝ E) {s : Set E}
    (hs : IsClosed s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (hspace : K.space = s) : (K.frontierSubcomplex s).space = frontier s := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact ht.2 hxt
  · intro x hx
    obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hx.2
    have hle : ∀ y ∈ s, L y ≤ L x := by
      intro y hy
      apply le_on_closure (fun z hz => (hL z hz).le)
        L.continuous.continuousOn continuousOn_const
      rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne, hs.closure_eq]
      exact hy
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hspace.symm ▸ hs.frontier_subset hx)
    let A : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (L x) - L.toLinearMap.toAffineMap
    let r := t.filter (fun v => A v = 0)
    have hxr : x ∈ convexHull ℝ (r : Set E) := by
      have hr : (r : Set E) = (t : Set E) ∩ {v | A v = 0} := by
        ext v
        simp only [r, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [hr]
      apply t.mem_convexHull_zero_vertices A
      · intro v hv
        exact sub_nonneg.mpr (hle v (hspace ▸ K.subset_space ht hv))
      · exact hxt
      · change L x - L x = 0
        exact sub_self _
    have hrne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxr⟩)
    have hrK := K.down_closed ht (Finset.filter_subset _ _) hrne
    refine mem_space_iff.mpr ⟨r, ⟨hrK, ?_⟩, hxr⟩
    intro y hy
    have hAy : A y = 0 :=
      (AffineMap.eqOn_affineSpan (f := A) (g := AffineMap.const ℝ E 0)
        (fun v hv => (Finset.mem_filter.mp hv).2)) (convexHull_subset_affineSpan _ hy)
    have hyS : y ∈ s := hspace ▸ K.convexHull_subset_space hrK hy
    refine ⟨subset_closure hyS, fun hyi => ?_⟩
    have hlt := hL y hyi
    change L x - L y = 0 at hAy
    linarith

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedSubdivisionRestriction
section
/-!
# Coherent derived subdivisions of finite subcomplexes

Writing chains using their actual finite vertex sets makes the
derived construction compatible with subcomplex inclusion when
the centers are fixed face by face. See Hudson 1969, pp. 8--9
and M76 derivation 85.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (K : SimplicialComplex ℝ E) [Fintype K.faces]

/-- Derived faces can be indexed by chains of actual finite
vertex sets, with one center assignment shared between all
subcomplexes. See Hudson pp. 8--9 and M76 derivation 85. -/
theorem derivedSubdivision_faces_of_ambient_centers (c : Finset E → E)
    (hc : ∀ s ∈ K.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) (t : Finset E) :
    t ∈ (K.derivedSubdivision (fun s => c s.val) (fun s => hc s.val s.property)).faces ↔
      ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
  classical
  rw [K.derivedSubdivision_faces]
  constructor
  · rintro ⟨a, ha, hchain, rfl⟩
    refine ⟨a.image Subtype.val, ha.image _, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact i.property
    · intro s hs u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      exact hchain i hi j hj
    · rw [Finset.image_image]
      rfl
  · rintro ⟨a, ha, hfaces, hchain, rfl⟩
    let v : a → K.faces := fun s => ⟨s.val, hfaces s.val s.property⟩
    refine ⟨a.attach.image v, ha.attach.image v, ?_, ?_⟩
    · intro i hi j hj
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
      exact hchain s.val s.property u.val u.property
    · rw [Finset.image_image]
      change a.image c = a.attach.image (c ∘ ((↑) : a → Finset E))
      rw [← Finset.image_image, Finset.attach_image_val]

omit [DecidableEq E] in
/-- Coherent positive centers make derived subdivision preserve
finite subcomplex inclusion. See Hudson pp. 8--9 and M76
derivation 85. -/
theorem derivedSubdivision_mono {L : SimplicialComplex ℝ E} [Fintype L.faces]
    (hKL : K ≤ L) (c : Finset E → E)
    (hc : ∀ s ∈ L.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) :
    K.derivedSubdivision (fun s => c s.val) (fun s => hc s.val (hKL s.property)) ≤
      L.derivedSubdivision (fun s => c s.val) (fun s => hc s.val s.property) := by
  classical
  change K.faces ⊆ L.faces at hKL
  intro t ht
  change t ∈ (K.derivedSubdivision (fun s => c s.val)
    (fun s => hc s.val (hKL s.property))).faces at ht
  change t ∈ (L.derivedSubdivision (fun s => c s.val)
    (fun s => hc s.val s.property)).faces
  obtain ⟨a, ha, hfaces, hchain, rfl⟩ :=
    (K.derivedSubdivision_faces_of_ambient_centers c
      (fun s hs => hc s (hKL hs)) t).mp ht
  apply (L.derivedSubdivision_faces_of_ambient_centers c hc (a.image c)).mpr
  exact ⟨a, ha, fun s hs => hKL (hfaces s hs), hchain, rfl⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FiniteFaceSpan
section
/-!
# Finite subcomplexes generated by actual faces

A finite family of source faces generates a finite subcomplex.
These subcomplexes are directed by union and cover the original
complex. See Hudson 1969, pp. 3--5, 8--9 and M76 derivation 85.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] (K : SimplicialComplex 𝕜 E)

/-- The finite subcomplex generated by a finite family of actual
faces. See Hudson pp. 3--5 and M76 derivation 85. -/
def finiteFaceSpan (A : Finset K.faces) : SimplicialComplex 𝕜 E :=
  ofGenerators (Subtype.val '' (A : Set K.faces))
    (by rintro _ ⟨s, _, rfl⟩; exact K.indep s.property)
    (by rintro _ ⟨s, _, rfl⟩ _ ⟨t, _, rfl⟩; exact K.inter_subset_convexHull s.property t.property)

/-- Faces of a finite generated subcomplex are the nonempty
subfaces of its generators. See Hudson pp. 3--5 and M76
derivation 85. -/
theorem finiteFaceSpan_faces (A : Finset K.faces) (s : Finset E) :
    s ∈ (K.finiteFaceSpan A).faces ↔ s.Nonempty ∧ ∃ t ∈ A, s ⊆ t.val := by
  constructor
  · rintro ⟨hs, _, ⟨t, ht, rfl⟩, hst⟩
    exact ⟨hs, t, ht, hst⟩
  · rintro ⟨hs, t, ht, hst⟩
    exact ⟨hs, t.val, ⟨t, ht, rfl⟩, hst⟩

/-- Generated finite face spans remain subcomplexes of their
original complex. See Hudson pp. 3--5 and M76 derivation 85. -/
theorem finiteFaceSpan_le (A : Finset K.faces) : K.finiteFaceSpan A ≤ K := by
  intro s hs
  obtain ⟨hne, t, _, hst⟩ := (K.finiteFaceSpan_faces A s).mp hs
  exact K.down_closed t.property hst hne

/-- A finite face span has finitely many faces. See Hudson
pp. 3--5 and M76 derivation 85. -/
theorem finiteFaceSpan_finite (A : Finset K.faces) : (K.finiteFaceSpan A).faces.Finite :=
  finite_ofGenerators_faces (A.finite_toSet.image Subtype.val) _ _

/-- Enlarging the finite family enlarges its generated subcomplex.
See Hudson pp. 3--5 and M76 derivation 85. -/
theorem finiteFaceSpan_mono : Monotone K.finiteFaceSpan := by
  intro A B hAB s hs
  change s ∈ (K.finiteFaceSpan A).faces at hs
  change s ∈ (K.finiteFaceSpan B).faces
  rw [K.finiteFaceSpan_faces] at hs ⊢
  obtain ⟨hne, t, ht, hst⟩ := hs
  exact ⟨hne, t, hAB ht, hst⟩

/-- Every source face belongs to some finite face span.
See Hudson pp. 3--5 and M76 derivation 85. -/
theorem iUnion_finiteFaceSpan_faces :
    (⋃ A : Finset K.faces, (K.finiteFaceSpan A).faces) = K.faces := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨A, hA⟩ := mem_iUnion.mp hs
    exact K.finiteFaceSpan_le A hA
  · intro hs
    refine mem_iUnion.mpr ⟨{⟨s, hs⟩}, ?_⟩
    exact (K.finiteFaceSpan_faces _ _).mpr
      ⟨K.nonempty_of_mem_faces hs, ⟨s, hs⟩, Finset.mem_singleton_self _, Finset.Subset.refl s⟩

/-- The finite face spans cover exactly the original carrier.
See Hudson pp. 3--5 and M76 derivation 85. -/
theorem iUnion_finiteFaceSpan_space :
    (⋃ A : Finset K.faces, (K.finiteFaceSpan A).space) = K.space := by
  ext x
  constructor
  · intro hx
    obtain ⟨A, hA⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hA
    exact K.convexHull_subset_space (K.finiteFaceSpan_le A hs) hxs
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    rw [← K.iUnion_finiteFaceSpan_faces] at hs
    obtain ⟨A, hA⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨A, mem_space_iff.mpr ⟨s, hA, hxs⟩⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.DirectedSimplicialUnion
section
/-!+# Directed unions of geometric complexes

Directed unions preserve the affine independence and geometric
intersection law because every pair of faces lies in one upper
member. See Hudson 1969, pp. 3--5 and M76 derivation 84.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {ι 𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- The union of a directed family of geometric subcomplexes.
See Hudson pp. 3--5 and M76 derivation 84. -/
def directedUnion (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K) :
    SimplicialComplex 𝕜 E where
  faces := ⋃ i, (K i).faces
  indep := by
    rintro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact (K i).indep hi
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    refine ⟨(K i).nonempty_of_mem_faces hi, fun t hts ht => ?_⟩
    exact mem_iUnion.mpr ⟨i, (K i).down_closed hi hts ht⟩
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    obtain ⟨k, hik, hjk⟩ := hK i j
    exact (K k).inter_subset_convexHull (hik hi) (hjk hj)

/-- Faces of the directed union are exactly the member faces.
See Hudson pp. 3--5 and M76 derivation 84. -/
theorem directedUnion_faces (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K) :
    (directedUnion K hK).faces = ⋃ i, (K i).faces := rfl

/-- Each member is a subcomplex of the directed union.
See Hudson pp. 3--5 and M76 derivation 84. -/
theorem le_directedUnion (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K)
    (i : ι) : K i ≤ directedUnion K hK :=
  fun _ hs => mem_iUnion.mpr ⟨i, hs⟩

/-- Directed union preserves the exact union of the geometric
carriers. See Hudson pp. 3--5 and M76 derivation 84. -/
theorem directedUnion_space (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K) :
    (directedUnion K hK).space = ⋃ i, (K i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i, mem_space_iff.mpr ⟨s, hi, hxs⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
    exact mem_space_iff.mpr ⟨s, mem_iUnion.mpr ⟨i, hs⟩, hxs⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.InfiniteDerivedSubdivision
section
/-!
# Derived subdivisions without global finiteness

Coherent subdivisions of finite face spans form a directed
system. Its union realizes exactly the positive-center chains
and preserves the carrier. See Hudson 1969, pp. 8--9, Hamilton
1976, pp. 67--69 and M76 derivation 85.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- An arbitrary geometric complex admits the positive-center
derived subdivision with exactly the expected chain faces.
Global finiteness is not required. See Hudson pp. 8--9 and
M76 derivation 85. -/
theorem exists_derived_subdivision (K : SimplicialComplex ℝ E) (c : Finset E → E)
    (hc : ∀ s ∈ K.faces, ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s) :
    ∃ D : SimplicialComplex ℝ E, D.IsSubdivision K ∧
      ∀ t : Finset E, t ∈ D.faces ↔
        ∃ a : Finset (Finset E), a.Nonempty ∧ (∀ s ∈ a, s ∈ K.faces) ∧
          (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
  classical
  let L (A : Finset K.faces) : SimplicialComplex ℝ E := by
    let : Fintype (K.finiteFaceSpan A).faces := (K.finiteFaceSpan_finite A).fintype
    exact (K.finiteFaceSpan A).derivedSubdivision (fun s => c s.val)
      (fun s => hc s.val (K.finiteFaceSpan_le A s.property))
  have hLA (A : Finset K.faces) : (L A).IsSubdivision (K.finiteFaceSpan A) := by
    let : Fintype (K.finiteFaceSpan A).faces := (K.finiteFaceSpan_finite A).fintype
    exact (K.finiteFaceSpan A).derivedSubdivision_isSubdivision (fun s => c s.val)
      (fun s => hc s.val (K.finiteFaceSpan_le A s.property))
  have hLfaces (A : Finset K.faces) (t : Finset E) :
      t ∈ (L A).faces ↔ ∃ a : Finset (Finset E), a.Nonempty ∧
        (∀ s ∈ a, s ∈ (K.finiteFaceSpan A).faces) ∧
        (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c := by
    let : Fintype (K.finiteFaceSpan A).faces := (K.finiteFaceSpan_finite A).fintype
    exact (K.finiteFaceSpan A).derivedSubdivision_faces_of_ambient_centers c
      (fun s hs => hc s (K.finiteFaceSpan_le A hs)) t
  have hmono : Monotone L := by
    intro A B hAB
    let : Fintype (K.finiteFaceSpan A).faces := (K.finiteFaceSpan_finite A).fintype
    let : Fintype (K.finiteFaceSpan B).faces := (K.finiteFaceSpan_finite B).fintype
    exact (K.finiteFaceSpan A).derivedSubdivision_mono (K.finiteFaceSpan_mono hAB) c
      (fun s hs => hc s (K.finiteFaceSpan_le B hs))
  have hdir : Directed (· ≤ ·) L := fun A B =>
    ⟨A ∪ B, hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  let D := directedUnion L hdir
  have hspace : D.space = K.space := by
    change (directedUnion L hdir).space = K.space
    rw [directedUnion_space]
    calc
      (⋃ A, (L A).space) = ⋃ A, (K.finiteFaceSpan A).space :=
        iUnion_congr fun A => (hLA A).space_eq
      _ = K.space := K.iUnion_finiteFaceSpan_space
  refine ⟨D, ⟨hspace, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨A, hA⟩ := mem_iUnion.mp ht
    obtain ⟨s, hs, hts⟩ := (hLA A).face_subset t hA
    exact ⟨s, K.finiteFaceSpan_le A hs, hts⟩
  · intro t
    constructor
    · intro ht
      obtain ⟨A, hA⟩ := mem_iUnion.mp ht
      obtain ⟨a, ha, hfaces, hchain, he⟩ := (hLfaces A t).mp hA
      exact ⟨a, ha, fun s hs => K.finiteFaceSpan_le A (hfaces s hs), hchain, he⟩
    · rintro ⟨a, ha, hfaces, hchain, rfl⟩
      let v : a → K.faces := fun s => ⟨s.val, hfaces s.val s.property⟩
      let A := a.attach.image v
      apply mem_iUnion.mpr
      refine ⟨A, (hLfaces A (a.image c)).mpr ⟨a, ha, ?_, hchain, rfl⟩⟩
      intro s hs
      apply (K.finiteFaceSpan_faces A s).mpr
      refine ⟨K.nonempty_of_mem_faces (hfaces s hs), v ⟨s, hs⟩, ?_, Finset.Subset.refl s⟩
      exact Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach a ⟨s, hs⟩, rfl⟩

/-- Center-chain faces retain any uniform coarse dimension bound,
even for infinite complexes. See Hudson pp. 8--9 and M76
derivation 85. -/
theorem center_chain_faces_card_le {K D : SimplicialComplex ℝ E} {c : Finset E → E}
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ t ∈ D.faces, t.card ≤ N + 1 := by
  classical
  intro t ht
  obtain ⟨a, _, hfaces, hchain, rfl⟩ := hD t ht
  have hcard : a.card ≤ (Finset.Icc 1 (N + 1)).card := by
    apply Finset.card_le_card_of_injOn Finset.card
    · intro s hs
      exact Finset.mem_Icc.mpr
        ⟨(K.nonempty_of_mem_faces (hfaces s hs)).card_pos, hN s (hfaces s hs)⟩
    · intro s hs u hu he
      rcases hchain s hs u hu with h | h
      · exact Finset.eq_of_subset_of_card_le h he.ge
      · exact (Finset.eq_of_subset_of_card_le h he.le).symm
  exact Finset.card_image_le.trans (by simpa using hcard)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedLocalFiniteness
section
/-!
# Local finiteness of center-chain subdivisions

A fine simplex lies in the largest coarse face of its chain.
There are only finitely many chains below each coarse face, so
local finiteness passes to the derived complex. See Hudson 1969,
pp. 5, 8--9 and M76 derivation 85.
-/

set_option autoImplicit false

open Set Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K D : SimplicialComplex ℝ E} {c : Finset E → E}

/-- Finitely many coarse faces meeting a set imply finitely many
center-chain faces meeting it. Only membership of each center in
its coarse convex hull is used here. See Hudson pp. 5, 8--9
and M76 derivation 85. -/
theorem finite_center_chain_faces_meeting
    (hc : ∀ s ∈ K.faces, c s ∈ convexHull ℝ (s : Set E))
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    {U : Set E}
    (hU : {s : K.faces | (convexHull ℝ (s.val : Set E) ∩ U).Nonempty}.Finite) :
    {t : D.faces | (convexHull ℝ (t.val : Set E) ∩ U).Nonempty}.Finite := by
  classical
  have hfinite := hU.biUnion fun s _ =>
    (s.val.powerset.powerset.image (fun a : Finset (Finset E) => a.image c)).finite_toSet
  apply (hfinite.preimage (f := (Subtype.val : D.faces → Finset E))
    Subtype.val_injective.injOn).subset
  intro t ht
  obtain ⟨a, ha, hfaces, hchain, he⟩ := hD t.val t.property
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal ha
  have ham (s : Finset E) (hs : s ∈ a) : s ⊆ m := by
    rcases hchain s hs m hm with h | h
    · exact h
    · exact hmax hs h
  have hsub : convexHull ℝ (t.val : Set E) ⊆ convexHull ℝ (m : Set E) := by
    rw [he]
    apply convexHull_min _ (convex_convexHull ℝ _)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact convexHull_mono (ham s hs) (hc s (hfaces s hs))
  refine mem_iUnion₂.mpr ⟨⟨m, hfaces m hm⟩, ?_, ?_⟩
  · obtain ⟨x, hxt, hxU⟩ := ht
    exact ⟨x, hsub hxt, hxU⟩
  · exact Finset.mem_image.mpr ⟨a,
      Finset.mem_powerset.mpr (fun s hs => Finset.mem_powerset.mpr (ham s hs)), he.symm⟩

/-- Center-chain subdivision preserves ambient local finiteness.
See Hudson pp. 5, 8--9 and M76 derivation 85. -/
theorem locallyFinite_center_chain_faces
    (hc : ∀ s ∈ K.faces, c s ∈ convexHull ℝ (s : Set E))
    (hD : ∀ t ∈ D.faces, ∃ a : Finset (Finset E), a.Nonempty ∧
      (∀ s ∈ a, s ∈ K.faces) ∧ (∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s) ∧ t = a.image c)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    LocallyFinite (fun t : D.faces => convexHull ℝ (t.val : Set E)) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hK x
  exact ⟨U, hxU, finite_center_chain_faces_meeting hc hD hU⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.LocallyFiniteHyperplaneSubdivision
section
/-!
# Hyperplane subdivisions of locally finite complexes

Choose centers once on all coarse faces, then use their coherent
chain subdivision. The same-side argument and local finiteness
apply without a finite carrier. See Hudson 1969, Lemma 1.5,
pp. 12--14, Hamilton 1976, pp. 67--69 and M76 derivation 85.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A locally finite complex admits a dimension-preserving,
locally finite subdivision respecting one affine hyperplane.
Constant affine functions are permitted. See Hudson pp. 12--14
and M76 derivation 85. -/
theorem exists_locallyFinite_subdivision_respectsAffineHyperplane
    (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) (A : E →ᵃ[ℝ] ℝ) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.IsSubdivision K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      D.RespectsAffineHyperplane A := by
  classical
  have hcenters (s : K.faces) : ∃ c : E,
      (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c) ∧
      ((∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0) →
        A c = 0) := by
    by_cases hz : ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0
    · obtain ⟨z, hw, hAz⟩ := hz
      exact ⟨z, hw, fun _ => hAz⟩
    · have hs := K.nonempty_of_mem_faces s.property
      refine ⟨s.val.centroid ℝ id, ⟨s.val.centroidWeights ℝ, ?_,
        s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩, fun h => (hz h).elim⟩
      · intro v _
        simp only [Finset.centroidWeights_apply, inv_pos]
        exact_mod_cast hs.card_pos
      · rw [Finset.centroid_eq_inv_card_smul_sum _ hs]
        simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
  choose c₀ hc₀ hz₀ using hcenters
  let c (s : Finset E) : E := if hs : s ∈ K.faces then c₀ ⟨s, hs⟩ else 0
  have hc (s : Finset E) (hs : s ∈ K.faces) :
      ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
        (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = c s := by
    simpa only [c, dif_pos hs] using hc₀ ⟨s, hs⟩
  have hz (s : Finset E) (hs : s ∈ K.faces) :
      (∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
        (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = z) ∧ A z = 0) → A (c s) = 0 := by
    simpa only [c, dif_pos hs] using hz₀ ⟨s, hs⟩
  obtain ⟨D, hDK, hD⟩ := K.exists_derived_subdivision c hc
  have hcent (s : Finset E) (hs : s ∈ K.faces) : c s ∈ convexHull ℝ (s : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hc s hs
    exact Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩
  refine ⟨D, locallyFinite_center_chain_faces hcent (fun t ht => (hD t).mp ht) hK,
    hDK, center_chain_faces_card_le (fun t ht => (hD t).mp ht) hN, ?_⟩
  intro t ht
  obtain ⟨a, _, hfaces, hchain, rfl⟩ := (hD t).mp ht
  have hpair (s : Finset E) (hs : s ∈ a) (u : Finset E) (hu : u ∈ a) :
      (A (c s) ≤ 0 ∧ A (c u) ≤ 0) ∨ (0 ≤ A (c s) ∧ 0 ≤ A (c u)) := by
    rcases hchain s hs u hu with h | h
    · exact Finset.positive_centers_same_side h A (hc s (hfaces s hs))
        (hc u (hfaces u hu)) (hz u (hfaces u hu))
    · exact (Finset.positive_centers_same_side h A (hc u (hfaces u hu))
        (hc s (hfaces s hs)) (hz s (hfaces s hs))).imp And.symm And.symm
  by_cases hpos : ∃ s ∈ a, 0 < A (c s)
  · obtain ⟨s, hs, hAs⟩ := hpos
    right
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rcases hpair s hs u hu with h | h
    · exact (not_lt_of_ge h.1 hAs).elim
    · exact h.2
  · left
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_not_gt (fun h => hpos ⟨s, hs, h⟩)

/-- Finitely many affine boundaries can be aligned simultaneously
on a locally finite complex, preserving its carrier and dimension
bound. See Hudson pp. 12--14 and M76 derivation 85. -/
theorem exists_locallyFinite_subdivision_respectsAffineHyperplanes
    (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.IsSubdivision K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      ∀ A ∈ H, D.RespectsAffineHyperplane A := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨K, hK, IsSubdivision.refl K, hN, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨L, hL, hLK, hLN, hLH⟩ := ih
    obtain ⟨D, hD, hDL, hDN, hDA⟩ :=
      L.exists_locallyFinite_subdivision_respectsAffineHyperplane hL hLN A
    refine ⟨D, hD, hDL.trans hLK, hDN, ?_⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hDA
    · exact hDL.respectsAffineHyperplane (hLH B hB)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.MaxAffineSubdivision
section
/-!
# Subdivisions selecting a maximal affine function on each face

Align every pairwise difference with a hyperplane. A maximizing
function at the positive centroid then dominates on the entire
face. This supplies the core and dominant-coordinate sectors
for Hamilton's compression, pp. 67--68. See Hudson 1969,
pp. 12--14 and M76 derivation 86.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A locally finite complex can be subdivided so that one
member of a finite nonempty affine family is maximal throughout
each fine face. See Hudson pp. 12--14 and M76 derivation 86. -/
theorem exists_locallyFinite_subdivision_max_affine (K : SimplicialComplex ℝ E)
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E)))
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → E →ᵃ[ℝ] ℝ) :
    ∃ D : SimplicialComplex ℝ E,
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set E)) ∧
      D.IsSubdivision K ∧ (∀ s ∈ D.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ D.faces, ∃ i, ∀ x ∈ convexHull ℝ (s : Set E), ∀ j, A j x ≤ A i x := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.biUnion fun i : ι => Finset.univ.image fun j : ι => A j - A i
  obtain ⟨D, hD, hDK, hDN, hDH⟩ :=
    K.exists_locallyFinite_subdivision_respectsAffineHyperplanes hK hN H
  refine ⟨D, hD, hDK, hDN, fun s hs => ?_⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun i => A i (s.centroid ℝ id)) Finset.univ_nonempty
  refine ⟨i, fun x hx j => ?_⟩
  have hmem : A j - A i ∈ H := Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
  have hside := (hDH _ hmem s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have hcent : (A j - A i) (s.centroid ℝ id) ≤ 0 :=
    sub_nonpos.mpr (hi j (Finset.mem_univ j))
  exact sub_nonpos.mp (s.affine_nonpos_on_hull_of_centroid
    (D.nonempty_of_mem_faces hs) (A j - A i) hside hcent x hx)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.CubeSectorSubdivision
section
/-!
# A locally finite subdivision into cubical radial sectors

The maximum of one and the signed coordinates is affine on
each aligned simplex. Thus each simplex lies in the unit core
or in one exterior dominant-coordinate sector. See Hamilton
1976, pp. 67--68, Hudson 1969, pp. 12--14 and M76 derivation 86.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {ι : Type*}

/-- Positive and negative coordinate functionals used to express
the supremum norm. See M76 derivation 86. -/
def signedCubeCoordinate (j : ι ⊕ ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  match j with
  | .inl i => LinearMap.proj i
  | .inr i => -LinearMap.proj i

/-- The affine family consisting of the constant one and every
signed coordinate. Its index is nonempty in dimension zero.
See Hamilton pp. 67--68 and M76 derivation 86. -/
def cubeSectorForms (j : Option (ι ⊕ ι)) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  match j with
  | none => AffineMap.const ℝ (ι → ℝ) 1
  | some i => (signedCubeCoordinate i).toAffineMap

variable [Fintype ι]

/-- A bound on all cubical forms bounds the supremum norm.
The constant form supplies a nonnegative bound. See M76 derivation 86. -/
theorem norm_le_of_cubeSectorForms_le (x : ι → ℝ) {r : ℝ}
    (h : ∀ j, cubeSectorForms j x ≤ r) : ‖x‖ ≤ r := by
  have hr : 1 ≤ r := h none
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  rw [Real.norm_eq_abs]
  have hp : x i ≤ r := h (some (.inl i))
  have hn : -x i ≤ r := h (some (.inr i))
  exact abs_le.mpr ⟨by linarith, hp⟩

/-- Each signed coordinate is bounded above by the supremum norm.
See M76 derivation 86. -/
theorem signedCubeCoordinate_le_norm (j : ι ⊕ ι) (x : ι → ℝ) :
    signedCubeCoordinate j x ≤ ‖x‖ := by
  cases j with
  | inl i =>
    exact (le_abs_self (x i)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
  | inr i =>
    exact (neg_le_abs (x i)).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)

namespace SimplicialComplex

/-- A locally finite complex in a finite product of real lines
admits a subdivision into unit-core faces and exterior faces
where a single linear functional equals the supremum norm.
See Hamilton pp. 67--68 and M76 derivation 86. -/
theorem exists_cubeSector_subdivision (K : SimplicialComplex ℝ (ι → ℝ))
    (hK : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set (ι → ℝ)))) :
    ∃ D : SimplicialComplex ℝ (ι → ℝ),
      LocallyFinite (fun s : D.faces => convexHull ℝ (s.val : Set (ι → ℝ))) ∧
      D.IsSubdivision K ∧ ∀ s ∈ D.faces,
        (∀ x ∈ convexHull ℝ (s : Set (ι → ℝ)), ‖x‖ ≤ 1) ∨
        ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ,
          ∀ x ∈ convexHull ℝ (s : Set (ι → ℝ)), 1 ≤ L x ∧ ‖x‖ = L x := by
  classical
  have hN (s : Finset (ι → ℝ)) (hs : s ∈ K.faces) :
      s.card ≤ Module.finrank ℝ (ι → ℝ) + 1 := by
    have h := (K.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe] using h
  obtain ⟨D, hD, hDK, _, hmax⟩ :=
    K.exists_locallyFinite_subdivision_max_affine hK hN (@cubeSectorForms ι)
  refine ⟨D, hD, hDK, fun s hs => ?_⟩
  obtain ⟨j, hj⟩ := hmax s hs
  cases j with
  | none =>
    left
    intro x hx
    exact norm_le_of_cubeSectorForms_le x (hj x hx)
  | some i =>
    right
    refine ⟨signedCubeCoordinate i, fun x hx => ?_⟩
    exact ⟨hj x hx none,
      le_antisymm (norm_le_of_cubeSectorForms_le x (hj x hx))
        (signedCubeCoordinate_le_norm i x)⟩

end SimplicialComplex
end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexCubeNormalization
section
/-!
# Convex polyhedral bodies have standard cubical PL models

Translate an interior point to zero, choose linear coordinates,
normalize the boundary and cone the resulting PL map. The full
frontier is preserved. See Hudson 1969, pp. 12--19, Cairns 1940,
pp. 801--802 and M76 derivation 132.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Each signed coordinate is a nonzero linear functional.
See the standard cube calculation in M76 derivation 132. -/
theorem signedCubeCoordinate_ne_zero (i : ι ⊕ ι) : signedCubeCoordinate i ≠ 0 := by
  intro h
  have hv := congrArg (fun L : (ι → ℝ) →ₗ[ℝ] ℝ => L (fun _ => 1)) h
  cases i <;> simp [signedCubeCoordinate] at hv

/-- The closed unit ball in real product coordinates is exactly
the intersection of the signed unit halfspaces.
See Hudson pp. 12--14 and M76 derivation 132. -/
theorem closedBall_eq_signedCube_halfspaces :
    Metric.closedBall (0 : ι → ℝ) 1 = {x | ∀ i, signedCubeCoordinate i x ≤ 1} := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx i
    exact (signedCubeCoordinate_le_norm i x).trans hx
  · intro hx
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_eq_abs]
    have hp : x i ≤ 1 := hx (.inl i)
    have hn : -x i ≤ 1 := hx (.inr i)
    exact abs_le.mpr ⟨by linarith, hp⟩

end Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finitely triangulated compact convex body with nonempty
interior has a finite PL cubical model in any prescribed linear
coordinates, identifying its entire frontier. See M76 derivation 132. -/
theorem IsCompact.exists_finitePL_cube_homeomorph {s : Set E} (hs : IsCompact s)
    (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hspace : K.space = s)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : E ≃L[ℝ] (ι → ℝ)) :
    ∃ e : s ≃ₜ Metric.closedBall (0 : ι → ℝ) 1, e.IsFinitePL ∧
      ∀ x : s, (x : E) ∈ frontier s ↔
        (e x : ι → ℝ) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1) := by
  classical
  obtain ⟨p, hp⟩ := hne
  let a : E ≃ᴬ[ℝ] (ι → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-p)).trans c.toContinuousAffineEquiv
  have hap : a p = 0 := by change c (-p + p) = 0; simp
  let C := a '' s
  have hC : IsCompact C := hs.image a.continuous
  have hCcv : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have hC0 : (0 : ι → ℝ) ∈ interior C := by
    change (0 : ι → ℝ) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨p, hp, hap⟩
  have haff : K.AffineOnFaces a := K.affineOnFaces_affine a.toContinuousAffineMap
  let J := haff.embeddedImage a.injective.injOn
  have hJ : J.faces.Finite := haff.embeddedImage_finite _ hK
  have hJC : J.space = C := by rw [haff.embeddedImage_space, hspace]
  have hb := J.frontierSubcomplex_space hC.isClosed hCcv ⟨0, hC0⟩ hJC
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : IsCompact T := isCompact_closedBall _ _
  have hTcv : Convex ℝ T := convex_closedBall _ _
  have hT0 : (0 : ι → ℝ) ∈ interior T :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  obtain ⟨eb, heb⟩ := (J.frontierSubcomplex C).exists_finitePL_convex_frontier_halfspaces
    (J.frontierSubcomplex_finite C hJ) hC hT hCcv hTcv hC0 hT0 hb
    signedCubeCoordinate signedCubeCoordinate_ne_zero closedBall_eq_signedCube_halfspaces
  obtain ⟨H, hH, _, hHb⟩ := heb.exists_convex_extension hC hT hCcv hTcv
    ⟨0, hC0⟩ ⟨0, hT0⟩
  let ea := a.toHomeomorph.image s
  have hea : ea.IsFinitePL := ⟨a, ⟨K, hK, hspace, haff⟩, fun _ => rfl⟩
  refine ⟨ea.trans H, hea.trans hH, fun x => ?_⟩
  have hx : (x : E) ∈ frontier s ↔ (ea x : ι → ℝ) ∈ frontier C := by
    change (x : E) ∈ frontier s ↔ a x ∈ frontier (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_frontier]
    exact a.injective.mem_set_image.symm
  exact hx.trans (hHb (ea x))

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Handles.HamiltonHandleCubeBall
section
/-!
# The actual coordinate cube as a finite PL ball pair

The compact signed-coordinate halfspaces triangulate the closed
unit cube, with the whole norm-one sphere as its boundary. This
supplies the standard ball in Hamilton's index-three construction,
Theorem 1, p. 66. See M76 derivation 257.
-/

set_option autoImplicit false

open Set Geometry Metric

namespace Set

/-- The closed unit cube in finite real coordinates is a finite
PL ball pair with its entire norm-one boundary. This is the
standard source model for Hamilton's index-three case, p. 66;
see M76 derivation 257. -/
theorem isFinitePLBallPair_unit_cube {ι : Type*} [Fintype ι] :
    IsFinitePLBallPair (ι → ℝ) (closedBall (0 : ι → ℝ) 1)
      (sphere (0 : ι → ℝ) 1) := by
  classical
  let A : ι ⊕ ι → (ι → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    (signedCubeCoordinate i).toAffineMap - AffineMap.const ℝ (ι → ℝ) 1
  let H := Finset.univ.image A
  have hrep : closedBall (0 : ι → ℝ) 1 = {x | ∀ a ∈ H, a x ≤ 0} := by
    rw [closedBall_eq_signedCube_halfspaces]
    ext x
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      change signedCubeCoordinate i x - 1 ≤ 0
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      have h := hx (A i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      exact sub_nonpos.mp h
  have hball := isFinitePLBallPair_of_affine_halfspaces (isCompact_closedBall _ _) H hrep
    ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
  simpa only [frontier_closedBall _ one_ne_zero] using hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.MarkedSquarePLApproximation
section
/-!
# Approximate the literal square pair and retain its excluded rim class

The original continuous filling and entire prescribed rim construct
one chartwise PL square map. Its actual whole-rim homotopy stays in
the same original marked surface. The homotopy's basepoint trace
retains exclusion from the original subgroup in the fixed path order.
See Hatcher, Theorem 3.1, pp. 45--48, and Dehn derivations 020,
022 section 3 and 023 section 4. No disk embedding or interior
properness is asserted at this initialization step.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]

/-- The arbitrary continuous square pair produces an actual PL pair
in the same original region and marked surface. The whole rim and
its explicit basepoint transport retain the original excluded class.
See Dehn derivation 023, section 4; no input rim regularity is used. -/
theorem exists_marked_PL_square_pair
    {e : ι → OpenPartialHomeomorph X V3} {R : Set X} (he : PLDomain e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D, R)) (gamma : C(Q, F))
    (hpair : ∀ x : Q,
      (f ⟨x.val, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma squareRimBase)))
    (houtside : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ∉ J) :
    ∃ (g : V2 → X) (gamma₀ : C(Q, F)),
      PolyhedralPLInCharts e g D ∧ MapsTo g D R ∧
      (∀ x : Q, g x.val = (gamma₀ x : X)) ∧
      ∃ H : gamma.Homotopy gamma₀,
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((H.evalAt squareRimBase).trans (squareRimLoop.map gamma₀.continuous)).trans
            (H.evalAt squareRimBase).symm)) ∉ J := by
  classical
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨S, hS, hSD, _⟩, _⟩ := hmodel
  let inc : C(Q, D) :=
    ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let B : Set D := (Subtype.val : D → V2) ⁻¹' Q
  have hB : IsCompact B := (isClosed_sphere.preimage continuous_subtype_val).isCompact
  have hBF : MapsTo (fun x : D => (f x : X)) B F := by
    intro x hx
    change (f ⟨x.val, x.property⟩ : X) ∈ F
    rw [hpair ⟨x.val, hx⟩]
    exact (gamma ⟨x.val, hx⟩).property
  obtain ⟨g, a, hg, hga, eta, heta⟩ := he.exists_marked_PL_approximation
    D ⟨S, hS, hSD⟩ (inc squareRimBase) f B hB F hF hFopen hBF
  have haF (x : Q) : (a (inc x) : X) ∈ F := by
    have h := heta 1 (inc x) x.property
    have hval : (eta (1, inc x) : X) = (a (inc x) : X) :=
      congrArg (fun y : R => (y : X)) (eta.map_one_left (inc x))
    exact hval ▸ h
  let gamma₀ : C(Q, F) :=
    ⟨fun x => ⟨(a (inc x) : X), haF x⟩,
      (continuous_subtype_val.comp (a.continuous.comp inc.continuous)).subtype_mk _⟩
  let H : gamma.Homotopy gamma₀ :=
    { toFun := fun z => ⟨(eta (z.1, inc z.2) : X), heta z.1 (inc z.2) z.2.property⟩
      continuous_toFun := (continuous_subtype_val.comp
        (eta.continuous.comp (continuous_fst.prodMk
          (inc.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := by
        intro x
        apply Subtype.ext
        change (eta (0, inc x) : X) = (gamma x : X)
        exact (congrArg (fun y : R => (y : X)) (eta.map_zero_left (inc x))).trans (hpair x)
      map_one_left := by
        intro x
        apply Subtype.ext
        change (eta (1, inc x) : X) = (a (inc x) : X)
        exact congrArg (fun y : R => (y : X)) (eta.map_one_left (inc x)) }
  refine ⟨g, gamma₀, hg, ?_, ?_, H, ?_⟩
  · intro x hx
    rw [hga ⟨x, hx⟩]
    exact (a ⟨x, hx⟩).property
  · intro x
    exact hga (inc x)
  · have heq := H.loop_quotient_eq_whisker squareRimLoop
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((H.evalAt squareRimBase).trans (squareRimLoop.map gamma₀.continuous)).trans
        (H.evalAt squareRimBase).symm)) ∉ J
    rw [← heq]
    exact houtside

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.AtlasOfCover
section
/-!
# Manifold atlases from covering coordinate families

Given coordinate neighborhoods and regularity of all ordered transitions,
assemble the corresponding atlas. This packages the coordinates in Cairns
1940, Section 1, p. 796, and Section 9, p. 806. See M76 derivation 05.
The existence of such a compatible family is an explicit premise.
-/

set_option autoImplicit false

open scoped Manifold ContDiff

namespace ChartedSpace

variable {ι H M : Type*} [TopologicalSpace H] [TopologicalSpace M]

/-- Assemble a covering family of open coordinate maps into an atlas on the
existing topology. See Cairns p. 796 and M76 derivation 05. -/
@[instance_reducible]
noncomputable def ofChartCover (c : ι → OpenPartialHomeomorph M H)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) : ChartedSpace H M where
  atlas := Set.range c
  chartAt x := c (Classical.choose (hcover x))
  mem_chart_source x := Classical.choose_spec (hcover x)
  chart_mem_atlas x := ⟨Classical.choose (hcover x), rfl⟩

/-- Pairwise compatibility of a covering family gives its atlas a structure
groupoid. See M76 derivation 05; both ordered transitions are required. -/
theorem hasGroupoid_ofChartCover (c : ι → OpenPartialHomeomorph M H)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) (G : StructureGroupoid H)
    (hcompat : ∀ i j, (c i).symm.trans (c j) ∈ G) :
    letI := ofChartCover c hcover
    HasGroupoid M G := by
  let := ofChartCover c hcover
  constructor
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact hcompat i j

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- Regular coordinate transitions yield a manifold for the identity model
with corners. See Cairns p. 806 and M76 derivation 05. -/
theorem isManifold_ofChartCover_of_contDiffOn (c : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) (n : ℕ∞ω)
    (hcompat : ∀ i j, ContDiffOn 𝕜 n ((c i).symm.trans (c j))
      ((c i).symm.trans (c j)).source) :
    letI := ofChartCover c hcover
    IsManifold (𝓘(𝕜, E)) n M := by
  let := ofChartCover c hcover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [mfld_simps] using hcompat i j

/-- Analytic coordinate transitions yield a manifold of every differentiability
order, including smooth. See Cairns pp. 796--797 and M76 derivation 05. -/
theorem isManifold_ofChartCover_of_analyticOnNhd (c : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) (n : ℕ∞ω)
    (hcompat : ∀ i j, AnalyticOnNhd 𝕜 ((c i).symm.trans (c j))
      ((c i).symm.trans (c j)).source) :
    letI := ofChartCover c hcover
    IsManifold (𝓘(𝕜, E)) n M := by
  apply isManifold_ofChartCover_of_contDiffOn c hcover n
  intro i j
  exact (hcompat i j).contDiffOn ((c i).symm.trans (c j)).open_source.uniqueDiffOn

end ChartedSpace
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.ImmersionPLAtlas
section
/-!
# The actual PL atlas induced by a Euclidean immersion

Local charts agreeing with one actual local homeomorphism
have literal identity transitions on their overlaps. They
give a PL structure on the original topology, retaining
the precise immersion coordinates. See Hamilton 1976,
p. 66 and M76 derivation270.
-/

set_option autoImplicit false

open Set Geometry

namespace IsLocalHomeomorph

/-- An actual immersion into a real model supplies its
own PL coordinate cover, retaining agreement with that
same map on every chart source. Ordered transitions are
identity on their full sources. See Hamilton p. 66 and
M76 derivation270, the pullback structure. -/
theorem exists_piecewiseAffine_coordinate_cover
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {f : X → E} (hf : IsLocalHomeomorph f) :
    ∃ c : X → OpenPartialHomeomorph X E,
      (∀ x, x ∈ (c x).source) ∧
      (∀ i, EqOn (c i) f (c i).source) ∧
      (∀ i j, EqOn ((c i).symm.trans (c j)) id ((c i).symm.trans (c j)).source) ∧
      ∀ i j, (c i).symm.trans (c j) ∈ piecewiseAffineGroupoid E := by
  classical
  choose c hc heq using hf
  have htrans (i j : X) : EqOn ((c i).symm.trans (c j)) id
      ((c i).symm.trans (c j)).source := by
    intro x hx
    change c j ((c i).symm x) = x
    rw [← heq j, heq i]
    exact (c i).right_inv hx.1
  refine ⟨c, hc, fun i _ _ => (congrFun (heq i) _).symm, htrans, ?_⟩
  intro i j
  apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
  exact (locallyPiecewiseAffineOn_affine (ContinuousAffineMap.id ℝ E)
    ((c i).symm.trans (c j)).open_source).congr (htrans i j).symm

/-- The immersion coordinate cover gives an actual PL
charted-space structure on the existing topology. The
same chosen charts still agree with the given immersion.
See Hamilton p. 66 and M76 derivation270. -/
theorem exists_piecewiseAffine_chartedSpace
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {f : X → E} (hf : IsLocalHomeomorph f) :
    ∃ (c : X → OpenPartialHomeomorph X E)
      (hcover : ∀ x, ∃ i, x ∈ (c i).source),
      (∀ i, EqOn (c i) f (c i).source) ∧
      (letI := ChartedSpace.ofChartCover c hcover
       HasGroupoid X (piecewiseAffineGroupoid E)) := by
  obtain ⟨c, hc, hfval, _, hPL⟩ := hf.exists_piecewiseAffine_coordinate_cover
  let hcover : ∀ x, ∃ i, x ∈ (c i).source := fun x => ⟨x, hc x⟩
  exact ⟨c, hcover, hfval, ChartedSpace.hasGroupoid_ofChartCover c hcover _ hPL⟩

end IsLocalHomeomorph

namespace IsLocalHomeomorphOn

/-- Restricting an actual immersion to its open source
gives a local homeomorphism on that entire subtype. No
off-domain value is used. See M76 derivation270. -/
theorem isLocalHomeomorph_domRestrict
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} (hf : IsLocalHomeomorphOn f U) (hU : IsOpen U) :
    IsLocalHomeomorph (fun x : U => f x) := by
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact hf.comp hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    (fun x _ => x.property)

/-- A Euclidean immersion on an actual open subset gives
its PL charted structure on precisely that subtype's original
topology and retains the immersion chart formulas. See
Hamilton p. 66 and M76 derivation270. -/
theorem exists_piecewiseAffine_chartedSpace_domRestrict
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {f : X → E} {U : Set X} (hf : IsLocalHomeomorphOn f U) (hU : IsOpen U) :
    ∃ (c : U → OpenPartialHomeomorph U E)
      (hcover : ∀ x, ∃ i, x ∈ (c i).source),
      (∀ i, EqOn (c i) (fun x : U => f x) (c i).source) ∧
      (letI := ChartedSpace.ofChartCover c hcover
       HasGroupoid U (piecewiseAffineGroupoid E)) :=
  (hf.isLocalHomeomorph_domRestrict hU).exists_piecewiseAffine_chartedSpace

end IsLocalHomeomorphOn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coverings.CoveringPLAtlas
section
/-!
# PL coordinate covers on actual covering successors

Local inverses lift an existing PL coordinate cover, retaining its exact
forward and inverse coordinate formulas. Continuous lifts from finite
polyhedra remain PL in these same coordinates. This is the open ambient
successor in Hatcher, Theorem 3.1, pp. 45--46 and Hamilton 1976, p. 66;
see M76 derivations 270 and 315.
-/

set_option autoImplicit false

open Set Geometry

namespace IsLocalHomeomorph

/-- An actual local homeomorphism lifts every original coordinate chart
around each point above its source. The complete transition maps are
restrictions of the original PL transitions. The same family is chosen
before any source map is lifted. See Hamilton p. 66, Hatcher Theorem 3.1,
pp. 45--46 and M76 derivation 315. -/
theorem exists_piecewiseAffine_coordinate_cover_over
    {X M E ι : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : X → M} (hp : IsLocalHomeomorph p)
    (c : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ y, ∃ i, y ∈ (c i).source)
    (hcompat : ∀ i j, (c i).symm.trans (c j) ∈ piecewiseAffineGroupoid E) :
    ∃ d : ι × X → OpenPartialHomeomorph X E,
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ i x, x ∈ (d (i, x)).source ↔ p x ∈ (c i).source) ∧
      (∀ k, MapsTo p (d k).source (c k.1).source) ∧
      (∀ k, (d k).target ⊆ (c k.1).target) ∧
      (∀ k, (d k : X → E) = (c k.1) ∘ p) ∧
      (∀ k, EqOn (p ∘ (d k).symm) (c k.1).symm (d k).target) ∧
      ∀ k l, (d k).symm.trans (d l) ∈ piecewiseAffineGroupoid E := by
  let d : ι × X → OpenPartialHomeomorph X E :=
    fun k => (hp.localInverseAt k.2).symm.trans (c k.1)
  have hval (k : ι × X) : (d k : X → E) = (c k.1) ∘ p := by
    funext x
    change c k.1 ((hp.localInverseAt k.2).symm x) = c k.1 (p x)
    rw [hp.localInverseAt_symm]
  have hsource (k : ι × X) : MapsTo p (d k).source (c k.1).source := by
    intro x hx
    change x ∈ (hp.localInverseAt k.2).target ∧
      (hp.localInverseAt k.2).symm x ∈ (c k.1).source at hx
    simpa only [hp.localInverseAt_symm] using hx.2
  have htarget (k : ι × X) : (d k).target ⊆ (c k.1).target := fun _ hx => hx.1
  have hinv (k : ι × X) :
      EqOn (p ∘ (d k).symm) (c k.1).symm (d k).target := by
    intro y hy
    exact hp.apply_localInverseAt_of_mem hy.2
  have hcenter (i : ι) (x : X) :
      x ∈ (d (i, x)).source ↔ p x ∈ (c i).source := by
    change (x ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm x ∈ (c i).source) ↔ _
    simp only [hp.self_mem_localInverseAt_target, hp.localInverseAt_symm, true_and]
  refine ⟨d, ?_, hcenter, hsource, htarget, hval, hinv, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hcover (p x)
    exact ⟨(i, x), (hcenter i x).mpr hi⟩
  · intro k l
    have hsub : ((d k).symm.trans (d l)).source ⊆
        ((c k.1).symm.trans (c l.1)).source := by
      intro y hy
      refine ⟨htarget k hy.1, ?_⟩
      have h := hsource l hy.2
      have he : p ((d k).symm y) = (c k.1).symm y := hinv k hy.1
      change p ((d k).symm y) ∈ (c l.1).source at h
      change (c k.1).symm y ∈ (c l.1).source
      exact he ▸ h
    have heq : EqOn ((d k).symm.trans (d l))
        ((c k.1).symm.trans (c l.1)) ((d k).symm.trans (d l)).source := by
      intro y hy
      change d l ((d k).symm y) = c l.1 ((c k.1).symm y)
      rw [hval l]
      exact congrArg (c l.1) (hinv k hy.1)
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact (((mem_piecewiseAffineGroupoid_iff_forward _).mp (hcompat k.1 l.1)).mono
      ((d k).symm.trans (d l)).open_source hsub).congr heq.symm

end IsLocalHomeomorph

namespace Geometry

/-- A continuous lift of the original polyhedral PL map is PL in the
unchanged lifted chart family. Relative source neighborhoods retain the
complete closed source, including its boundary. See Hudson pp. 15--19,
Hatcher Theorem 3.1, pp. 45--46 and M76 derivation 315. -/
theorem PolyhedralPLInCharts.lift
    {V E M X ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [TopologicalSpace X]
    {p : X → M} {c : ι → OpenPartialHomeomorph M E}
    (d : ι × X → OpenPartialHomeomorph X E)
    (hcenter : ∀ i x, p x ∈ (c i).source → x ∈ (d (i, x)).source)
    (hval : ∀ k, EqOn (d k) ((c k.1) ∘ p) (d k).source)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {f : V → M} (hf : PolyhedralPLInCharts c f K.space)
    {g : V → X} (hg : ContinuousOn g K.space) (hpg : EqOn (p ∘ g) f K.space) :
    PolyhedralPLInCharts d g K.space := by
  refine ⟨hg, ?_⟩
  intro x
  obtain ⟨i, J, W, _, _, hW, hxW, hWJ, hfJ, hcoords⟩ := hf.coordinates x
  let k : ι × X := (i, g x)
  let O : Set K.space := W ∩ (fun y : K.space => g y) ⁻¹' (d k).source
  have hgc : Continuous (fun y : K.space => g y) :=
    hg.comp_continuous continuous_subtype_val (fun y => y.property)
  have hO : IsOpen O := hW.inter ((d k).open_source.preimage hgc)
  have hxO : x ∈ O := by
    refine ⟨hxW, hcenter i (g x) ?_⟩
    change (p ∘ g) x ∈ (c i).source
    rw [hpg x.property]
    exact hfJ (hWJ (mem_image_of_mem Subtype.val hxW))
  obtain ⟨L, U, hL, hLK, hU, hxU, hUL, hLO⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x hO hxO
  have hLJ : L.space ⊆ J.space := by
    intro y hy
    have hyO := hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)
    exact hWJ (mem_image_of_mem Subtype.val hyO.1)
  have hgL : MapsTo g L.space (d k).source := by
    intro y hy
    exact (hLO (show (⟨y, hLK hy⟩ : K.space) ∈ Subtype.val ⁻¹' L.space from hy)).2
  refine ⟨k, L, U, hL, hLK, hU, hxU, hUL, hgL, ?_⟩
  apply (hcoords.restrict L hL hLJ).congr
  intro y hy
  change c i (f y) = d k (g y)
  rw [hval k (hgL hy)]
  exact congrArg (c i) (hpg (hLK hy)).symm

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Regions.Mathlib.HalfspaceBoundaryPullback
section
/-!
# Original halfspace charts in actual local covers

The original halfspace chart is composed with the actual local inverse
of the projection. Its full transition source and inverse coordinate
formula retain the entire boundary of the literal preimage region.
See Hatcher's 3-manifold notes, pp. 45--46, Hudson pp. 12--17, and
M76 Dehn derivation 008.
-/

set_option autoImplicit false

open Set Geometry

namespace IsLocalHomeomorph

variable {X M E ι κ : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The full inverse coordinate formulas transport every original
halfspace chart to the literal preimage region. This applies to both
actual covering charts and actual open-subtype charts, with their
existing topologies. See Dehn derivation 008. -/
theorem halfspace_boundary_preimage
    {p : X → M} (hp : IsLocalHomeomorph p)
    (e : ι → OpenPartialHomeomorph M E)
    (d : κ → OpenPartialHomeomorph X E) (index : κ → ι)
    (hdtarget : ∀ k, (d k).target ⊆ (e (index k)).target)
    (hdinv : ∀ k, EqOn (p ∘ (d k).symm) (e (index k)).symm (d k).target)
    {R : Set M}
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier (p ⁻¹' R),
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph X E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ k, (d k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ p ⁻¹' R ↔ 0 ≤ ell (B y) := by
  intro x hx
  have hpx : p x ∈ frontier R := by
    rw [← hp.isOpenMap.preimage_frontier_eq_frontier_preimage hp.continuous R] at hx
    exact hx
  obtain ⟨ell, v, B, hv, hxB, hellx, hcompat, hcut⟩ := hboundary (p x) hpx
  let B' : OpenPartialHomeomorph X E := (hp.localInverseAt x).symm.trans B
  have hval : (B' : X → E) = B ∘ p := by
    funext y
    change B ((hp.localInverseAt x).symm y) = B (p y)
    rw [hp.localInverseAt_symm]
  have hsource : MapsTo p B'.source B.source := by
    intro y hy
    change y ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm y ∈ B.source at hy
    simpa only [hp.localInverseAt_symm] using hy.2
  have hxB' : x ∈ B'.source := by
    change x ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm x ∈ B.source
    simpa only [hp.self_mem_localInverseAt_target, hp.localInverseAt_symm, true_and]
      using hxB
  refine ⟨ell, v, B', hv, hxB', ?_, ?_, ?_⟩
  · rw [hval]
    exact hellx
  · intro k
    have hsub : ((d k).symm.trans B').source ⊆
        ((e (index k)).symm.trans B).source := by
      intro z hz
      refine ⟨hdtarget k hz.1, ?_⟩
      have h := hsource hz.2
      have he : p ((d k).symm z) = (e (index k)).symm z := hdinv k hz.1
      change p ((d k).symm z) ∈ B.source at h
      change (e (index k)).symm z ∈ B.source
      exact he ▸ h
    have heq : EqOn ((d k).symm.trans B')
        ((e (index k)).symm.trans B) ((d k).symm.trans B').source := by
      intro z hz
      change B' ((d k).symm z) = B ((e (index k)).symm z)
      rw [hval]
      exact congrArg B (hdinv k hz.1)
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact (((mem_piecewiseAffineGroupoid_iff_forward _).mp (hcompat (index k))).mono
      ((d k).symm.trans B').open_source hsub).congr heq.symm
  · intro y hy
    rw [hval]
    exact hcut (p y) (hsource hy)

/-- The actual lifted coordinate cover retains all forward and inverse
identities and the full original halfspace boundary. No scalar zero-set
regularity is substituted for these charts. See Dehn derivation 008. -/
theorem exists_halfspace_coordinate_cover_over
    {p : X → M} (hp : IsLocalHomeomorph p)
    (e : ι → OpenPartialHomeomorph M E)
    (hcover : ∀ y, ∃ i, y ∈ (e i).source)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E)
    {R : Set M}
    (hboundary : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ d : ι × X → OpenPartialHomeomorph X E,
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ i x, x ∈ (d (i, x)).source ↔ p x ∈ (e i).source) ∧
      (∀ k, MapsTo p (d k).source (e k.1).source) ∧
      (∀ k, (d k).target ⊆ (e k.1).target) ∧
      (∀ k, (d k : X → E) = (e k.1) ∘ p) ∧
      (∀ k, EqOn (p ∘ (d k).symm) (e k.1).symm (d k).target) ∧
      (∀ k l, (d k).symm.trans (d l) ∈ piecewiseAffineGroupoid E) ∧
      ∀ x ∈ frontier (p ⁻¹' R),
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : OpenPartialHomeomorph X E),
          ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
          (∀ k, (d k).symm.trans B ∈ piecewiseAffineGroupoid E) ∧
          ∀ y ∈ B.source, y ∈ p ⁻¹' R ↔ 0 ≤ ell (B y) := by
  obtain ⟨d, hdcover, hdcenter, hdsource, hdtarget, hdval, hdinv, hdcompat⟩ :=
    hp.exists_piecewiseAffine_coordinate_cover_over e hcover hcompat
  exact ⟨d, hdcover, hdcenter, hdsource, hdtarget, hdval, hdinv, hdcompat,
    hp.halfspace_boundary_preimage e d Prod.fst hdtarget hdinv hboundary⟩

end IsLocalHomeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.FineFacesNearCompact
section
/-!

# Fine faces meeting a prescribed compact subset

Subdivide subordinate to a relative open neighborhood and
the complement of the compact subset. Every original face
that meets the subset is then retained inside that neighborhood.
Their finite closed union confines later deformation support.
See Hudson 1969, p. 9, Hatcher, Theorem 3.1, p. 45 and
M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- After an actual finite subdivision, every face meeting
a prescribed compact subset lies in one compact union of
faces inside its chosen relative open neighborhood. Neither
ambient interior nor a triangulation of the compact subset
is assumed. See Hudson p. 9 and M76 derivation 270. -/
theorem exists_subdivision_faces_near_compact
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {A : Set E} (hA : IsCompact A) (hAK : A ⊆ K.space)
    {O : Set K.space} (hO : IsOpen O)
    (hAO : ∀ x : K.space, (x : E) ∈ A → x ∈ O) :
    ∃ (R : SimplicialComplex ℝ E) (P : Set E),
      R.faces.Finite ∧ R.IsSubdivision K ∧ IsCompact P ∧ A ⊆ P ∧
      P ⊆ Subtype.val '' O ∧
      ∀ s ∈ R.faces, (convexHull ℝ (s : Set E) ∩ A).Nonempty →
        convexHull ℝ (s : Set E) ⊆ P := by
  classical
  let U : Bool → Set K.space := fun b => if b then O else Subtype.val ⁻¹' Aᶜ
  have hU (b : Bool) : IsOpen (U b) := by
    cases b
    · exact hA.isClosed.isOpen_compl.preimage continuous_subtype_val
    · exact hO
  have hcover (x : K.space) : ∃ b, x ∈ U b := by
    by_cases hx : (x : E) ∈ A
    · exact ⟨true, hAO x hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨R, hR, hRK, hstars⟩ := K.exists_finite_subdivision_stars hK U hU hcover
  have hface (s : Finset E) (hs : s ∈ R.faces)
      (hmeet : (convexHull ℝ (s : Set E) ∩ A).Nonempty) :
      convexHull ℝ (s : Set E) ⊆ Subtype.val '' O := by
    obtain ⟨x, hxs, hxA⟩ := hmeet
    obtain ⟨p, hps⟩ := R.nonempty_of_mem_faces hs
    have hp : {p} ∈ R.faces :=
      R.down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
    have hpss : {p} ⊆ s := Finset.singleton_subset_iff.mpr hps
    have hsstar : s ∈ (R.closedFaceStar {p}).faces :=
      ⟨hs, by simpa only [Finset.union_eq_right.mpr hpss] using hs⟩
    have hstar : convexHull ℝ (s : Set E) ⊆ (R.closedFaceStar {p}).space :=
      (R.closedFaceStar {p}).convexHull_subset_space hsstar
    obtain ⟨b, hb⟩ := hstars p hp
    have hbtrue : b = true := by
      cases b
      · exact False.elim ((hb ⟨x, hAK hxA⟩ (hstar hxs)) hxA)
      · rfl
    intro y hys
    have hyK : y ∈ K.space := hRK.space_eq ▸ R.convexHull_subset_space hs hys
    refine ⟨⟨y, hyK⟩, ?_, rfl⟩
    simpa only [hbtrue, U, if_true] using hb ⟨y, hyK⟩ (hstar hys)
  let F : Set (Finset E) :=
    {s | s ∈ R.faces ∧ (convexHull ℝ (s : Set E) ∩ A).Nonempty}
  have hF : F.Finite := hR.subset (fun _ hs => hs.1)
  let P : Set E := ⋃ s ∈ F, convexHull ℝ (s : Set E)
  refine ⟨R, P, hR, hRK, hF.isCompact_biUnion
    (fun s _ => s.finite_toSet.isCompact_convexHull ℝ), ?_, ?_, ?_⟩
  · intro x hx
    have hxR : x ∈ R.space := hRK.space_eq.symm ▸ hAK hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxR
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, x, hxs, hx⟩, hxs⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
    exact hface s hs.1 hs.2 hxs
  · intro s hs hmeet x hx
    exact mem_iUnion₂.mpr ⟨s, ⟨hs, hmeet⟩, hx⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FullSubcomplexConfinement
section
/-!

# Full subcomplexes with confined incident faces

First make all faces meeting the prescribed finite polyhedron
small. Align that polyhedron as an exact subcomplex and then
make it full by barycentric subdivision. Every final incident
face remains in the same prescribed compact neighborhood.
See Hudson 1969, pp. 8--9, 12--19, Hatcher, Theorem 3.1,
p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite polyhedron becomes an exact full subcomplex
whose entire incident faces lie in a compact subset of any
prescribed relative open neighborhood. The original ambient
carrier is unchanged. See Hudson pp. 8--9, 12--19 and
M76 derivation 270. -/
theorem exists_full_subcomplex_confined_neighborhood
    (K J : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (hJK : J.space ⊆ K.space) {O : Set K.space} (hO : IsOpen O)
    (hJO : ∀ x : K.space, (x : E) ∈ J.space → x ∈ O) :
    ∃ (R L : SimplicialComplex ℝ E) (P : Set E),
      R.faces.Finite ∧ R.IsSubdivision K ∧ L ≤ R ∧ L.space = J.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
      IsCompact P ∧ J.space ⊆ P ∧ P ⊆ Subtype.val '' O ∧
      ∀ s ∈ R.faces, (convexHull ℝ (s : Set E) ∩ J.space).Nonempty →
        convexHull ℝ (s : Set E) ⊆ P := by
  classical
  obtain ⟨T, P, hT, hTK, hP, hJP, hPO, hfaces⟩ :=
    K.exists_subdivision_faces_near_compact hK (J.isCompact_space_of_finite hJ) hJK hO hJO
  obtain ⟨R, L, hR, hRT, hLR, hLJ⟩ :=
    T.exists_subdivision_with_polyhedron_subcomplex J hT hJ
      (fun x hx => hTK.space_eq.symm ▸ hJK hx)
  let : Fintype R.faces := hR.fintype
  let : Fintype L.faces := (hR.subset hLR).fintype
  have hsub := R.barycentricSubdivision_isSubdivision.trans hRT
  refine ⟨R.barycentricSubdivision, L.barycentricSubdivision, P,
    R.barycentricSubdivision_finite, hsub.trans hTK,
    L.barycentricSubdivision_mono hLR,
    L.barycentricSubdivision_isSubdivision.space_eq.trans hLJ,
    fun s hs hv => R.barycentricSubdivision_full hLR hs hv,
    hP, hJP, hPO, ?_⟩
  intro s hs hmeet
  obtain ⟨t, ht, hst⟩ := hsub.face_subset s hs
  have htmeet : (convexHull ℝ (t : Set E) ∩ J.space).Nonempty := by
    obtain ⟨x, hxs, hxJ⟩ := hmeet
    exact ⟨x, hst hxs, hxJ⟩
  exact hst.trans (hfaces t ht htmeet)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.BarycentricSuperlevelDeformation
section
/-!

# Strong deformation of positive barycentric superlevels

Normalize the coordinates in a chosen vertex block. Each point
and its normalized endpoint remain in every original containing
simplex, while their straight interpolation increases the block
mass. Thus every positive superlevel strongly deforms onto the
actual induced carrier. See Hatcher, Theorem 3.1, p. 45,
Hudson 1969, pp. 8--9, 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set unitInterval
open scoped BigOperators

namespace StdSimplexCore

variable {ι : Type*} [Fintype ι]

/-- The complete coordinate mass of a barycentric face is
already carried by its indicated vertices. See Hudson
pp. 15--19 and M76 derivation 270. -/
theorem sum_eq_one_of_mem_barycentricFace {s : Finset ι} {q : ι → ℝ}
    (hq : q ∈ barycentricFace s) : ∑ i ∈ s, q i = 1 := by
  classical
  rw [Fintype.sum_subset (fun i hi => by_contra fun hn => hi (hq.2 i hn))]
  exact hq.1.2

end StdSimplexCore

namespace PreAbstractSimplicialComplex

open StdSimplexCore

variable {ι : Type*} [Fintype ι]

/-- A positive block-mass superlevel in an actual finite
barycentric carrier is a compact relative neighborhood of
the induced carrier and strongly deforms onto it. The whole
homotopy stays in that same superlevel and fixes its complete
induced carrier, preserving every containing barycentric face
and retaining its exact affine block-mass formula.
The chosen vertex block need not be a face.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_barycentric_superlevel_deformation_preserving_faces_mass
    (A : PreAbstractSimplicialComplex ι) (s : Finset ι)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    let N : Set (ι → ℝ) := {q | q ∈ A.barycentricSpace ∧ c ≤ ∑ i ∈ s, q i}
    let D : Set (ι → ℝ) := A.barycentricSpace ∩ barycentricFace s
    IsCompact N ∧ D ⊆ N ∧
      ∃ U : Set (ι → ℝ), IsOpen U ∧ D ⊆ U ∧ U ∩ A.barycentricSpace ⊆ N ∧
        ∃ H : C(I × N, (ι → ℝ)),
          (∀ z, H z ∈ N) ∧
          (∀ q : N, H (0, q) = (q : ι → ℝ)) ∧
          (∀ q : N, H (1, q) ∈ D) ∧
          (∀ (t : I) (q : N), (q : ι → ℝ) ∈ D → H (t, q) = (q : ι → ℝ)) ∧
          (∀ (t : I) (q : N) (u : Finset ι),
            (q : ι → ℝ) ∈ barycentricFace u → H (t, q) ∈ barycentricFace u) ∧
          ∀ (t : I) (q : N), (∑ i ∈ s, H (t, q) i) =
            (1 - (t : ℝ)) * (∑ i ∈ s, (q : ι → ℝ) i) + (t : ℝ) := by
  classical
  let N : Set (ι → ℝ) := {q | q ∈ A.barycentricSpace ∧ c ≤ ∑ i ∈ s, q i}
  let D : Set (ι → ℝ) := A.barycentricSpace ∩ barycentricFace s
  let m : (ι → ℝ) → ℝ := fun q => ∑ i ∈ s, q i
  have hmc : Continuous m := continuous_finsetSum s (fun i _ => continuous_apply i)
  have hm (q : N) : 0 < m q := hc.trans_le q.property.2
  have hr (q : N) : projectToFace s 0 q ∈ D := by
    obtain ⟨f, hf, hqf⟩ := mem_iUnion₂.mp q.property.1
    exact ⟨A.barycentricFace_subset_barycentricSpace hf
      (projectToFace_zero_mem_of_mem hqf (hm q)),
      projectToFace_zero_mem s hqf.1.1 (hm q)⟩
  have hDN : D ⊆ N := fun q hq => ⟨hq.1, by
    rw [sum_eq_one_of_mem_barycentricFace hq.2]
    exact hc1.le⟩
  let U : Set (ι → ℝ) := {q | c < m q}
  have hU : IsOpen U := isOpen_lt continuous_const hmc
  have hDU : D ⊆ U := by
    intro q hq
    change c < ∑ i ∈ s, q i
    rw [sum_eq_one_of_mem_barycentricFace hq.2]
    exact hc1
  have hUN : U ∩ A.barycentricSpace ⊆ N := fun _ hq => ⟨hq.2, hq.1.le⟩
  let H : I × N → (ι → ℝ) := fun z =>
    (1 - (z.1 : ℝ)) • (z.2 : ι → ℝ) + (z.1 : ℝ) • projectToFace s 0 z.2
  have hqc : Continuous (fun z : I × N => (z.2 : ι → ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have htc : Continuous (fun z : I × N => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hrc : Continuous (fun z : I × N => projectToFace s 0 z.2) :=
    (continuousOn_projectToFace_zero s).comp_continuous hqc (fun z => (hm z.2).ne')
  have hHc : Continuous H := ((continuous_const.sub htc).smul hqc).add (htc.smul hrc)
  have hHN (z : I × N) : H z ∈ N := by
    obtain ⟨f, hf, hqf⟩ := mem_iUnion₂.mp z.2.property.1
    refine ⟨A.barycentricFace_subset_barycentricSpace hf
      (convex_barycentricFace f hqf (projectToFace_zero_mem_of_mem hqf (hm z.2))
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)), ?_⟩
    have hsum : (∑ i ∈ s, H z i) = (1 - (z.1 : ℝ)) * m z.2 + (z.1 : ℝ) := by
      simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_eq_one_of_mem_barycentricFace (hr z.2).2, mul_one, m]
    rw [hsum]
    have hnonneg := mul_nonneg (sub_nonneg.mpr z.1.property.2)
      (sub_nonneg.mpr z.2.property.2)
    have hrest := mul_nonneg z.1.property.1 (sub_nonneg.mpr hc1.le)
    dsimp only [m] at hnonneg ⊢
    nlinarith
  refine ⟨A.isCompact_barycentricSpace.inter_right
    (isClosed_le continuous_const hmc), hDN, U, hU, hDU, hUN, ⟨H, hHc⟩, hHN,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    change H (0, q) = (q : ι → ℝ)
    simp only [H, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · intro q
    change H (1, q) ∈ D
    simpa only [H, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add] using hr q
  · intro t q hq
    have hfix : projectToFace s 0 (q : ι → ℝ) = (q : ι → ℝ) :=
      projectToFace_eq_self s 0 q (sum_eq_one_of_mem_barycentricFace hq.2) hq.2.2 (by simp)
    change (1 - (t : ℝ)) • (q : ι → ℝ) + (t : ℝ) • projectToFace s 0 q = q
    rw [hfix, ← add_smul]
    simp
  · intro t q u hqu
    exact convex_barycentricFace u hqu (projectToFace_zero_mem_of_mem hqu (hm q))
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  · intro t q
    change (∑ i ∈ s, H (t, q) i) = _
    simp only [H, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_eq_one_of_mem_barycentricFace (hr q).2, mul_one]

/-- The block-mass deformation preserves every containing
barycentric face while fixing the entire induced carrier.
This retains the original compact-superlevel interface.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_barycentric_superlevel_deformation_preserving_faces
    (A : PreAbstractSimplicialComplex ι) (s : Finset ι)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    let N : Set (ι → ℝ) := {q | q ∈ A.barycentricSpace ∧ c ≤ ∑ i ∈ s, q i}
    let D : Set (ι → ℝ) := A.barycentricSpace ∩ barycentricFace s
    IsCompact N ∧ D ⊆ N ∧
      ∃ U : Set (ι → ℝ), IsOpen U ∧ D ⊆ U ∧ U ∩ A.barycentricSpace ⊆ N ∧
        ∃ H : C(I × N, (ι → ℝ)),
          (∀ z, H z ∈ N) ∧
          (∀ q : N, H (0, q) = (q : ι → ℝ)) ∧
          (∀ q : N, H (1, q) ∈ D) ∧
          (∀ (t : I) (q : N), (q : ι → ℝ) ∈ D → H (t, q) = (q : ι → ℝ)) ∧
          ∀ (t : I) (q : N) (u : Finset ι),
            (q : ι → ℝ) ∈ barycentricFace u → H (t, q) ∈ barycentricFace u := by
  obtain ⟨hN, hDN, U, hU, hDU, hUN, H, hHN, hH0, hH1, hfix, hface, _⟩ :=
    A.exists_barycentric_superlevel_deformation_preserving_faces_mass s hc hc1
  exact ⟨hN, hDN, U, hU, hDU, hUN, H, hHN, hH0, hH1, hfix, hface⟩

/-- A positive block-mass superlevel in an actual finite
barycentric carrier strongly deforms onto the full induced
carrier and contains an open relative neighborhood of it.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_barycentric_superlevel_deformation
    (A : PreAbstractSimplicialComplex ι) (s : Finset ι)
    {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    let N : Set (ι → ℝ) := {q | q ∈ A.barycentricSpace ∧ c ≤ ∑ i ∈ s, q i}
    let D : Set (ι → ℝ) := A.barycentricSpace ∩ barycentricFace s
    IsCompact N ∧ D ⊆ N ∧
      ∃ U : Set (ι → ℝ), IsOpen U ∧ D ⊆ U ∧ U ∩ A.barycentricSpace ⊆ N ∧
        ∃ H : C(I × N, (ι → ℝ)),
          (∀ z, H z ∈ N) ∧
          (∀ q : N, H (0, q) = (q : ι → ℝ)) ∧
          (∀ q : N, H (1, q) ∈ D) ∧
          ∀ (t : I) (q : N), (q : ι → ℝ) ∈ D → H (t, q) = (q : ι → ℝ) := by
  obtain ⟨hN, hDN, U, hU, hDU, hUN, H, hHN, hH0, hH1, hfix, _⟩ :=
    A.exists_barycentric_superlevel_deformation_preserving_faces s hc hc1
  exact ⟨hN, hDN, U, hU, hDU, hUN, H, hHN, hH0, hH1, hfix⟩

end PreAbstractSimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.InducedBarycentricCarrier
section
/-!

# Exact barycentric carriers of induced subcomplexes

Keeping only a selected block of barycentric coordinates
recovers exactly the geometric subcomplex induced by the
same actual vertices. A full subcomplex is that induced
complex. See Hudson 1969, pp. 8--9, 15--19, Hatcher,
Theorem 3.1, p. 45 and M76 derivation 270.
-/

set_option autoImplicit false

open Set StdSimplexCore

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fullness identifies an actual subcomplex with the
subcomplex induced by its own vertices. See Hudson pp. 8--9
and M76 derivation 270. -/
theorem vertexSubcomplex_eq_of_full
    {K L : SimplicialComplex ℝ E} (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    K.vertexSubcomplex L.vertices = L := by
  apply le_antisymm
  · intro s hs
    exact hfull s hs.1 hs.2
  · exact le_vertexSubcomplex hLK Subset.rfl

open scoped Classical in
/-- Synthesis of the selected barycentric coordinates gives
exactly the original vertex-induced geometric carrier, even
when the vertex block itself is not a face. See Hudson
pp. 15--19 and M76 derivation 270. -/
theorem image_barycentric_vertexSubcomplex
    (K : SimplicialComplex ℝ E) [Fintype K.vertices] (V : Set E) :
    let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ V)
    barycentricMap ((↑) : K.vertices → E) ''
      (K.vertexAbstractComplex.toPreAbstractSimplicialComplex.barycentricSpace ∩
        barycentricFace s) = (K.vertexSubcomplex V).space := by
  classical
  let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ V)
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  change barycentricMap ((↑) : K.vertices → E) ''
    (A.barycentricSpace ∩ barycentricFace s) = (K.vertexSubcomplex V).space
  apply Subset.antisymm
  · rintro _ ⟨q, ⟨hqA, hqs⟩, rfl⟩
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp hqA
    let r := t ∩ s
    have hqr : q ∈ barycentricFace r := by
      refine ⟨hqt.1, ?_⟩
      intro i hi
      by_cases hit : i ∈ t
      · exact hqs.2 i (fun his => hi (Finset.mem_inter.mpr ⟨hit, his⟩))
      · exact hqt.2 i hit
    have hrne : r.Nonempty := by
      by_contra h
      have hrempty := Finset.not_nonempty_iff_eq_empty.mp h
      have hsum := sum_eq_one_of_mem_barycentricFace hqr
      simp only [hrempty, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    have hrA : r ∈ A.faces :=
      (A.isRelLowerSet_faces ht).2 Finset.inter_subset_left hrne
    let u := r.map (Function.Embedding.subtype (fun x => x ∈ K.vertices))
    have hu : u ∈ (K.vertexSubcomplex V).faces := by
      refine ⟨hrA, ?_⟩
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
    apply (K.vertexSubcomplex V).convexHull_subset_space hu
    rw [Finset.coe_map, Function.Embedding.coe_subtype, ← image_barycentricFace]
    exact mem_image_of_mem _ hqr
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨u, hu, he⟩ := K.faces_eq_vertexAbstractComplex_images ▸ ht.1
    have hus : u ⊆ s := by
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      apply ht.2 i.val
      change (i : E) ∈ (t : Set E)
      rw [he]
      exact mem_image_of_mem Subtype.val hi
    rw [he, ← image_barycentricFace ((↑) : K.vertices → E) u] at hxt
    obtain ⟨q, hqu, hqx⟩ := hxt
    exact ⟨q, ⟨mem_iUnion₂.mpr ⟨u, hu, hqu⟩,
      ⟨hqu.1, fun i hi => hqu.2 i (fun hiu => hi (hus hiu))⟩⟩, hqx⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FullSubcomplexSuperlevelDeformation
section
/-!

# Actual geometric superlevels deform onto a full subcomplex

One face-affine coordinate mass is chosen before its level.
Every strictly intermediate superlevel is a compact relative
neighborhood and strongly deforms onto the unchanged full
subcomplex. The entire homotopy consists of original geometric
points. See Hatcher, Theorem 3.1, p. 45, Hudson 1969,
pp. 8--9, 15--19 and M76 derivation 270.
-/

set_option autoImplicit false

open Set StdSimplexCore unitInterval
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped Classical in
/-- The vertex indicator of a full subcomplex extends to one
face-affine scalar. Every positive level below one gives an
actual compact relative neighborhood with a strong deformation
onto the complete original subcomplex. The same homotopy
preserves every original subcomplex, chosen afterwards,
and retains the exact original scalar formula at every time.
All choices of the scalar precede the level.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_full_subcomplex_superlevel_deformation_preserving_subcomplexes_mass
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ w : E → ℝ, K.AffineOnFaces w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        IsCompact N ∧ L.space ⊆ N ∧
          ∃ U : Set K.space, IsOpen U ∧
            (∀ x : K.space, (x : E) ∈ L.space → x ∈ U) ∧ Subtype.val '' U ⊆ N ∧
            ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
              (∀ x : N, H (0, x) = (x : E)) ∧
              (∀ x : N, H (1, x) ∈ L.space) ∧
              (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
              (∀ (B : SimplicialComplex ℝ E), B ≤ K →
                ∀ (t : I) (x : N), (x : E) ∈ B.space → H (t, x) ∈ B.space) ∧
              ∀ (t : I) (x : N), w (H (t, x)) =
                (1 - (t : ℝ)) * w x + (t : ℝ) := by
  classical
  let : Fintype K.vertices := (K.finite_vertices_of_finite_faces hK).fintype
  let A := K.vertexAbstractComplex.toPreAbstractSimplicialComplex
  let s := Finset.univ.filter (fun v : K.vertices => (v : E) ∈ L.vertices)
  let beta := barycentricMap ((↑) : K.vertices → E)
  let m : (K.vertices → ℝ) →L[ℝ] ℝ := ∑ i ∈ s, ContinuousLinearMap.proj i
  have hm (q : K.vertices → ℝ) : m q = ∑ i ∈ s, q i := by simp [m]
  obtain ⟨f, hf, hleft⟩ := K.exists_barycentric_leftInverse
  have hfK (x : E) (hx : x ∈ K.space) : f x ∈ A.barycentricSpace ∧ beta (f x) = x := by
    have hx' : x ∈ beta '' A.barycentricSpace := K.image_barycentricSpace.symm ▸ hx
    obtain ⟨q, hq, hqx⟩ := hx'
    have hfx : f x = q := by rw [← hqx]; exact hleft hq
    exact ⟨hfx.symm ▸ hq, by rw [hfx]; exact hqx⟩
  let D : Set (K.vertices → ℝ) := A.barycentricSpace ∩ barycentricFace s
  have hD : beta '' D = L.space :=
    (K.image_barycentric_vertexSubcomplex L.vertices).trans
      (congrArg SimplicialComplex.space (vertexSubcomplex_eq_of_full hLK hfull))
  have hfL (x : E) (hx : x ∈ L.space) : f x ∈ D := by
    obtain ⟨q, hq, hqx⟩ := hD.symm ▸ hx
    have hfx : f x = q := by rw [← hqx]; exact hleft hq.1
    exact hfx.symm ▸ hq
  let w : E → ℝ := m ∘ f
  have hw : K.AffineOnFaces w := hf.postcomp m.toContinuousAffineMap
  have hwL (x : E) (hx : x ∈ L.space) : w x = 1 :=
    (hm (f x)).trans (sum_eq_one_of_mem_barycentricFace (hfL x hx).2)
  have hfv (v : K.vertices) : f (v : E) = Pi.single v 1 := by
    have hsingle : Pi.single v (1 : ℝ) ∈ A.barycentricSpace := by
      apply A.barycentricFace_subset_barycentricSpace (K.vertexAbstractComplex.singleton_mem v)
      refine ⟨single_mem_stdSimplex ℝ v, ?_⟩
      intro i hi
      simp only [Finset.mem_singleton] at hi
      simp [Ne.symm hi]
    simpa only [barycentricMap_single] using hleft hsingle
  refine ⟨w, hw, ?_, hwL, ?_⟩
  · intro v hv
    change m (f v) = _
    rw [hfv ⟨v, hv⟩, hm]
    simp [s, Pi.single_apply]
  · intro c hc hc1
    let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
    let B : Set (K.vertices → ℝ) :=
      {q | q ∈ A.barycentricSpace ∧ c ≤ ∑ i ∈ s, q i}
    obtain ⟨hB, _, _, _, _, _, T, hTB, hT0, hT1, hTfix, hTface, hTmass⟩ :=
      A.exists_barycentric_superlevel_deformation_preserving_faces_mass s hc hc1
    have hbetaN (q : B) : beta q ∈ N := by
      refine ⟨?_, ?_⟩
      · rw [← K.image_barycentricSpace]
        exact mem_image_of_mem beta q.property.1
      · change c ≤ m (f (beta q))
        rw [hleft q.property.1, hm]
        exact q.property.2
    have hfB (x : N) : f x ∈ B := by
      refine ⟨(hfK x x.property.1).1, ?_⟩
      rw [← hm]
      exact x.property.2
    have himage : beta '' B = N := by
      apply Subset.antisymm
      · rintro _ ⟨q, hq, rfl⟩
        exact hbetaN ⟨q, hq⟩
      · intro x hx
        exact ⟨f x, hfB ⟨x, hx⟩, (hfK x hx.1).2⟩
    have hN : IsCompact N := himage ▸ hB.image beta.continuous
    have hLN : L.space ⊆ N := fun x hx =>
      ⟨space_subset_of_le hLK hx, by rw [hwL x hx]; exact hc1.le⟩
    let U : Set K.space := {x | c < w x}
    have hwc : Continuous (fun x : K.space => w x) :=
      (hw.continuousOn hK).comp_continuous continuous_subtype_val (fun x => x.property)
    have hU : IsOpen U := isOpen_lt continuous_const hwc
    have hLU (x : K.space) (hx : (x : E) ∈ L.space) : x ∈ U := by
      change c < w x
      rw [hwL x hx]
      exact hc1
    have hUN : Subtype.val '' U ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.property, hx.le⟩
    let j : N → B := fun x => ⟨f x, hfB x⟩
    have hj : Continuous j :=
      ((hf.continuousOn hK).comp_continuous continuous_subtype_val
        (fun x : N => x.property.1)).subtype_mk _
    let H : C(I × N, E) :=
      ⟨fun z => beta (T (z.1, j z.2)), beta.continuous.comp
        (T.continuous.comp (continuous_fst.prodMk (hj.comp continuous_snd)))⟩
    refine ⟨hN, hLN, U, hU, hLU, hUN, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z
      exact hbetaN ⟨T (z.1, j z.2), hTB (z.1, j z.2)⟩
    · intro x
      change beta (T (0, j x)) = x
      rw [hT0]
      exact (hfK x x.property.1).2
    · intro x
      rw [← hD]
      exact mem_image_of_mem beta (hT1 (j x))
    · intro t x hx
      change beta (T (t, j x)) = x
      rw [hTfix t (j x) (hfL x hx)]
      exact (hfK x x.property.1).2
    · intro R hRK t x hx
      obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp hx
      have hrK : r ∈ K.faces := hRK hr
      rw [K.faces_eq_vertexAbstractComplex_images] at hrK
      obtain ⟨u, hu, hur⟩ := hrK
      have hxu : (x : E) ∈ beta '' barycentricFace u := by
        change (x : E) ∈ barycentricMap ((↑) : K.vertices → E) '' barycentricFace u
        rw [image_barycentricFace, ← hur]
        exact hxr
      obtain ⟨q, hqu, hqx⟩ := hxu
      have hfq : f x = q := by
        rw [← hqx]
        exact hleft (A.barycentricFace_subset_barycentricSpace hu hqu)
      apply R.convexHull_subset_space hr
      rw [hur, ← image_barycentricFace ((↑) : K.vertices → E) u]
      refine ⟨T (t, j x), hTface t (j x) u ?_, rfl⟩
      change f x ∈ barycentricFace u
      rw [hfq]
      exact hqu
    · intro t x
      change m (f (beta (T (t, j x)))) = (1 - (t : ℝ)) * m (f x) + (t : ℝ)
      rw [hleft (hTB (t, j x)).1, hm, hTmass, hm]

open scoped Classical in
/-- The original full-subcomplex superlevel interface retains
every original subcomplex throughout the same deformation.
See Hatcher Theorem 3.1, p. 45 and M76 derivation 270. -/
theorem exists_full_subcomplex_superlevel_deformation_preserving_subcomplexes
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ w : E → ℝ, K.AffineOnFaces w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        IsCompact N ∧ L.space ⊆ N ∧
          ∃ U : Set K.space, IsOpen U ∧
            (∀ x : K.space, (x : E) ∈ L.space → x ∈ U) ∧ Subtype.val '' U ⊆ N ∧
            ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
              (∀ x : N, H (0, x) = (x : E)) ∧
              (∀ x : N, H (1, x) ∈ L.space) ∧
              (∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E)) ∧
              ∀ (B : SimplicialComplex ℝ E), B ≤ K →
                ∀ (t : I) (x : N), (x : E) ∈ B.space → H (t, x) ∈ B.space := by
  obtain ⟨w, hw, hwv, hwL, hlevel⟩ :=
    K.exists_full_subcomplex_superlevel_deformation_preserving_subcomplexes_mass L hK hLK hfull
  refine ⟨w, hw, hwv, hwL, ?_⟩
  intro c hc hc1
  obtain ⟨hN, hLN, U, hU, hLU, hUN, H, hHN, hH0, hH1, hfix, hpreserve, _⟩ :=
    hlevel c hc hc1
  exact ⟨hN, hLN, U, hU, hLU, hUN, H, hHN, hH0, hH1, hfix, hpreserve⟩

open scoped Classical in
/-- The vertex indicator of a full subcomplex extends to one
face-affine scalar. Every positive level below one gives an
actual compact relative neighborhood with a strong deformation
onto the complete original subcomplex. All choices of the
scalar precede the level. See Hatcher Theorem 3.1, p. 45 and
M76 derivation 270. -/
theorem exists_full_subcomplex_superlevel_deformation
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hLK : L ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) :
    ∃ w : E → ℝ, K.AffineOnFaces w ∧
      (∀ v ∈ K.vertices, w v = if v ∈ L.vertices then 1 else 0) ∧
      (∀ x ∈ L.space, w x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set E := {x | x ∈ K.space ∧ c ≤ w x}
        IsCompact N ∧ L.space ⊆ N ∧
          ∃ U : Set K.space, IsOpen U ∧
            (∀ x : K.space, (x : E) ∈ L.space → x ∈ U) ∧ Subtype.val '' U ⊆ N ∧
            ∃ H : C(I × N, E), (∀ z, H z ∈ N) ∧
              (∀ x : N, H (0, x) = (x : E)) ∧
              (∀ x : N, H (1, x) ∈ L.space) ∧
              ∀ (t : I) (x : N), (x : E) ∈ L.space → H (t, x) = (x : E) := by
  obtain ⟨w, hw, hwv, hwL, hlevel⟩ :=
    K.exists_full_subcomplex_superlevel_deformation_preserving_subcomplexes L hK hLK hfull
  refine ⟨w, hw, hwv, hwL, ?_⟩
  intro c hc hc1
  obtain ⟨hN, hLN, U, hU, hLU, hUN, H, hHN, hH0, hH1, hfix, _⟩ := hlevel c hc hc1
  exact ⟨hN, hLN, U, hU, hLU, hUN, H, hHN, hH0, hH1, hfix⟩

end Geometry.SimplicialComplex
end
