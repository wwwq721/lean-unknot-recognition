-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Data.Set.Lattice
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralPLFixedChart
section
/-!
# Finite polyhedral maps in one actual atlas chart

A whole-image chart gives one finite PL formula, and a finite formula
in that chart gives actual atlas-valued PL coordinates through its
inverse. These are the original-chart operations used for Hamilton's
protected Dehn ball, pp.66--67; see M76 derivation345.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X F}

/-- Express a whole polyhedral map in a specified chart containing its
complete image. Atlas transitions are used only on their actual overlap.
See Hamilton pp.66--67 and M76 derivation345. -/
theorem PolyhedralPLInCharts.finitePiecewiseAffineOn_fixed_chart
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : PolyhedralPLInCharts e f K.space)
    (i0 : ι) (himage : MapsTo f K.space (e i0).source) :
    FinitePiecewiseAffineOn ((e i0) ∘ f) K.space := by
  apply K.finitePiecewiseAffineOn_of_relative_local hK
  intro x
  obtain ⟨i, N, V, _, hNK, hV, hxV, hVN, hfi, hcoords⟩ := hf.coordinates x
  have hchange := ((mem_piecewiseAffineGroupoid_iff _ _).mp (hcompat i i0)).1
  have hresult := hchange.comp_finitePiecewiseAffineOn hcoords (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ (e i0).source
    exact ⟨(e i).mapsTo (hfi hy), by
      rw [(e i).left_inv (hfi hy)]
      exact himage (hNK hy)⟩)
  have hfixed : FinitePiecewiseAffineOn ((e i0) ∘ f) N.space :=
    hresult.congr (by
      intro y hy
      change e i0 ((e i).symm (e i (f y))) = e i0 (f y)
      rw [(e i).left_inv (hfi hy)])
  obtain ⟨J, hJ, hJN, hJF⟩ := hfixed
  exact ⟨J, V, hJ, hV, hxV, fun y hy => hJN.symm.subset (hVN hy), hJF⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A finite PL formula landing wholly in one actual chart target
defines a chartwise PL map through that chart's inverse, on the whole
source polyhedron. See Hamilton pp.66--67 and M76 derivation345. -/
theorem polyhedralPLInCharts_of_one_chart_inverse
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → F} (hf : FinitePiecewiseAffineOn f K.space)
    (i : ι) (himage : MapsTo f K.space (e i).target) :
    PolyhedralPLInCharts e ((e i).symm ∘ f) K.space := by
  refine ⟨(e i).symm.continuousOn.comp hf.continuousOn himage, ?_⟩
  intro x
  refine ⟨i, K, univ, hK, subset_rfl, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
  · rintro y ⟨z, _, rfl⟩
    exact z.property
  · intro y hy
    exact (e i).map_target (himage hy)
  · exact hf.congr (fun y hy => ((e i).right_inv (himage hy)).symm)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.OriginalChartBall
section
/-!
# A genuine small ball in an original chart

A closed affine cube inside the restricted chart target gives the
actual whole ball and its entire ambient frontier in any prescribed
open neighborhood. See Hamilton1976 p.67 and rigidity043, section1.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3}

/-- An actual retained chart constructs a compact original-atlas
ball in the prescribed open set, with its whole ambient frontier.
No ball or PL-domain supplier is assumed. See043, section1. -/
theorem exists_original_chart_ball (i : ι) (x : X) (hx : x ∈ (e i).source)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ D : Set X, IsCompact D ∧ x ∈ D ∧ D ⊆ U ∧
      Nonempty (ChartwisePLBall e D (frontier D)) := by
  let c := (e i).restrOpen U hU
  have hxc : x ∈ c.source := ⟨hx, hxU⟩
  let z : V3 := c x
  obtain ⟨eps, heps, htarget⟩ := Metric.isOpen_iff.mp c.open_target z (c.map_source hxc)
  let r : ℝ := eps / 2
  have hr : 0 < r := half_pos heps
  let a : V3 ≃ₜ V3 := (Homeomorph.smulOfNeZero r hr.ne').trans
    (ContinuousAffineEquiv.constVAdd ℝ V3 z).toHomeomorph
  let f : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.const ℝ V3 z + r • ContinuousAffineMap.id ℝ V3
  have ha (u : V3) : a u = z + r • u := rfl
  have hf (u : V3) : f u = a u := rfl
  let C : Set V3 := closedBall 0 1
  let B : Set V3 := a '' C
  have hBC : B ⊆ c.target := by
    rintro y ⟨u, hu, rfl⟩
    apply htarget
    rw [mem_ball, dist_eq_norm, ha, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr]
    have hu' : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hbound : r * ‖u‖ ≤ r := by nlinarith
    exact hbound.trans_lt (by dsimp [r]; linarith)
  let D : Set X := c.symm '' B
  have hB : IsCompact B := (isCompact_closedBall (0 : V3) 1).image a.continuous
  have hD : IsCompact D := hB.image_of_continuousOn (c.symm.continuousOn.mono hBC)
  have hDU : D ⊆ U := by
    rintro y ⟨v, hv, rfl⟩
    exact (c.map_target (hBC hv)).2
  let b : C ≃ₜ D := (a.image C).trans (c.symm.homeomorphOfImageSubsetSource hBC rfl)
  have hb (u : C) : (b u : X) = c.symm (a u) := rfl
  have hBD : c.symm.IsImage B D := by
    intro u hu
    constructor
    · rintro ⟨v, hv, heq⟩
      exact c.symm.injOn (hBC hv) hu heq ▸ hv
    · exact fun hv => mem_image_of_mem _ hv
  have hfrontB : frontier B = a '' sphere (0 : V3) 1 := by
    change frontier (a '' closedBall (0 : V3) 1) = _
    rw [← a.image_frontier, frontier_closedBall _ one_ne_zero]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKC, _⟩, _⟩, _⟩ :=
    (isFinitePLBallPair_unit_cube : IsFinitePLBallPair V3 C (sphere (0 : V3) 1))
  have hfPL : FinitePiecewiseAffineOn f K.space :=
    ⟨K, hK, rfl, K.affineOnFaces_affine f⟩
  have hformula : PolyhedralPLInCharts e (c.symm ∘ f) C := by
    change PolyhedralPLInCharts e ((e i).symm ∘ f) (closedBall (0 : V3) 1)
    rw [← hKC]
    apply polyhedralPLInCharts_of_one_chart_inverse K hK hfPL i
    intro u hu
    rw [hf]
    exact (hBC ⟨u, hKC.subset hu, rfl⟩).1
  have hball : ChartwisePLBall e D (frontier D) := {
    boundary_subset := hD.isClosed.frontier_subset
    parametrization := b
    map := c.symm ∘ f
    map_eq := fun u => congrArg c.symm (hf u)
    piecewiseAffine := hformula
    boundary_eq := by
      intro u
      rw [hb, hBD.frontier.apply_mem_iff (hBC ⟨u, u.property, rfl⟩), hfrontB]
      exact a.injective.mem_set_image
  }
  have hxD : x ∈ D := by
    refine ⟨z, ?_, c.left_inv hxc⟩
    exact ⟨0, mem_closedBall_self zero_le_one, by simp only [ha, smul_zero, add_zero]⟩
  exact ⟨D, hD, hxD, hDU, ⟨hball⟩⟩

/-- The cover supplies the chart of an actual interior point,
constructing the small ball required by the collar producer. See043. -/
theorem PLDomain.exists_ball_in_interior {R : Set X} (he : PLDomain e R)
    (hne : (interior R).Nonempty) :
    ∃ D : Set X, IsCompact D ∧ D ⊆ interior R ∧
      Nonempty (ChartwisePLBall e D (frontier D)) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hxi⟩ := he.cover x
  obtain ⟨D, hD, _, hDR, hb⟩ := exists_original_chart_ball i x hxi isOpen_interior hx
  exact ⟨D, hD, hDR, hb⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.ClosedExtension
section
/-!
# Extending a boundary-fixed homeomorphism of a closed set

A homeomorphism of a closed subset, fixed on its frontier, extends by the
identity to the ambient space. Closed-set pasting proves continuity in both
directions. This is the extension preceding the Alexander isotopy in
Hamilton 1976, pp. 66, 68. See M76 derivation 10.
-/

set_option autoImplicit false

open Set

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] {S : Set X}

private theorem continuous_closedExtension (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) :
    letI := Classical.propDecidable
    Continuous (Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S) : X → X) := by
  classical
  let f : X → X := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S)
  have hfS : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl S) x.property
  have hfix : EqOn f id (closure Sᶜ) := by
    intro x hx
    by_cases hxS : x ∈ S
    · have hfront : x ∈ frontier S := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hxS, hx⟩
      simpa [f, Equiv.Perm.extendDomain_apply_subtype _ _ hxS] using
        congrArg Subtype.val (he ⟨x, hxS⟩ hfront)
    · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxS
  have hcover : S ∪ closure Sᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  have hcont := hfS.union_of_isClosed (continuous_id.continuousOn.congr hfix)
    hS isClosed_closure
  rw [hcover] at hcont
  exact continuousOn_univ.mp hcont

/-- Extend a homeomorphism of a closed set by the identity, provided it
fixes the frontier. See Hamilton pp. 66, 68 and M76 derivation 10. -/
noncomputable def closedExtension (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) : X ≃ₜ X := by
  classical
  refine
    { toEquiv := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S)
      continuous_toFun := continuous_closedExtension e hS he
      continuous_invFun := continuous_closedExtension e.symm hS ?_ }
  intro x hx
  apply e.injective
  rw [e.apply_symm_apply, he x hx]

/-- The closed extension agrees with the given map on its original domain.
See M76 derivation 10. -/
theorem closedExtension_apply_mem (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∈ S) :
    e.closedExtension hS he x = (e ⟨x, hx⟩ : X) := by
  classical
  exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl S) hx

/-- The closed extension is the identity off its original domain.
See M76 derivation 10. -/
theorem closedExtension_apply_notMem (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∉ S) :
    e.closedExtension hS he x = x := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hx

/-- The closed extension fixes the original frontier pointwise.
See Hamilton p. 68 and M76 derivation 10. -/
theorem closedExtension_apply_frontier (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∈ frontier S) :
    e.closedExtension hS he x = x := by
  rw [e.closedExtension_apply_mem hS he (hS.frontier_subset hx)]
  exact congrArg Subtype.val (he _ hx)

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.General.ZeroChargeJointAnnulus
section
/-!
# Exact annulus range in the zero-charge joint disk construction

An injective finite PL deformation of the initial planar annulus,
starting at the identity and fixing its entire frontier, maps that
annulus onto itself. Interior trajectories cannot cross the fixed
frontier. PL openness and compactness then give surjectivity on the
connected interior. Only after this range equality is proved do we
extend by the identity to the whole plane.

This is the range step of M76 derivation 316. See Alexander 1924,
p. 7, and Hudson 1969, Chapter VI, pp. 147--151. The normed space in
this file is the intrinsic height plane, not the three-dimensional
ambient space in which the annulus has empty interior.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.ZeroChargeJoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The slow-cutoff deformation has the whole original annulus as its
image once its pointwise injection, fixed frontier and joint trajectories
have been established. The image assertion is proved, rather than
inferred from boundary agreement. See derivation 316 and Hudson 1969,
pp. 149--151. -/
theorem image_eq_of_boundary_fixed_finitePL_homotopy
    {N : Set E} (hN : IsCompact N) (hconn : IsConnected (interior N))
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) (H : ℝ → E → E)
    (hpath : ∀ x ∈ N, ContinuousOn (fun t => H t x) (Icc 0 epsilon))
    (hPL : ∀ t ∈ Icc 0 epsilon, FinitePiecewiseAffineOn (H t) N)
    (hinj : ∀ t ∈ Icc 0 epsilon, InjOn (H t) N)
    (hfix : ∀ t ∈ Icc 0 epsilon, EqOn (H t) id (frontier N))
    (hzero : EqOn (H 0) id N) :
    ∀ t ∈ Icc 0 epsilon, H t '' N = N := by
  have hzeroI : (0 : ℝ) ∈ Icc 0 epsilon := ⟨le_rfl, hepsilon⟩
  have hinside (t : ℝ) (ht : t ∈ Icc 0 epsilon)
      (x : E) (hx : x ∈ interior N) : H t x ∈ interior N := by
    let P := (fun s => H s x) '' Icc 0 epsilon
    have hP : IsPreconnected P :=
      isPreconnected_Icc.image _ (hpath x (interior_subset hx))
    have havoid : Disjoint (frontier (interior N)) P := by
      apply disjoint_left.mpr
      rintro y hy ⟨s, hs, rfl⟩
      have hyfront : H s x ∈ frontier N := frontier_interior_subset hy
      have hyN : H s x ∈ N := hN.isClosed.frontier_subset hyfront
      have hsame : H s (H s x) = H s x := hfix s hs hyfront
      have hpoint : H s x = x := hinj s hs hyN (interior_subset hx) hsame
      exact hyfront.2 (hpoint.symm ▸ hx)
    have hstart : x ∈ P := ⟨0, hzeroI, hzero (interior_subset hx)⟩
    exact (hP.m76_subset_of_disjoint_frontier isOpen_interior havoid
      ⟨x, hstart, hx⟩) (mem_image_of_mem _ ht)
  intro t ht
  have himageClosed : IsClosed (H t '' N) :=
    (hN.image_of_continuousOn (hPL t ht).continuousOn).isClosed
  have hinsideImage (y : E) (hy : y ∈ H t '' N) (hyN : y ∈ interior N) :
      y ∈ interior (H t '' N) := by
    obtain ⟨x, hx, rfl⟩ := hy
    have hxint : x ∈ interior N := by
      by_contra hxout
      have hxfront : x ∈ frontier N := ⟨subset_closure hx, hxout⟩
      have htx : H t x = x := hfix t ht hxfront
      exact hxout (htx ▸ hyN)
    exact (hPL t ht).mem_interior_image rfl (hinj t ht) hxint
  have hwholeInterior : interior N ⊆ interior (H t '' N) := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := hconn.nonempty
      exact ⟨H t x, hinside t ht x hx,
        (hPL t ht).mem_interior_image rfl (hinj t ht) hx⟩
    · intro y hy
      have hyimage : y ∈ H t '' N :=
        (closure_minimal interior_subset himageClosed) hy.1
      exact hinsideImage y hyimage hy.2
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_cases hxint : x ∈ interior N
    · exact interior_subset (hinside t ht x hxint)
    · have htx : H t x = x := hfix t ht ⟨subset_closure hx, hxint⟩
      exact htx.symm ▸ hx
  · intro y hy
    by_cases hyint : y ∈ interior N
    · exact interior_subset (hwholeInterior hyint)
    · exact ⟨y, hy, hfix t ht ⟨subset_closure hy, hyint⟩⟩

omit [FiniteDimensional ℝ E] in
/-- Once the exact annulus image is known, its finite PL embedding
extends to an actual homeomorphism of the entire height plane, agreeing
with the original values throughout the annulus and fixed outside it.
This conclusion alone does not assert joint finite PL regularity in
time. See derivation 316 and Hamilton 1976, pp. 66--68. -/
theorem exists_plane_homeomorph_of_annulus_image
    {N : Set E} {f : E → E} (hf : FinitePiecewiseAffineOn f N)
    (hinj : InjOn f N) (himage : f '' N = N)
    (hfix : EqOn f id (frontier N)) :
    ∃ G : E ≃ₜ E, EqOn G f N ∧ EqOn G id Nᶜ := by
  obtain ⟨e, _, he⟩ := hf.exists_homeomorph_image hinj
  let h : N ≃ₜ N := e.trans (Homeomorph.setCongr himage)
  have hh (x : N) : (h x : E) = f x := he x
  have hboundary (x : N) (hx : (x : E) ∈ frontier N) : h x = x :=
    Subtype.ext ((hh x).trans (hfix hx))
  let G := h.closedExtension hf.isCompact.isClosed hboundary
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    exact (h.closedExtension_apply_mem hf.isCompact.isClosed hboundary hx).trans
      (hh ⟨x, hx⟩)
  · intro x hx
    exact h.closedExtension_apply_notMem hf.isCompact.isClosed hboundary hx

end PoincareMT.M76.ZeroChargeJoint
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Products.ZeroChargeJointCylinder
section
/-!
# One joint finite PL cylinder map for the zero-charge sweep

The cutoff displacement on the entire annulus product extends with
compact spatial support over a containing finite planar carrier.
The exact annulus image and injection give a single finite PL
homeomorphism of the whole carrier times the closed interval.
The same map fixes the full bottom fiber and preserves time exactly.

This is the compact-support implementation in M76 derivation 316.
See Alexander 1924, p. 7, and Hudson 1969, Chapter VI, pp. 147--151.
Joint finite PL regularity is an input on the full annulus product;
it is not inferred from separately PL time slices.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.ZeroChargeJoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual joint annulus deformation, zero outside a compact
spatial core, fills the whole containing cylinder by one finite PL
homeomorphism. All closed time fibers, all original annulus values,
and the complete initial fiber are retained. The annulus image
hypothesis is supplied by `image_eq_of_boundary_fixed_finitePL_homotopy`.
See the compact-support construction in derivation 316. -/
theorem exists_joint_finitePL_cylinder
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {N T : Set E} (hNK : N ⊆ K.space) (hT : IsCompact T)
    (hTN : T ⊆ interior N) {a b : ℝ} (hab : a < b)
    (H : E × ℝ → E) (hH : FinitePiecewiseAffineOn H (N ×ˢ Icc a b))
    (hsupport : ∀ p ∈ N ×ˢ Icc a b, p.1 ∉ T → H p = p.1)
    (hinj : ∀ t ∈ Icc a b, InjOn (fun x => H (x, t)) N)
    (himage : ∀ t ∈ Icc a b, (fun x => H (x, t)) '' N = N)
    (t₀ : ℝ) (hstart : ∀ x ∈ N, H (x, t₀) = x) :
    ∃ e : (K.space ×ˢ Icc a b : Set (E × ℝ)) ≃ₜ (K.space ×ˢ Icc a b),
      e.IsFinitePL ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)),
        (e p : E × ℝ).2 = (p : E × ℝ).2) ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).1 ∈ N →
        (e p : E × ℝ) = (H p, (p : E × ℝ).2)) ∧
      (∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).1 ∉ T → e p = p) ∧
      ∀ p : (K.space ×ˢ Icc a b : Set (E × ℝ)), (p : E × ℝ).2 = t₀ → e p = p := by
  classical
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJI, _⟩, _⟩, _⟩ :=
    isFinitePLBallPair_Icc hab
  obtain ⟨R, hR, hRprod, _⟩ := K.exists_finite_triangulation_prod J hK hJ
  have hRC : R.space = K.space ×ˢ Icc a b := by rw [hRprod, hJI]
  let fstA := (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
  let sndA := (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap
  have hfstN : FinitePiecewiseAffineOn (fun p : E × ℝ => p.1) (N ×ˢ Icc a b) := by
    obtain ⟨Q, hQ, hQN, _⟩ := hH
    exact ⟨Q, hQ, hQN, Q.affineOnFaces_affine fstA⟩
  have hdisp := hH.sub hfstN
  have hsub : N ×ˢ Icc a b ⊆ R.space := by
    rw [hRC]
    exact prod_mono hNK Subset.rfl
  have hdispzero (p : E × ℝ) (hp : p ∈ N ×ˢ Icc a b)
      (houtside : p ∉ T ×ˢ Icc a b) : H p - p.1 = 0 := by
    rw [hsupport p hp (fun hx => houtside ⟨hx, hp.2⟩), sub_self]
  obtain ⟨g, hg, hgeq, hgzero, _⟩ :=
    hdisp.exists_supported_extension_of_eq_zero_off R hR hsub
      (hT.prod isCompact_Icc) hdispzero (isOpen_interior.prod isOpen_univ)
      (prod_mono hTN (subset_univ _))
  let F : E × ℝ → E × ℝ := fun p => (p.1 + g p, p.2)
  have hF : FinitePiecewiseAffineOn F (K.space ×ˢ Icc a b) := by
    rw [← hRC]
    exact (((R.affineOnFaces_affine fstA).finitePiecewiseAffineOn hR).add hg).prod_mk
      ((R.affineOnFaces_affine sndA).finitePiecewiseAffineOn hR)
  have hFinside (p : E × ℝ) (hp : p ∈ K.space ×ˢ Icc a b) (hx : p.1 ∈ N) :
      F p = (H p, p.2) := by
    change (p.1 + g p, p.2) = (H p, p.2)
    rw [hgeq ⟨hx, hp.2⟩]
    change (p.1 + (H p - p.1), p.2) = (H p, p.2)
    have hsum : p.1 + (H p - p.1) = H p := by abel
    exact congrArg (fun x : E => (x, p.2)) hsum
  have hFoutside (p : E × ℝ) (hp : p ∈ K.space ×ˢ Icc a b) (hx : p.1 ∉ T) :
      F p = p := by
    have hg0 : g p = 0 := by
      by_cases hxN : p.1 ∈ N
      · rw [hgeq ⟨hxN, hp.2⟩]
        change H p - p.1 = 0
        rw [hsupport p ⟨hxN, hp.2⟩ hx, sub_self]
      · exact hgzero p (fun hu => hxN (interior_subset hu.1))
    simp only [F, hg0, add_zero, Prod.mk.eta]
  have hnotT {x : E} (hx : x ∉ N) : x ∉ T :=
    fun h => hx (interior_subset (hTN h))
  have hFinj : InjOn F (K.space ×ˢ Icc a b) := by
    rintro ⟨x, t⟩ hp ⟨y, s⟩ hq heq
    have hts : t = s := congrArg Prod.snd heq
    subst s
    by_cases hxN : x ∈ N
    · by_cases hyN : y ∈ N
      · rw [hFinside _ hp hxN, hFinside _ hq hyN] at heq
        exact congrArg (fun x : E => (x, t)) (hinj t hp.2 hxN hyN (congrArg Prod.fst heq))
      · rw [hFinside _ hp hxN, hFoutside _ hq (hnotT hyN)] at heq
        exact (hyN ((himage t hp.2).subset ⟨x, hxN, congrArg Prod.fst heq⟩)).elim
    · by_cases hyN : y ∈ N
      · rw [hFoutside _ hp (hnotT hxN), hFinside _ hq hyN] at heq
        exact (hxN ((himage t hq.2).subset ⟨y, hyN, (congrArg Prod.fst heq).symm⟩)).elim
      · rw [hFoutside _ hp (hnotT hxN), hFoutside _ hq (hnotT hyN)] at heq
        exact heq
  have hFimage : F '' (K.space ×ˢ Icc a b) = K.space ×ˢ Icc a b := by
    apply Subset.antisymm
    · rintro p ⟨⟨x, t⟩, hp, rfl⟩
      by_cases hxN : x ∈ N
      · rw [hFinside _ hp hxN]
        exact ⟨hNK ((himage t hp.2).subset ⟨x, hxN, rfl⟩), hp.2⟩
      · rwa [hFoutside _ hp (hnotT hxN)]
    · rintro ⟨y, t⟩ hp
      by_cases hyN : y ∈ N
      · obtain ⟨x, hx, hxy⟩ := (himage t hp.2).symm.subset hyN
        change H (x, t) = y at hxy
        have hxp : (x, t) ∈ K.space ×ˢ Icc a b := ⟨hNK hx, hp.2⟩
        refine ⟨(x, t), hxp, ?_⟩
        rw [hFinside _ hxp hx, hxy]
      · exact ⟨(y, t), hp, hFoutside _ hp (hnotT hyN)⟩
  obtain ⟨e, he, heval⟩ := hF.exists_homeomorph_image hFinj
  let E' := e.trans (Homeomorph.setCongr hFimage)
  have hE : E'.IsFinitePL := he.setCongr rfl hFimage
  have hEval (p : (K.space ×ˢ Icc a b : Set (E × ℝ))) :
      (E' p : E × ℝ) = F p := heval p
  refine ⟨E', hE, ?_, ?_, ?_, ?_⟩
  · intro p
    simpa only [F] using congrArg Prod.snd (hEval p)
  · intro p hp
    exact (hEval p).trans (hFinside p p.property hp)
  · intro p hp
    exact Subtype.ext ((hEval p).trans (hFoutside p p.property hp))
  · intro p hp
    apply Subtype.ext
    rw [hEval]
    by_cases hxN : (p : E × ℝ).1 ∈ N
    · rw [hFinside p p.property hxN]
      have hHp : H (p : E × ℝ) = (p : E × ℝ).1 := by
        have hpair : (p : E × ℝ) = ((p : E × ℝ).1, t₀) := Prod.ext rfl hp
        rw [hpair]
        exact hstart _ hxN
      rw [hHp]
    · exact hFoutside p p.property (hnotT hxN)

end PoincareMT.M76.ZeroChargeJoint
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.PLBallActualDiskAttachment
section
/-!
# Attaching actual three-balls along a specified boundary disk

Both complementary boundary disks are constructed from the
original ball models. The resulting boundary removes exactly
the shared relative disk interior and retains the full rim.
See Alexander 1924, pp. 6--8 and M76 derivation 284.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Two actual three-balls attached exactly along a common
boundary disk form a three-ball. Their complementary disks
are produced internally from the stated outside points.
See Alexander pp. 6--8 and M76 derivation 284. -/
theorem IsFinitePLBallPair.union_of_actual_disk_contact
    {B U S T d q : Set X}
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B S)
    (hU : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) U T)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hdS : d ⊆ S) (hdT : d ⊆ T)
    (hSout : (S \ d).Nonempty) (hTout : (T \ d).Nonempty)
    (hBU : B ∩ U = d) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (B ∪ U)
      ((S \ (d \ q)) ∪ (T \ (d \ q))) := by
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have hb := hB.boundary_disk_complement hdim hd hdS hSout
  have hc := hU.boundary_disk_complement hdim hd hdT hTout
  have hunion {s : Set X} (hds : d ⊆ s) : (s \ (d \ q)) ∪ d = s := by
    ext x
    have hx := @hds x
    change ((x ∈ s ∧ ¬ (x ∈ d ∧ x ∉ q)) ∨ x ∈ d) ↔ x ∈ s
    tauto
  have hinter {s : Set X} (hds : d ⊆ s) : (s \ (d \ q)) ∩ d = q := by
    ext x
    have hx := @hds x
    have hxq := @hd.1 x
    change ((x ∈ s ∧ ¬ (x ∈ d ∧ x ∉ q)) ∧ x ∈ d) ↔ x ∈ q
    tauto
  have hB' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B ((S \ (d \ q)) ∪ d) := by
    rwa [hunion hdS]
  have hU' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) U ((T \ (d \ q)) ∪ d) := by
    rwa [hunion hdT]
  exact hB'.union_of_ball_disk_attachment hU' hb hc hd (hinter hdS) (hinter hdT) hBU

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.HeightSeparatedSets
section
/-!
# Exact contact from opposite height bounds

Opposite closed height bounds force any common point into
the shared height fiber. Retaining the upper set's whole
fiber and its inclusion in the lower set identifies their
entire intersection. See Alexander 1924, pp. 6--8 and M76
derivations 248g and 284.
-/

set_option autoImplicit false

namespace Set

variable {X α : Type*} [PartialOrder α]

/-- Opposite closed height bounds identify the full contact
with the upper set's exact bottom fiber, provided that fiber
lies in the lower set. Empty fibers and arbitrary partial
orders are allowed. See Alexander pp. 6--8 and derivation248g. -/
theorem inter_eq_of_height_separation (A : X → α) {c : α} {B T d : Set X}
    (hB : B ⊆ {x | A x ≤ c}) (hT : T ⊆ {x | c ≤ A x})
    (hcut : T ∩ {x | A x = c} = d) (hdB : d ⊆ B) : B ∩ T = d := by
  apply Subset.antisymm
  · intro x hx
    exact hcut.subset ⟨hx.2, le_antisymm (hB hx.1) (hT hx.2)⟩
  · intro x hx
    exact ⟨hdB hx, (hcut.symm.subset hx).1⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.TerminalHeightBallAttachment
section
/-!
# Joining terminal height fillings along their actual disk

Opposite height bounds force the exact common disk. The
complete complementary boundaries are the original lower
and upper surface pieces, so their union is the whole
original surface. See Alexander 1924, pp. 6--8 and M76
derivation 248g.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Lower and upper three-ball fillings separated by height
join to a three-ball whose exact boundary is the original
whole surface. The actual shared planar disk and points on
both strict sides are retained. This asserts no exterior
ball for their union. See Alexander pp. 6--8 and derivation248g. -/
theorem IsFinitePLBallPair.union_of_height_cut_contact
    {B T s d : Set E} (A : E → ℝ) {c : ℝ}
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (d ∪ (s ∩ {x | A x ≤ c})))
    (hT : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) T (d ∪ (s ∩ {x | c ≤ A x})))
    (hd : IsFinitePLBallPair (ℝ × ℝ) d (s ∩ {x | A x = c}))
    (hdplane : d ⊆ {x | A x = c}) (hdcontact : d ∩ s = s ∩ {x | A x = c})
    (hBbelow : B ⊆ {x | A x ≤ c}) (hTabove : T ⊆ {x | c ≤ A x})
    (hTcut : T ∩ {x | A x = c} = d)
    (hlower : (s ∩ {x | A x < c}).Nonempty)
    (hupper : (s ∩ {x | c < A x}).Nonempty) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (B ∪ T) s := by
  have hBT : B ∩ T = d := inter_eq_of_height_separation A hBbelow hTabove hTcut
    (subset_union_left.trans hB.1)
  have hlout : ((d ∪ (s ∩ {x | A x ≤ c})) \ d).Nonempty := by
    obtain ⟨x, hxs, hxc⟩ := hlower
    change A x < c at hxc
    refine ⟨x, Or.inr ⟨hxs, hxc.le⟩, ?_⟩
    intro hx
    exact hxc.ne (hdplane hx)
  have huout : ((d ∪ (s ∩ {x | c ≤ A x})) \ d).Nonempty := by
    obtain ⟨x, hxs, hcx⟩ := hupper
    change c < A x at hcx
    refine ⟨x, Or.inr ⟨hxs, hcx.le⟩, ?_⟩
    intro hx
    exact hcx.ne' (hdplane hx)
  have hboundary (u : Set E) (hus : u ⊆ s) (hqu : s ∩ {x | A x = c} ⊆ u) :
      (d ∪ u) \ (d \ (s ∩ {x | A x = c})) = u := by
    ext x
    have hu := @hus x
    have hq := @hqu x
    have hds : x ∈ d → x ∈ s → x ∈ s ∩ {x | A x = c} :=
      fun hxd hxs => hdcontact.subset ⟨hxd, hxs⟩
    change ((x ∈ d ∨ x ∈ u) ∧ ¬ (x ∈ d ∧ x ∉ s ∩ {x | A x = c})) ↔ x ∈ u
    tauto
  have hleft : (d ∪ (s ∩ {x | A x ≤ c})) \ (d \ (s ∩ {x | A x = c})) =
      s ∩ {x | A x ≤ c} :=
    hboundary _ inter_subset_left (fun _ hx => ⟨hx.1, hx.2.le⟩)
  have hright : (d ∪ (s ∩ {x | c ≤ A x})) \ (d \ (s ∩ {x | A x = c})) =
      s ∩ {x | c ≤ A x} :=
    hboundary _ inter_subset_left (fun _ hx => ⟨hx.1, hx.2.symm.le⟩)
  have hcover : (s ∩ {x | A x ≤ c}) ∪ (s ∩ {x | c ≤ A x}) = s := by
    ext x
    have h := le_total (A x) c
    change ((x ∈ s ∧ A x ≤ c) ∨ (x ∈ s ∧ c ≤ A x)) ↔ x ∈ s
    tauto
  have hball := hB.union_of_actual_disk_contact hT hd subset_union_left subset_union_left
    hlout huout hBT
  rwa [hleft, hright, hcover] at hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionCollarCompression
section
/-!
# Compressing an attached ball into a boundary collar

Attach the old ball and its actual collar along the exposed
disk. The marked-piece extension maps this union onto the
collar, fixing the collar's inner boundary disk pointwise.
This is the local compression in Hudson 1969, Lemma 2.14,
pp. 60--61; see M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- An actual ball attached to its ball collar compresses
into that collar by a finite PL homeomorphism fixing the
exposed inner disk and sending the old remaining disk to
the collar base. All overlaps are exact, explicit data.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.exists_boundary_collar_compression
    {s C b d e q : Set X}
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (he : IsFinitePLBallPair (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hsC : s ∩ C = b) :
    ∃ H : (s ∪ C : Set X) ≃ₜ C, H.IsFinitePL ∧
      (∀ x : e, (H ⟨x, Or.inr (hC.1 (Or.inr x.property))⟩ : X) = x) ∧
      (∀ x : (s ∪ C : Set X), (x : X) ∈ d ↔ (H x : X) ∈ b) ∧
      ∀ x : (s ∪ C : Set X), (x : X) ∈ e ↔ (H x : X) ∈ e := by
  have hs' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (d ∪ b) := by
    simpa only [union_comm] using hs
  have hC' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (e ∪ b) := by
    simpa only [union_comm] using hC
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have heb : e ∩ b = q := (inter_comm _ _).trans hbe
  have hde : d ∩ e = q := by
    apply Subset.antisymm
    · intro x hx
      have hxb : x ∈ b := hsC.subset
        ⟨hs.1 (Or.inr hx.1), hC.1 (Or.inr hx.2)⟩
      exact hbd.subset ⟨hxb, hx.1⟩
    · exact subset_inter hd.1 he.1
  have hunion := hs'.union_of_ball_disk_attachment hC' hd he hb hdb heb hsC
  have hecopy := he
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKe, _⟩, _⟩, _⟩ := hecopy
  have hid : (Homeomorph.refl e).IsFinitePL :=
    ⟨id, ⟨K, hK, hKe, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ X)⟩,
      fun _ => rfl⟩
  obtain ⟨H, hH, hHe, hHd, hHeq⟩ := hunion.exists_extension_of_boundary_piece
    hC hd hb hde hbe (Homeomorph.refl e) hid (fun _ => Iff.rfl)
  exact ⟨H, hH, fun x => congrArg Subtype.val (hHe x), hHd, hHeq⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionCompressionGluing
section
/-!
# Gluing a finite PL compression to the identity

The closed remainder need not have a separately supplied
triangulation. Compact pasting gives a homeomorphism, and the
carrier-continuous supported-affine theorem gives its finite PL
certificate on the already triangulated whole domain.
See Hudson 1969, Lemma 2.14, pp. 60--61 and derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A finite PL compression into its own source glues to
the identity on a compact remainder whenever it fixes the
actual overlap. Only the whole source union needs an explicit
finite triangulation. See Hudson pp. 60--61 and derivation 247. -/
theorem exists_finitePL_union_id_of_fixed_overlap
    {P C R : Set X} (e : P ≃ₜ C) (he : e.IsFinitePL)
    (hR : IsCompact R) (hCP : C ⊆ P)
    (hfix : ∀ x : P, (x : X) ∈ R → (e x : X) = x)
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite) (hspace : K.space = P ∪ R) :
    ∃ H : (P ∪ R : Set X) ≃ₜ (C ∪ R : Set X), H.IsFinitePL ∧
      (∀ x : P, (H ⟨x, Or.inl x.property⟩ : X) = e x) ∧
      ∀ x : R, (H ⟨x, Or.inr x.property⟩ : X) = x := by
  classical
  obtain ⟨g, hg, hgv⟩ := he
  have hoverlap (x : P) : (x : X) ∈ R ↔ (e x : X) ∈ R := by
    constructor
    · intro hx
      rwa [hfix x hx]
    · intro hx
      let y : P := ⟨e x, hCP (e x).property⟩
      have hey : e y = e x := Subtype.ext (hfix y hx)
      have hyx : y = x := e.injective hey
      exact congrArg Subtype.val hyx ▸ hx
  obtain ⟨H, hHP, hHR⟩ := exists_union_of_compact hg.isCompact hR e
    (Homeomorph.refl R) hoverlap (fun x hxP hxR => hfix ⟨x, hxP⟩ hxR)
  let f : X → X := fun x => if hx : x ∈ P ∪ R then H ⟨x, hx⟩ else x
  have hfv (x : (P ∪ R : Set X)) : f x = (H x : X) := by
    dsimp only [f]
    rw [dif_pos x.property]
  have hgf : EqOn g f P := by
    intro x hx
    exact (hgv ⟨x, hx⟩).symm.trans
      ((hHP ⟨x, hx⟩).symm.trans (hfv ⟨x, Or.inl hx⟩).symm)
  have hfcont : ContinuousOn f (P ∪ R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp H.continuous using 1
    funext x
    exact hfv x
  have hoff (x : X) (hx : x ∈ K.space) (hxP : x ∉ P) : f x = x := by
    have hxR : x ∈ R := (hspace.subset hx).resolve_left hxP
    exact (hfv ⟨x, Or.inr hxR⟩).trans (hHR ⟨x, hxR⟩)
  have hPL := (hg.congr hgf).on_finite_polyhedron_of_continuousOn_eq_affine_off
    K hK (hspace.symm ▸ hfcont) (ContinuousAffineMap.id ℝ X) hoff
  rw [hspace] at hPL
  exact ⟨H, ⟨f, hPL, fun x => (hfv x).symm⟩, hHP, hHR⟩

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionBoundaryCollarTopology
section
/-!
# A protected ball collar stays in the desired relative region

A ball with only part of its boundary removed is connected and
dense in the whole ball. Avoidance of the other sphere, together
with one boundary-disk approach point, selects its side. The
argument is stated in the relative topology of any containing
carrier. See Hudson 1969, Lemma 2.14, pp. 60--61, Alexander 1924,
p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Removing a subset of the specified boundary from a finite
PL ball leaves a connected nonempty set. See Hudson pp. 60--61
and M76 derivation 247. -/
theorem IsFinitePLBallPair.isConnected_sdiff_of_subset_boundary
    {C b q : Set X} (hC : IsFinitePLBallPair E C b) (hqb : q ⊆ b) :
    IsConnected (C \ q) := by
  apply hC.isConnected_sdiff.subset_closure
    (sdiff_subset_sdiff_right hqb)
  rw [hC.closure_sdiff]
  exact sdiff_subset

/-- The same punctured ball is dense in its entire carrier,
even when only a proper subset of the boundary was removed.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.closure_sdiff_of_subset_boundary
    {C b q : Set X} (hC : IsFinitePLBallPair E C b) (hqb : q ⊆ b) :
    closure (C \ q) = C := by
  apply Subset.antisymm (closure_minimal sdiff_subset hC.isCompact.isClosed)
  calc
    C = closure (C \ b) := hC.closure_sdiff.symm
    _ ⊆ closure (C \ q) := closure_mono (sdiff_subset_sdiff_right hqb)

/-- A collar avoiding a relative region frontier off its rim
lies in that region off the rim whenever its exposed disk does.
The full collar lies in the region closure. In particular the
ambient containing carrier may be the polyhedral sphere used
in Alexander surgery. See Hudson pp. 60--61 and derivation 247. -/
theorem IsFinitePLBallPair.boundary_collar_subset_relative_region
    {C b e q S : Set X} (hC : IsFinitePLBallPair E C (b ∪ e))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hCS : C ⊆ S)
    {V : Set S} (hV : IsOpen V)
    (hfront : ∀ x : S, x ∈ frontier V → (x : X) ∈ C → (x : X) ∈ q)
    (hside : ∀ x : S, (x : X) ∈ b \ q → x ∈ V) :
    (Subtype.val : S → X) ⁻¹' (C \ q) ⊆ V ∧
      (Subtype.val : S → X) ⁻¹' C ⊆ closure V := by
  let D : Set S := (Subtype.val : S → X) ⁻¹' (C \ q)
  have hqb : q ⊆ b ∪ e := hb.1.trans subset_union_left
  have hconn := hC.isConnected_sdiff_of_subset_boundary hqb
  have himage : (Subtype.val : S → X) '' D = C \ q :=
    image_preimage_eq_of_subset (by simpa using (sdiff_subset.trans hCS : C \ q ⊆ S))
  have hpre : IsPreconnected D := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [himage]
    exact hconn.isPreconnected
  have hdis : Disjoint (frontier V) D := by
    apply disjoint_left.mpr
    intro x hxf hxD
    exact hxD.2 (hfront x hxf hxD.1)
  obtain ⟨x, hxb, hxq⟩ := hb.sdiff_nonempty
  have hxC : x ∈ C := hC.1 (Or.inl hxb)
  let y : S := ⟨x, hCS hxC⟩
  have hmeet : (D ∩ V).Nonempty := ⟨y, ⟨hxC, hxq⟩, hside y ⟨hxb, hxq⟩⟩
  have hsub : D ⊆ V := hpre.m76_subset_of_disjoint_frontier hV hdis hmeet
  have hclosure : closure D = (Subtype.val : S → X) ⁻¹' C := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      himage, hC.closure_sdiff_of_subset_boundary hqb]
  refine ⟨hsub, ?_⟩
  rw [← hclosure]
  exact closure_mono hsub

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionCollarExcision
section
/-!
# Excision by an actual protected boundary collar

The local compression glues to the identity over the closed
remainder. Its boundary image is the old free disk together
with the retained outer disk. The relative neighborhood premise
is explicit and is supplied separately from finite PL interior
openness. See Hudson 1969, Lemma 2.14, pp. 60--61 and derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A ball attached along a boundary disk can be removed by
compressing it into an actual collar in the remainder. The
relative neighborhood condition ensures the identity overlap;
no ball or triangulation of the closed remainder is assumed.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.excision_of_boundary_collar
    {B s C b c d e q : Set X}
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (he : IsFinitePLBallPair (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hsC : s ∩ C = b)
    (hsB : s ⊆ B) (hCB : C ⊆ B) (hPc : (s ∪ C) ∩ c ⊆ e)
    (hint : ∀ x : B, (x : X) ∈ (s ∪ C) \ e →
      x ∈ interior ((Subtype.val : B → X) ⁻¹' (s ∪ C))) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let P := s ∪ C
  let R := closure (B \ P)
  have hPB : P ⊆ B := union_subset hsB hCB
  have hRB : R ⊆ B := closure_minimal sdiff_subset hB.isCompact.isClosed
  have hR : IsCompact R := hB.isCompact.of_isClosed_subset isClosed_closure hRB
  have hwhole : P ∪ R = B := by
    apply Subset.antisymm (union_subset hPB hRB)
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr (subset_closure ⟨hx, hxP⟩)
  have hPR : P ∩ R ⊆ e := by
    rintro x ⟨hxP, hxR⟩
    by_contra hxe
    let z : B := ⟨x, hPB hxP⟩
    have hzint := hint z ⟨hxP, hxe⟩
    have hzcl : z ∈ closure ((Subtype.val : B → X) ⁻¹' (B \ P)) := by
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
        image_preimage_eq_of_subset (by simp)]
      exact hxR
    obtain ⟨y, hyP, hyout⟩ := mem_closure_iff.mp hzcl
      (interior ((Subtype.val : B → X) ⁻¹' P)) isOpen_interior hzint
    have hyin : y ∈ (Subtype.val : B → X) ⁻¹' P := interior_subset hyP
    exact hyout.2 hyin
  obtain ⟨H, hH, hHe, hHd, _⟩ := hs.exists_boundary_collar_compression hC hb hd he
    hbd hbe hsC
  have hfix (x : P) (hxR : (x : X) ∈ R) : (H x : X) = x :=
    hHe ⟨x, hPR ⟨x.property, hxR⟩⟩
  have hcopy := hB
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKB, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨G, hG, hGP, hGR⟩ := H.exists_finitePL_union_id_of_fixed_overlap hH hR
    subset_union_right hfix K hK (hKB.trans hwhole.symm)
  have hcsource : c ⊆ P ∪ R := fun _ hx => hwhole.symm.subset (hB.1 (Or.inl hx))
  have hGc (x : c) : (G ⟨x, hcsource x.property⟩ : X) = x := by
    by_cases hxP : (x : X) ∈ P
    · exact (hGP ⟨x, hxP⟩).trans (hHe ⟨x, hPc ⟨hxP, x.property⟩⟩)
    · exact hGR ⟨x, (hcsource x.property).resolve_left hxP⟩
  have hctarget : c ⊆ C ∪ R := by
    intro x hx
    have hval : (G ⟨x, hcsource hx⟩ : X) = x := hGc ⟨x, hx⟩
    exact hval ▸ (G ⟨x, hcsource hx⟩).property
  have hciff (x : (P ∪ R : Set X)) : (x : X) ∈ c ↔ (G x : X) ∈ c := by
    constructor
    · intro hx
      exact (hGc ⟨x, hx⟩).symm ▸ hx
    · intro hx
      have heq : G ⟨G x, hcsource hx⟩ = G x := Subtype.ext (hGc ⟨G x, hx⟩)
      exact congrArg Subtype.val (G.injective heq) ▸ hx
  have hdiff (x : (P ∪ R : Set X)) : (x : X) ∈ d ↔ (G x : X) ∈ b := by
    constructor
    · intro hx
      have hxP : (x : X) ∈ P := Or.inl (hs.1 (Or.inr hx))
      rw [hGP ⟨x, hxP⟩]
      exact (hHd ⟨x, hxP⟩).mp hx
    · intro hx
      let y : C := ⟨G x, hC.1 (Or.inl hx)⟩
      let z : P := H.symm y
      have hz : (H z : X) = (G x : X) := congrArg Subtype.val (H.apply_symm_apply y)
      have hGz : G ⟨z, Or.inl z.property⟩ = G x := Subtype.ext ((hGP z).trans hz)
      have hzx : (z : X) = x := congrArg Subtype.val (G.injective hGz)
      exact hzx ▸ (hHd z).mpr (hz.symm ▸ hx)
  have hball : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (C ∪ R) (b ∪ c) := by
    have hB' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (P ∪ R) (c ∪ d) := hwhole.symm ▸ hB
    apply hB'.of_homeomorph
      (union_subset (fun _ hx => Or.inl (hC.1 (Or.inl hx))) hctarget) G.symm hG.symm
    intro y
    have hc' := hciff (G.symm y)
    have hd' := hdiff (G.symm y)
    have hGy : (G (G.symm y) : X) = y := congrArg Subtype.val (G.apply_symm_apply y)
    change (G.symm y : X) ∈ c ↔ (G (G.symm y) : X) ∈ c at hc'
    change (G.symm y : X) ∈ d ↔ (G (G.symm y) : X) ∈ b at hd'
    rw [hGy] at hc' hd'
    change ((y : X) ∈ b ∨ (y : X) ∈ c) ↔
      ((G.symm y : X) ∈ c ∨ (G.symm y : X) ∈ d)
    tauto
  have htarget : C ∪ R = closure (B \ s) := by
    apply Subset.antisymm
    · apply union_subset
      · have hCsub : C \ b ⊆ B \ s := by
          rintro x ⟨hxC, hxb⟩
          exact ⟨hCB hxC, fun hxs => hxb (hsC.subset ⟨hxs, hxC⟩)⟩
        calc
          C = closure (C \ b) :=
            (hC.closure_sdiff_of_subset_boundary subset_union_left).symm
          _ ⊆ closure (B \ s) := closure_mono hCsub
      · exact closure_mono (sdiff_subset_sdiff_right subset_union_left)
    · apply closure_minimal _ (hC.isCompact.isClosed.union isClosed_closure)
      rintro x ⟨hxB, hxs⟩
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr (subset_closure ⟨hxB, fun hxP => hxP.elim hxs hxC⟩)
  exact htarget ▸ hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionNested
section
/-!
# The exact exterior attachment in nested Alexander regions

Containment of the bounded open regions changes the choice
of complementary side. The bounded closed region and the
other complementary closed region meet exactly in the cap.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Set

/-- Nested open regions have exact cap overlap with the
opposite complementary closed region. This statement is
topological and applies also to relative regions in spherical
space. See Alexander p. 7 and M76 derivation 247. -/
theorem closure_inter_compl_eq_frontier_inter_of_subset {X : Type*}
    [TopologicalSpace X] {U V : Set X} (hV : IsOpen V)
    (hUV : U ⊆ V) : closure U ∩ Vᶜ = frontier U ∩ frontier V := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨⟨hx.1, fun hi => hx.2 (hUV (interior_subset hi))⟩,
      ⟨(closure_mono hUV) hx.1, fun hi => hx.2 (interior_subset hi)⟩⟩
  · intro x hx
    refine ⟨hx.1.1, ?_⟩
    intro hxV
    exact hx.2.2 (by rwa [hV.interior_eq])

/-- A nested pair of capped regions meets exactly in the cap
when the outer region is replaced by its complementary closed
side. No compactness is asserted for an Euclidean exterior.
See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_nested_region_inter_exterior {X : Type*} [TopologicalSpace X]
    {U V b c d q : Set X} (hV : IsOpen V)
    (hUV : U ⊆ V) (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hbc : b ∩ c = q) (hqd : q ⊆ d) : closure U ∩ Vᶜ = d := by
  rw [closure_inter_compl_eq_frontier_inter_of_subset hV hUV, hUf, hVf]
  apply Subset.antisymm
  · intro x hx
    rcases hx.1 with hxb | hxd
    · rcases hx.2 with hxc | hxd
      · exact hqd (hbc ▸ And.intro hxb hxc)
      · exact hxd
    · exact hxd
  · intro x hx
    exact ⟨Or.inr hx, Or.inr hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Each capped-region configuration has an exact attachment
intersection: either both bounded closures meet in the cap,
or the bounded closure of the inner region meets the other's
complementary closed side there. The containment alternatives
are derived from the planar cap. See Alexander p. 7 and
M76 derivation 247. -/
theorem alexander_region_attachment_incidence {b c d q U V : Set E}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : E →ᵃ[ℝ] ℝ) (v : E) (hv : 0 < A.linear v) {a : ℝ}
    (hdplane : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d) :
    closure U ∩ closure V = d ∨
      (U ⊆ V ∧ closure U ∩ Vᶜ = d) ∨
      (V ⊆ U ∧ Uᶜ ∩ closure V = d) := by
  have hqd : q ⊆ d := by rw [← hbd]; exact inter_subset_right
  rcases alexander_bounded_region_incidence_open hb hc hbc hbd hcd A v hv hdplane
    hU hV hUb hVb hUc hVc hUf hVf with hinter | hUV | hVU
  · exact Or.inl hinter
  · exact Or.inr (Or.inl ⟨hUV,
      alexander_nested_region_inter_exterior hV hUV hUf hVf hbc hqd⟩)
  · right
    right
    refine ⟨hVU, ?_⟩
    rw [inter_comm]
    exact alexander_nested_region_inter_exterior hU hVU hVf hUf
      ((inter_comm _ _).trans hbc) hqd

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalFrontier
section
/-!
# Actual regions in the top face of a polyhedral sphere

Open regions in the interior of a cylinder's base embed as
relatively open top-face regions. Their closures and frontiers
are the exact embedded Euclidean sets. The spherical exterior
is compact, and nested capped regions retain exact cap incidence.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- Every subset of the base lies in the top face of the
cylinder frontier. No full-dimensionality is needed for this
inclusion. See Alexander p. 7 and M76 derivation 247. -/
theorem prod_singleton_one_subset_frontier_cylinder {U C : Set X} (hUC : U ⊆ C) :
    U ×ˢ {(1 : ℝ)} ⊆ frontier (C ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have ht' : t = 1 := ht
  subst t
  exact Or.inl ⟨subset_closure (hUC hx), by simp⟩

/-- Inside the cylinder frontier, the top face over an
interior base set is exactly the corresponding positive-height
band. This supplies relative openness. See derivation 247. -/
theorem preimage_top_face_eq_preimage_positive_band {U C : Set X}
    (hUC : U ⊆ interior C) :
    (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' (U ×ˢ {1}) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' (U ×ˢ Ioi 0) := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, by rw [show (x : X × ℝ).2 = 1 from hx.2]; norm_num⟩
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hfront : (x : X × ℝ) ∈
        (closure C ×ˢ {(-1 : ℝ), 1}) ∪ (frontier C ×ˢ closure (Icc (-1 : ℝ) 1)) := by
      simpa only [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] using
        (frontier_prod_eq C (Icc (-1 : ℝ) 1)).subset x.property
    rcases hfront with htop | hside
    · have ht : (x : X × ℝ).2 = -1 ∨ (x : X × ℝ).2 = 1 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using htop.2
      rcases ht with ht | ht
      · have hpos : 0 < (x : X × ℝ).2 := hx.2
        rw [ht] at hpos
        norm_num at hpos
      · exact ht
    · exact (hside.1.2 (hUC hx.1)).elim

/-- An open region contained in the base interior has an
open image relative to the cylinder frontier. See Alexander
p. 7 and M76 derivation 247. -/
theorem isOpen_preimage_top_face {U C : Set X} (hU : IsOpen U)
    (hUC : U ⊆ interior C) :
    IsOpen ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) := by
  rw [preimage_top_face_eq_preimage_positive_band hUC]
  exact (hU.prod isOpen_Ioi).preimage continuous_subtype_val

/-- Relative closure in the spherical carrier is the exact
embedded closure of the original region. The original region
need only lie in the cylinder base. See derivation 247. -/
theorem closure_preimage_top_face {U C : Set X} (hUC : U ⊆ C) :
    closure ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (closure U ×ˢ {1}) := by
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by
      simpa using prod_singleton_one_subset_frontier_cylinder hUC),
    closure_prod_eq, isClosed_singleton.closure_eq]

/-- The relative frontier of an embedded open region is
exactly its original frontier in the top face. This does not
use the higher-dimensional ambient frontier of that face.
See Alexander p. 7 and M76 derivation 247. -/
theorem frontier_preimage_top_face {U C : Set X} (hU : IsOpen U)
    (hUC : U ⊆ interior C) :
    frontier ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) =
      (Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (frontier U ×ˢ {1}) := by
  change closure ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (U ×ˢ {1})) \
      interior ((Subtype.val : frontier (C ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (U ×ˢ {1})) = _
  rw [closure_preimage_top_face (hUC.trans interior_subset),
    (isOpen_preimage_top_face hU hUC).interior_eq, ← preimage_sdiff]
  congr 1
  rw [frontier, hU.interior_eq]
  ext p
  simp only [mem_sdiff, mem_prod]
  tauto

/-- The complementary closed side in a compact cylinder
frontier is compact, even though its corresponding Euclidean
exterior is unbounded. See Alexander p. 7 and derivation 247. -/
theorem isCompact_cylinderExterior [T2Space X] {U C : Set X}
    (hC : IsCompact C) (hU : IsOpen U) (hUC : U ⊆ interior C) :
    IsCompact (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) := by
  have heq : frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1} =
      frontier (C ×ˢ Icc (-1 : ℝ) 1) ∩ (U ×ˢ Ioi (0 : ℝ))ᶜ := by
    ext x
    by_cases hx : x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1)
    · have hmem := Set.ext_iff.mp (preimage_top_face_eq_preimage_positive_band hUC)
        ⟨x, hx⟩
      change (x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1) ∧ x ∉ U ×ˢ {1}) ↔
        (x ∈ frontier (C ×ˢ Icc (-1 : ℝ) 1) ∧ x ∉ U ×ˢ Ioi (0 : ℝ))
      exact and_congr_right fun _ => not_congr hmem
    · simp only [mem_sdiff, mem_inter_iff, hx, false_and]
  rw [heq]
  have hfront : IsCompact (frontier (C ×ˢ Icc (-1 : ℝ) 1)) :=
    (hC.prod isCompact_Icc).of_isClosed_subset isClosed_frontier
      (hC.isClosed.prod isClosed_Icc).frontier_subset
  exact hfront.inter_right (hU.prod isOpen_Ioi).isClosed_compl

/-- Nested capped regions retain their exact cap overlap
with the outer region's compactified complementary side.
The containing-face condition is checked on the whole inner
closure. See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_nested_region_inter_cylinderExterior {U V C b c d q : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) (hUC : closure U ⊆ C)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hbc : b ∩ c = q) (hqd : q ⊆ d) :
    (closure U ×ˢ {(1 : ℝ)}) ∩
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) = d ×ˢ {1} := by
  have hinter := alexander_nested_region_inter_exterior hV hUV hUf hVf hbc hqd
  have htop := prod_singleton_one_subset_frontier_cylinder hUC
  ext x
  constructor
  · intro hx
    refine ⟨hinter.subset ⟨hx.1.1, ?_⟩, hx.1.2⟩
    intro hxV
    exact hx.2.2 ⟨hxV, hx.1.2⟩
  · intro hx
    have hxU := hinter.symm.subset hx.1
    refine ⟨⟨hxU.1, hx.2⟩, htop ⟨hxU.1, hx.2⟩, ?_⟩
    exact fun hxV => hxU.2 hxV.1

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.BoundedRegionPLTopFace
section
/-!
# Finite PL ball interior in a spherical top-face chart

The positive band over the base interior is the literal top
face of the cylinder frontier. Restricting to a small source
neighborhood makes projection injective and reduces openness
to equal-dimensional finite PL interior openness. See
Alexander 1924, p. 7, Hudson 1969, pp. 60--61 and derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- An injective finite PL map into a cylinder frontier has
an open top-face image near every interior source point whose
image lies over the base interior. See Hudson pp. 60--61 and
M76 derivation 247. -/
theorem FinitePiecewiseAffineOn.exists_open_topFace_image
    {f : E → X × ℝ} {S : Set E} {D : Set X}
    (hf : FinitePiecewiseAffineOn f S)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) (hinj : InjOn f S)
    (hmap : MapsTo f S (frontier (D ×ˢ Icc (-1 : ℝ) 1)))
    {x : E} (hx : x ∈ interior S) (hxD : (f x).1 ∈ interior D)
    (hxtop : (f x).2 = 1) :
    ∃ U : Set X, IsOpen U ∧ (f x).1 ∈ U ∧ U ⊆ interior D ∧
      U ×ˢ {(1 : ℝ)} ⊆ f '' S := by
  let V := interior S ∩ f ⁻¹' (interior D ×ˢ Ioi (0 : ℝ))
  have hV : IsOpen V := (hf.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (isOpen_interior.prod isOpen_Ioi)
  have hxV : x ∈ V := ⟨hx, hxD, by rw [hxtop]; norm_num⟩
  obtain ⟨K, hK, hcv, hxK, hKV⟩ := hV.exists_finite_convex_neighborhood hxV
  have hKS : K.space ⊆ S := fun y hy => interior_subset (hKV hy).1
  have htop (y : E) (hy : y ∈ K.space) : (f y).2 = 1 := by
    let z : frontier (D ×ˢ Icc (-1 : ℝ) 1) := ⟨f y, hmap (hKS hy)⟩
    have hband := Set.ext_iff.mp
      (preimage_top_face_eq_preimage_positive_band (Subset.rfl : interior D ⊆ interior D)) z
    exact ((hband.mpr (hKV hy).2).2 : (f y).2 ∈ ({1} : Set ℝ))
  let a := (ContinuousLinearMap.fst ℝ X ℝ).toContinuousAffineMap
  have hfst : FinitePiecewiseAffineOn (a ∘ f) K.space := (hf.restrict K hK hKS).postcomp a
  have hfstinj : InjOn (a ∘ f) K.space := by
    intro y hy z hz he
    apply hinj (hKS hy) (hKS hz)
    exact Prod.ext he ((htop y hy).trans (htop z hz).symm)
  have hxi : (f x).1 ∈ interior ((a ∘ f) '' K.space) :=
    hfst.mem_interior_image_of_convex hcv hdim hfstinj hxK
  let U := interior ((a ∘ f) '' K.space) ∩ interior D
  refine ⟨U, isOpen_interior.inter isOpen_interior, ⟨hxi, hxD⟩,
    inter_subset_right, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  have ht' : t = 1 := ht
  obtain ⟨z, hz, hzy⟩ := interior_subset hy.1
  exact ⟨z, hKS hz, Prod.ext hzy ((htop z hz).trans ht'.symm)⟩

end Geometry

namespace Set

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A finite PL ball in the cylinder frontier is relatively
open off its specified boundary at top-face points over the
base interior. The ball may extend outside the top face.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.mem_interior_preimage_cylinder
    {s b : Set (X × ℝ)} {D : Set X} (hs : IsFinitePLBallPair E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X)
    (hsub : s ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (p : frontier (D ×ˢ Icc (-1 : ℝ) 1)) (hp : (p : X × ℝ) ∈ s \ b)
    (hpD : (p : X × ℝ).1 ∈ interior D) (hptop : (p : X × ℝ).2 = 1) :
    p ∈ interior ((Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹' s) := by
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hs
  obtain ⟨f, hf, hfv⟩ := he.symm
  have hinj : InjOn f C := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (e.symm.injective h)
  have hmap : MapsTo f C (frontier (D ×ˢ Icc (-1 : ℝ) 1)) := by
    intro x hx
    rw [← hfv ⟨x, hx⟩]
    exact hsub (e.symm ⟨x, hx⟩).property
  let y : C := e ⟨p, hp.1⟩
  have hy : (y : E) ∈ interior C := by
    by_contra hnot
    exact hp.2 ((heb ⟨p, hp.1⟩).mpr ⟨subset_closure y.property, hnot⟩)
  have hfy : f y = (p : X × ℝ) := by
    rw [← hfv y]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp.1⟩)
  obtain ⟨U, hU, hpU, hUD, hUimage⟩ := hf.exists_open_topFace_image hdim hinj hmap
    hy (hfy.symm ▸ hpD) (hfy.symm ▸ hptop)
  have hUs : U ×ˢ {(1 : ℝ)} ⊆ s := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hUimage hx
    rw [← hzx, ← hfv ⟨z, hz⟩]
    exact (e.symm ⟨z, hz⟩).property
  apply interior_maximal (preimage_mono hUs) (isOpen_preimage_top_face hU hUD)
  exact ⟨by simpa only [hfy] using hpU, hptop⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalExcision
section
/-!
# Spherical exterior attachment justifies collar excision

Attach the compression region to the certified outer exterior.
Its finite PL ball chart gives the missing relative neighborhood
along the old boundary cap. Compression then proves the actual
complementary ball assertion. See Alexander 1924, p. 7,
Hudson 1969, Lemma 2.14, pp. 60--61 and derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- An actual protected collar and the certified spherical
exterior construct the other ball in nested Alexander surgery.
The relative neighborhood required for identity gluing is
derived from finite PL interior openness and disk attachment.
See Alexander p. 7, Hudson pp. 60--61 and derivation 247. -/
theorem IsFinitePLBallPair.excision_of_spherical_boundary_collar
    {B O s C b c d e q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hC : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (b ∪ e))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (he : IsFinitePLBallPair (ℝ × ℝ) e q)
    (hbd : b ∩ d = q) (hbe : b ∩ e = q) (hcd : c ∩ d = q)
    (hsC : s ∩ C = b) (hsB : s ⊆ B) (hCB : C ⊆ B)
    (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d) (hCO : C ∩ O ⊆ q)
    (hBsphere : B ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hOsphere : O ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hPtop : s ∪ C ⊆ interior D ×ˢ {(1 : ℝ)}) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let P := s ∪ C
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have hPB : P ⊆ B := union_subset hsB hCB
  have hPS : P ⊆ S := hPB.trans hBsphere
  have hPO : P ∩ O = d := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hxO⟩
      rcases hxP with hxs | hxC
      · exact hsO.subset ⟨hxs, hxO⟩
      · exact hd.1 (hCO ⟨hxC, hxO⟩)
    · intro x hx
      have hh := hsO.symm.subset hx
      exact ⟨Or.inl hh.1, hh.2⟩
  have hPc : P ∩ c ⊆ e := by
    rintro x ⟨hxP, hxc⟩
    have hxd : x ∈ d := hPO.subset ⟨hxP, hO.1 (Or.inl hxc)⟩
    exact he.1 (hcd.subset ⟨hxc, hxd⟩)
  have hs' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (d ∪ b) := by
    simpa only [union_comm] using hs
  have hC' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (e ∪ b) := by
    simpa only [union_comm] using hC
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have heb : e ∩ b = q := (inter_comm _ _).trans hbe
  have hde : d ∩ e = q := by
    apply Subset.antisymm
    · rintro x ⟨hxd, hxe⟩
      have hxb := hsC.subset ⟨hs.1 (Or.inr hxd), hC.1 (Or.inr hxe)⟩
      exact hbd.subset ⟨hxb, hxd⟩
    · exact subset_inter hd.1 he.1
  have hP : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) P (d ∪ e) :=
    hs'.union_of_ball_disk_attachment hC' hd he hb hdb heb hsC
  have hP' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) P (e ∪ d) := by
    simpa only [union_comm] using hP
  have hW : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (P ∪ O) (e ∪ c) :=
    hP'.union_of_ball_disk_attachment hO he hc hd
      ((inter_comm _ _).trans hde) hcd hPO
  have hmodeldim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ X := by
    simp [Module.finrank_prod, hdim]
  let j : B → S := fun x => ⟨x, hBsphere x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hint (x : B) (hx : (x : X × ℝ) ∈ P \ e) :
      x ∈ interior ((Subtype.val : B → X × ℝ) ⁻¹' P) := by
    have hxD : (x : X × ℝ).1 ∈ interior D := (hPtop hx.1).1
    have hxtop : (x : X × ℝ).2 = 1 := (hPtop hx.1).2
    by_cases hxd : (x : X × ℝ) ∈ d
    · have hxc : (x : X × ℝ) ∉ c := fun hc' => hx.2 (he.1 (hcd.subset ⟨hc', hxd⟩))
      have hxW : j x ∈ interior ((Subtype.val : S → X × ℝ) ⁻¹' (P ∪ O)) :=
        hW.mem_interior_preimage_cylinder hmodeldim (union_subset hPS hOsphere)
          (j x) ⟨Or.inl hx.1, fun h => h.elim hx.2 hxc⟩ hxD hxtop
      let V := interior ((Subtype.val : S → X × ℝ) ⁻¹' (P ∪ O)) \
        (Subtype.val : S → X × ℝ) ⁻¹' c
      have hV : IsOpen V := isOpen_interior.sdiff
        (hc.isCompact.isClosed.preimage continuous_subtype_val)
      have hsub : j ⁻¹' V ⊆ (Subtype.val : B → X × ℝ) ⁻¹' P := by
        intro y hy
        rcases interior_subset hy.1 with hyP | hyO
        · exact hyP
        · rcases hBO.subset ⟨y.property, hyO⟩ with hyc | hyd
          · exact (hy.2 hyc).elim
          · exact Or.inl (hs.1 (Or.inr hyd))
      exact interior_maximal hsub (hV.preimage hj) ⟨hxW, hxc⟩
    · have hxP : j x ∈ interior ((Subtype.val : S → X × ℝ) ⁻¹' P) :=
        hP.mem_interior_preimage_cylinder hmodeldim hPS (j x)
          ⟨hx.1, fun h => h.elim hxd hx.2⟩ hxD hxtop
      exact preimage_interior_subset_interior_preimage hj hxP
  exact hB.excision_of_boundary_collar hs hC hb hd he hbd hbe hsC hsB hCB hPc hint

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionThinCollarModel
section
/-!
# A thin finite PL collar of a triangular boundary disk

Positive vertical scaling gives an explicit three-ball between
the flat triangle and a small roof cap. A scale below one keeps
it inside the original half-ball, meeting its other boundary
disk only on the rim. This is the local collar in Hudson 1969,
Lemma 2.14, pp. 60--61; see M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- The closed tapered collar below a scaled triangular roof.
Only positive scales are used for its ball interpretation.
See Hudson Lemma 2.14 and M76 derivation 247. -/
def thinCollar (t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1}

/-- A positive thin collar is a finite PL three-ball whose
boundary is its exact scaled cap and flat disk. It is the
vertical affine image of the standard half-ball.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem isFinitePLBallPair_thinCollar {t : ℝ} (ht : 0 < t) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (thinCollar t) (cap t ∪ disk) := by
  let a : ((ℝ × ℝ) × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap.prod
      (t • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap)
  have hinj : InjOn a (halfBall 1) := by
    intro x _ y _ hxy
    change (x.1, t * x.2) = (y.1, t * y.2) at hxy
    have hfirst := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1) hxy
    have hsecond := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hxy
    exact Prod.ext hfirst (mul_left_cancel₀ ht.ne' hsecond)
  have hcarrier : a '' halfBall 1 = thinCollar t := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      change 0 ≤ (1 : ℝ) * x.2 ∧ (1 : ℝ) * x.2 ≤ roof x.1 at hx
      simp only [one_mul] at hx
      change 0 ≤ t * x.2 ∧ t * x.2 ≤ t * roof x.1
      exact ⟨mul_nonneg ht.le hx.1, mul_le_mul_of_nonneg_left hx.2 ht.le⟩
    · intro hp
      change 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1 at hp
      refine ⟨(p.1, p.2 / t), ?_, ?_⟩
      · change 0 ≤ (1 : ℝ) * (p.2 / t) ∧ (1 : ℝ) * (p.2 / t) ≤ roof p.1
        simp only [one_mul]
        exact ⟨div_nonneg hp.1 ht.le, (div_le_iff₀ ht).mpr (by simpa [mul_comm] using hp.2)⟩
      · apply Prod.ext
        · rfl
        · change t * (p.2 / t) = p.2
          field_simp [ht.ne']
  have hcap : a '' cap 1 = cap t := by
    rw [cap, image_image]
    apply image_congr
    intro x _
    apply Prod.ext
    · rfl
    · change t * ((1 : ℝ) * roof x) = t * roof x
      rw [one_mul]
  have hdisk : a '' disk = disk := by
    rw [disk, image_image]
    apply image_congr
    intro x _
    apply Prod.ext
    · rfl
    · change t * (0 : ℝ) = 0
      exact mul_zero t
  have hpair := (isFinitePLBallPair_halfBall (h := 1) (Or.inl rfl)).affine_image a hinj
  rwa [image_union, hcarrier, hcap, hdisk] at hpair

/-- A collar of scale at most one stays inside its parent
half-ball. See Hudson pp. 60--61 and M76 derivation 247. -/
theorem thinCollar_subset_halfBall {t : ℝ} (ht : 0 < t) (htone : t ≤ 1) :
    thinCollar t ⊆ halfBall 1 := by
  intro p hp
  change 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1 at hp
  change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ roof p.1
  simp only [one_mul]
  have hr : 0 ≤ roof p.1 := by nlinarith [hp.1, hp.2]
  exact ⟨hp.1, hp.2.trans (by nlinarith)⟩

/-- A strictly thinner collar meets the parent roof cap
exactly in their common triangular rim. See Hudson pp. 60--61
and M76 derivation 247. -/
theorem thinCollar_inter_cap {t : ℝ} (htone : t < 1) :
    thinCollar t ∩ cap 1 = rim := by
  ext p
  rw [mem_inter_iff, mem_cap, mem_rim]
  constructor
  · rintro ⟨hp, hb, hz⟩
    change 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1 at hp
    simp only [one_mul] at hz
    have hr := (roof_nonneg_iff p.1).mpr hb
    have hrzero : roof p.1 = 0 := by nlinarith [hp.2]
    exact ⟨hrzero, hz.trans hrzero⟩
  · rintro ⟨hr, hz⟩
    have hb := (roof_nonneg_iff p.1).mp hr.ge
    exact ⟨by change 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1; simp [hr, hz],
      hb, by simp [hr, hz]⟩

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLDomination
section
/-!
# Uniform comparison of finite PL scalar functions

A common subdivision and finitely many vertex ratios give
one global bound, including at zero vertices. This supplies
the uniform small time in the pointed cap/collar construction.
See Alexander 1924, pp. 7--8, Hudson 1969, pp. 13--19 and
M76 derivation 225.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A nonnegative finite PL denominator dominates a second
finite PL function by one positive multiple if the latter is
nonpositive on its zero set. Empty carriers and signed
numerators are allowed. See Hudson pp. 13--19 and derivation 225. -/
theorem FinitePiecewiseAffineOn.exists_le_pos_mul
    {f g : E → ℝ} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hg : FinitePiecewiseAffineOn g S) (hgn : ∀ x ∈ S, 0 ≤ g x)
    (hzero : ∀ x ∈ S, g x = 0 → f x ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, f x ≤ C * g x := by
  classical
  obtain ⟨K, hK, hKs, hKf⟩ := hf
  obtain ⟨L, hL, hLs, hLg⟩ := hg
  obtain ⟨R, hR, hRK, hRL⟩ := K.exists_common_finite_subdivision L hK hL
    (hKs.trans hLs.symm)
  have hRs : R.space = S := hRK.space_eq.trans hKs
  have hRf := hRK.affineOnFaces hKf
  have hRg := hRL.affineOnFaces hLg
  let V := hR.toFinset.biUnion id
  let M : ℝ := ∑ v ∈ V, Max.max (f v / g v) 0
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hratio (v : E) (hv : v ∈ V) : f v / g v ≤ 1 + M := by
    have hm : Max.max (f v / g v) 0 ≤ M :=
      Finset.single_le_sum (f := fun v => Max.max (f v / g v) 0)
        (fun _ _ => le_max_right _ _) hv
    exact (le_max_left _ _).trans (hm.trans (by linarith))
  have hvert (v : E) (hv : v ∈ V) (hvS : v ∈ S) : f v ≤ (1 + M) * g v := by
    by_cases hgv : g v = 0
    · rw [hgv, mul_zero]
      exact hzero v hvS hgv
    · exact (div_le_iff₀ (lt_of_le_of_ne (hgn v hvS) (Ne.symm hgv))).mp (hratio v hv)
  refine ⟨1 + M, by linarith, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp (hRs.symm.subset hx)
  obtain ⟨a, ha⟩ := hRf s hs
  obtain ⟨b, hb⟩ := hRg s hs
  let A : E →ᵃ[ℝ] ℝ := a.toAffineMap - (1 + M) • b.toAffineMap
  have hA (v : E) (hv : v ∈ s) : A v ≤ 0 := by
    have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨s, hR.mem_toFinset.mpr hs, hv⟩
    have hvS : v ∈ S := hRs.subset (R.subset_space hs hv)
    have hvh := subset_convexHull ℝ (s : Set E) hv
    change a v - (1 + M) * b v ≤ 0
    rw [← ha hvh, ← hb hvh]
    exact sub_nonpos.mpr (hvert v hvV hvS)
  have hxA : A x ≤ 0 := convexHull_min hA ((convex_Iic (0 : ℝ)).affine_preimage A) hxs
  change a x - (1 + M) * b x ≤ 0 at hxA
  rw [← ha hxs, ← hb hxs] at hxA
  exact sub_nonpos.mp hxA

/-- One positive time bound makes every nonnegative small
multiple of the numerator strictly smaller than the positive
denominator throughout the carrier. The upper time endpoint
is included. See Alexander pp. 7--8 and derivation 225. -/
theorem FinitePiecewiseAffineOn.exists_small_mul_lt_of_pos
    {f g : E → ℝ} {S : Set E} (hf : FinitePiecewiseAffineOn f S)
    (hg : FinitePiecewiseAffineOn g S) (hgn : ∀ x ∈ S, 0 ≤ g x)
    (hzero : ∀ x ∈ S, g x = 0 → f x ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc 0 ε, ∀ x ∈ S, 0 < g x → t * f x < g x := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_le_pos_mul hg hgn hzero
  let ε := 1 / (C + 1)
  have hε : 0 < ε := one_div_pos.mpr (by linarith)
  have hεC : ε * C < 1 := by
    have heq : ε * C = C / (C + 1) := by dsimp [ε]; ring
    rw [heq]
    exact (div_lt_one (by linarith : 0 < C + 1)).mpr (by linarith)
  refine ⟨ε, hε, fun t ht x hx hgx => ?_⟩
  have htC : t * C < 1 :=
    (mul_le_mul_of_nonneg_right ht.2 hC.le).trans_lt hεC
  calc
    t * f x ≤ t * (C * g x) := mul_le_mul_of_nonneg_left (hbound x hx) ht.1
    _ = (t * C) * g x := (mul_assoc _ _ _).symm
    _ < 1 * g x := mul_lt_mul_of_pos_right htC hgx
    _ = g x := one_mul _

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionThinCollar
section
/-!
# A thin boundary collar avoiding a finite polyhedron

A polyhedron in the standard half-ball that meets the flat disk
only on its rim misses a uniformly thin tapered collar off that
rim. Finite PL domination proves the uniform bound even at the
rim. This is an explicit instance of Hudson 1969, Lemma 2.14,
pp. 60--61; see M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace TriangularRoofModel

/-- One strictly positive collar width avoids an entire finite
polyhedron except on the common rim. Compactness alone would
not supply the needed bound near the rim; the finite affine
certificates do. See Hudson pp. 60--61 and M76 derivation 247. -/
theorem exists_thinCollar_avoiding_polyhedron
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hKh : K.space ⊆ halfBall 1) (hKd : K.space ∩ disk ⊆ rim) :
    ∃ t : ℝ, t ∈ Ioo 0 1 ∧ K.space ∩ thinCollar t ⊆ rim ∧
      thinCollar t ⊆ halfBall 1 ∧ thinCollar t ∩ cap 1 = rim ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (thinCollar t) (cap t ∪ disk) := by
  let a := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap
  have hbase : MapsTo a K.space base := by
    intro p hp
    have hh := hKh hp
    change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ roof p.1 at hh
    exact (roof_nonneg_iff p.1).mp (hh.1.trans hh.2)
  have hf : FinitePiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => roof p.1) K.space :=
    finitePiecewiseAffineOn_roof.comp
      ⟨K, hK, rfl, K.affineOnFaces_affine a⟩ hbase
  have hg : FinitePiecewiseAffineOn (fun p : (ℝ × ℝ) × ℝ => p.2) K.space :=
    ⟨K, hK, rfl, K.affineOnFaces_affine
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap⟩
  have hgn (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K.space) : 0 ≤ p.2 := by
    have hh := hKh hp
    change 0 ≤ (1 : ℝ) * p.2 ∧ (1 : ℝ) * p.2 ≤ roof p.1 at hh
    simpa only [one_mul] using hh.1
  have hzero (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K.space) (hpzero : p.2 = 0) :
      roof p.1 ≤ 0 := by
    have hpd : p ∈ disk := (mem_disk p).mpr ⟨hbase hp, hpzero⟩
    exact ((mem_rim p).mp (hKd ⟨hp, hpd⟩)).1.le
  obtain ⟨ε, hε, hbound⟩ := hf.exists_small_mul_lt_of_pos hg hgn hzero
  let t := min ε (1 / 2)
  have ht : 0 < t := lt_min hε (by norm_num)
  have htε : t ≤ ε := min_le_left _ _
  have htone : t < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
  refine ⟨t, ⟨ht, htone⟩, ?_, thinCollar_subset_halfBall ht htone.le,
    thinCollar_inter_cap htone, isFinitePLBallPair_thinCollar ht⟩
  rintro p ⟨hpK, hpt⟩
  change 0 ≤ p.2 ∧ p.2 ≤ t * roof p.1 at hpt
  by_cases hpzero : p.2 = 0
  · exact hKd ⟨hpK, (mem_disk p).mpr ⟨hbase hpK, hpzero⟩⟩
  · have hpos : 0 < p.2 := lt_of_le_of_ne (hgn p hpK) (Ne.symm hpzero)
    exact ((not_lt_of_ge hpt.2) (hbound t ⟨ht.le, htε⟩ p hpK hpos)).elim

end TriangularRoofModel
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.BoundedRegionBoundaryCollar
section
/-!
# A protected collar of an actual marked ball boundary disk

Normalize the actual exterior ball with its exposed disk as the
flat boundary piece, build a uniformly thin protected collar,
and transport its ball and boundary disks through the same
finite PL inverse chart. See Hudson 1969, Lemma 2.14,
pp. 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry TriangularRoofModel

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- A marked disk in the boundary of a certified finite PL
three-ball has a tapered ball collar avoiding a given finite
polyhedron off its rim. The complementary boundary disk is
also avoided off the rim. The actual ball and disks retain
their exact finite PL pair certificates. See Hudson pp. 60--61
and M76 derivation 247. -/
theorem IsFinitePLBallPair.exists_protected_boundary_collar
    {B b d q : Set X} (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (b ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (hKB : K.space ⊆ B) (hKb : K.space ∩ b ⊆ q) :
    ∃ C e : Set X, C ⊆ B ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (b ∪ e) ∧
      IsFinitePLBallPair (ℝ × ℝ) e q ∧ b ∩ e = q ∧
      C ∩ d = q ∧ C ∩ K.space ⊆ q := by
  have hB' : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (d ∪ b) := by
    simpa only [union_comm] using hB
  have hdb : d ∩ b = q := (inter_comm _ _).trans hbd
  have hmodel := isFinitePLBallPair_halfBall (h := 1) (Or.inl rfl)
  obtain ⟨eb, heb, hebq⟩ := hb.exists_homeomorph isFinitePLBallPair_disk
  obtain ⟨H, hH, _, hHd, hHb⟩ := hB'.exists_extension_of_boundary_piece hmodel
    hd (isFinitePLBallPair_cap 1) hdb (cap_inter_disk one_ne_zero) eb heb hebq
  obtain ⟨f, hf, hfv⟩ := hH
  obtain ⟨g, hg, hgv⟩ := (show H.IsFinitePL from ⟨f, hf, hfv⟩).symm
  have hfinj : InjOn f B := by
    intro x hx y hy hxy
    have h : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hfv ⟨x, hx⟩).trans (hxy.trans (hfv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective h)
  have hginj : InjOn g (halfBall 1) := by
    intro x hx y hy hxy
    have h : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hgv ⟨x, hx⟩).trans (hxy.trans (hgv ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.symm.injective h)
  have hfg (p : (ℝ × ℝ) × ℝ) (hp : p ∈ halfBall 1) : f (g p) = p := by
    rw [← hgv ⟨p, hp⟩, ← hfv, H.apply_symm_apply]
  have hgf (x : X) (hx : x ∈ B) : g (f x) = x := by
    rw [← hfv ⟨x, hx⟩, ← hgv, H.symm_apply_apply]
  have himage (s : Set X) (t : Set ((ℝ × ℝ) × ℝ)) (hs : s ⊆ B)
      (ht : t ⊆ halfBall 1)
      (hmem : ∀ x : B, (x : X) ∈ s ↔ (H x : (ℝ × ℝ) × ℝ) ∈ t) :
      g '' t = s := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hm := (hmem (H.symm ⟨p, ht hp⟩)).mpr (by
        simpa only [H.apply_symm_apply] using hp)
      rwa [hgv] at hm
    · intro hx
      refine ⟨f x, ?_, hgf x (hs hx)⟩
      rw [← hfv ⟨x, hs hx⟩]
      exact (hmem ⟨x, hs hx⟩).mp hx
  have hgb : g '' disk = b := himage b disk
    (fun _ hx => hB.1 (Or.inl hx)) (fun _ hx => hmodel.1 (Or.inr hx)) hHb
  have hgd : g '' cap 1 = d := himage d (cap 1)
    (fun _ hx => hB.1 (Or.inr hx)) (fun _ hx => hmodel.1 (Or.inl hx)) hHd
  have hgr : g '' rim = q := by
    rw [← cap_inter_disk one_ne_zero,
      image_inter_on (fun x hx y hy hxy =>
        hginj (hmodel.1 (Or.inr hx)) (hmodel.1 (Or.inl hy)) hxy), hgd, hgb, hdb]
  obtain ⟨L, hL, hLK, hLf⟩ := hf.restrict K hK hKB
  have hLinj : InjOn f L.space := hfinj.mono (hLK.subset.trans hKB)
  let Q := hLf.embeddedImage hLinj
  have hQ : Q.faces.Finite := hLf.embeddedImage_finite hLinj hL
  have hQs : Q.space = f '' K.space := by
    rw [hLf.embeddedImage_space, hLK]
  have hQh : Q.space ⊆ halfBall 1 := by
    rw [hQs]
    rintro _ ⟨x, hx, rfl⟩
    rw [← hfv ⟨x, hKB hx⟩]
    exact (H ⟨x, hKB hx⟩).property
  have hQd : Q.space ∩ disk ⊆ rim := by
    rintro p ⟨hpQ, hpd⟩
    obtain ⟨x, hx, rfl⟩ := hQs.subset hpQ
    have hxb : x ∈ b := (hHb ⟨x, hKB hx⟩).mpr (by rwa [hfv])
    have hxd : x ∈ d := hd.1 (hKb ⟨hx, hxb⟩)
    have hxcap : f x ∈ cap 1 := by
      rw [← hfv ⟨x, hKB hx⟩]
      exact (hHd ⟨x, hKB hx⟩).mp hxd
    exact (cap_inter_disk one_ne_zero).subset ⟨hxcap, hpd⟩
  obtain ⟨t, ht, havoid, hthin, hcap, hball⟩ :=
    exists_thinCollar_avoiding_polyhedron Q hQ hQh hQd
  have hcapt : cap t ⊆ halfBall 1 := fun _ hx => hthin (hball.1 (Or.inl hx))
  let C := g '' thinCollar t
  let e := g '' cap t
  have hCB : C ⊆ B := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hgv ⟨p, hthin hp⟩]
    exact (H.symm ⟨p, hthin hp⟩).property
  have hCball : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) C (b ∪ e) := by
    have hh := hball.image_of_subset hg hthin hginj
    rw [image_union, hgb, union_comm] at hh
    exact hh
  have heball : IsFinitePLBallPair (ℝ × ℝ) e q := by
    have hh := (isFinitePLBallPair_cap t).image_of_subset hg hcapt hginj
    rwa [hgr] at hh
  have hbe : b ∩ e = q := by
    change b ∩ (g '' cap t) = q
    rw [← hgb, ← image_inter_on (fun x hx y hy hxy =>
      hginj (hcapt hx) (hmodel.1 (Or.inr hy)) hxy),
      inter_comm disk (cap t), cap_inter_disk ht.1.ne', hgr]
  have hCd : C ∩ d = q := by
    change (g '' thinCollar t) ∩ d = q
    rw [← hgd, ← image_inter_on (fun x hx y hy hxy =>
      hginj (hmodel.1 (Or.inl hx)) (hthin hy) hxy), hcap, hgr]
  refine ⟨C, e, hCB, hCball, heball, hbe, hCd, ?_⟩
  rintro x ⟨⟨p, hp, rfl⟩, hpK⟩
  have hpQ : p ∈ Q.space := hQs.symm.subset ⟨g p, hpK, hfg p (hthin hp)⟩
  exact hgr.subset ⟨p, havoid ⟨hpQ, hp⟩, rfl⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Products.BoundedRegionCylinderProtection
section
/-!
# A finite protected carrier outside the spherical top face

The bottom and side faces of a closed convex polyhedral cylinder
form exactly the complement of its open top-face chart. Finite
frontier, product and union triangulations give an actual finite
protected polyhedron for the collar construction.
See Hudson 1969, pp. 12--19, Lemma 2.14, pp. 60--61 and
M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [TopologicalSpace E]

/-- The bottom and side faces are exactly the part of a
closed cylinder frontier outside the interior top-face chart.
See Hudson pp. 60--61 and M76 derivation 247. -/
theorem cylinder_frontier_sdiff_top_interior {D : Set E} (hD : IsClosed D) :
    frontier (D ×ˢ Icc (-1 : ℝ) 1) \ interior D ×ˢ {1} =
      (D ×ˢ {-1}) ∪ (frontier D ×ˢ Icc (-1 : ℝ) 1) := by
  rw [frontier_prod_eq, hD.closure_eq, isClosed_Icc.closure_eq,
    frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  ext p
  constructor
  · rintro ⟨hp, hpnot⟩
    rcases hp with ⟨hpD, hpt⟩ | hpside
    · have hpt' : p.2 = -1 ∨ p.2 = 1 := by
        simpa only [mem_insert_iff, mem_singleton_iff] using hpt
      rcases hpt' with ht | ht
      · exact Or.inl ⟨hpD, ht⟩
      · exact Or.inr ⟨⟨subset_closure hpD, fun hi => hpnot ⟨hi, ht⟩⟩,
          by rw [ht]; constructor <;> norm_num⟩
    · exact Or.inr hpside
  · intro hp
    rcases hp with ⟨hpD, hpt⟩ | hpside
    · have ht : p.2 = -1 := hpt
      refine ⟨Or.inl ⟨hpD, ?_⟩, ?_⟩
      · simp only [ht, mem_insert_iff, mem_singleton_iff, true_or]
      · intro hi
        have htop : p.2 = 1 := hi.2
        linarith
    · exact ⟨Or.inr hpside, fun hi => hpside.1.2 hi.1⟩

end Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The complement of the open top-face chart in a compact
convex polyhedral cylinder frontier has an actual finite
triangulation. See Hudson pp. 12--19, 60--61 and derivation 247. -/
theorem exists_finite_triangulation_cylinder_nonTop
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {D : Set E} (hD : IsCompact D) (hcv : Convex ℝ D)
    (hne : (interior D).Nonempty) (hKD : K.space = D) :
    ∃ L : SimplicialComplex ℝ (E × ℝ), L.faces.Finite ∧
      L.space = frontier (D ×ˢ Icc (-1 : ℝ) 1) \ interior D ×ˢ {1} := by
  let a : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E (-1))
  have ha : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have hKa := K.affineOnFaces_affine a
  let B := hKa.embeddedImage ha.injOn
  have hB : B.faces.Finite := hKa.embeddedImage_finite ha.injOn hK
  have hBD : B.space = D ×ˢ {(-1 : ℝ)} := by
    rw [hKa.embeddedImage_space, hKD]
    exact (prod_singleton (s := D) (b := (-1 : ℝ))).symm
  let J := K.frontierSubcomplex D
  have hJ : J.faces.Finite := K.frontierSubcomplex_finite D hK
  have hJD : J.space = frontier D := K.frontierSubcomplex_space hD.isClosed hcv hne hKD
  have hinterval := isFinitePLBallPair_Icc (by norm_num : (-1 : ℝ) < 1)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨R, hR, hRI, _⟩, _⟩, _⟩ := hinterval
  obtain ⟨C, hC, hCs, _⟩ := J.exists_finite_triangulation_prod R hJ hR
  rw [hJD, hRI] at hCs
  obtain ⟨L, hL, hLs⟩ := B.exists_finite_triangulation_union C hB hC
  refine ⟨L, hL, ?_⟩
  rw [hLs, hBD, hCs, cylinder_frontier_sdiff_top_interior hD.isClosed]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionProtectedExcision
section
/-!
# Spherical ball excision with a collar in the top-face chart

Protect the outer exterior together with the bottom and sides
of the polyhedral cylinder. The actual collar then lies in the
top-face chart even when the ball being excised from extends
over the remaining sphere. See Alexander 1924, p. 7,
Hudson 1969, Lemma 2.14, pp. 60--61 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Two certified spherical ball decompositions construct
the complementary excision ball whenever the inner ball lies
in the top-face chart. The outer ball may extend across the
entire spherical carrier. The chart containment of the collar
is obtained by protecting an actual finite polyhedron.
See Alexander p. 7, Hudson pp. 60--61 and derivation 247. -/
theorem IsFinitePLBallPair.excision_of_spherical_balls_in_top_face
    {B O s I b c d q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hI : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) I (b ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hsB : s ⊆ B) (hOI : O ⊆ I)
    (hsI : s ∩ I = b ∪ d) (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d)
    (hcover : B ∪ O = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hinner : s ∪ I = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hstop : s ⊆ interior D ×ˢ {(1 : ℝ)})
    (K : SimplicialComplex ℝ X) (hK : K.faces.Finite)
    (hD : IsCompact D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  let T := interior D ×ˢ {(1 : ℝ)}
  obtain ⟨J, hJ, hJs⟩ := K.exists_finite_triangulation_cylinder_nonTop
    hK hD hcv hne hKD
  have hJI : J.space ⊆ I := by
    intro x hxJ
    have hx := hJs.subset hxJ
    exact (hinner.symm.subset hx.1).resolve_left (fun hxs => hx.2 (hstop hxs))
  have hOcopy := hO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨L, hL, hLO, _⟩, _⟩, _⟩ := hOcopy
  obtain ⟨Q, hQ, hQs⟩ := L.exists_finite_triangulation_union J hL hJ
  have hQI : Q.space ⊆ I := by
    rw [hQs, hLO]
    exact union_subset hOI hJI
  have hQb : Q.space ∩ b ⊆ q := by
    rintro x ⟨hxQ, hxb⟩
    rcases hQs.subset hxQ with hxL | hxJ
    · have hxd : x ∈ d := hsO.subset ⟨hs.1 (Or.inl hxb), hLO.subset hxL⟩
      exact hbd.subset ⟨hxb, hxd⟩
    · exact ((hJs.subset hxJ).2 (hstop (hs.1 (Or.inl hxb)))).elim
  obtain ⟨C, e, hCI, hC, he, hbe, hCd, hCQ⟩ :=
    hI.exists_protected_boundary_collar hb hd hbd Q hQ hQI hQb
  have hCO : C ∩ O ⊆ q := by
    rintro x ⟨hxC, hxO⟩
    exact hCQ ⟨hxC, hQs.symm.subset (Or.inl (hLO.symm.subset hxO))⟩
  have hCJ : C ∩ J.space ⊆ q := by
    rintro x ⟨hxC, hxJ⟩
    exact hCQ ⟨hxC, hQs.symm.subset (Or.inr hxJ)⟩
  have hqB : q ⊆ B := fun _ hx => hsB (hs.1 (Or.inl (hb.1 hx)))
  have hqT : q ⊆ T := fun _ hx => hstop (hs.1 (Or.inl (hb.1 hx)))
  have hCS : C ⊆ S := hCI.trans (subset_union_right.trans hinner.subset)
  have hCB : C ⊆ B := by
    intro x hxC
    rcases hcover.symm.subset (hCS hxC) with hxB | hxO
    · exact hxB
    · exact hqB (hCO ⟨hxC, hxO⟩)
  have hCT : C ⊆ T := by
    intro x hxC
    by_contra hxT
    have hxJ : x ∈ J.space := hJs.symm.subset ⟨hCS hxC, hxT⟩
    exact hxT (hqT (hCJ ⟨hxC, hxJ⟩))
  have hsC : s ∩ C = b := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hxC⟩
      rcases hsI.subset ⟨hxs, hCI hxC⟩ with hxb | hxd
      · exact hxb
      · exact hb.1 (hCd.subset ⟨hxC, hxd⟩)
    · intro x hxb
      exact ⟨hs.1 (Or.inl hxb), hC.1 (Or.inl hxb)⟩
  exact hB.excision_of_spherical_boundary_collar hdim hO hs hC hb hc hd he
    hbd hbe hcd hsC hsB hCB hBO hsO hCO
    (subset_union_left.trans hcover.subset)
    (subset_union_right.trans hcover.subset) (union_subset hstop hCT)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalPartition
section
/-!
# Actual spherical covering and boundary intersections

An open region and its top-face closure determine a spherical
cover whose overlap is exactly the embedded frontier. These
identities instantiate the ball-pair collar constructions.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- A region's top-face closure and its spherical exterior
cover the entire cylinder frontier. See Alexander p. 7
and M76 derivation 247. -/
theorem top_face_union_cylinderExterior {U D : Set X} (hUD : closure U ⊆ D) :
    (closure U ×ˢ {(1 : ℝ)}) ∪
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) := by
  apply Subset.antisymm
    (union_subset (prod_singleton_one_subset_frontier_cylinder hUD) sdiff_subset)
  intro x hx
  by_cases hxU : x ∈ U ×ˢ {(1 : ℝ)}
  · exact Or.inl ⟨subset_closure hxU.1, hxU.2⟩
  · exact Or.inr ⟨hx, hxU⟩

/-- The actual overlap of a top-face region closure and its
spherical exterior is its entire embedded frontier.
See Alexander p. 7 and M76 derivation 247. -/
theorem top_face_inter_cylinderExterior {U D : Set X}
    (hU : IsOpen U) (hUD : closure U ⊆ D) :
    (closure U ×ˢ {(1 : ℝ)}) ∩
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) =
      frontier U ×ˢ {1} := by
  have hUS := prod_singleton_one_subset_frontier_cylinder hUD
  rw [show frontier U = closure U \ U from by rw [frontier, hU.interior_eq]]
  ext x
  constructor
  · rintro ⟨hxU, _, hxnot⟩
    exact ⟨⟨hxU.1, fun hx => hxnot ⟨hx, hxU.2⟩⟩, hxU.2⟩
  · rintro ⟨⟨hxU, hxnot⟩, hxone⟩
    exact ⟨⟨hxU, hxone⟩, hUS ⟨hxU, hxone⟩, fun hx => hxnot hx.1⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionExteriorExcision
section
/-!
# The exterior ball in the attachment case of Alexander surgery

When the two bounded capped balls meet exactly in the cap,
excise the second ball from the first one's certified spherical
exterior. Protecting the cylinder's bottom and sides supplies
the actual top-face collar used in the compression.
See Alexander 1924, p. 7, Hudson 1969, Lemma 2.14, pp. 60--61
and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The exact-cap attachment alternative constructs the
other spherical ball by excising the second bounded ball
from the first spherical exterior. The collar is constructed
inside the top-face chart. See Alexander p. 7,
Hudson pp. 60--61 and M76 derivation 247. -/
theorem alexander_attached_spherical_exterior_ball {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hinter : closure U ∩ closure V = d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : IsCompact D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (closure ((frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) \
        closure V ×ˢ {1})) ((b ∪ c) ×ˢ {1}) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have hUD' : closure U ⊆ D := hUD.trans interior_subset
  have hVD' : closure V ⊆ D := hVD.trans interior_subset
  have hUout : closure U ⊆ Vᶜ := by
    intro x hxU hxV
    have hxd : x ∈ d := hinter.subset ⟨hxU, subset_closure hxV⟩
    have hxf : x ∈ frontier V := hVf.symm.subset (Or.inr hxd)
    exact hxf.2 (hV.interior_eq.symm ▸ hxV)
  have hVout : closure V ⊆ Uᶜ := by
    intro x hxV hxU
    have hxd : x ∈ d := hinter.subset ⟨subset_closure hxU, hxV⟩
    have hxf : x ∈ frontier U := hUf.symm.subset (Or.inr hxd)
    exact hxf.2 (hU.interior_eq.symm ▸ hxU)
  have hsB : closure V ×ˢ {(1 : ℝ)} ⊆ S \ U ×ˢ {1} := by
    rintro x ⟨hxV, hxone⟩
    exact ⟨prod_singleton_one_subset_frontier_cylinder hVD' ⟨hxV, hxone⟩,
      fun hx => hVout hxV hx.1⟩
  have hOI : closure U ×ˢ {(1 : ℝ)} ⊆ S \ V ×ˢ {1} := by
    rintro x ⟨hxU, hxone⟩
    exact ⟨prod_singleton_one_subset_frontier_cylinder hUD' ⟨hxU, hxone⟩,
      fun hx => hUout hxU hx.1⟩
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVB.prod_singleton (1 : ℝ)
  have hUi := hUE
  have hVi := hVE
  rw [union_prod] at hUb hVb hUi hVi
  have hbd' : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hbd]
  have hcd' : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hcd]
  have hsi : (closure V ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) =
      (c ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [top_face_inter_cylinderExterior hV hVD', hVf, union_prod]
  have hbo : (S \ U ×ˢ {(1 : ℝ)}) ∩ (closure U ×ˢ {1}) =
      (b ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [inter_comm, top_face_inter_cylinderExterior hU hUD', hUf, union_prod]
  have hso : (closure V ×ˢ {(1 : ℝ)}) ∩ (closure U ×ˢ {1}) = d ×ˢ {1} := by
    rw [← inter_prod, inter_comm, hinter]
  have hcover : (S \ U ×ˢ {(1 : ℝ)}) ∪ (closure U ×ˢ {1}) = S := by
    rw [union_comm]
    exact top_face_union_cylinderExterior hUD'
  have hinner : (closure V ×ˢ {(1 : ℝ)}) ∪ (S \ V ×ˢ {1}) = S :=
    top_face_union_cylinderExterior hVD'
  have hball := hUi.excision_of_spherical_balls_in_top_face hdim hUb hVb hVi
    (hc.prod_singleton (1 : ℝ)) (hb.prod_singleton (1 : ℝ))
    (hd.prod_singleton (1 : ℝ)) hcd' hbd' hsB hOI hsi hbo hso hcover hinner
    (prod_mono hVD Subset.rfl) K hK hD hcv hne hKD
  simpa only [union_prod, union_comm] using hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Spheres.BoundedRegionSphericalComplement
section
/-!
# The literal spherical exterior after attachment

Relative top-face interior and elementary closure identities
identify the actual exterior of the attached open region.
No separation theorem for arbitrary spheres is used here.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- Relative interior in the cylinder frontier agrees with
ordinary interior under its top-face chart. The whole set
must lie over the base interior. See derivation 247. -/
theorem interior_preimage_top_face {A D : Set X} (hAD : A ⊆ interior D) :
    interior ((Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
      (A ×ˢ {1})) =
      (Subtype.val : frontier (D ×ˢ Icc (-1 : ℝ) 1) → X × ℝ) ⁻¹'
        (interior A ×ˢ {1}) := by
  apply Subset.antisymm
  · intro p hp
    have hps := interior_subset hp
    change (p : X × ℝ) ∈ A ×ˢ {(1 : ℝ)} at hps
    obtain ⟨v, hvA, hv, hpv⟩ := mem_interior.mp hp
    obtain ⟨O, hO, hOv⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hv
    let f : X → X × ℝ := fun x => (x, 1)
    let T : Set X := f ⁻¹' O ∩ interior D
    have hf : Continuous f := continuous_id.prodMk continuous_const
    have hT : IsOpen T := (hO.preimage hf).inter isOpen_interior
    have hTA : T ⊆ A := by
      intro x hx
      let y : frontier (D ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨(x, 1), prod_singleton_one_subset_frontier_cylinder
          (Subset.rfl : D ⊆ D) ⟨interior_subset hx.2, rfl⟩⟩
      have hyv : y ∈ v := hOv.subset hx.1
      exact (hvA hyv).1
    have hpO : (p : X × ℝ) ∈ O := hOv.symm.subset hpv
    have hfp : f (p : X × ℝ).1 = (p : X × ℝ) := Prod.ext rfl hps.2.symm
    exact ⟨interior_maximal hTA hT ⟨hfp.symm ▸ hpO, hAD hps.1⟩, hps.2⟩
  · exact interior_maximal
      (preimage_mono (prod_mono interior_subset Subset.rfl))
      (isOpen_preimage_top_face isOpen_interior (interior_subset.trans hAD))

/-- Removing a closed set preserves density of the interior
of a regular closed carrier. See Alexander p. 7 and
M76 derivation 247. -/
theorem closure_sdiff_eq_closure_interior_sdiff {B s : Set X}
    (hB : closure (interior B) = B) (hs : IsClosed s) :
    closure (B \ s) = closure (interior B \ s) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    intro x hx
    change x ∈ closure (interior B ∩ sᶜ)
    exact hs.isOpen_compl.closure_inter ⟨hB.symm ▸ hx.1, hx.2⟩
  · exact closure_mono (fun _ hx => ⟨interior_subset hx.1, hx.2⟩)

/-- The closed remainder of a regular open complement has
the expected complementary interior expression.
See Alexander p. 7 and M76 derivation 247. -/
theorem closure_compl_sdiff_of_interior_closure_eq {u v : Set X}
    (hu : interior (closure u) = u) (hv : IsClosed v) :
    closure (uᶜ \ v) = (interior (closure u ∪ v))ᶜ := by
  have hreg : closure (interior uᶜ) = uᶜ := by
    rw [interior_compl, closure_compl, hu]
  rw [closure_sdiff_eq_closure_interior_sdiff hreg hv, interior_compl,
    sdiff_eq, ← compl_union, closure_compl]

/-- The exact excision carrier in a spherical cylinder is
the literal exterior of the interior of the two closed regions'
union. Regular openness of the first region is explicit.
See Alexander p. 7 and M76 derivation 247. -/
theorem closure_cylinderExterior_sdiff_top_face {U V D : Set X}
    (hU : interior (closure U) = U)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D) :
    closure ((frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) \
      closure V ×ˢ {1}) =
      frontier (D ×ˢ Icc (-1 : ℝ) 1) \
        interior (closure U ∪ closure V) ×ˢ {1} := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  let a : S → X × ℝ := Subtype.val
  let u : Set S := a ⁻¹' (U ×ˢ {1})
  let v : Set S := a ⁻¹' (closure V ×ˢ {1})
  have hucl : closure u = a ⁻¹' (closure U ×ˢ {1}) :=
    closure_preimage_top_face ((subset_closure.trans hUD).trans interior_subset)
  have hu : interior (closure u) = u := by
    rw [hucl, interior_preimage_top_face hUD, hU]
  have hv : IsClosed v := (isClosed_closure.prod isClosed_singleton).preimage
    continuous_subtype_val
  have hUnion : closure u ∪ v = a ⁻¹' ((closure U ∪ closure V) ×ˢ {1}) := by
    rw [hucl, union_prod, preimage_union]
  have hcomp := closure_compl_sdiff_of_interior_closure_eq hu hv
  rw [hUnion, interior_preimage_top_face (union_subset hUD hVD)] at hcomp
  have hraw : a '' (uᶜ \ v) = (S \ U ×ˢ {1}) \ closure V ×ˢ {1} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p.property, hp.1⟩, hp.2⟩
    · rintro ⟨⟨hxS, hxU⟩, hxV⟩
      exact ⟨⟨x, hxS⟩, ⟨hxU, hxV⟩, rfl⟩
  calc
    closure ((S \ U ×ˢ {1}) \ closure V ×ˢ {1}) = closure (a '' (uᶜ \ v)) :=
      congrArg closure hraw.symm
    _ = a '' closure (uᶜ \ v) := isClosed_frontier.isClosedEmbedding_subtypeVal.closure_image_eq _
    _ = S \ interior (closure U ∪ closure V) ×ˢ {1} := by
      rw [hcomp]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.property, hp⟩
      · rintro ⟨hxS, hx⟩
        exact ⟨⟨x, hxS⟩, hx, rfl⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Regions.AlexanderRegionOpenAttachment
section
/-!
# The actual open region in Alexander ball attachment

Attach the two bounded balls along the actual cap. The
interior of their union and its literal spherical exterior
have the constructed finite PL ball certificates with the
same original sphere as boundary. See Alexander 1924, p. 7
and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In the exact-cap alternative, attachment and protected
excision certify both sides of the same actual connected open
region. No new choice of complementary region is introduced.
See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_attached_open_region_balls {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V)
    (hUD : closure U ⊆ interior D) (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hinter : closure U ∩ closure V = d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1}))
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hD : IsCompact D) (hcv : Convex ℝ D) (hne : (interior D).Nonempty)
    (hKD : K.space = D) :
    IsConnected (interior (closure U ∪ closure V)) ∧
      frontier (interior (closure U ∪ closure V)) = b ∪ c ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
        (closure (interior (closure U ∪ closure V))) (b ∪ c) ∧
      IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
        (frontier (D ×ˢ Icc (-1 : ℝ) 1) \
          interior (closure U ∪ closure V) ×ˢ {1}) ((b ∪ c) ×ˢ {1}) := by
  have hmodel : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    simp [Module.finrank_prod, hdim]
  have hR := hUB.union_of_ball_disk_attachment hVB hb hc hd hbd hcd hinter
  have hO := alexander_attached_spherical_exterior_ball hdim hb hc hd hbd hcd
    hU hV hUD hVD hUf hVf hinter hUB hVB hUE hVE K hK hD hcv hne hKD
  have hUreg : interior (closure U) = U := by
    rw [hUB.interior_eq_sdiff_of_finrank_eq hmodel, ← hUf,
      closure_sdiff_frontier, hU.interior_eq]
  rw [closure_cylinderExterior_sdiff_top_face hUreg hUD hVD] at hO
  exact ⟨hR.isConnected_interior_of_finrank_eq hmodel,
    hR.frontier_interior_of_finrank_eq hmodel,
    (hR.closure_interior_of_finrank_eq hmodel).symm ▸ hR, hO⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.BoundedRegionNestedExcision
section
/-!
# Complementary ball from nested certified spherical regions

Protect the entire outer exterior while taking a boundary collar
inside the inner exterior. Spherical covering forces this collar
into the outer ball. The resulting exact incidences feed the
finite PL compression and excision construction.
See Alexander 1924, p. 7, Hudson 1969, Lemma 2.14, pp. 60--61
and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Both sides of two nested capped spheres construct the
remaining finite PL ball by an actual protected collar and
compression. The collar and all its incidence equations are
derived from the certified sides. See Alexander p. 7,
Hudson pp. 60--61 and M76 derivation 247. -/
theorem IsFinitePLBallPair.excision_of_nested_spherical_balls
    {B O s I b c d q : Set (X × ℝ)} {D : Set X}
    (hdim : Module.finrank ℝ X = 3)
    (hB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) B (c ∪ d))
    (hO : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) O (c ∪ d))
    (hs : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) s (b ∪ d))
    (hI : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) I (b ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hsB : s ⊆ B) (hOI : O ⊆ I)
    (hsI : s ∩ I = b ∪ d) (hBO : B ∩ O = c ∪ d) (hsO : s ∩ O = d)
    (hcover : B ∪ O = frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hIsphere : I ⊆ frontier (D ×ˢ Icc (-1 : ℝ) 1))
    (hBtop : B ⊆ interior D ×ˢ {(1 : ℝ)}) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure (B \ s)) (b ∪ c) := by
  have hOcopy := hO
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKO, _⟩, _⟩, _⟩ := hOcopy
  have hKI : K.space ⊆ I := hKO.subset.trans hOI
  have hKb : K.space ∩ b ⊆ q := by
    rintro x ⟨hxK, hxb⟩
    have hxd : x ∈ d := hsO.subset ⟨hs.1 (Or.inl hxb), hKO.subset hxK⟩
    exact hbd.subset ⟨hxb, hxd⟩
  obtain ⟨C, e, hCI, hC, he, hbe, hCd, hCK⟩ :=
    hI.exists_protected_boundary_collar hb hd hbd K hK hKI hKb
  have hCO : C ∩ O ⊆ q := by
    simpa only [hKO] using hCK
  have hqB : q ⊆ B := fun _ hx => hsB (hs.1 (Or.inl (hb.1 hx)))
  have hCB : C ⊆ B := by
    intro x hxC
    rcases hcover.symm.subset (hIsphere (hCI hxC)) with hxB | hxO
    · exact hxB
    · exact hqB (hCO ⟨hxC, hxO⟩)
  have hsC : s ∩ C = b := by
    apply Subset.antisymm
    · rintro x ⟨hxs, hxC⟩
      rcases hsI.subset ⟨hxs, hCI hxC⟩ with hxb | hxd
      · exact hxb
      · exact hb.1 (hCd.subset ⟨hxC, hxd⟩)
    · intro x hxb
      exact ⟨hs.1 (Or.inl hxb), hC.1 (Or.inl hxb)⟩
  exact hB.excision_of_spherical_boundary_collar hdim hO hs hC hb hc hd he
    hbd hbe hcd hsC hsB hCB hBO hsO hCO
    (subset_union_left.trans hcover.subset)
    (subset_union_right.trans hcover.subset)
    ((union_subset hsB hCB).trans hBtop)

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Spheres.AlexanderRegionSphericalAttachment
section
/-!
# The nested attachment in a polyhedral spherical carrier

Lift the inner bounded region to the top face and attach it to
the outer capped sphere's compact complementary ball. The actual
region topology supplies the exact cap intersection. This proves
the ball assertion for the chosen spherical side.
See Alexander 1924, p. 7 and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In a nested configuration, the inner bounded ball and the
outer capped sphere's compactified complementary ball attach to
give a ball bounded by the original sphere in the same spherical
carrier. The overlap is derived, not an extra ball-incidence
hypothesis. See Alexander p. 7 and M76 derivation 247. -/
theorem alexander_nested_spherical_ball_attachment {b c d q U V C : Set E}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hV : IsOpen V) (hUV : U ⊆ V) (hUC : closure U ⊆ C)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      ((closure U ×ˢ {(1 : ℝ)}) ∪
        (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1})) ((b ∪ c) ×ˢ {1}) := by
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVE
  rw [union_prod] at hUb hVb
  have hbd' : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    ext x
    have hx := Set.ext_iff.mp hbd x.1
    simp only [mem_inter_iff, mem_prod] at *
    tauto
  have hcd' : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    ext x
    have hx := Set.ext_iff.mp hcd x.1
    simp only [mem_inter_iff, mem_prod] at *
    tauto
  have hinter := alexander_nested_region_inter_cylinderExterior
    hV hUV hUC hUf hVf hbc hd.1
  have hball := hUb.union_of_ball_disk_attachment hVb (hb.prod_singleton (1 : ℝ))
    (hc.prod_singleton (1 : ℝ)) (hd.prod_singleton (1 : ℝ)) hbd' hcd' hinter
  simpa only [union_prod] using hball

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Spheres.AlexanderRegionSphericalExcision
section
/-!
# The second ball in nested Alexander surgery

The actual open regions determine their top-face balls and
spherical exteriors. Their covering and cap incidences supply
the protected-collar excision theorem, yielding the closed
region between the nested capped spheres with its exact boundary.
See Alexander 1924, p. 7, Hudson 1969, Lemma 2.14, pp. 60--61
and M76 derivation 247.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In the nested alternative, the four inductive ball
certificates construct the region between the actual capped
spheres as a finite PL ball. All covering and intersection
conditions of collar excision follow from the given open
regions and their exact frontiers. See Alexander p. 7,
Hudson pp. 60--61 and M76 derivation 247. -/
theorem alexander_nested_spherical_ball_excision {b c d q U V D : Set E}
    (hdim : Module.finrank ℝ E = 3)
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q)
    (hc : IsFinitePLBallPair (ℝ × ℝ) c q)
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hVD : closure V ⊆ interior D)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d)
    (hUB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure U) (b ∪ d))
    (hVB : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (closure V) (c ∪ d))
    (hUE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((b ∪ d) ×ˢ {1}))
    (hVE : IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (frontier (D ×ˢ Icc (-1 : ℝ) 1) \ V ×ˢ {1}) ((c ∪ d) ×ˢ {1})) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ)
      (closure (closure V \ closure U) ×ˢ {(1 : ℝ)}) ((b ∪ c) ×ˢ {1}) := by
  let S := frontier (D ×ˢ Icc (-1 : ℝ) 1)
  have hUD : closure U ⊆ D := (closure_mono hUV).trans (hVD.trans interior_subset)
  have hVD' : closure V ⊆ D := hVD.trans interior_subset
  have hUb := hUB.prod_singleton (1 : ℝ)
  have hVb := hVB.prod_singleton (1 : ℝ)
  have hUi := hUE
  have hVo := hVE
  rw [union_prod] at hUb hVb hUi hVo
  have hbd' : (b ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hbd]
  have hcd' : (c ×ˢ {(1 : ℝ)}) ∩ (d ×ˢ {1}) = q ×ˢ {1} := by
    rw [← inter_prod, hcd]
  have hsi : (closure U ×ˢ {(1 : ℝ)}) ∩ (S \ U ×ˢ {1}) =
      (b ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [top_face_inter_cylinderExterior hU hUD, hUf, union_prod]
  have hbo : (closure V ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) =
      (c ×ˢ {1}) ∪ (d ×ˢ {1}) := by
    rw [top_face_inter_cylinderExterior hV hVD', hVf, union_prod]
  have hso : (closure U ×ˢ {(1 : ℝ)}) ∩ (S \ V ×ˢ {1}) = d ×ˢ {1} :=
    alexander_nested_region_inter_cylinderExterior hV hUV hUD hUf hVf hbc hd.1
  have hcover : (closure V ×ˢ {(1 : ℝ)}) ∪ (S \ V ×ˢ {1}) = S :=
    top_face_union_cylinderExterior hVD'
  have hball := hVb.excision_of_nested_spherical_balls hdim hVo hUb hUi
    (hb.prod_singleton (1 : ℝ)) (hc.prod_singleton (1 : ℝ))
    (hd.prod_singleton (1 : ℝ)) hbd' hcd'
    (prod_mono (closure_mono hUV) Subset.rfl)
    (sdiff_subset_sdiff_right (prod_mono hUV Subset.rfl)) hsi hbo hso
    hcover sdiff_subset (prod_mono hVD Subset.rfl)
  have hdiff : (closure V ×ˢ {(1 : ℝ)}) \ (closure U ×ˢ {1}) =
      (closure V \ closure U) ×ˢ {1} := by
    ext x
    simp only [mem_sdiff, mem_prod]
    tauto
  rw [hdiff, closure_prod_eq, isClosed_singleton.closure_eq] at hball
  simpa only [union_prod] using hball

end Set
end
