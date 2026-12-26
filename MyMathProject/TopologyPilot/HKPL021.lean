-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import MyMathProject.TopologyPilot.HKPL002
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL019

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexFiniteAffineCover
section
/-!
# Convex sets covered by finitely many affine subspaces

In the actual affine span, a nonempty convex set has nonempty
interior. Finitely many proper affine subspaces cannot cover
that interior. This supplies the section-dimension argument
in Alexander 1924, pp. 6--8 and M76 derivation 269.
-/

set_option autoImplicit false

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite ι]

/-- A nonempty convex set covered by finitely many affine
subspaces lies entirely in one of them. The argument uses
the intrinsic interior in its actual affine span, so no
ambient full-dimensionality is required. See Alexander
pp. 6--8 and M76 derivation 269. -/
theorem Convex.exists_subset_affineSubspace_of_subset_iUnion
    {s : Set E} (hcv : Convex ℝ s) (hne : s.Nonempty)
    (A : ι → AffineSubspace ℝ E) (hcover : s ⊆ ⋃ i, (A i : Set E)) :
    ∃ i, s ⊆ A i := by
  classical
  by_contra h
  have hnot : ∀ i, ¬s ⊆ A i := not_exists.mp h
  obtain ⟨p, hp⟩ := hne
  let W := affineSpan ℝ s
  let p' : W := ⟨p, subset_affineSpan ℝ s hp⟩
  let : Nonempty W := ⟨p'⟩
  let e := (AffineIsometryEquiv.constVSub ℝ p').symm
  let f : W.direction →ᵃ[ℝ] E := W.subtype.comp e.toAffineEquiv.toAffineMap
  let B : ι → AffineSubspace ℝ W.direction := fun i => (A i).comap f
  have hB (i : ι) : B i ≠ ⊤ := by
    intro heq
    apply hnot i
    intro x hx
    let x' : W := ⟨x, subset_affineSpan ℝ s hx⟩
    have hmem : e.symm x' ∈ B i := by
      rw [heq]
      trivial
    change ((e (e.symm x') : W) : E) ∈ A i at hmem
    rw [AffineIsometryEquiv.apply_symm_apply] at hmem
    exact hmem
  have hU : (interior ((↑) ⁻¹' s : Set W)).Nonempty := by
    simpa only [intrinsicInterior, image_nonempty] using
      Set.Nonempty.intrinsicInterior hcv ⟨p, hp⟩
  have hU' : (interior (f ⁻¹' s)).Nonempty := by
    change (interior (e.toHomeomorph ⁻¹' ((↑) ⁻¹' s : Set W))).Nonempty
    rw [← e.toHomeomorph.preimage_interior]
    obtain ⟨x, hx⟩ := hU
    exact ⟨e.symm x, by simpa using hx⟩
  have hdense := AffineSubspace.dense_compl_iUnion B hB
  obtain ⟨x, hx, hxB⟩ := hdense.inter_open_nonempty _ isOpen_interior hU'
  have hxS : x ∈ f ⁻¹' s := interior_subset hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hxS)
  exact hxB (mem_iUnion.mpr ⟨i, hi⟩)
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexCapFlattening
section
/-!
# Flattening a convex boundary cap onto a plane section

Radial vertex interpolation maps the entire far boundary to
the closed section and fixes its rim pointwise. See Hudson 1969,
pp. 12--19, Cairns 1940, pp. 801--802 and M76 derivation 134.
-/

set_option autoImplicit false

open Set NormedSpace

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finitely triangulated convex frontier cap flattens by a
finite PL homeomorphism to its whole plane section. The section
rim is fixed pointwise and is the exact preimage of the original
frontier. See M76 derivation 134. -/
theorem exists_finitePL_frontier_cap_flattening (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (L : E →ₗ[ℝ] ℝ)
    (hspace : K.space = frontier s ∩ {x | 1 ≤ L x}) :
    ∃ e : (frontier s ∩ {x | 1 ≤ L x} : Set E) ≃ₜ (s ∩ {x | L x = 1} : Set E),
      e.IsFinitePL ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 → (e x : E) = x) ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 ↔ (e x : E) ∈ frontier s) := by
  classical
  have hKfront : K.space ⊆ frontier s := hspace.subset.trans inter_subset_left
  have hlin := K.linearIndependent_faces_of_space_subset_frontier hcv hs0 hKfront
  have hinj := (hcv.injOn_normalize_frontier hs0).mono hKfront
  let r : E → ℝ := fun x => (L x)⁻¹
  have hLx (x : E) (hx : x ∈ K.space) : 1 ≤ L x := (hspace ▸ hx).2
  have hr (x : E) (hx : x ∈ K.vertices) : 0 < r x :=
    inv_pos.mpr (zero_lt_one.trans_le (hLx x (K.vertices_subset_space hx)))
  let R := K.radialRescale hlin hinj r hr
  have hvertex (x : E) (hx : x ∈ K.space) : r x • x ∈ s ∩ {y | L y = 1} := by
    have hp : 0 < L x := zero_lt_one.trans_le (hLx x hx)
    have hle : r x ≤ 1 := (inv_le_one₀ hp).mpr (hLx x hx)
    refine ⟨?_, ?_⟩
    · simpa only [smul_zero, zero_add] using hcv (interior_subset hs0)
        (hs.isClosed.frontier_subset (hKfront hx))
        (sub_nonneg.mpr hle) (inv_nonneg.mpr hp.le) (sub_add_cancel 1 (r x))
    · change L ((L x)⁻¹ • x) = 1
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
  have hRsub : R.space ⊆ s ∩ {x | L x = 1} := by
    intro y hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := mem_space_iff.mp hy
    rw [Finset.coe_image] at hyu
    exact convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩
      exact hvertex v (K.subset_space hu hv))
      (hcv.inter ((convex_singleton (1 : ℝ)).linear_preimage L)) hyu
  have hRspace : R.space = s ∩ {x | L x = 1} := by
    apply Subset.antisymm hRsub
    rintro y ⟨hyS, hyL⟩
    have hy0 : y ≠ 0 := by intro he; simp [he] at hyL
    obtain ⟨x, hx, a, ha, hya⟩ := hs.exists_frontier_pos_smul hcv hs0 hyS hy0
    have hprod : a * L x = 1 := by
      simpa only [mem_ofPred_eq, hya, map_smul, smul_eq_mul] using hyL
    have hxp : 0 < L x := (mul_pos_iff.mp (hprod.symm ▸ zero_lt_one)).resolve_right
      (fun h => (not_lt_of_ge ha.1.le) h.1) |>.2
    have hxL : 1 ≤ L x := by nlinarith [mul_le_mul_of_nonneg_right ha.2 hxp.le]
    have hxK : x ∈ K.space := hspace.symm ▸ And.intro hx hxL
    have hxy : NormedSpace.normalize x = NormedSpace.normalize y := by
      rw [hya, normalize_smul_of_pos ha.1]
    have hnorm : NormedSpace.normalize y ∈ NormedSpace.normalize '' R.space := by
      rw [K.normalize_image_radialRescale_space hlin hinj r hr]
      exact ⟨x, hxK, hxy⟩
    obtain ⟨z, hz, hzy⟩ := hnorm
    have heq : z = y := L.injOn_normalize_of_eq_one
      (s := s ∩ {x | L x = 1}) (fun _ hw => hw.2) (hRsub hz) ⟨hyS, hyL⟩ hzy
    exact heq ▸ hz
  obtain ⟨f, _, e, hf, _, hfv, hef, _⟩ :=
    K.exists_radialRescale_homeomorph hK hlin hinj r hr
  have hfix (x : E) (hx : x ∈ K.space) (hxL : L x = 1) : f x = x := by
    obtain ⟨u, hu, hxu⟩ := mem_space_iff.mp hx
    let A : E →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ E 1
    let v := u.filter (fun z => A z = 0)
    have hxv : x ∈ convexHull ℝ (v : Set E) := by
      have hv : (v : Set E) = (u : Set E) ∩ {z | A z = 0} := by
        ext z
        simp only [v, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      rw [hv]
      exact u.mem_convexHull_zero_vertices A
        (fun z hz => sub_nonneg.mpr (hLx z (K.subset_space hu hz))) hxu
        (by change L x - 1 = 0; rw [hxL, sub_self])
    have hvne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxv⟩)
    have hvK := K.down_closed hu (Finset.filter_subset _ _) hvne
    obtain ⟨a, ha⟩ := hf v hvK
    have hav (z : E) (hz : z ∈ v) : a z = z := by
      have hzA := (Finset.mem_filter.mp hz).2
      have hzL : L z = 1 := sub_eq_zero.mp hzA
      rw [← ha (subset_convexHull ℝ _ hz), hfv (K.face_subset_vertices hvK hz)]
      simp only [r, hzL, inv_one, one_smul]
    exact (ha hxv).trans ((AffineMap.eqOn_affineSpan
      (f := a.toAffineMap) (g := AffineMap.id ℝ E) hav) (convexHull_subset_affineSpan _ hxv))
  let G := (Homeomorph.setCongr hspace.symm).trans (e.trans (Homeomorph.setCongr hRspace))
  have he : e.IsFinitePL := ⟨f, ⟨K, hK, rfl, hf⟩, hef⟩
  have hGval (x : (frontier s ∩ {x | 1 ≤ L x} : Set E)) : (G x : E) = f x :=
    hef ⟨x, hspace.symm ▸ x.property⟩
  have hGfix (x : (frontier s ∩ {x | 1 ≤ L x} : Set E)) (hxL : L (x : E) = 1) :
      (G x : E) = x := (hGval x).trans (hfix x (hspace.symm ▸ x.property) hxL)
  refine ⟨G, he.setCongr hspace hRspace, hGfix, fun x => ?_⟩
  constructor
  · intro hx
    rw [hGfix x hx]
    exact x.property.1
  · intro hx
    let z : (frontier s ∩ {x | 1 ≤ L x} : Set E) := ⟨G x, hx, (G x).property.2.ge⟩
    have hGz : G z = G x := Subtype.ext (hGfix z (G x).property.2)
    have hz : (z : E) = x := congrArg Subtype.val (G.injective hGz)
    exact hz ▸ (G x).property.2

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralCapFlattening
section
/-!
# Automatic PL flattening of polyhedral convex caps

The boundary subcomplex and a single halfspace subdivision
supply the exact triangulation required for cap flattening.
See Hudson 1969, pp. 12--19 and M76 derivation 134.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite triangulation of the whole convex body supplies
a rim-fixing finite PL map of its far boundary to any closed
unit plane section. No cap triangulation is assumed.
See M76 derivation 134. -/
theorem exists_finitePL_polyhedral_cap_flattening (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (hspace : K.space = s) (L : E →ₗ[ℝ] ℝ) :
    ∃ e : (frontier s ∩ {x | 1 ≤ L x} : Set E) ≃ₜ (s ∩ {x | L x = 1} : Set E),
      e.IsFinitePL ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 → (e x : E) = x) ∧
      (∀ x : (frontier s ∩ {x | 1 ≤ L x} : Set E),
        L (x : E) = 1 ↔ (e x : E) ∈ frontier s) := by
  classical
  let A : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E 1 - L.toAffineMap
  obtain ⟨J, hJ, hJs⟩ := (K.frontierSubcomplex s).exists_finite_triangulation_inter_halfspaces
    (K.frontierSubcomplex_finite s hK) {A}
  rw [K.frontierSubcomplex_space hs.isClosed hcv ⟨0, hs0⟩ hspace] at hJs
  have heq : {x | ∀ B ∈ ({A} : Finset (E →ᵃ[ℝ] ℝ)), B x ≤ 0} = {x | 1 ≤ L x} := by
    ext x
    simp only [Finset.mem_singleton, forall_eq, A, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.const_apply, LinearMap.coe_toAffineMap, sub_nonpos, mem_ofPred_eq]
  rw [heq] at hJs
  exact J.exists_finitePL_frontier_cap_flattening hJ hs hcv hs0 L hJs

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexAffineSectionFrontier
section
/-!
# Exact interiors and frontiers of affine convex sections

If the affine range meets a convex set's interior, interior
and frontier commute with preimage. Supporting separation
excludes spurious relative-interior boundary points. See Hudson
1969, pp. 12--19 and M76 derivation 135.
-/

set_option autoImplicit false

open Set

namespace ContinuousAffineMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Interior commutes with affine preimage when the range
meets the ambient convex interior. See M76 derivation 135. -/
theorem interior_preimage_convex (a : F →ᴬ[ℝ] E) {s : Set E} (hcv : Convex ℝ s)
    (hne : ∃ y, a y ∈ interior s) : interior (a ⁻¹' s) = a ⁻¹' interior s := by
  apply Subset.antisymm _ (preimage_interior_subset_interior_preimage a.continuous)
  intro x hx
  by_contra hnot
  obtain ⟨y, hy⟩ := hne
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hnot
  have hle : ∀ z ∈ s, L z ≤ L (a x) := by
    intro z hz
    apply le_on_closure (fun w hw => (hL w hw).le)
      L.continuous.continuousOn continuousOn_const
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior ⟨a y, hy⟩]
    exact subset_closure hz
  let A : F →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap.comp a.toAffineMap -
    AffineMap.const ℝ F (L (a x))
  have hAx : A x = 0 := sub_self _
  have hAy : A y < 0 := sub_neg.mpr (hL (a y) hy)
  have hA : A.linear ≠ 0 := by
    intro hzero
    have h := A.linearMap_vsub y x
    change A.linear (y - x) = A y - A x at h
    rw [hzero, LinearMap.zero_apply, hAx, sub_zero] at h
    linarith
  have hsub : a ⁻¹' s ⊆ {z | A z ≤ 0} := fun z hz => sub_nonpos.mpr (hle (a z) hz)
  have hxi := interior_mono hsub hx
  rw [A.interior_nonpos hA] at hxi
  change A x < 0 at hxi
  exact (hAx ▸ hxi).false

/-- Frontier commutes with affine preimage of a closed convex
set when the affine range meets its ambient interior.
See M76 derivation 135. -/
theorem frontier_preimage_convex (a : F →ᴬ[ℝ] E) {s : Set E}
    (hs : IsClosed s) (hcv : Convex ℝ s) (hne : ∃ y, a y ∈ interior s) :
    frontier (a ⁻¹' s) = a ⁻¹' frontier s := by
  rw [frontier, (hs.preimage a.continuous).closure_eq, a.interior_preimage_convex hcv hne,
    frontier, hs.closure_eq, preimage_sdiff]

end ContinuousAffineMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexSectionBallPair
section
/-!
# Finite PL ball models of full-dimensional affine sections

Affine coordinates and their retraction identify a compact
convex section with a convex body in its actual plane. The
frontier is exactly the original-body frontier intersection.
See Hudson 1969, pp. 12--19 and M76 derivation 135.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A finitely triangulated affine section meeting a convex
body's interior is a finite PL ball with its exact frontier
intersection as boundary. Its affine coordinates determine the
model dimension. See M76 derivation 135. -/
theorem IsCompact.isFinitePLBallPair_affine_section {s : Set E}
    (hs : IsCompact s) (hcv : Convex ℝ s) (L : E →ₗ[ℝ] ℝ)
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F) (hleft : Function.LeftInverse r a)
    (hright : LeftInvOn a r {x | L x = 1}) (ha : ∀ y, L (a y) = 1)
    (hne : (interior s ∩ {x | L x = 1}).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hspace : K.space = s ∩ {x | L x = 1}) :
    IsFinitePLBallPair F (s ∩ {x | L x = 1}) (frontier s ∩ {x | L x = 1}) := by
  let T := s ∩ {x | L x = 1}
  let C := a ⁻¹' s
  have hrC : r '' T = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ s
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, ha y⟩, hleft y⟩
  have hT : IsCompact T := hs.inter_right
    (isClosed_eq L.continuous_of_finiteDimensional continuous_const)
  have hC : IsCompact C := hrC ▸ hT.image r.continuous
  have hCcv : Convex ℝ C := hcv.affine_preimage a.toAffineMap
  obtain ⟨w, hwS, hwL⟩ := hne
  have hrange : ∃ y, a y ∈ interior s :=
    ⟨r w, by rw [hright hwL]; exact hwS⟩
  have hCne : (interior C).Nonempty := by
    obtain ⟨y, hy⟩ := hrange
    exact ⟨y, preimage_interior_subset_interior_preimage a.continuous hy⟩
  have hf : FinitePiecewiseAffineOn r T :=
    ⟨K, hK, hspace, K.affineOnFaces_affine r⟩
  have hinj : InjOn r T := fun x hx y hy hxy => by
    have h := congrArg a hxy
    rwa [hright hx.2, hright hy.2] at h
  obtain ⟨e, he, hval⟩ := hf.exists_homeomorph_image hinj
  let G := (Homeomorph.setCongr (rfl : T = T)).trans (e.trans (Homeomorph.setCongr hrC))
  have hGval (x : T) : (G x : F) = r x := hval x
  refine ⟨fun x hx => ⟨hs.isClosed.frontier_subset hx.1, hx.2⟩,
    C, hC, hCcv, hCne, G, he.setCongr rfl hrC, fun x => ?_⟩
  rw [hGval, a.frontier_preimage_convex hs.isClosed hcv hrange]
  change ((x : E) ∈ frontier s ∧ L (x : E) = 1) ↔ a (r x) ∈ frontier s
  rw [hright x.property.2]
  exact and_iff_left x.property.2

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexSphereCapDisks
section
/-!
# Actual finite PL disks on convex polyhedral spheres

A plane through a convex body's interior cuts off a boundary
cap with a complete finite PL ball-pair certificate. All plane
coordinates and triangulations are constructed internally.
See Alexander 1924, p. 7, Hamilton 1976, p. 66, Hudson 1969,
pp. 12--19 and M76 derivations 134--135.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A far boundary cap of a finitely triangulated convex
body is a finite PL ball in one lower dimension, with its
entire section rim as boundary. The cutting plane meets the
body's interior. See M76 derivation 135. -/
theorem isFinitePLBallPair_convex_frontier_cap (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hs0 : (0 : E) ∈ interior s) (hspace : K.space = s)
    (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0)
    (hne : (interior s ∩ {x | L x = 1}).Nonempty)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    IsFinitePLBallPair F (frontier s ∩ {x | 1 ≤ L x}) (frontier s ∩ {x | L x = 1}) := by
  obtain ⟨H, hH, _, hHb⟩ :=
    K.exists_finitePL_polyhedral_cap_flattening hK hs hcv hs0 hspace L
  have hcopy := hH.symm
  obtain ⟨_, ⟨J, hJ, hJspace, _⟩, _⟩ := hcopy
  let A : E →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ E 1
  have hA : A.linear ≠ 0 := by simpa [A] using hL
  obtain ⟨a, r, hleft, hright, ha⟩ := A.exists_zeroLevel_coordinates (F := F) hA hdim
  have hr : LeftInvOn a r {x | L x = 1} := by
    intro x hx
    apply hright
    exact sub_eq_zero.mpr hx
  have hai (y : F) : L (a y) = 1 := sub_eq_zero.mp (ha y)
  have hT := hs.isFinitePLBallPair_affine_section hcv L a r hleft hr hai hne J hJ hJspace
  have hq : frontier s ∩ {x | L x = 1} ⊆ frontier s ∩ {x | 1 ≤ L x} :=
    fun x hx => ⟨hx.1, hx.2.ge⟩
  apply hT.of_homeomorph hq H hH
  intro x
  simpa only [mem_inter_iff, mem_ofPred_eq, x.property.1, true_and,
    (H x).property.2, and_true] using hHb x

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.AffineConvexSphereCapDisks
section
/-!
# Affine cutting planes on convex polyhedral spheres

Translate an interior point on the negative side to zero and
rescale the affine form. The positive cap and its complete rim
then have the checked finite PL disk model. See Alexander 1924,
p. 7, Hudson 1969, pp. 12--19 and M76 derivation 137.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An affine plane meeting the interior of a convex polyhedron
cuts out a finite PL boundary disk on its positive side, provided
the negative side contains an interior point. The entire cutting
rim is the specified boundary. See M76 derivation 137. -/
theorem isFinitePLBallPair_convex_frontier_affine_cap (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hspace : K.space = s) (A : E →ᵃ[ℝ] ℝ)
    (hneg : ∃ q ∈ interior s, A q < 0)
    (hplane : ∃ w ∈ interior s, A w = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    IsFinitePLBallPair F (frontier s ∩ {x | 0 ≤ A x}) (frontier s ∩ {x | A x = 0}) := by
  obtain ⟨q, hq, hAq⟩ := hneg
  obtain ⟨w, hw, hAw⟩ := hplane
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-q)
  let C := a '' s
  let L : E →ₗ[ℝ] ℝ := (-A q)⁻¹ • A.linear
  have hpos : 0 < -A q := neg_pos.mpr hAq
  have heval (x : E) : L (a x) = (A x - A q) / (-A q) := by
    change (-A q)⁻¹ * A.linear (-q + x) = _
    have hsub : A.linear (x - q) = A x - A q := A.linearMap_vsub x q
    rw [show -q + x = x - q by abel, hsub]
    exact (div_eq_inv_mul _ _).symm
  have hcap (x : E) : 1 ≤ L (a x) ↔ 0 ≤ A x := by
    rw [heval, le_div_iff₀ hpos]
    constructor <;> intro h <;> linarith
  have hrim (x : E) : L (a x) = 1 ↔ A x = 0 := by
    rw [heval, div_eq_iff hpos.ne']
    constructor <;> intro h <;> linarith
  have hLw : L (a w) = 1 := (hrim w).mpr hAw
  have hL : L ≠ 0 := by
    intro he
    simp only [he, LinearMap.zero_apply] at hLw
    exact zero_ne_one hLw
  have hC : IsCompact C := hs.image a.continuous
  have hCcv : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have haint (x : E) (hx : x ∈ interior s) : a x ∈ interior C := by
    change a x ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact mem_image_of_mem a hx
  have haq : a q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hC0 : (0 : E) ∈ interior C := haq ▸ haint q hq
  have hfa : a '' frontier s = frontier C := a.toHomeomorph.image_frontier s
  have hfront (x : E) : a x ∈ frontier C ↔ x ∈ frontier s := by
    rw [← hfa]
    exact a.injective.mem_set_image
  have haff : K.AffineOnFaces a := K.affineOnFaces_affine a.toContinuousAffineMap
  let J := haff.embeddedImage a.injective.injOn
  have hJ : J.faces.Finite := haff.embeddedImage_finite _ hK
  have hJC : J.space = C := by rw [haff.embeddedImage_space, hspace]
  have hp := J.isFinitePLBallPair_convex_frontier_cap hJ hC hCcv hC0 hJC L hL
    ⟨a w, haint w hw, hLw⟩ hdim
  have hbackcap : a.symm '' (frontier C ∩ {x | 1 ≤ L x}) =
      frontier s ∩ {x | 0 ≤ A x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfront (a.symm y)).mp (by simpa using hy.1),
        (hcap (a.symm y)).mp (by simpa using hy.2)⟩
    · intro hx
      exact ⟨a x, ⟨(hfront x).mpr hx.1, (hcap x).mpr hx.2⟩, a.symm_apply_apply x⟩
  have hbackrim : a.symm '' (frontier C ∩ {x | L x = 1}) =
      frontier s ∩ {x | A x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfront (a.symm y)).mp (by simpa using hy.1),
        (hrim (a.symm y)).mp (by simpa using hy.2)⟩
    · intro hx
      exact ⟨a x, ⟨(hfront x).mpr hx.1, (hrim x).mpr hx.2⟩, a.symm_apply_apply x⟩
  have hback := hp.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change IsFinitePLBallPair F (a.symm '' (frontier C ∩ {x | 1 ≤ L x}))
    (a.symm '' (frontier C ∩ {x | L x = 1})) at hback
  rwa [hbackcap, hbackrim] at hback

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CubeCornerSeparation
section
/-!
# Compact subsets separated from a cube corner

The coordinate sum uniquely maximizes at the all-ones corner.
Compactness gives a strict cutting level separating any compact
subset avoiding this corner. This prepares the large PL cap disks
used for Alexander 1924, p. 7. See M76 derivation 137.
-/

set_option autoImplicit false

open Set Geometry
open scoped BigOperators

namespace Geometry

variable {ι : Type*} [Fintype ι]

/-- The coordinate sum is strictly below the number of coordinates
at every point of the closed unit cube other than its all-ones
corner. See M76 derivation 137. -/
theorem sum_lt_card_of_mem_cube_ne_one {x : ι → ℝ}
    (hx : x ∈ Metric.closedBall (0 : ι → ℝ) 1) (hne : x ≠ fun _ => 1) :
    ∑ i, x i < (Fintype.card ι : ℝ) := by
  have hn : ‖x‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hle (i : ι) : x i ≤ 1 :=
    (signedCubeCoordinate_le_norm (.inl i) x).trans hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hlt : x i < 1 := lt_of_le_of_ne (hle i) hi
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hle j)
      ⟨i, Finset.mem_univ i, hlt⟩

/-- A compact subset of the closed cube avoiding its all-ones
corner lies strictly below an interior cutting level. Empty
compact sets are allowed. See M76 derivation 137. -/
theorem exists_cube_cutting_level [Nonempty ι] {s : Set (ι → ℝ)}
    (hs : IsCompact s) (hsub : s ⊆ Metric.closedBall (0 : ι → ℝ) 1)
    (hp : (fun _ : ι => (1 : ℝ)) ∉ s) :
    ∃ r : ℝ, -(Fintype.card ι : ℝ) < r ∧ r < Fintype.card ι ∧
      ∀ x ∈ s, ∑ i, x i < r := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hne : s.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn hne
      (by fun_prop : Continuous (fun y : ι → ℝ => ∑ i, y i)).continuousOn
    have hxlt := sum_lt_card_of_mem_cube_ne_one (hsub hx) (fun he => hp (he ▸ hx))
    have hlt : max (∑ i, x i) (-(Fintype.card ι : ℝ)) < Fintype.card ι :=
      max_lt hxlt (by linarith)
    obtain ⟨r, hr, hrn⟩ := exists_between hlt
    exact ⟨r, (le_max_right _ _).trans_lt hr, hrn,
      fun y hy => (hmax hy).trans_lt ((le_max_left _ _).trans_lt hr)⟩
  · refine ⟨0, by linarith, hcard, fun x hx => ?_⟩
    exact (hne ⟨x, hx⟩).elim

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.CubeSphereLargeDisks
section
/-!
# Large finite PL disks on cubical spheres

A compact subset of the cube frontier avoiding the all-ones
corner lies inside a finite PL disk whose rim misses that subset.
See Alexander 1924, p. 7, Hudson 1969, pp. 12--19 and
M76 derivation 137.
-/

set_option autoImplicit false

open Set Geometry
open scoped BigOperators

namespace Geometry

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every interior coordinate-sum cut of the cube sphere gives
a finite PL disk, with the complete level rim as boundary.
See M76 derivation 137. -/
theorem isFinitePLBallPair_cube_frontier_cut {r : ℝ}
    (hrlo : -(Fintype.card ι : ℝ) < r) (hrhi : r < Fintype.card ι)
    (hdim : Fintype.card ι = Module.finrank ℝ F + 1) :
    IsFinitePLBallPair F
      (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i ≤ r})
      (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i = r}) := by
  classical
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : IsCompact T := isCompact_closedBall _ _
  let B (i : ι ⊕ ι) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
    (signedCubeCoordinate i).toAffineMap - AffineMap.const ℝ _ 1
  let H := Finset.univ.image B
  have hrep : T = {x | ∀ A ∈ H, A x ≤ 0} := by
    change Metric.closedBall (0 : ι → ℝ) 1 = _
    rw [closedBall_eq_signedCube_halfspaces]
    ext x
    constructor
    · intro hx A hA
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
      exact sub_nonpos.mpr (hx i)
    · intro hx i
      exact sub_nonpos.mp (hx (B i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  obtain ⟨K, hK, hKT⟩ := hT.exists_finite_triangulation_of_halfspaces H hrep
  let L : (ι → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
  let A : (ι → ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ r - L.toAffineMap
  have heval (x : ι → ℝ) : A x = r - ∑ i, x i := by simp [A, L]
  have hconst (t : ℝ) : A (fun _ => t) = r - (Fintype.card ι : ℝ) * t := by
    simp [heval]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let z := r / (Fintype.card ι : ℝ)
  have hzlo : -1 < z := (lt_div_iff₀ hcard).mpr (by linarith)
  have hzhi : z < 1 := (div_lt_iff₀ hcard).mpr (by linarith)
  have hzsum : (Fintype.card ι : ℝ) * z = r := by
    dsimp [z]
    field_simp
  have hint (t : ℝ) (htlo : -1 < t) (hthi : t < 1) : (fun _ : ι => t) ∈ interior T := by
    apply Metric.ball_subset_interior_closedBall
    simpa only [Metric.mem_ball, dist_zero_right, pi_norm_const, Real.norm_eq_abs,
      abs_lt] using And.intro htlo hthi
  have hneg : ∃ q ∈ interior T, A q < 0 := by
    refine ⟨fun _ => (z + 1) / 2, hint _ (by linarith) (by linarith), ?_⟩
    rw [hconst]
    nlinarith
  have hplane : ∃ w ∈ interior T, A w = 0 :=
    ⟨fun _ => z, hint z hzlo hzhi, by rw [hconst, hzsum, sub_self]⟩
  have hpair := K.isFinitePLBallPair_convex_frontier_affine_cap hK hT
    (convex_closedBall _ _) hKT A hneg hplane (by simpa using hdim)
  simpa only [heval, sub_nonneg, sub_eq_zero, eq_comm] using hpair

/-- The large cubical disk can be chosen with its rim complement
open in the whole cube sphere. See M76 derivations 137 and 140. -/
theorem exists_cube_frontier_disk_of_compact_with_open_interior {s : Set (ι → ℝ)}
    (hs : IsCompact s) (hsub : s ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1))
    (hp : (fun _ : ι => (1 : ℝ)) ∉ s)
    (hdim : Fintype.card ι = Module.finrank ℝ F + 1) :
    ∃ d q : Set (ι → ℝ), IsFinitePLBallPair F d q ∧
      d ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1) ∧ s ⊆ d \ q ∧
      (fun _ : ι => (1 : ℝ)) ∉ d ∧
      IsOpen ((Subtype.val : frontier (Metric.closedBall (0 : ι → ℝ) 1) → (ι → ℝ)) ⁻¹'
        (d \ q)) := by
  obtain ⟨r, hrlo, hrhi, hsr⟩ := exists_cube_cutting_level hs
    (hsub.trans (isCompact_closedBall (0 : ι → ℝ) 1).isClosed.frontier_subset) hp
  refine ⟨_, _, isFinitePLBallPair_cube_frontier_cut hrlo hrhi hdim,
    inter_subset_left, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨hsub hx, (hsr x hx).le⟩, fun hq => (hsr x hx).ne hq.2⟩
  · intro hp
    have h := hp.2
    simp only [mem_ofPred_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact hrhi.not_ge h
  · have heq : (Subtype.val : frontier (Metric.closedBall (0 : ι → ℝ) 1) → (ι → ℝ)) ⁻¹'
        ((frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i ≤ r}) \
          (frontier (Metric.closedBall (0 : ι → ℝ) 1) ∩ {x | ∑ i, x i = r})) =
        {x : frontier (Metric.closedBall (0 : ι → ℝ) 1) | ∑ i, (x : ι → ℝ) i < r} := by
      ext x
      simp only [mem_preimage, mem_sdiff, mem_inter_iff, mem_ofPred_eq, x.property,
        true_and, lt_iff_le_and_ne]
    rw [heq]
    exact isOpen_lt (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp continuous_subtype_val) continuous_const

/-- A compact subset of a cubical sphere avoiding its all-ones
corner fits inside a finite PL disk, disjoint from that disk's rim.
The corner is outside the disk. See M76 derivation 137. -/
theorem exists_cube_frontier_disk_of_compact {s : Set (ι → ℝ)}
    (hs : IsCompact s) (hsub : s ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1))
    (hp : (fun _ : ι => (1 : ℝ)) ∉ s)
    (hdim : Fintype.card ι = Module.finrank ℝ F + 1) :
    ∃ d q : Set (ι → ℝ), IsFinitePLBallPair F d q ∧
      d ⊆ frontier (Metric.closedBall (0 : ι → ℝ) 1) ∧ s ⊆ d \ q ∧
      (fun _ : ι => (1 : ℝ)) ∉ d := by
  obtain ⟨d, q, hd, hds, hsq, hpd, _⟩ :=
    exists_cube_frontier_disk_of_compact_with_open_interior hs hsub hp hdim
  exact ⟨d, q, hd, hds, hsq, hpd⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.LinearPoleCoordinates
section
/-!
# Linear coordinates carrying a nonzero vector to a cube corner

An explicit rank-one change of coordinates sends a prescribed
nonzero vector to the all-ones vector. This prepares the marked
radial interpolation of Cairns 1940, pp. 801--802.
See M76 derivation 137 for the inverse calculation.
-/

set_option autoImplicit false

namespace ContinuousLinearEquiv

/-- A nonzero real product vector can be sent to the all-ones
vector by continuous linear coordinates. The coordinate change
need not depend continuously on the vector. See derivation 137. -/
theorem exists_apply_eq_one {ι : Type*} [Finite ι]
    {v : ι → ℝ} (hv : v ≠ 0) :
    ∃ e : (ι → ℝ) ≃L[ℝ] (ι → ℝ), e v = fun _ => 1 := by
  let := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let w : ι → ℝ := fun j => 1 - v j
  let f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.id + ((v i)⁻¹ • LinearMap.proj i).smulRight w
  let g : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.id - (LinearMap.proj i).smulRight w
  have hf (y : ι → ℝ) (j : ι) : f y j = y j + (v i)⁻¹ * y i * (1 - v j) := rfl
  have hg (z : ι → ℝ) (j : ι) : g z j = z j - z i * (1 - v j) := rfl
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
    { f with
      invFun := g
      left_inv := by
        intro y
        funext j
        change g (f y) j = y j
        simp only [hg, hf]
        field_simp [hi]
        ring
      right_inv := by
        intro z
        funext j
        change f (g z) j = z j
        simp only [hf, hg]
        field_simp [hi]
        ring }
  refine ⟨e.toContinuousLinearEquiv, ?_⟩
  funext j
  change f v j = 1
  rw [hf, inv_mul_cancel₀ hi, one_mul]
  ring

end ContinuousLinearEquiv
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.ConvexSpherePoleNormalization
section
/-!
# Finite PL convex-sphere coordinates with a prescribed pole

Translate an interior point to zero, move the pole to the cube
corner by linear coordinates, and use marked radial interpolation.
See Cairns 1940, pp. 801--802, Hudson 1969, pp. 12--19 and
M76 derivation 137.
-/

set_option autoImplicit false

open Set Geometry
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite triangulated compact convex frontier admits finite
PL cubical coordinates carrying any specified pole to the all-ones
corner. See M76 derivation 137. -/
theorem exists_finitePL_convex_frontier_cube_pole (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    {ι : Type*} [Fintype ι] [Nonempty ι] (c : E ≃L[ℝ] (ι → ℝ))
    (p : frontier s) :
    ∃ e : frontier s ≃ₜ frontier (Metric.closedBall (0 : ι → ℝ) 1),
      e.IsFinitePL ∧ (e p : ι → ℝ) = fun _ => 1 := by
  classical
  obtain ⟨q, hq⟩ := hne
  let b : E ≃ᴬ[ℝ] (ι → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ E (-q)).trans c.toContinuousAffineEquiv
  have hbq : b q = 0 := by change c (-q + q) = 0; simp
  have hbp : b p ≠ 0 := by
    intro he
    have hpq : (p : E) = q := b.injective (he.trans hbq.symm)
    exact p.property.2 (hpq.symm ▸ hq)
  obtain ⟨u, hu⟩ := ContinuousLinearEquiv.exists_apply_eq_one hbp
  let a : E ≃ᴬ[ℝ] (ι → ℝ) := b.trans u.toContinuousAffineEquiv
  have hap : a p = fun _ => 1 := hu
  have haq : a q = 0 := by change u (b q) = 0; rw [hbq, map_zero]
  let C := a '' s
  have hC : IsCompact C := hs.image a.continuous
  have hCcv : Convex ℝ C := hcv.affine_image a.toAffineEquiv.toAffineMap
  have hC0 : (0 : ι → ℝ) ∈ interior C := by
    change (0 : ι → ℝ) ∈ interior (a.toHomeomorph '' s)
    rw [← a.toHomeomorph.image_interior]
    exact ⟨q, hq, haq⟩
  have hfa : a '' frontier s = frontier C := a.toHomeomorph.image_frontier s
  have haff : K.AffineOnFaces a := K.affineOnFaces_affine a.toContinuousAffineMap
  let J := haff.embeddedImage a.injective.injOn
  have hJ : J.faces.Finite := haff.embeddedImage_finite _ hK
  have hJC : J.space = frontier C := by
    rw [haff.embeddedImage_space, hspace, hfa]
  let T := Metric.closedBall (0 : ι → ℝ) 1
  have hT : IsCompact T := isCompact_closedBall _ _
  have hTcv : Convex ℝ T := convex_closedBall _ _
  have hT0 : (0 : ι → ℝ) ∈ interior T :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have honeC : (fun _ : ι => (1 : ℝ)) ∈ frontier C := by
    rw [← hfa]
    exact ⟨p, p.property, hap⟩
  obtain ⟨e, he, hem⟩ := J.exists_finitePL_convex_frontier_halfspaces_marked hJ hC hT
    hCcv hTcv hC0 hT0 hJC signedCubeCoordinate signedCubeCoordinate_ne_zero
    closedBall_eq_signedCube_halfspaces {fun _ => 1} (by simpa using honeC)
  have honeT : (fun _ : ι => (1 : ℝ)) ∈ frontier T := by
    change (fun _ : ι => (1 : ℝ)) ∈ frontier (Metric.closedBall (0 : ι → ℝ) 1)
    rw [closedBall_eq_signedCube_halfspaces,
      frontier_finite_linear_unit_halfspaces (signedCubeCoordinate (ι := ι))
        (signedCubeCoordinate_ne_zero (ι := ι))]
    refine ⟨?_, .inl (Classical.arbitrary ι), rfl⟩
    intro i
    cases i <;> norm_num [signedCubeCoordinate]
  have hgauge : gauge T (fun _ : ι => (1 : ℝ)) = 1 :=
    (gauge_eq_one_iff_mem_frontier hTcv (mem_interior_iff_mem_nhds.mp hT0)).mpr honeT
  let ea := (a.toHomeomorph.image (frontier s)).trans (Homeomorph.setCongr hfa)
  have hea : ea.IsFinitePL := by
    have h : (a.toHomeomorph.image (frontier s)).IsFinitePL :=
      ⟨a, ⟨K, hK, hspace, haff⟩, fun _ => rfl⟩
    exact h.setCongr rfl hfa
  refine ⟨ea.trans e, hea.trans he, ?_⟩
  have heamp : (ea p : ι → ℝ) = fun _ => 1 := hap
  have hepm := hem (ea p) (by simp only [heamp, Finset.mem_singleton])
  change (e (ea p) : ι → ℝ) = fun _ => 1
  rw [hepm, heamp, hgauge, inv_one, one_smul]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexSphereLargeDisks
section
/-!
# Finite PL disk neighborhoods away from a convex-sphere pole

Marked normalization to a cube and its large cap disks give
an actual finite PL disk around any compact subset avoiding a
specified pole. The complete rim avoids the compact subset.
See Alexander 1924, pp. 6--7, Cairns 1940, pp. 801--802,
Hudson 1969, pp. 12--19 and M76 derivation 137.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- A pole-avoiding large disk has its rim complement open in
the entire convex sphere. See M76 derivations 137 and 140. -/
theorem exists_convex_frontier_disk_of_compact_with_open_interior (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (p : frontier s) {a : Set E} (ha : IsCompact a) (has : a ⊆ frontier s)
    (hpa : (p : E) ∉ a) :
    ∃ d q : Set E, IsFinitePLBallPair F d q ∧ d ⊆ frontier s ∧
      a ⊆ d \ q ∧ (p : E) ∉ d ∧
      IsOpen ((Subtype.val : frontier s → E) ⁻¹' (d \ q)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let ι := Fin (Module.finrank ℝ E)
  let c : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  obtain ⟨e, he, hep⟩ := K.exists_finitePL_convex_frontier_cube_pole hK hs hcv hne hspace c p
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  let T := frontier (Metric.closedBall (0 : ι → ℝ) 1)
  have hfmap (x : E) (hx : x ∈ frontier s) : f x ∈ T := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hgmap (y : ι → ℝ) (hy : y ∈ T) : g y ∈ frontier s := by
    rw [← hgval ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hgf : LeftInvOn g f (frontier s) := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g T := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have haf : IsCompact (f '' a) := ha.image_of_continuousOn (hf.continuousOn.mono has)
  have hafsub : f '' a ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact hfmap x (has hx)
  have hfp : f p = fun _ => 1 := (heval p).symm.trans hep
  have hpf : (fun _ : ι => (1 : ℝ)) ∉ f '' a := by
    rintro ⟨x, hx, hfx⟩
    have hxp := hgf.injOn (has hx) p.property (hfx.trans hfp.symm)
    exact hpa (hxp ▸ hx)
  obtain ⟨d, q, hd, hdT, had, hpd, hopen⟩ :=
    exists_cube_frontier_disk_of_compact_with_open_interior haf hafsub hpf
      (F := F) (by simpa [ι] using hdim)
  have hdcopy := hd
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJd, _⟩, _⟩, _⟩ := hdcopy
  have hgD : FinitePiecewiseAffineOn g d := by
    rw [← hJd]
    exact hg.restrict J hJ (hJd.subset.trans hdT)
  refine ⟨g '' d, g '' q, hd.image hgD (hfg.injOn.mono hdT), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hgmap y (hdT hy)
  · intro x hx
    have hfx := had (mem_image_of_mem f hx)
    refine ⟨⟨f x, hfx.1, hgf (has hx)⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hfy : f x = y := by rw [← hyx, hfg (hdT (hd.1 hy))]
    exact hfx.2 (hfy.symm ▸ hy)
  · rintro ⟨y, hy, hyp⟩
    have hfy : y = fun _ => 1 := by rw [← hfg (hdT hy), hyp, hfp]
    exact hpd (hfy ▸ hy)
  · have hmem (b : Set (ι → ℝ)) (hb : b ⊆ T) (x : frontier s) :
        (x : E) ∈ g '' b ↔ (e x : ι → ℝ) ∈ b := by
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hexy : (e x : ι → ℝ) = y := by
          rw [heval, ← hyx, hfg (hb hy)]
        rwa [hexy]
      · intro hx
        refine ⟨e x, hx, ?_⟩
        rw [← hgval (e x), e.symm_apply_apply]
    have heq : (Subtype.val : frontier s → E) ⁻¹' (g '' d \ g '' q) =
        e ⁻¹' ((Subtype.val : T → (ι → ℝ)) ⁻¹' (d \ q)) := by
      ext x
      change ((x : E) ∈ g '' d ∧ (x : E) ∉ g '' q) ↔
        ((e x : ι → ℝ) ∈ d ∧ (e x : ι → ℝ) ∉ q)
      rw [hmem d hdT, hmem q (hd.1.trans hdT)]
    rw [heq]
    exact hopen.preimage e.continuous

/-- A compact subset of a finite triangulated convex sphere,
avoiding a specified pole, lies inside a finite PL disk whose
rim misses the subset and whose whole carrier misses the pole.
The model dimension is one lower. See M76 derivation 137. -/
theorem exists_convex_frontier_disk_of_compact (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1)
    (p : frontier s) {a : Set E} (ha : IsCompact a) (has : a ⊆ frontier s)
    (hpa : (p : E) ∉ a) :
    ∃ d q : Set E, IsFinitePLBallPair F d q ∧ d ⊆ frontier s ∧
      a ⊆ d \ q ∧ (p : E) ∉ d := by
  obtain ⟨d, q, hd, hds, had, hpd, _⟩ :=
    K.exists_convex_frontier_disk_of_compact_with_open_interior hK hs hcv hne hspace
      hdim p ha has hpa
  exact ⟨d, q, hd, hds, had, hpd⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangulationData
section
/-!
# Finite frugal geometric triangulations of polygon regions

The carrier is the canonical closed inside, the original edges
remain faces, no new vertices are introduced, and every face has
a triangular coface. See Erickson, Simple Polygons, pp. 6--9
and M76 derivation 114.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- A finite pure geometric triangulation of the closed polygon
inside, retaining all original edges and using only its vertices.
This is a frugal triangulation in Erickson pp. 6--9; see derivation 114. -/
structure IsTriangulation {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) : Prop where
  /-- Finitely many simplices suffice. -/
  finite_faces : K.faces.Finite
  /-- The geometric carrier is the entire closed inside. -/
  space_eq : K.space = closure P.inside
  /-- No auxiliary vertices are introduced. -/
  vertices_subset : K.vertices ⊆ range P
  /-- Every polygon edge is an unsplit face. -/
  edge_mem : ∀ i, P.edgeVertices i ∈ K.faces
  /-- Every face has a triangular coface. -/
  pure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3

/-- A frugal triangulation has exactly the original vertices:
retaining the polygon edges supplies the reverse inclusion.
See M76 derivation 114. -/
theorem IsTriangulation.vertices_eq {n : ℕ} {P : Polygon (ℝ × ℝ) n}
    {K : SimplicialComplex ℝ (ℝ × ℝ)} (h : P.IsTriangulation K) : K.vertices = range P := by
  classical
  apply Subset.antisymm h.vertices_subset
  rintro x ⟨i, rfl⟩
  apply K.down_closed (h.edge_mem i) _ (Finset.singleton_nonempty _)
  simp [edgeVertices]

/-- A cyclic relabeling changes neither a polygon's triangulation
nor its geometric carrier. See M76 derivation 114. -/
theorem IsTriangulation.of_reindex {m n : ℕ} {P : Polygon (ℝ × ℝ) n}
    {K : SimplicialComplex ℝ (ℝ × ℝ)} (e : Fin m ≃ Fin n)
    (he : ∀ i, e (finRotate m i) = finRotate n (e i))
    (h : (P.reindex e).IsTriangulation K) : P.IsTriangulation K := by
  refine ⟨h.finite_faces, ?_, ?_, ?_, h.pure⟩
  · rw [h.space_eq, P.inside_reindex e he]
  · intro x hx
    obtain ⟨i, rfl⟩ := h.vertices_subset hx
    exact mem_range_self (e i)
  · intro i
    have hi := h.edge_mem (e.symm i)
    rwa [P.edgeVertices_reindex e he, e.apply_symm_apply] at hi

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangleTriangulation
section
/-!
# The frugal triangulation of a simple triangle

All nonempty subsets of the three vertices form the required
finite pure complex. The preceding region theorem identifies
its carrier. See Erickson pp. 8--9 and M76 derivation 114.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- A simple three-vertex polygon has its single-triangle
frugal triangulation. See M76 derivation 114. -/
theorem exists_triangle_triangulation (P : Polygon (ℝ × ℝ) 3)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), P.IsTriangulation K := by
  classical
  let V := Finset.univ.image P
  have hV : (V : Set (ℝ × ℝ)) = range P := by simp [V]
  have hind : AffineIndependent ℝ ((↑) : V → ℝ × ℝ) := by
    change AffineIndependent ℝ ((↑) : ↥(V : Set (ℝ × ℝ)) → ℝ × ℝ)
    rw [hV]
    exact (P.affineIndependent_triangle hP hinj).range
  have hgen : ∀ s ∈ ({V} : Set (Finset (ℝ × ℝ))),
      AffineIndependent ℝ ((↑) : s → ℝ × ℝ) := by
    rintro s rfl
    exact hind
  have hinter : ∀ s ∈ ({V} : Set (Finset (ℝ × ℝ))), ∀ t ∈ ({V} : Set (Finset (ℝ × ℝ))),
      convexHull ℝ (s : Set (ℝ × ℝ)) ∩ convexHull ℝ (t : Set (ℝ × ℝ)) ⊆
        convexHull ℝ ((s : Set (ℝ × ℝ)) ∩ t) := by
    rintro s rfl t rfl
    simp
  let K := SimplicialComplex.ofGenerators {V} hgen hinter
  have hfaces (s) : s ∈ K.faces ↔ s.Nonempty ∧ s ⊆ V := by
    simp [K, SimplicialComplex.mem_ofGenerators_faces]
  have hcard : V.card = 3 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  refine ⟨K, ?_⟩
  constructor
  · exact SimplicialComplex.finite_ofGenerators_faces (finite_singleton V) hgen hinter
  · rw [SimplicialComplex.space_ofGenerators]
    simp only [biUnion_singleton]
    rw [hV, P.closure_inside_triangle hP hinj]
  · intro x hx
    have hxV : x ∈ V := (hfaces {x}).mp hx |>.2 (Finset.mem_singleton_self x)
    exact hV ▸ hxV
  · intro i
    apply (hfaces _).mpr
    constructor
    · simp [edgeVertices]
    · simp [edgeVertices, V, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  · intro s hs
    refine ⟨V, (hfaces V).mpr ⟨?_, Finset.Subset.refl V⟩, (hfaces s).mp hs |>.2, hcard⟩
    exact Finset.card_pos.mp (by omega)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CyclicDiagonalIndices
section
/-!
# Cyclic labels split at two nonadjacent endpoints

Translation in the cyclic finite group puts one endpoint at zero.
The other endpoint cuts the sequence into two strings, each of
length at least two. See Erickson, Simple Polygons, pp. 8--9
and M76 derivation 112.
-/

set_option autoImplicit false

private theorem finCongr_rotate {m n : ℕ} (h : m = n) (i : Fin m) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst n
  rfl

/-- Two distinct nonadjacent cyclic labels can be moved to the
first entries of two consecutive strings of length at least two.
The resulting two closed cycles are strictly shorter than the
original cycle. See M76 derivation 112. -/
theorem Fin.exists_cyclic_diagonal_split {N : ℕ} (a b : Fin (N + 4))
    (hab : a ≠ b) (hba : b ≠ finRotate (N + 4) a)
    (hab' : a ≠ finRotate (N + 4) b) :
    ∃ (m n : ℕ) (e : Fin ((m + 2) + (n + 2)) ≃ Fin (N + 4)),
      m + 3 < N + 4 ∧ n + 3 < N + 4 ∧
      (∀ i, e (finRotate _ i) = finRotate _ (e i)) ∧
      e ((0 : Fin (m + 2)).castAdd (n + 2)) = a ∧
      e (Fin.natAdd (m + 2) (0 : Fin (n + 2))) = b := by
  let k := b - a
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hab.symm
  have hk1 : k ≠ 1 := by
    intro h
    apply hba
    rw [finRotate_apply]
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp h)
  have hkLast : k + 1 ≠ 0 := by
    intro h
    apply hab'
    rw [finRotate_apply]
    have heq : b + 1 = (k + 1) + a := by dsimp [k]; abel
    rw [h, zero_add] at heq
    exact heq.symm
  have hklo : 2 ≤ k.val := by
    have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have h1 : k.val ≠ 1 := by
      intro h
      apply hk1
      apply Fin.ext
      simpa only [Fin.val_one] using h
    omega
  have hkhi : k.val + 2 ≤ N + 4 := by
    by_contra h
    apply hkLast
    apply Fin.ext
    change (k.val + 1 % (N + 4)) % (N + 4) = 0
    rw [Nat.mod_eq_of_lt (by omega : 1 < N + 4)]
    have heq : k.val + 1 = N + 4 := by have := k.isLt; omega
    rw [heq, Nat.mod_self]
  let m := k.val - 2
  let n := N + 4 - k.val - 2
  have hm : m + 2 = k.val := by dsimp [m]; omega
  have hsize : (m + 2) + (n + 2) = N + 4 := by dsimp [m, n]; omega
  let e := (finCongr hsize).trans (finCycle a)
  refine ⟨m, n, e, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [m]
    omega
  · dsimp [n]
    omega
  · intro i
    change finCycle a (finCongr hsize (finRotate _ i)) =
      finRotate _ (finCycle a (finCongr hsize i))
    rw [finCongr_rotate]
    simp only [finCycle_apply, finRotate_apply]
    ac_rfl
  · change finCongr hsize ((0 : Fin (m + 2)).castAdd (n + 2)) + a = a
    have hz : finCongr hsize ((0 : Fin (m + 2)).castAdd (n + 2)) = 0 := by
      apply Fin.ext
      rfl
    rw [hz, zero_add]
  · change finCongr hsize (Fin.natAdd (m + 2) (0 : Fin (n + 2))) + a = b
    have heq : finCongr hsize (Fin.natAdd (m + 2) (0 : Fin (n + 2))) = k := by
      apply Fin.ext
      change m + 2 + 0 = k.val
      omega
    rw [heq]
    exact sub_add_cancel b a
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonDiagonalStrings
section
/-!
# Actual vertex strings for an arbitrary polygon diagonal

Cyclic relabeling splits the polygon at the prescribed endpoints,
preserving its boundary, inside, vertex set and simplicity. See
Erickson, Simple Polygons, pp. 8--9 and M76 derivation 112.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The vertices of either closed split string belong to the
original concatenated string. See M76 derivation 112. -/
theorem range_split_subset {E : Type*} {m n : ℕ}
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    range (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ⊆ range (Fin.append u v) ∧
      range (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) ⊆ range (Fin.append u v) := by
  have hu : range u ⊆ range (Fin.append u v) := by
    rintro x ⟨i, rfl⟩
    exact ⟨i.castAdd (n + 1), Fin.append_left u v i⟩
  have hv : range v ⊆ range (Fin.append u v) := by
    rintro x ⟨i, rfl⟩
    exact ⟨Fin.natAdd (m + 1) i, Fin.append_right u v i⟩
  rw [Fin.range_snoc, Fin.range_snoc]
  exact ⟨insert_subset (hv (mem_range_self 0)) hu,
    insert_subset (hu (mem_range_self 0)) hv⟩

/-- Distinct nonadjacent endpoints determine consecutive vertex
strings, each of length at least two, for the same simple polygon.
The closed split cycles are strictly shorter. See derivation 112. -/
theorem exists_strings_at_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (P : Polygon E (N + 4)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (a b : Fin (N + 4))
    (hab : a ≠ b) (hba : b ≠ finRotate (N + 4) a)
    (hab' : a ≠ finRotate (N + 4) b) :
    ∃ (m n : ℕ) (u : Fin (m + 2) → E) (v : Fin (n + 2) → E),
      m + 3 < N + 4 ∧ n + 3 < N + 4 ∧
      Function.Injective (Fin.append u v) ∧ (mk (Fin.append u v)).HasSimplicialEdges ∧
      (mk (Fin.append u v)).boundary ℝ = P.boundary ℝ ∧
      (mk (Fin.append u v)).inside = P.inside ∧
      range (Fin.append u v) = range P ∧ u 0 = P a ∧ v 0 = P b := by
  obtain ⟨m, n, e, hm, hn, he, ha, hb⟩ := Fin.exists_cyclic_diagonal_split a b hab hba hab'
  let u : Fin (m + 2) → E := fun i => P (e (i.castAdd (n + 2)))
  let v : Fin (n + 2) → E := fun i => P (e (Fin.natAdd (m + 2) i))
  have hfun : Fin.append u v = P ∘ e := by
    funext i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right] <;> rfl
  have hpoly : mk (Fin.append u v) = P.reindex e := congrArg mk hfun
  refine ⟨m, n, u, v, hm, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfun]
    exact hinj.comp e.injective
  · rw [hpoly]
    exact P.hasSimplicialEdges_reindex hP e he
  · rw [hpoly]
    exact P.boundary_reindex e he
  · rw [hpoly]
    exact P.inside_reindex e he
  · rw [hfun]
    exact e.surjective.range_comp P
  · exact congrArg P ha
  · exact congrArg P hb

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitIndex
section
/-!
# Exact crossing-index addition for split vertex strings

Reversing an edge negates its signed ray contribution. The two
added diagonal edges therefore cancel for every query. See
Erickson, Simple Polygons, pp. 8--9 and M76 derivation 103.
-/

set_option autoImplicit false

namespace PlanarSegment

/-- Reversing a nonvertical line does not change its height
graph, including outside the segment. See M76 derivation 103. -/
theorem height_swap {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) (x : ℝ) :
    height b a x = height a b x := by
  simp only [height, AffineMap.lineMap_apply_module', smul_eq_mul]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hab.symm]
  ring

/-- Reversing an edge negates its crossing contribution for every
query. Vertical edges have zero contribution in both directions.
See Erickson pp. 8--9 and M76 derivation 103. -/
theorem crossingContribution_swap (a b q : ℝ × ℝ) :
    crossingContribution b a q = -crossingContribution a b q := by
  by_cases hab : a.1 = b.1
  · simp [crossingContribution, hab]
  · unfold crossingContribution aboveLine
    rw [height_swap hab]
    ring

end PlanarSegment

/-- The two cyclic strings obtained by adding opposite copies of
a diagonal have crossing indices summing to the original index.
This algebraic identity does not require simplicity or nonvertical
edges. See Erickson pp. 8--9 and M76 derivation 103. -/
theorem Polygon.crossingIndex_append_split {m n : ℕ}
    (u : Fin (m + 1) → ℝ × ℝ) (v : Fin (n + 1) → ℝ × ℝ) (q : ℝ × ℝ) :
    (Polygon.mk (Fin.append u v)).crossingIndex q =
      (Polygon.mk (Fin.snoc u (v 0))).crossingIndex q +
        (Polygon.mk (Fin.snoc v (u 0))).crossingIndex q := by
  apply Fin.cyclicEdgeSum_append_split (fun a b => PlanarSegment.crossingContribution a b q)
  rw [PlanarSegment.crossingContribution_swap (u 0) (v 0), add_neg_cancel]
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonExteriorIndex
section
/-!
# Crossing-index constancy and its exterior value

The locally constant index is constant on each preconnected
complementary set and zero on the unbounded component. See
Erickson, Simple Polygons, pp. 4--6 and M76 derivation 101.
-/

set_option autoImplicit false

open Set Metric PlanarSegment
open scoped BigOperators

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) n)

/-- The index is constant on a preconnected ambient subset of
the complement. See Erickson p. 4 and M76 derivation 101. -/
theorem crossingIndex_eq_on_preconnected (hnv : P.HasNonverticalEdges)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    {x y : ℝ × ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    P.crossingIndex x = P.crossingIndex y := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let f : S → ↥((P.boundary ℝ)ᶜ) := fun q => ⟨q.val, hsub q.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact ((P.isLocallyConstant_crossingIndex hnv).comp_continuous hf).apply_eq_of_preconnectedSpace
    ⟨x, hx⟩ ⟨y, hy⟩

/-- A query strictly left of every vertex has crossing index zero,
even for a degenerate polygon. See Erickson pp. 4--6 and derivation 101. -/
theorem crossingIndex_eq_zero_of_left {q : ℝ × ℝ}
    (hq : ∀ i, q.1 < (P i).1) : P.crossingIndex q = 0 := by
  unfold crossingIndex
  apply Finset.sum_eq_zero
  intro i _
  simp only [crossingContribution, horizontalStep, if_neg (not_le_of_gt (hq i)),
    if_neg (not_le_of_gt (hq (finRotate n i))), sub_self, zero_mul]

/-- The crossing index vanishes on an unbounded complementary
component, without a simplicity hypothesis on the polygon.
See Erickson pp. 4--6 and M76 derivation 101. -/
theorem crossingIndex_eq_zero_of_unbounded_component (hnv : P.HasNonverticalEdges)
    {x : ℝ × ℝ} (hx : x ∈ (P.boundary ℝ)ᶜ)
    (hunbounded : ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ x)) :
    P.crossingIndex x = 0 := by
  obtain ⟨r, hr, hbound⟩ := P.isCompact_boundary.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  have hdim : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num [Module.finrank_prod]
  have hinter : ((closedBall (0 : ℝ × ℝ) r)ᶜ ∩
      connectedComponentIn (P.boundary ℝ)ᶜ x).Nonempty := by
    by_contra h
    apply hunbounded
    apply (isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := r)).subset
    intro y hy
    by_contra hyr
    exact h ⟨y, hyr, hy⟩
  have hc := (isConnected_compl_closedBall_zero hdim r).isPreconnected
  have hext : (closedBall (0 : ℝ × ℝ) r)ᶜ ⊆
      connectedComponentIn (P.boundary ℝ)ᶜ x :=
    hc.subset_connectedComponentIn_of_inter_nonempty
      (compl_subset_compl.mpr hbound) hinter
  let q : ℝ × ℝ := (-r - 1, 0)
  have hqnorm : r < ‖q‖ := by
    have hfst := norm_fst_le q
    have hneg : -r - 1 < 0 := by linarith
    simp only [q, Real.norm_eq_abs, abs_of_neg hneg] at hfst
    linarith
  have hqC : q ∈ connectedComponentIn (P.boundary ℝ)ᶜ x :=
    hext (by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hqnorm)
  have hleft (i : Fin n) : q.1 < (P i).1 := by
    have hi : P i ∈ P.boundary ℝ := mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
    have hnorm : ‖P i‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using hbound hi
    have hfst : |(P i).1| ≤ r := (norm_fst_le (P i)).trans hnorm
    have hlow := (abs_le.mp hfst).1
    change -r - 1 < (P i).1
    linarith
  calc
    P.crossingIndex x = P.crossingIndex q :=
      P.crossingIndex_eq_on_preconnected hnv isPreconnected_connectedComponentIn
        (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx) hqC
    _ = 0 := P.crossingIndex_eq_zero_of_left hleft

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonUnitJump
section
/-!
# Unit jumps of the polygon crossing index

The two local sides of a regular edge have crossing indices
differing by one in absolute value. See Erickson, Simple
Polygons, pp. 4--6 and M76 derivation 101.
-/

set_option autoImplicit false

open Set Filter PlanarSegment
open scoped Topology

namespace Polygon

/-- A simple nonvertical polygon has complementary points with
crossing-index difference exactly +1 or -1. See Erickson
pp. 4--6 and M76 derivation 101. -/
theorem exists_crossingIndex_unit_jump {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (hnv : P.HasNonverticalEdges) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.crossingIndex a - P.crossingIndex b = 1 ∨
      P.crossingIndex a - P.crossingIndex b = -1 := by
  obtain ⟨q, hqi, hreg, hother⟩ := P.exists_regular_point_on_edge hP hinj hnv 0
  have hqv : q ∉ range P := by
    rintro ⟨j, rfl⟩
    exact hreg j rfl
  have hsegment := (mem_segment_iff (hnv 0)).mp (show
      q ∈ segment ℝ (P 0) (P (finRotate (n + 3) 0)) by
    simpa only [edgeSet, affineSegment_eq_segment] using hqi)
  let d := horizontalStep (P 0).1 q - horizontalStep (P (finRotate (n + 3) 0)).1 q
  have hd : d = 1 ∨ d = -1 := by
    rcases mem_uIcc.mp hsegment.1 with h | h
    · have hb := lt_of_le_of_ne h.2 (hreg _)
      left
      norm_num only [d, horizontalStep, if_pos h.1, if_neg (not_le_of_gt hb)]
    · have ha := lt_of_le_of_ne h.2 (hreg _)
      right
      norm_num only [d, horizontalStep, if_pos h.1, if_neg (not_le_of_gt ha)]
  have hlocal : ∀ᶠ y in 𝓝 q.2, (q.1, y) ∈ P.boundary ℝ ↔ y = q.2 := by
    have hc : Continuous (fun y : ℝ => (q.1, y)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto q.2).eventually
      (P.eventually_boundary_iff_single_edge hP hinj hqv hqi)] with y hy
    rw [hy, edgeSet, affineSegment_eq_segment, mem_segment_iff (hnv 0)]
    simpa only [hsegment.1, true_and] using
      (show y = height (P 0) (P (finRotate (n + 3) 0)) q.1 ↔ y = q.2 by rw [hsegment.2])
  have hnear := (P.eventually_crossingIndex_vertical hnv hqi hother).and hlocal
  obtain ⟨l, hl, hli, hlb⟩ := ((frequently_lt_nhds q.2).and_eventually hnear).exists
  obtain ⟨u, hu, hui, hub⟩ := ((frequently_gt_nhds q.2).and_eventually hnear).exists
  refine ⟨(q.1, l), fun h => hl.ne (hlb.mp h),
    (q.1, u), fun h => hu.ne' (hub.mp h), ?_⟩
  simp only [if_pos hl, mul_one] at hli
  simp only [if_neg (not_lt_of_ge hu.le), mul_zero, add_zero] at hui
  rw [hli, hui]
  change P.crossingIndex q + d - P.crossingIndex q = 1 ∨
    P.crossingIndex q + d - P.crossingIndex q = -1
  omega

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonIndexRegions
section
/-!
# The signed crossing index detects polygon regions

The index is zero outside and is a single value +1 or -1 inside.
No orientation is prescribed. See Erickson, Simple Polygons,
pp. 4--8 and M76 derivation 101.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
  (hnv : P.HasNonverticalEdges)

include hP hinj hnv

/-- The index of a simple nonvertical polygon is zero precisely
on its unbounded component and a constant +1 or -1 precisely on
its bounded component. See Erickson pp. 4--8 and derivation 101. -/
theorem exists_crossingIndex_region_value :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ q ∈ (P.boundary ℝ)ᶜ,
      (P.crossingIndex q = c ↔ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)) ∧
      (P.crossingIndex q = 0 ↔ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)) := by
  obtain ⟨a, ha, b, hb, habounded, hbunbounded, hcover⟩ :=
    P.exists_bounded_unbounded_complement_components hP hinj
  have hbzero := P.crossingIndex_eq_zero_of_unbounded_component hnv hb hbunbounded
  have hconstant {x q : ℝ × ℝ} (hx : x ∈ (P.boundary ℝ)ᶜ)
      (hq : q ∈ connectedComponentIn (P.boundary ℝ)ᶜ x) :
      P.crossingIndex q = P.crossingIndex x :=
    P.crossingIndex_eq_on_preconnected hnv isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) hq (mem_connectedComponentIn hx)
  have hvalues (q : ℝ × ℝ) (hq : q ∈ (P.boundary ℝ)ᶜ) :
      P.crossingIndex q = P.crossingIndex a ∨ P.crossingIndex q = 0 := by
    rcases hcover ▸ hq with hqa | hqb
    · exact Or.inl (hconstant ha hqa)
    · exact Or.inr ((hconstant hb hqb).trans hbzero)
  obtain ⟨x, hx, y, hy, hjump⟩ := P.exists_crossingIndex_unit_jump hP hinj hnv
  have hxvalue := hvalues x hx
  have hyvalue := hvalues y hy
  have hc : P.crossingIndex a = 1 ∨ P.crossingIndex a = -1 := by omega
  have hcne : P.crossingIndex a ≠ 0 := by omega
  refine ⟨P.crossingIndex a, hc, ?_⟩
  intro q hq
  rcases hcover ▸ hq with hqa | hqb
  · have hqvalue := hconstant ha hqa
    have hqbound : Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
      rwa [← connectedComponentIn_eq hqa]
    simp [hqvalue, hqbound, hcne]
  · have hqvalue := (hconstant hb hqb).trans hbzero
    have hqunbound : ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
      rwa [← connectedComponentIn_eq hqb]
    simp [hqvalue, hqunbound, hcne.symm]

/-- Zero index characterizes the unbounded component of a simple
nonvertical polygon. Boundary queries are excluded.
See Erickson pp. 4--6 and M76 derivation 101. -/
theorem crossingIndex_eq_zero_iff_unbounded {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    P.crossingIndex q = 0 ↔ ¬ Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q) := by
  obtain ⟨_, _, h⟩ := P.exists_crossingIndex_region_value hP hinj hnv
  exact (h q hq).2

/-- Off a simple nonvertical polygon, the signed crossing index
takes only the values -1, 0, and +1. See Erickson pp. 4--8 and
M76 derivation 101. -/
theorem crossingIndex_mem_three {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    P.crossingIndex q = -1 ∨ P.crossingIndex q = 0 ∨ P.crossingIndex q = 1 := by
  classical
  obtain ⟨c, hc, h⟩ := P.exists_crossingIndex_region_value hP hinj hnv
  by_cases hbound : Bornology.IsBounded (connectedComponentIn (P.boundary ℝ)ᶜ q)
  · have hqvalue := (h q hq).1.mpr hbound
    omega
  · exact Or.inr (Or.inl ((h q hq).2.mpr hbound))

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegionIndex
section
/-!
# Crossing-index tests for the canonical polygon regions

The canonical bounded and unbounded regions are detected by
nonzero and zero signed ray count. See Erickson, Simple Polygons,
pp. 4--8 and M76 derivations 101--102.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (hnv : P.HasNonverticalEdges)

include hP hinj hnv

/-- Off the boundary, a query is inside precisely when its
signed ray count is nonzero. See Erickson pp. 4--6 and derivation 101. -/
theorem mem_inside_iff_crossingIndex_ne_zero {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    q ∈ P.inside ↔ P.crossingIndex q ≠ 0 := by
  have hz := P.crossingIndex_eq_zero_iff_unbounded hP hinj hnv hq
  simpa only [inside, mem_ofPred_eq, hq, true_and, not_not] using (not_congr hz).symm

/-- Off the boundary, a query is outside precisely when its
signed ray count is zero. See Erickson pp. 4--6 and derivation 101. -/
theorem mem_outside_iff_crossingIndex_eq_zero {q : ℝ × ℝ} (hq : q ∈ (P.boundary ℝ)ᶜ) :
    q ∈ P.outside ↔ P.crossingIndex q = 0 := by
  have hz := P.crossingIndex_eq_zero_iff_unbounded hP hinj hnv hq
  simpa only [outside, mem_ofPred_eq, hq, true_and] using hz.symm

/-- Inside a simple polygon the index is +1 or -1, with the
sign depending on its orientation. See Erickson pp. 4--8 and
M76 derivation 101. -/
theorem crossingIndex_eq_one_or_neg_one_of_mem_inside {q : ℝ × ℝ} (hq : q ∈ P.inside) :
    P.crossingIndex q = 1 ∨ P.crossingIndex q = -1 := by
  have hne := (P.mem_inside_iff_crossingIndex_ne_zero hP hinj hnv hq.1).mp hq
  have hvalues := P.crossingIndex_mem_three hP hinj hnv hq.1
  omega

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegionNesting
section
/-!
# Nesting and intersections of polygon regions

Boundary containment in a closed inside implies containment
of insides. Disjoint open insides have closed intersection
equal to their common boundary. See Erickson, Simple Polygons,
pp. 8--9 and M76 derivation 102.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- An unbounded preconnected set avoiding the boundary lies
in the polygon's outside. Simplicity is not needed.
See M76 derivation 102. -/
theorem subset_outside_of_unbounded_preconnected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (P : Polygon E n)
    {S : Set E} (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (hunbounded : ¬ Bornology.IsBounded S) : S ⊆ P.outside := by
  intro q hq
  refine ⟨hsub hq, fun h => hunbounded ?_⟩
  exact h.subset (hS.subset_connectedComponentIn hq hsub)

/-- A polygon whose boundary lies in another simple polygon's
closed inside has an outside containing that polygon's outside.
See Erickson pp. 8--9 and M76 derivation 102. -/
theorem outside_subset_outside_of_boundary_subset {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) m)
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hboundary : Q.boundary ℝ ⊆ closure P.inside) : P.outside ⊆ Q.outside := by
  apply Q.subset_outside_of_unbounded_preconnected
    (P.isConnected_outside hP hinj).isPreconnected _ (P.not_isBounded_outside hP hinj)
  intro q hq hqQ
  have hqcl := hboundary hqQ
  rw [P.closure_inside hP hinj] at hqcl
  exact hqcl hq

/-- Containment of a simple polygon's boundary in another's
closed inside implies containment of their open insides.
See Erickson pp. 8--9 and M76 derivation 102. -/
theorem inside_subset_inside_of_boundary_subset {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hboundary : Q.boundary ℝ ⊆ closure P.inside) : Q.inside ⊆ P.inside := by
  have hout := P.outside_subset_outside_of_boundary_subset Q hP hinjP hboundary
  have hclosed : Q.inside ⊆ closure P.inside := by
    rw [P.closure_inside hP hinjP]
    intro q hq hqP
    exact Set.disjoint_left.mp Q.disjoint_inside_outside hq (hout hqP)
  have h := interior_maximal hclosed (Q.isOpen_inside hQ hinjQ)
  rwa [P.interior_closure_inside hP hinjP] at h

/-- Disjoint polygon insides have closed intersection equal to
their boundary intersection. See Erickson pp. 8--9 and derivation 102. -/
theorem closure_inside_inter_eq_boundary_inter {n m : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdis : Disjoint P.inside Q.inside) :
    closure P.inside ∩ closure Q.inside = P.boundary ℝ ∩ Q.boundary ℝ := by
  rw [← P.frontier_inside hP hinjP, ← Q.frontier_inside hQ hinjQ]
  apply Subset.antisymm
  · intro q hq
    refine ⟨⟨hq.1, ?_⟩, ⟨hq.2, ?_⟩⟩
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_right (P.isOpen_inside hP hinjP))
        (interior_subset hi) hq.2
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_left (Q.isOpen_inside hQ hinjQ))
        hq.1 (interior_subset hi)
  · exact inter_subset_inter frontier_subset_closure frontier_subset_closure

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegionPartition
section
/-!
# Partitioning a polygon region by an index-sum identity

Nested subpolygon boundaries, boundary coverage, and an exact
index-sum identity force disjoint insides and exact closed-region
coverage. See Erickson, Simple Polygons, pp. 8--9 and M76
derivation 102. Actual diagonal construction remains separate.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The region-partition step for two simple subpolygons, with
all geometric containment and signed-index hypotheses explicit.
See Erickson pp. 8--9 and M76 derivation 102. -/
theorem region_partition_of_index_sum {n m k : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (Q : Polygon (ℝ × ℝ) (m + 3))
    (R : Polygon (ℝ × ℝ) (k + 3))
    (hP : P.HasSimplicialEdges) (hiP : Function.Injective P) (hvP : P.HasNonverticalEdges)
    (hQ : Q.HasSimplicialEdges) (hiQ : Function.Injective Q) (hvQ : Q.HasNonverticalEdges)
    (hR : R.HasSimplicialEdges) (hiR : Function.Injective R) (hvR : R.HasNonverticalEdges)
    (hQP : Q.boundary ℝ ⊆ closure P.inside) (hRP : R.boundary ℝ ⊆ closure P.inside)
    (hcover : P.boundary ℝ ⊆ Q.boundary ℝ ∪ R.boundary ℝ)
    (hsum : ∀ q, P.crossingIndex q = Q.crossingIndex q + R.crossingIndex q) :
    Disjoint Q.inside R.inside ∧ closure P.inside = closure Q.inside ∪ closure R.inside := by
  have hQinside := P.inside_subset_inside_of_boundary_subset Q hP hiP hQ hiQ hQP
  have hRinside := P.inside_subset_inside_of_boundary_subset R hP hiP hR hiR hRP
  constructor
  · refine Set.disjoint_left.mpr fun q hqQ hqR => ?_
    have hpvalue := P.crossingIndex_eq_one_or_neg_one_of_mem_inside hP hiP hvP (hQinside hqQ)
    have hqvalue := Q.crossingIndex_eq_one_or_neg_one_of_mem_inside hQ hiQ hvQ hqQ
    have hrvalue := R.crossingIndex_eq_one_or_neg_one_of_mem_inside hR hiR hvR hqR
    have heq := hsum q
    omega
  · apply Subset.antisymm
    · intro q hq
      by_cases hqQ : q ∈ Q.boundary ℝ
      · left
        exact frontier_subset_closure (by rwa [Q.frontier_inside hQ hiQ])
      by_cases hqR : q ∈ R.boundary ℝ
      · right
        exact frontier_subset_closure (by rwa [R.frontier_inside hR hiR])
      have hqP : q ∉ P.boundary ℝ := fun h => (hcover h).elim hqQ hqR
      have hqinside : q ∈ P.inside := by
        rw [closure_eq_self_union_frontier, P.frontier_inside hP hiP] at hq
        exact hq.resolve_right hqP
      have hpne := (P.mem_inside_iff_crossingIndex_ne_zero hP hiP hvP hqP).mp hqinside
      by_cases hqi : q ∈ Q.inside
      · exact Or.inl (subset_closure hqi)
      · right
        apply subset_closure
        apply (R.mem_inside_iff_crossingIndex_ne_zero hR hiR hvR hqR).mpr
        have hqzero : Q.crossingIndex q = 0 := by
          by_contra hn
          exact hqi ((Q.mem_inside_iff_crossingIndex_ne_zero hQ hiQ hvQ hqQ).mpr hn)
        have heq := hsum q
        omega
    · exact union_subset (closure_mono hQinside) (closure_mono hRinside)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitRegions
section
/-!
# Region partition for an actual interior diagonal

An interior diagonal produces two simple polygons with disjoint
insides, exact closed-region coverage, and precisely the diagonal
as their closed-region intersection. The crossing-index proof
here assumes nonvertical edges. See Erickson, Simple Polygons,
pp. 8--9 and M76 derivation 104.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {m n : ℕ}

/-- Splitting preserves nonvertical edges when the new diagonal
is also nonvertical. See M76 derivation 104. -/
theorem hasNonverticalEdges_split (u : Fin (m + 1) → ℝ × ℝ)
    (v : Fin (n + 1) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasNonverticalEdges) (hd : (u 0).1 ≠ (v 0).1) :
    (mk (Fin.snoc u (v 0))).HasNonverticalEdges ∧
      (mk (Fin.snoc v (u 0))).HasNonverticalEdges := by
  constructor
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [finRotate_last, Fin.snoc_last, Fin.snoc_apply_zero] using hd.symm
    | cast i =>
      have hrot : finRotate ((m + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [hrot, Fin.snoc_castSucc, Fin.append_left, Fin.append_finRotate_castAdd] using
        hP (i.castAdd (n + 1))
  · intro i
    induction i using Fin.lastCases with
    | last => simpa only [finRotate_last, Fin.snoc_last, Fin.snoc_apply_zero] using hd
    | cast i =>
      have hrot : finRotate ((n + 1) + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
      simpa only [hrot, Fin.snoc_castSucc, Fin.append_right, Fin.append_finRotate_natAdd] using
        hP (Fin.natAdd (m + 1) i)

/-- A specified interior diagonal partitions the closed polygon
region into the two actual subpolygon regions, meeting exactly in
that diagonal. Both strings have at least two vertices. See
Erickson pp. 8--9 and M76 derivation 104. -/
theorem region_partition_split_of_nonvertical (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hvP : (mk (Fin.append u v)).HasNonverticalEdges)
    (hdv : (u 0).1 ≠ (v 0).1)
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.snoc u (v 0))).inside ∩ closure (mk (Fin.snoc v (u 0))).inside =
        segment ℝ (u 0) (v 0) := by
  have hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hdiagonal hx).1 hxb).elim
  have hs := hasSimplicialEdges_split u v hP hinj hchord
  have hi := injective_split u v hinj
  have hv := hasNonverticalEdges_split u v hvP hdv
  have hfront : frontier (mk (Fin.append u v)).inside = (mk (Fin.append u v)).boundary ℝ := by
    cases n <;> exact frontier_inside _ hP hinj
  have hb : (mk (Fin.append u v)).boundary ℝ ⊆ closure (mk (Fin.append u v)).inside := by
    rw [← hfront]
    exact frontier_subset_closure
  have hvertex (i) : (Fin.append u v) i ∈ (mk (Fin.append u v)).boundary ℝ := by
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [edgeSet, affineSegment_eq_segment]
    exact left_mem_segment ℝ _ _
  have hu : u 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_left] using hvertex ((0 : Fin (m + 2)).castAdd (n + 2))
  have hv0 : v 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_right] using hvertex (Fin.natAdd (m + 2) (0 : Fin (n + 2)))
  have hd : segment ℝ (u 0) (v 0) ⊆ closure (mk (Fin.append u v)).inside := by
    rw [← insert_endpoints_openSegment]
    exact insert_subset (hb hu) (insert_subset (hb hv0) (hdiagonal.trans subset_closure))
  have hboth : (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ ⊆
      closure (mk (Fin.append u v)).inside := by
    rw [boundary_split_union]
    exact union_subset hb hd
  have hcover : (mk (Fin.append u v)).boundary ℝ ⊆
      (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ := by
    rw [boundary_split_union]
    exact subset_union_left
  have hpartition :
      Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside := by
    cases n <;>
      exact region_partition_of_index_sum _ _ _ hP hinj hvP hs.1 hi.1 hv.1 hs.2 hi.2 hv.2
        (fun _ hx => hboth (Or.inl hx)) (fun _ hx => hboth (Or.inr hx)) hcover
        (crossingIndex_append_split u v)
  refine ⟨hpartition.1, hpartition.2, ?_⟩
  rw [closure_inside_inter_eq_boundary_inter _ _ hs.1 hi.1 hs.2 hi.2 hpartition.1]
  exact boundary_split_inter u v hP hinj hchord

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PolygonRegionAffineImage
section
/-!
# Affine coordinate changes preserve canonical polygon regions

Bounded complementary components are preserved by continuous affine
equivalences, so the polygon inside, outside and closed inside are
preserved. See Erickson, Simple Polygons, pp. 2--9 and M76 derivation 111.
-/

set_option autoImplicit false

open Set

/-- A continuous affine map between normed spaces is Lipschitz
with the norm of its linear part. See M76 derivation 111. -/
theorem ContinuousAffineMap.lipschitz {K E F : Type*}
    [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] (f : E →ᴬ[K] F) :
    LipschitzWith ‖f.contLinear‖₊ f := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have h : f.contLinear (x - y) = f x - f y := f.contLinear_map_vsub x y
  rw [← h]
  exact f.contLinear.le_opNorm (x - y)

/-- An invertible continuous affine map preserves and reflects
boundedness. See M76 derivation 111. -/
theorem ContinuousAffineEquiv.isBounded_image_iff {K E F : Type*}
    [NontriviallyNormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] (e : E ≃ᴬ[K] F) (s : Set E) :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  constructor
  · intro h
    have hb := e.symm.toContinuousAffineMap.lipschitz.isBounded_image h
    simpa only [image_image, ContinuousAffineEquiv.coe_toContinuousAffineMap,
      e.symm_apply_apply, image_id'] using hb
  · exact e.toContinuousAffineMap.lipschitz.isBounded_image

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private theorem complement_affineImage (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    ((P.affineImage e.toAffineEquiv.toAffineMap).boundary ℝ)ᶜ =
      e '' (P.boundary ℝ)ᶜ := by
  rw [P.affineImage_boundary]
  exact (e.toHomeomorph.image_compl _).symm

/-- Affine coordinates preserve membership in the canonical
inside, without a simplicity hypothesis. See M76 derivation 111. -/
theorem mem_inside_affineImage_iff (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) (x : E) :
    e x ∈ (P.affineImage e.toAffineEquiv.toAffineMap).inside ↔ x ∈ P.inside := by
  change (e x ∈ _ ∧ Bornology.IsBounded _) ↔ (x ∈ _ ∧ Bornology.IsBounded _)
  rw [complement_affineImage, e.injective.mem_set_image]
  by_cases hx : x ∈ (P.boundary ℝ)ᶜ
  · have hc : e '' connectedComponentIn (P.boundary ℝ)ᶜ x =
        connectedComponentIn (e '' (P.boundary ℝ)ᶜ) (e x) :=
      e.toHomeomorph.image_connectedComponentIn hx
    rw [← hc, e.isBounded_image_iff]
  · simp only [hx, false_and]

/-- The canonical inside commutes with continuous affine
equivalences. See M76 derivation 111. -/
theorem inside_affineImage (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    (P.affineImage e.toAffineEquiv.toAffineMap).inside = e '' P.inside := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [P.mem_inside_affineImage_iff, e.injective.mem_set_image]

/-- The canonical outside commutes with continuous affine
equivalences. See M76 derivation 111. -/
theorem outside_affineImage (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    (P.affineImage e.toAffineEquiv.toAffineMap).outside = e '' P.outside := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [e.injective.mem_set_image]
  change (e x ∈ _ ∧ ¬ Bornology.IsBounded _) ↔ (x ∈ _ ∧ ¬ Bornology.IsBounded _)
  rw [complement_affineImage, e.injective.mem_set_image]
  by_cases hx : x ∈ (P.boundary ℝ)ᶜ
  · have hc : e '' connectedComponentIn (P.boundary ℝ)ᶜ x =
        connectedComponentIn (e '' (P.boundary ℝ)ᶜ) (e x) :=
      e.toHomeomorph.image_connectedComponentIn hx
    rw [← hc, e.isBounded_image_iff]
  · simp only [hx, false_and]

/-- Closed polygon regions commute with continuous affine
equivalences. See M76 derivation 111. -/
theorem closure_inside_affineImage (P : Polygon E n) (e : E ≃ᴬ[ℝ] F) :
    closure (P.affineImage e.toAffineEquiv.toAffineMap).inside = e '' closure P.inside := by
  rw [P.inside_affineImage]
  exact (e.toHomeomorph.image_closure _).symm

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PolygonRegionLinearImage
section
/-!
# Linear coordinate changes preserve canonical polygon regions

A continuous linear equivalence preserves boundedness and carries
complementary components onto complementary components. Therefore
it preserves the canonical inside and outside of every polygon.
See Erickson, Simple Polygons, pp. 2--9 and M76 derivation 105.
-/

set_option autoImplicit false

open Set

/-- A continuous linear equivalence preserves and reflects
boundedness, by the Lipschitz bounds for it and its inverse.
See M76 derivation 105. -/
theorem ContinuousLinearEquiv.isBounded_image_iff {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (e : E ≃L[𝕜] F) (s : Set E) :
    Bornology.IsBounded (e '' s) ↔ Bornology.IsBounded s := by
  exact e.toContinuousAffineEquiv.isBounded_image_iff s

namespace Polygon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A linear coordinate change preserves membership in the
canonical polygon inside. See M76 derivation 105. -/
theorem mem_inside_linearImage_iff (P : Polygon E n) (e : E ≃L[ℝ] F) (x : E) :
    e x ∈ (P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap).inside ↔ x ∈ P.inside := by
  exact P.mem_inside_affineImage_iff e.toContinuousAffineEquiv x

/-- The canonical inside of a linear-image polygon is exactly
the image of the original inside, without any simplicity or
dimension assumption. See M76 derivation 105. -/
theorem inside_linearImage (P : Polygon E n) (e : E ≃L[ℝ] F) :
    (P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap).inside = e '' P.inside := by
  exact P.inside_affineImage e.toContinuousAffineEquiv

/-- The canonical outside of a linear-image polygon is exactly
the image of its outside. See M76 derivation 105. -/
theorem outside_linearImage (P : Polygon E n) (e : E ≃L[ℝ] F) :
    (P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap).outside = e '' P.outside := by
  exact P.outside_affineImage e.toContinuousAffineEquiv

/-- Closed polygon regions commute with continuous linear
coordinate equivalences. See M76 derivation 105. -/
theorem closure_inside_linearImage (P : Polygon E n) (e : E ≃L[ℝ] F) :
    closure (P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap).inside =
      e '' closure P.inside := by
  exact P.closure_inside_affineImage e.toContinuousAffineEquiv

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonDiagonalPartition
section
/-!
# Interior diagonals partition polygon regions in arbitrary coordinates

One generic linear shear makes every original edge and the diagonal
nonvertical. Region invariance then transfers the partition to the
original coordinates. See Erickson, Simple Polygons, pp. 8--9 and
M76 derivation 105.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Distinct first coordinates of vertices give nonvertical edges
when there are at least two vertices. See M76 derivation 105. -/
theorem hasNonverticalEdges_of_injective_fst {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (hn : 2 ≤ n) (hinj : Function.Injective (fun i => (P i).1)) : P.HasNonverticalEdges := by
  let : NeZero n := ⟨by omega⟩
  intro i hi
  have hrot := (hinj hi).symm
  have h1 : (1 : Fin n) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [finRotate_apply, add_zero] using hrot)
  have hval := congrArg Fin.val h1
  change 1 % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  exact Nat.one_ne_zero hval

/-- A specified interior diagonal partitions the closed polygon
region into the two actual closed subpolygon regions. They have
disjoint insides and meet precisely in the diagonal, with no
coordinate restrictions. See Erickson pp. 8--9 and derivation 105. -/
theorem region_partition_split {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.snoc u (v 0))).inside ∩ closure (mk (Fin.snoc v (u 0))).inside =
        segment ℝ (u 0) (v 0) := by
  obtain ⟨e, he⟩ := (finite_range (Fin.append u v)).exists_planar_coordinates_injOn_fst
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  let u' := e ∘ u
  let v' := e ∘ v
  have hfun : Fin.append u' v' = e ∘ Fin.append u v := by
    funext i
    induction i using Fin.addCases <;> simp [u', v']
  have hmapP : mk (Fin.append u' v') = (mk (Fin.append u v)).affineImage f :=
    congrArg mk hfun
  have hmapQ : mk (Fin.snoc u' (v' 0)) = (mk (Fin.snoc u (v 0))).affineImage f := by
    change mk (Fin.snoc (e ∘ u) (e (v 0))) = mk (e ∘ Fin.snoc u (v 0))
    rw [Fin.comp_snoc]
  have hmapR : mk (Fin.snoc v' (u' 0)) = (mk (Fin.snoc v (u 0))).affineImage f := by
    change mk (Fin.snoc (e ∘ v) (e (u 0))) = mk (e ∘ Fin.snoc v (u 0))
    rw [Fin.comp_snoc]
  have hs : (mk (Fin.append u' v')).HasSimplicialEdges := by
    rw [hmapP]
    exact hasSimplicialEdges_affineImage _ hP f e.injective
  have hi : Function.Injective (Fin.append u' v') := by
    rw [hfun]
    exact e.injective.comp hinj
  have hfst : Function.Injective (fun i => ((Fin.append u' v') i).1) := by
    intro i j hij
    rw [hfun] at hij
    exact hinj (he (mem_range_self i) (mem_range_self j) hij)
  have hv := hasNonverticalEdges_of_injective_fst (mk (Fin.append u' v')) (by omega) hfst
  have hu : u 0 ∈ range (Fin.append u v) :=
    ⟨(0 : Fin (m + 2)).castAdd (n + 2), Fin.append_left u v 0⟩
  have hv0 : v 0 ∈ range (Fin.append u v) :=
    ⟨Fin.natAdd (m + 2) (0 : Fin (n + 2)), Fin.append_right u v 0⟩
  have hdv : (u' 0).1 ≠ (v' 0).1 := by
    intro h
    exact (Fin.append_injective_iff.mp hinj).2.2 0 0 (he hu hv0 h)
  have hd : openSegment ℝ (u' 0) (v' 0) ⊆ (mk (Fin.append u' v')).inside := by
    rw [hmapP, inside_linearImage]
    change openSegment ℝ (f (u 0)) (f (v 0)) ⊆ f '' (mk (Fin.append u v)).inside
    rw [← image_openSegment ℝ f]
    exact image_mono hdiagonal
  obtain ⟨hdis, hcover, hinter⟩ := region_partition_split_of_nonvertical u' v' hs hi hv hdv hd
  rw [hmapQ, hmapR, inside_linearImage, inside_linearImage] at hdis
  rw [hmapP, hmapQ, hmapR, closure_inside_linearImage,
    closure_inside_linearImage, closure_inside_linearImage] at hcover
  rw [hmapQ, hmapR, closure_inside_linearImage, closure_inside_linearImage] at hinter
  refine ⟨(disjoint_image_iff e.injective).mp hdis, ?_, ?_⟩
  · apply (image_injective.mpr e.injective)
    simpa only [image_union] using hcover
  · apply (image_injective.mpr e.injective)
    rw [image_inter e.injective]
    have hegd : e '' segment ℝ (u 0) (v 0) = segment ℝ (u' 0) (v' 0) :=
      image_segment ℝ f _ _
    rw [hegd]
    exact hinter

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialCompatibleUnion
section
/-!
# Unions of geometric complexes meeting along a common face

Cross-face compatibility permits a union with exactly the original
faces. A common face containing the carrier intersection supplies
that compatibility. See Erickson, Simple Polygons, pp. 8--9 and
M76 derivation 114.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]

/-- When two carriers meet only in a shared face, every pair of
cross faces satisfies the simplicial intersection law. The common
face can have any dimension. See M76 derivation 114. -/
theorem cross_inter_subset_of_common_face (C D : SimplicialComplex K E)
    (d : Finset E) (hdC : d ∈ C.faces) (hdD : d ∈ D.faces)
    (hinter : C.space ∩ D.space ⊆ convexHull K (d : Set E))
    {s t : Finset E} (hs : s ∈ C.faces) (ht : t ∈ D.faces) :
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hxd := hinter ⟨C.convexHull_subset_space hs hxs, D.convexHull_subset_space ht hxt⟩
  have hsd := C.inter_subset_convexHull hs hdC ⟨hxs, hxd⟩
  have htd := D.inter_subset_convexHull ht hdD ⟨hxt, hxd⟩
  have heq := (C.indep hdC).convexHull_inter
    (t₁ := s ∩ d) (t₂ := t ∩ d) Finset.inter_subset_right Finset.inter_subset_right
  simp only [Finset.coe_inter] at heq
  have hx : x ∈ convexHull K (((s : Set E) ∩ d) ∩ ((t : Set E) ∩ d)) := by
    rw [heq]
    exact ⟨hsd, htd⟩
  have hsub : (((s : Set E) ∩ d) ∩ ((t : Set E) ∩ d)) ⊆ (s : Set E) ∩ t :=
    fun _ h => ⟨h.1.1, h.2.1⟩
  exact convexHull_mono hsub hx

omit [IsStrictOrderedRing K]

/-- Unite geometric complexes whose cross faces satisfy the
intersection law. No subdivision or new face is introduced.
See M76 derivation 114. -/
def unionOfCompatible (C D : SimplicialComplex K E)
    (hcross : ∀ s ∈ C.faces, ∀ t ∈ D.faces,
      convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
        convexHull K ((s : Set E) ∩ t)) : SimplicialComplex K E where
  faces := C.faces ∪ D.faces
  isRelLowerSet_faces := by
    rintro s (hs | hs)
    · exact ⟨C.nonempty_of_mem_faces hs, fun t hts ht => Or.inl (C.down_closed hs hts ht)⟩
    · exact ⟨D.nonempty_of_mem_faces hs, fun t hts ht => Or.inr (D.down_closed hs hts ht)⟩
  indep := by
    rintro s (hs | hs)
    · exact C.indep hs
    · exact D.indep hs
  inter_subset_convexHull := by
    rintro s t (hs | hs) (ht | ht)
    · exact C.inter_subset_convexHull hs ht
    · exact hcross s hs t ht
    · simpa only [inter_comm] using hcross t ht s hs
    · exact D.inter_subset_convexHull hs ht

variable (C D : SimplicialComplex K E)
  (hcross : ∀ s ∈ C.faces, ∀ t ∈ D.faces,
    convexHull K (s : Set E) ∩ convexHull K (t : Set E) ⊆
      convexHull K ((s : Set E) ∩ t))

/-- The compatible union has exactly the union of the face sets.
See M76 derivation 114. -/
theorem faces_unionOfCompatible : (C.unionOfCompatible D hcross).faces = C.faces ∪ D.faces := rfl

/-- The compatible union has exactly the union of the carriers.
See M76 derivation 114. -/
theorem space_unionOfCompatible : (C.unionOfCompatible D hcross).space = C.space ∪ D.space := by
  ext x
  simp only [mem_space_iff, faces_unionOfCompatible, mem_union]
  aesop

/-- The compatible union has exactly the union of the vertex sets.
See M76 derivation 114. -/
theorem vertices_unionOfCompatible :
    (C.unionOfCompatible D hcross).vertices = C.vertices ∪ D.vertices := rfl

/-- Finite geometric complexes have finite compatible union.
See M76 derivation 114. -/
theorem finite_faces_unionOfCompatible (hC : C.faces.Finite) (hD : D.faces.Finite) :
    (C.unionOfCompatible D hcross).faces.Finite := hC.union hD

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangulationGluing
section
/-!
# Gluing the two triangulations along a polygon diagonal

The common edge supplies the cross-face intersection law, while
the actual vertex strings preserve each original boundary edge.
See Erickson, Simple Polygons, pp. 8--9 and M76 derivation 114.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- Frugal triangulations of the actual two diagonal subpolygons
unite to a frugal triangulation of the original polygon. Exact
region partition and the unsplit common edge ensure compatibility.
See Erickson pp. 8--9 and M76 derivation 114. -/
theorem exists_triangulation_of_split {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside)
    (C D : SimplicialComplex ℝ (ℝ × ℝ))
    (hC : (mk (Fin.snoc u (v 0))).IsTriangulation C)
    (hD : (mk (Fin.snoc v (u 0))).IsTriangulation D) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), (mk (Fin.append u v)).IsTriangulation K := by
  classical
  obtain ⟨_, hcover, hinter⟩ := region_partition_split u v hP hinj hdiagonal
  let d : Finset (ℝ × ℝ) := {u 0, v 0}
  have hdC : d ∈ C.faces := by
    have heq : (mk (Fin.snoc u (v 0))).edgeVertices (Fin.last (m + 2)) = d := by
      apply Finset.coe_injective
      rw [edgeVertices_snoc_last]
      simp [d, pair_comm]
    exact heq ▸ hC.edge_mem (Fin.last (m + 2))
  have hdD : d ∈ D.faces := by
    have heq : (mk (Fin.snoc v (u 0))).edgeVertices (Fin.last (n + 2)) = d := by
      apply Finset.coe_injective
      rw [edgeVertices_snoc_last]
      simp [d]
    exact heq ▸ hD.edge_mem (Fin.last (n + 2))
  have hCD : C.space ∩ D.space ⊆ convexHull ℝ (d : Set (ℝ × ℝ)) := by
    rw [hC.space_eq, hD.space_eq, hinter]
    simp only [d, Finset.coe_pair, convexHull_pair, Subset.rfl]
  have hcross := fun s hs t ht => C.cross_inter_subset_of_common_face D d hdC hdD hCD
    (s := s) (t := t) hs ht
  let K := C.unionOfCompatible D hcross
  refine ⟨K, ?_⟩
  constructor
  · exact C.finite_faces_unionOfCompatible D hcross hC.finite_faces hD.finite_faces
  · rw [C.space_unionOfCompatible, hC.space_eq, hD.space_eq]
    exact hcover.symm
  · intro x hx
    rcases hx with hx | hx
    · exact (range_split_subset u v).1 (hC.vertices_subset hx)
    · exact (range_split_subset u v).2 (hD.vertices_subset hx)
  · intro i
    change _ ∈ C.faces ∪ D.faces
    induction i using Fin.addCases with
    | left i =>
      rw [← edgeVertices_split_left u v i]
      exact Or.inl (hC.edge_mem i.castSucc)
    | right i =>
      rw [← edgeVertices_split_right u v i]
      exact Or.inr (hD.edge_mem i.castSucc)
  · intro s hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, hst, hcard⟩ := hC.pure s hs
      exact ⟨t, Or.inl ht, hst, hcard⟩
    · obtain ⟨t, ht, hst, hcard⟩ := hD.pure s hs
      exact ⟨t, Or.inr ht, hst, hcard⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCornerNormalization
section
/-!
# Supported axis coordinates at an extreme polygon vertex

The adjacent independent triple at a strict maximum is normalized
to the two coordinate unit vectors and zero. The transported height
supplies the supporting functional for the diagonal construction.
See Erickson, Simple Polygons, pp. 7--8 and M76 derivation 111.
-/

set_option autoImplicit false

open Set

private theorem independent_axis_corner :
    AffineIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, 0), (0, 1)] := by
  let S : AffineSubspace ℝ (ℝ × ℝ) :=
    (affineSpan ℝ {(1 : ℝ)}).comap
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap
  apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
  · norm_num
  · simp [S]
  · simp [S]
  · simp [S]

/-- Independent planar corners allow affine coordinates taking
their labeled vertices to the coordinate unit vectors and zero.
See M76 derivation 111. -/
theorem AffineIndependent.exists_axis_corner_coordinates {a b c : ℝ × ℝ}
    (h : AffineIndependent ℝ ![a, b, c]) :
    ∃ e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ), e a = (1, 0) ∧ e b = (0, 0) ∧ e c = (0, 1) := by
  let B : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨![a, b, c], h,
    h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C : AffineBasis (Fin 3) ℝ (ℝ × ℝ) :=
    ⟨![(1, 0), (0, 0), (0, 1)], independent_axis_corner,
      independent_axis_corner.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [Module.finrank_prod])⟩
  obtain ⟨e, he⟩ := B.exists_affineEquiv_map C 1
  exact ⟨e.toContinuousAffineEquiv, he 0, he 1, he 2⟩

namespace Polygon

/-- A simple planar polygon has a normalized corner and a linear
supporting height with positive value on the exterior negative
diagonal. No general-position restriction on other vertices is
needed. See Erickson pp. 7--8 and M76 derivation 111. -/
theorem exists_supported_axis_corner {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ (i : Fin (n + 3)) (e : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ))
      (L : (ℝ × ℝ) →ₗ[ℝ] ℝ),
      e (P ((finRotate (n + 3)).symm i)) = (1, 0) ∧
      e (P i) = (0, 0) ∧ e (P (finRotate (n + 3) i)) = (0, 1) ∧
      (∀ j, L (e (P j)) ≤ 0) ∧ 0 < L (-1, -1) := by
  obtain ⟨H, i, _, hmax, hind⟩ := P.exists_nondegenerate_strict_max hP hinj
  obtain ⟨e, hprev, hcenter, hnext⟩ := hind.exists_axis_corner_coordinates
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := H.comp e.symm.toAffineEquiv.linear.toLinearMap
  have hL : ∀ x, L (e x) = H x - H (P i) := by
    intro x
    have hx : e.symm.toAffineEquiv.linear (e x) = x - P i := by
      have he := e.symm.toAffineEquiv.toAffineMap.linearMap_vsub (e x) (e (P i))
      change e.symm.toAffineEquiv.linear (e x - e (P i)) =
        e.symm (e x) - e.symm (e (P i)) at he
      simp only [e.symm_apply_apply] at he
      simpa only [hcenter, show (0, 0) = (0 : ℝ × ℝ) from rfl,
        sub_zero] using he
    change H (e.symm.toAffineEquiv.linear (e x)) = _
    rw [hx, map_sub]
  have hpne : (finRotate (n + 3)).symm i ≠ i := by
    intro heq
    have h := hprev
    rw [heq, hcenter] at h
    norm_num at h
  have hnne : finRotate (n + 3) i ≠ i := by
    intro heq
    have h := hnext
    rw [heq, hcenter] at h
    norm_num at h
  have hp : L (1, 0) < 0 := by
    rw [← hprev, hL]
    exact sub_neg.mpr (hmax _ hpne)
  have hn : L (0, 1) < 0 := by
    rw [← hnext, hL]
    exact sub_neg.mpr (hmax _ hnne)
  refine ⟨i, e, L, hprev, hcenter, hnext, ?_, ?_⟩
  · intro j
    rw [hL]
    by_cases hji : j = i
    · simp only [hji, sub_self, le_refl]
    · exact (sub_neg.mpr (hmax j hji)).le
  · have heq : ((-1 : ℝ), (-1 : ℝ)) = -((1, 0) + (0, 1) : ℝ × ℝ) := by
      ext <;> norm_num
    rw [heq, map_neg, map_add]
    linarith

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PlanarSegmentCap
section
/-!
# A segment entering a triangular cap has an endpoint there

If a segment avoids the two coordinate sides of an open triangular
cap, any intersection with the cap forces an endpoint inside.
This is the elementary visibility step in the corner argument
for Erickson's interior-diagonal lemma, pp. 7--8. See M76
derivation 106 for the detailed argument.
-/

set_option autoImplicit false

open Set

namespace PlanarSegment

private theorem sum_mem_uIcc {a b q : ℝ × ℝ} (hq : q ∈ segment ℝ a b) :
    q.1 + q.2 ∈ uIcc (a.1 + a.2) (b.1 + b.2) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have h := mem_image_of_mem L.toAffineMap hq
  rw [image_segment, segment_eq_uIcc] at h
  exact h

private theorem positive_of_low_endpoint {a b q : ℝ × ℝ} {h : ℝ}
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 < h) (hah : a.1 + a.2 < h)
    (havoid : ∀ r ∈ segment ℝ a b,
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h))) :
    0 < a.1 ∧ 0 < a.2 := by
  by_contra hpos
  have hmin : min a.1 a.2 ≤ 0 := by
    simpa only [not_and_or, not_lt, min_le_iff] using hpos
  have hcont : Continuous (fun r : ℝ × ℝ => min r.1 r.2) := continuous_fst.min continuous_snd
  obtain ⟨r, hr, hzero⟩ := (convex_segment (𝕜 := ℝ) a q).isPreconnected.intermediate_value
    (left_mem_segment ℝ a q) (right_mem_segment ℝ a q) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (min a.1 a.2) (min q.1 q.2) from
      ⟨hmin, le_min hqx.le hqy.le⟩)
  change min r.1 r.2 = 0 at hzero
  have hrab : r ∈ segment ℝ a b :=
    (convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hq hr
  have hrh : r.1 + r.2 < h :=
    lt_of_le_of_lt (sum_mem_uIcc hr).2 (max_lt hah hqh)
  have hrnonneg : 0 ≤ r.1 ∧ 0 ≤ r.2 := le_min_iff.mp hzero.ge
  have haxis : r.1 = 0 ∨ r.2 = 0 := by
    rcases le_total r.1 r.2 with hle | hle
    · exact Or.inl (by rwa [min_eq_left hle] at hzero)
    · exact Or.inr (by rwa [min_eq_right hle] at hzero)
  apply havoid r hrab
  rcases haxis with hx | hy
  · exact Or.inl ⟨hx, hrnonneg.2, by simpa only [hx, zero_add] using hrh⟩
  · exact Or.inr ⟨hy, hrnonneg.1, by simpa only [hy, add_zero] using hrh⟩

/-- A segment entering an open triangular cap while avoiding both
coordinate sides below its top line has an endpoint in the cap.
See Erickson's diagonal lemma, pp. 7--8, and M76 derivation 106. -/
theorem endpoint_mem_cap_of_inter {a b q : ℝ × ℝ} {h : ℝ}
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 < h)
    (havoid : ∀ r ∈ segment ℝ a b,
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h))) :
    (0 < a.1 ∧ 0 < a.2 ∧ a.1 + a.2 < h) ∨
      (0 < b.1 ∧ 0 < b.2 ∧ b.1 + b.2 < h) := by
  have hlow := min_le_iff.mp (sum_mem_uIcc hq).1
  rcases hlow with ha | hb
  · have hh := ha.trans_lt hqh
    have hp := positive_of_low_endpoint hq hqx hqy hqh hh havoid
    exact Or.inl ⟨hp.1, hp.2, hh⟩
  · have hh := hb.trans_lt hqh
    have hp := positive_of_low_endpoint (by rwa [segment_symm]) hqx hqy hqh hh
      (fun r hr => havoid r (by rwa [segment_symm] at hr))
    exact Or.inr ⟨hp.1, hp.2, hh⟩

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCornerCap
section
/-!
# A vertex-free triangular corner cap misses the polygon boundary

In coordinates with adjacent vertices (1,0), (0,0), (0,1),
polygon edges cannot enter an empty open cap through the two
coordinate sides. See the interior-diagonal lemma in Erickson,
Simple Polygons, pp. 7--8 and the detailed M76 derivation 106.
-/

set_option autoImplicit false

open Set

namespace Polygon

private theorem eq_endpoint_of_mem_two_edges {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {i j : Fin (n + 3)} (hne : j ≠ i) {q : ℝ × ℝ}
    (hqj : q ∈ P.edgeSet ℝ j) (hqi : q ∈ P.edgeSet ℝ i) :
    q = P i ∨ q = P (finRotate (n + 3) i) := by
  by_cases hv : q ∈ range P
  · obtain ⟨k, rfl⟩ := hv
    exact Or.imp (congrArg P) (congrArg P) ((P.vertex_mem_edgeSet_iff hP hinj k i).mp hqi)
  · exact (hne (P.eq_of_mem_edgeSets_of_not_vertex hP hinj hv hqj hqi)).elim

/-- An open cap below height at most one contains no boundary point
if it contains no polygon vertex, in normalized adjacent-corner
coordinates. No inside classification is asserted here.
See Erickson pp. 7--8 and M76 derivation 106. -/
theorem disjoint_boundary_corner_cap {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 3))
    (hprev : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1)) {h : ℝ} (hh : h ≤ 1)
    (hvertices : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 < h)) :
    Disjoint {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} (P.boundary ℝ) := by
  apply Set.disjoint_left.mpr
  intro q hq hqb
  obtain ⟨j, hqj⟩ := mem_iUnion.mp hqb
  have hseg : segment ℝ (P j) (P (finRotate (n + 3) j)) = P.edgeSet ℝ j := by
    rw [edgeSet, affineSegment_eq_segment]
  have hji : j ≠ i := by
    rintro rfl
    have hmem : q ∈ segment ℝ (0, 0) (0, 1) := by
      simpa only [edgeSet, affineSegment_eq_segment, hcenter, hnext] using hqj
    have hx : q.1 = 0 := by
      simpa only [segment_same, mem_singleton_iff] using
        (Prod.segment_subset (𝕜 := ℝ) (0, 0) (0, 1) hmem).1
    exact hq.1.ne' hx
  have hjprev : j ≠ (finRotate (n + 3)).symm i := by
    rintro rfl
    have hmem : q ∈ segment ℝ (1, 0) (0, 0) := by
      simpa only [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply,
        hprev, hcenter] using hqj
    have hy : q.2 = 0 := by
      simpa only [segment_same, mem_singleton_iff] using
        (Prod.segment_subset (𝕜 := ℝ) (1, 0) (0, 0) hmem).2
    exact hq.2.1.ne' hy
  have horigin : (0, 0) ∉ P.edgeSet ℝ j := by
    rw [← hcenter, P.vertex_mem_edgeSet_iff hP hinj]
    rintro (hij | hij)
    · exact hji hij.symm
    · apply hjprev
      simpa only [Equiv.symm_apply_apply] using
        (congrArg (finRotate (n + 3)).symm hij).symm
  have havoid : ∀ r ∈ segment ℝ (P j) (P (finRotate (n + 3) j)),
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h)) := by
    intro r hr haxis
    have hrj : r ∈ P.edgeSet ℝ j := hseg ▸ hr
    rcases haxis with ⟨hx, hry, hrh⟩ | ⟨hy, hrx, hrh⟩
    · have hri : r ∈ P.edgeSet ℝ i := by
        rw [edgeSet, affineSegment_eq_segment, hcenter, hnext]
        refine ⟨1 - r.2, r.2, by linarith, hry, by ring, ?_⟩
        ext <;> simp [hx]
      rcases eq_endpoint_of_mem_two_edges P hP hinj hji hrj hri with heq | heq
      · exact horigin (by simpa only [heq, hcenter] using hrj)
      · have hy1 : r.2 = 1 := by rw [heq, hnext]
        linarith
    · have hri : r ∈ P.edgeSet ℝ ((finRotate (n + 3)).symm i) := by
        rw [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply, hprev, hcenter]
        refine ⟨r.1, 1 - r.1, hrx, by linarith, by ring, ?_⟩
        ext <;> simp [hy]
      rcases eq_endpoint_of_mem_two_edges P hP hinj hjprev hrj hri with heq | heq
      · have hx1 : r.1 = 1 := by rw [heq, hprev]
        linarith
      · exact horigin (by simpa only [heq, Equiv.apply_symm_apply, hcenter] using hrj)
  rcases PlanarSegment.endpoint_mem_cap_of_inter (hseg.symm ▸ hqj) hq.1 hq.2.1 hq.2.2 havoid with
    hj | hj
  · exact hvertices j hj
  · exact hvertices (finRotate (n + 3) j) hj

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonPreconnectedRegion
section
/-!
# Propagating polygon region membership across connected sets

A preconnected set avoiding the boundary belongs to the same
canonical region as any one of its points. This supports the
corner-cap inside classification for the diagonal lemma in
Erickson, pp. 7--8. See M76 derivation 106.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A preconnected set avoiding a polygon boundary and meeting
its inside is contained in the inside. Simplicity is not needed.
See M76 derivation 106. -/
theorem subset_inside_of_preconnected_inter (P : Polygon E n) {S : Set E}
    (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (hinter : (S ∩ P.inside).Nonempty) : S ⊆ P.inside := by
  obtain ⟨x, hxS, hxi⟩ := hinter
  intro y hy
  refine ⟨hsub hy, ?_⟩
  have heq := connectedComponentIn_eq (hS.subset_connectedComponentIn hxS hsub hy)
  rw [← heq]
  exact hxi.2

/-- A preconnected set avoiding a polygon boundary and meeting
its outside is contained in the outside. Simplicity is not needed.
See M76 derivation 106. -/
theorem subset_outside_of_preconnected_inter (P : Polygon E n) {S : Set E}
    (hS : IsPreconnected S) (hsub : S ⊆ (P.boundary ℝ)ᶜ)
    (hinter : (S ∩ P.outside).Nonempty) : S ⊆ P.outside := by
  obtain ⟨x, hxS, hxo⟩ := hinter
  intro y hy
  refine ⟨hsub hy, ?_⟩
  have heq := connectedComponentIn_eq (hS.subset_connectedComponentIn hxS hsub hy)
  rw [← heq]
  exact hxo.2

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSupportingHeight
section
/-!
# Supporting polygon heights and an exterior diagonal ray

Vertex height bounds extend to the full boundary. A strictly
positive-height ray is then in the canonical outside. This gives
the exterior side at the extreme corner in the diagonal argument;
see Erickson pp. 7--8 and M76 derivation 108.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- An affine height bound on vertices holds on the entire polygon
boundary, with no simplicity assumption. See M76 derivation 108. -/
theorem affine_height_le_on_boundary {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (P : Polygon E n) (L : E →ᵃ[ℝ] ℝ) {c : ℝ}
    (hL : ∀ i, L (P i) ≤ c) : ∀ q ∈ P.boundary ℝ, L q ≤ c := by
  intro q hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  have himg := mem_image_of_mem L hi
  rw [edgeSet, affineSegment_eq_segment, image_segment, segment_eq_uIcc] at himg
  exact himg.2.trans (max_le (hL i) (hL (finRotate n i)))

/-- A supporting linear height positive on the negative diagonal
places that whole open ray in the polygon outside. See M76
derivation 108. -/
theorem negative_diagonal_mem_outside {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ i, L (P i) ≤ 0)
    (hdir : 0 < L (-1, -1)) (t : ℝ) (ht : 0 < t) : (-t, -t) ∈ P.outside := by
  let S : Set (ℝ × ℝ) := (fun s : ℝ => (-s, -s)) '' Ioi 0
  have hconn : IsPreconnected S :=
    isPreconnected_Ioi.image _ (continuous_neg.prodMk continuous_neg).continuousOn
  have hsub : S ⊆ (P.boundary ℝ)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ hboundary
    have hb := P.affine_height_le_on_boundary L.toAffineMap hL _ hboundary
    have hvec : ((-s, -s) : ℝ × ℝ) = s • ((-1 : ℝ), (-1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    change L (-s, -s) ≤ 0 at hb
    rw [hvec, map_smul, smul_eq_mul] at hb
    exact (not_le_of_gt (mul_pos hs hdir)) hb
  have hunbounded : ¬ Bornology.IsBounded S := by
    intro hbounded
    obtain ⟨R, hR⟩ := hbounded.exists_norm_le
    let s := max R 0 + 1
    have hs : 0 < s := by dsimp [s]; linarith [le_max_right R 0]
    have hbound := hR (-s, -s) ⟨s, hs, rfl⟩
    have hnorm : ‖((-s, -s) : ℝ × ℝ)‖ = s := by
      simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos hs]
    rw [hnorm] at hbound
    dsimp [s] at hbound
    linarith [le_max_left R 0]
  exact P.subset_outside_of_unbounded_preconnected hconn hsub hunbounded ⟨t, ht, rfl⟩

end Polygon
end
