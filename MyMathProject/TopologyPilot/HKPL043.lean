-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Regular
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL028
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL040
import MyMathProject.TopologyPilot.HKPL041
import MyMathProject.TopologyPilot.HKPL042

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.BoundaryContactFaces
section
set_option maxHeartbeats 1200000
/-!
# Interior contact faces of a boundary-preserving motion

The actual endpoint face family preserves the provenance of every moved
zero vertex and zero edge. All other interior zero contacts have a
height-preserving chart of the whole endpoint carrier.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- Every positive-region interior zero contact of the actual endpoint
complex is a moved old zero vertex, a moved old zero-edge interior point,
or a constructed height-preserving crossing of the whole carrier. -/
theorem boundary_motion_interior_contact_cases
    (J K B : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (q : V3 → V2) (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (ell region : V3 →L[ℝ] ℝ)
    (hint : ∀ x ∈ K.space, x ∈ interior J.space → 0 < region x →
      q x ∈ interior (q '' K.space))
    {P₀ : Set V3} {ε : ℝ} (H : PLCarrierMotion J.space P₀ ε)
    (hH : K.AffineOnFaces (H.map 1))
    (hregion : ∀ x, region (H.map 1 x) = region x)
    (hzero : ∀ face ∈ K.faces, (∀ v ∈ face, ell (H.map 1 v) = 0) →
      ∀ v ∈ face, ell v = 0)
    (hfaces : B.faces = (fun face ↦ face.image (H.map 1)) '' K.faces)
    (happroach : ∀ x ∈ K.space, x ∈ interior J.space → 0 < region x → ell x = 0 →
      x ∈ closure (K.space ∩ {y | 0 < ell y})) :
    ∀ p ∈ B.space, p ∈ interior J.space → 0 < region p → ell p = 0 →
      (∃ v ∈ K.vertices, ell v = 0 ∧ H.map 1 v = p) ∨
      (∃ edge ∈ K.faces, edge.card = 2 ∧ (∀ v ∈ edge, ell v = 0) ∧
        (∀ v ∈ edge, ell (H.map 1 v) = 0) ∧
        p ∈ H.map 1 '' intrinsicInterior ℝ (convexHull ℝ (edge : Set V3))) ∨
      ∀ O : Set V3, IsOpen O → p ∈ O →
        ∃ T : OpenPartialHomeomorph V3 C3,
          p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
          LocallyPiecewiseAffineOn T T.source ∧
          LocallyPiecewiseAffineOn T.symm T.target ∧
          (∀ x ∈ T.source, x ∈ B.space ↔ (T x).1.1 = 0) ∧
          ∀ x ∈ T.source, ell x = (T x).2 := by
  classical
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hcq : K.AffineOnFaces (c ∘ q) :=
    hq.postcomp c.toContinuousLinearMap.toContinuousAffineMap
  have hcqi : InjOn (c ∘ q) K.space := c.injective.comp_injOn hi
  have hcint (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) : (c ∘ q) x ∈ interior ((c ∘ q) '' K.space) := by
    have h := c.toHomeomorph.image_interior (q '' K.space)
    change c '' interior (q '' K.space) = interior (c '' (q '' K.space)) at h
    have hm := mem_image_of_mem c (hint x hx hxJ hxR)
    rw [h] at hm
    simpa only [image_image, Function.comp_def] using hm
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hH.embeddedImage hHi
  have hBA : B = A := by
    apply SimplicialComplex.ext
    exact hfaces.trans (hH.embeddedImage_faces hHi).symm
  have hB : B.faces.Finite := hBA ▸ hH.embeddedImage_finite hHi hK
  have hBs : B.space = H.map 1 '' K.space :=
    (congrArg SimplicialComplex.space hBA).trans (hH.embeddedImage_space hHi)
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ ↦ (H.map 1).symm_apply_apply x
  have hparam : B.AffineOnFaces ((c ∘ q) ∘ (H.map 1).symm) := by
    rw [hBA]
    exact hH.comp_inverse_on_embeddedImage hcq hHi hleft
  have hparami : InjOn ((c ∘ q) ∘ (H.map 1).symm) B.space := by
    rw [hBA]
    exact hH.injOn_comp_inverse_on_embeddedImage hHi hcqi hleft
  have hparamimage : ((c ∘ q) ∘ (H.map 1).symm) '' B.space = (c ∘ q) '' K.space := by
    rw [hBs, image_image]
    congr 1
    funext x
    exact congrArg (c ∘ q) ((H.map 1).symm_apply_apply x)
  intro p hp hpJ hpR hpzero
  let x := (H.map 1).symm p
  have hxK : x ∈ K.space := by
    obtain ⟨y, hy, rfl⟩ := hBs.subset hp
    simpa only [x, (H.map 1).symm_apply_apply] using hy
  have hxp : H.map 1 x = p := (H.map 1).apply_symm_apply p
  have hxJ : x ∈ interior J.space := by
    have hinterior : H.map 1 '' interior J.space = interior J.space :=
      ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨y, hy, hyp⟩ := hinterior.symm.subset hpJ
    exact ((H.map 1).injective (hxp.trans hyp.symm)).symm ▸ hy
  have hxR : 0 < region x := by rw [← hregion x, hxp]; exact hpR
  obtain ⟨face, hf, hxf⟩ := K.exists_face_intrinsicInterior_of_finite hK hxK
  by_cases hz : ∀ v ∈ face, ell (H.map 1 v) = 0
  · have hfzero := hzero face hf hz
    have hxzero : ell x = 0 := convexHull_min hfzero
      ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap) (intrinsicInterior_subset hxf)
    have hcard := zero_face_card_le_two K hK hcq hcqi ell hf hfzero hxf
      (happroach x hxK hxJ hxR hxzero)
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hf)
    by_cases hone : face.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          intrinsicInterior_subset hxf
      exact Or.inl ⟨v, K.face_subset_vertices hf (Finset.mem_singleton_self v),
        hfzero v (Finset.mem_singleton_self v), hxv ▸ hxp⟩
    · exact Or.inr (Or.inl ⟨face, hf, by omega, hfzero, hz, x, hxf, hxp⟩)
  · right; right
    intro O hO hpO
    have hfree (s : Finset V3) (hs : s ∈ B.faces)
        (hps : p ∈ convexHull ℝ (s : Set V3)) : ∃ v ∈ s, ell v ≠ 0 := by
      rw [hfaces] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rw [Finset.coe_image, ← hH.image_convexHull ht] at hps
      obtain ⟨y, hyt, hyp⟩ := hps
      have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
      have hft := K.subset_of_mem_intrinsicInterior_face hf ht hxf (hxy.symm ▸ hyt)
      push Not at hz
      obtain ⟨v, hv, hvzero⟩ := hz
      exact ⟨H.map 1 v, Finset.mem_image.mpr ⟨v, hft hv, rfl⟩, hvzero⟩
    have hparamint : ((c ∘ q) ∘ (H.map 1).symm) p ∈
        interior (((c ∘ q) ∘ (H.map 1).symm) '' B.space) := by
      rw [hparamimage]
      exact hcint x hxK hxJ hxR
    exact exists_carrier_height_crossing B hB hparam hparami ell hp hpzero
      hparamint hfree hO hpO

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.LocalBranchCharts
section
set_option maxHeartbeats 1200000
/-!
# Local carrier crossings inside two-branch windows

Only the final restricted chart needs to lie in the interior region. The
original coordinate window may meet its boundary. Whole branch equations
are transported on that restricted source, with the left branch on the
first coordinate plane and the right branch on the last coordinate plane.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

theorem exists_two_branch_chart_of_local_carrier_chart
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (charts : ι → OpenPartialHomeomorph Y V3) (p : X → Y) (w : TwoBranchWindow p)
    (A : Set X) (Q : OpenPartialHomeomorph Y V3) (c : V3 ≃L[ℝ] C3)
    (J K : Set V3) (region W : Set Y)
    (hQw : Q.source ⊆ w.target)
    (hQPL : ∀ k, (charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hJ : J ⊆ Q.target)
    (hK : (w.right.trans Q) '' (A ∩ (w.right.trans Q).source) ∩ J = K)
    {z : V3} (hzJ : z ∈ interior J)
    (T : OpenPartialHomeomorph V3 C3) (hzT : z ∈ T.source) (hTz : T z = 0)
    (hTs : T.source ⊆ interior J ∩ (Q.target ∩ Q.symm ⁻¹' W))
    (hTPL : LocallyPiecewiseAffineOn T T.source)
    (hregion : ∀ y ∈ Q.source, Q y ∈ T.source → y ∈ region)
    (hleft : ∀ y ∈ Q.source, Q y ∈ T.source →
      (y ∈ p '' (A ∩ w.left.source) ↔ (T (Q y)).1.1 = 0))
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).2 = 0) :
    ∃ B : OpenPartialHomeomorph Y V3,
      Q.symm z ∈ B.source ∧ B (Q.symm z) = 0 ∧
      B.source ⊆ W ∩ (Q.source ∩ region) ∧
      (∀ k, (charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      p ⁻¹' B.source = (w.left.source ∩ p ⁻¹' B.source) ∪
        (w.right.source ∩ p ⁻¹' B.source) ∧
      (∀ y ∈ B.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (B y)).1.1 = 0) ∧
      ∀ y ∈ B.source, y ∈ p '' (A ∩ w.right.source) ↔ (c (B y)).2 = 0 := by
  let B := Q.trans (T.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzB : Q.symm z ∈ B.source := by
    refine ⟨Q.map_target (hJ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ T.source
    rwa [Q.right_inv (hJ (interior_subset hzJ))]
  have hvalue (y : Y) : c (B y) = T (Q y) := c.apply_symm_apply _
  have hsource (y : Y) (hy : y ∈ B.source) : y ∈ W ∩ (Q.source ∩ region) := by
    have hW : Q.symm (Q y) ∈ W := (hTs hy.2.1).2.2
    rw [Q.left_inv hy.1] at hW
    exact ⟨hW, hy.1, hregion y hy.1 hy.2.1⟩
  refine ⟨B, hzB, ?_, hsource, ?_, ?_, ?_, ?_⟩
  · change c.symm (T (Q (Q.symm z))) = 0
    rw [Q.right_inv (hJ (interior_subset hzJ)), hTz, map_zero]
  · intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have hf := (locallyPiecewiseAffineOn_affine
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hTPL
    exact (hf.comp (hQPL k).1).mono ((charts k).symm.trans B).open_source
      (fun x hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, mem_univ _⟩)
  · ext x
    constructor
    · intro hx
      rcases w.whole_preimage.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun h ↦ h.elim And.right And.right
  · intro y hy
    rw [hvalue]
    exact hleft y hy.1 hy.2.1
  · intro y hy
    have hyJ : Q y ∈ J := interior_subset (hTs hy.2.1).1
    have hright : y ∈ p '' (A ∩ w.right.source) ↔ Q y ∈ K := by
      rw [← hK]
      constructor
      · rintro ⟨x, ⟨hxA, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxA, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.right_eq x, hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.right_eq x, hxy]
      · rintro ⟨⟨x, ⟨hxA, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxA, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.right_eq x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rwa [congrFun w.right_eq x] at hxy
    rw [hright, hvalue]
    exact hTK (Q y) hy.2.1

/-- Swap the first and last carrier coordinates while preserving the source
and center. Exact height preservation supplies the new first-plane equation. -/
theorem exists_swapped_carrier_chart
    (K : Set V3) (ell : V3 → ℝ) (T : OpenPartialHomeomorph V3 C3)
    (hTPL : LocallyPiecewiseAffineOn T T.source)
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).1.1 = 0)
    (hheight : ∀ x ∈ T.source, (T x).2 = ell x) :
    ∃ B : OpenPartialHomeomorph V3 C3,
      B.source = T.source ∧ (∀ x, T x = 0 → B x = 0) ∧
      LocallyPiecewiseAffineOn B B.source ∧
      (∀ x ∈ B.source, ell x = 0 ↔ (B x).1.1 = 0) ∧
      ∀ x ∈ B.source, x ∈ K ↔ (B x).2 = 0 := by
  let swap : C3 ≃L[ℝ] C3 :=
    { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let B := T.trans swap.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext x; simp [B]
  refine ⟨B, hBs, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change swap (T x) = 0
    rw [hx, map_zero]
  · exact (locallyPiecewiseAffineOn_affine
      swap.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp hTPL
  · intro x hx
    change ell x = 0 ↔ (T x).2 = 0
    rw [hheight x (hBs.subset hx)]
  · intro x hx
    exact hTK x (hBs.subset hx)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryInteriorContacts
section
set_option maxHeartbeats 1200000
/-!
# All interior contacts of a boundary branch motion

The actual minimal endpoint face is a moved old zero vertex, a moved old
zero edge, or has nonzero height. The first two use the old ordinary germs;
the last uses the actual planar parameter and carrier crossing theorem.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 800000 in
theorem OriginalGeneralPositionData.boundary_interior_contact_chart
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (a : D) (w : TwoBranchWindow (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : PLCarrierMotion J.space C₀.space ε)
    (history : BoundaryMotionHistory data.initial.map (w.right.trans Q) c J C₀ B q ε H)
    (hJQ : J.space ⊆ Q.target)
    (hQPL : ∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (hplane : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (p : V3) (hpB : p ∈ B.space) (hpJ : p ∈ interior J.space)
    (hpR : 0 < (c p).1.1) (hpzero : (c p).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : OpenPartialHomeomorph V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      LocallyPiecewiseAffineOn T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ B.space ↔ (T x).2 = 0 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ambient_finite.subset history.sheet_subcomplex
  have hHK : K.AffineOnFaces (H.map 1) :=
    fun face hface => history.motion_affine face (history.sheet_subcomplex hface)
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  let region : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  have hparam (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) :
      history.parameter x ∈ interior (history.parameter '' K.space) := by
    have hn : history.parameter x ∉ sphere (0 : V2) 1 :=
      fun h => hxR.ne' ((history.parameter_rim x hx).mpr h)
    have hball : history.parameter x ∈ ball (0 : V2) 1 :=
      mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.parameter_inside hx))
        (fun heq => hn (mem_sphere.mpr heq)))
    exact (clipped_disk_parameter_interior data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.sheet_space
      history.parameter_inside history.parameter_right history.parameter_left x hx hxJ).2 hball
  have happroach (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) (hx0 : ell x = 0) :
      x ∈ closure (K.space ∩ {y | 0 < ell y}) :=
    (data.boundary_interior_signed_approach step a w c Q J K hJQ hQPL hQzero
      history.sheet_space hplane hbad x hx hxJ hxR hx0).1
  have hcases := boundary_motion_interior_contact_cases J K B hK history.parameter
    history.parameter_affine history.parameter_injective ell region hparam H hHK
    (history.region_height 1) history.zero_faces history.endpoint_faces happroach
    p hpB hpJ hpR hpzero
  rcases hcases with ⟨v, hvK, _hv0, rfl⟩ | ⟨edge, heK, he2, hezero, henew, hp⟩ | hfree
  · have hvB : H.map 1 v ∈ B.vertices := by
      have hBi : B = hHK.embeddedImage (H.map 1).injective.injOn := by
        ext1
        exact history.endpoint_faces.trans (hHK.embeddedImage_faces _).symm
      rw [hBi, hHK.embeddedImage_vertices]
      exact mem_image_of_mem (H.map 1) hvK
    exact data.boundary_moved_vertex_crossing step a w c Q J C₀ B q ε H history
      hJQ hQPL hQzero hplane hbad (H.map 1 v) hvB hpJ hpR hpzero O hO hpO
  · obtain ⟨T, hpT, hTs, hTzero, hTPL, hTK, hheight⟩ :=
      data.boundary_moved_edge_crossing step a w c Q J C₀ B q ε H history
        hJQ hQPL hQzero hplane hbad edge heK he2 hezero henew p hp hpJ hpR O hO hpO
    obtain ⟨T', hT's, hT'zero, hT'PL, hT'height, hT'K⟩ :=
      exists_swapped_carrier_chart B.space (fun x => (c x).2) T hTPL hTK hheight
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, hT'zero p hTzero,
      hT'PL, hT'height, hT'K⟩
  · obtain ⟨T, hpT, hTs, hTzero, hTPL, _hTinv, hTK, hheight⟩ := hfree O hO hpO
    obtain ⟨T', hT's, hT'zero, hT'PL, hT'height, hT'K⟩ :=
      exists_swapped_carrier_chart B.space ell T hTPL hTK (fun x hx => (hheight x hx).symm)
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, hT'zero p hTzero,
      hT'PL, hT'height, hT'K⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalBoundaryCrossings
section
set_option maxHeartbeats 1200000
/-!
# Whole interior and rim crossings of one boundary repair

The same actual boundary motion supplies both the rim half-space charts
and every interior crossing chart. The original triangulation and strict
signs are retained throughout, on the canonical initial disk.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

set_option maxHeartbeats 1600000 in
theorem OriginalGeneralPositionData.exists_boundary_operation_crossed_charts
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (data : OriginalGeneralPositionData step old) :
    let initial := data.initial
    ∀ a b : D, a ≠ b → (a : V2) ∈ Rim →
        step.projection (step.inclusion (initial.map a)) =
          step.projection (step.inclusion (initial.map b)) →
        ∀ U : Set s.Carrier, IsOpen U →
          step.projection (step.inclusion (initial.map a)) ∈ U →
          ∀ ε : ℝ, 0 < ε →
          ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
            (J C₀ B K : SimplicialComplex ℝ V3) (q : V3 → V2)
            (H : PLCarrierMotion J.space C₀.space ε)
            (G : I → t.Carrier ≃ₜ t.Carrier)
            (new : StageMarkedDisk t R Fmark base Jgroup)
            (eta : initial.rim.Homotopy new.rim),
            initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ w.target ∧ J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            Continuous (fun z : I × t.Carrier => G z.1 z.2) ∧
            Continuous (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
            (∀ x, G 0 x = x) ∧
            (∀ u, EqOn (G u)
              ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
                (w.right.trans Q).source) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
            (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' C₀.space)) ∧
            (∀ u, EqOn (G u) id w.left.source) ∧
            (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
              (G u) ⁻¹' frontier (t.projection ⁻¹' R) = frontier (t.projection ⁻¹' R) ∧
              (G u) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
            (∀ u k l, (t.charts k).symm.trans
              ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
            (∀ x, new.map x = G 1 (initial.map x)) ∧
            new.basepath = initial.basepath.trans (eta.evalAt squareRimBase) ∧
            B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
            B.space = (w.right.trans Q) ''
              (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = (w.right.trans Q) ''
              (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space ∧
            K.space = B.space ∩ {z | (c z).1.1 = 0} ∧
            B.AffineOnFaces q ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
            (∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim) ∧
            (∀ v ∈ K.vertices, (c v).2 ≠ 0) ∧
            (∀ z ∈ K.space, z ∈ interior J.space → (c z).2 = 0 →
              ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
                ∃ T : OpenPartialHomeomorph s.Carrier V3,
                  Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧ T.source ⊆ W ∩ Q.source ∧
                  (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                  (step.projection ∘ step.inclusion) ⁻¹' T.source =
                    (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                      (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                  (∀ y ∈ T.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (T y)).2) ∧
                  (∀ y ∈ T.source,
                    y ∈ frontier (s.projection ⁻¹' R) ↔ (c (T y)).2 = 0) ∧
                  (∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.left.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.1 = 0) ∧
                  ∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.right.source) ↔
                        0 ≤ (c (T y)).2 ∧ (c (T y)).1.2 = 0) ∧
            (∀ z ∈ B.space, z ∈ interior J.space → 0 < (c z).1.1 → (c z).2 = 0 →
              ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
                ∃ T : OpenPartialHomeomorph s.Carrier V3,
                  Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                  T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                  (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
                  (step.projection ∘ step.inclusion) ⁻¹' T.source =
                    (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                      (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                  (∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                  ∀ y ∈ T.source,
                    y ∈ (step.projection ∘ step.inclusion) ''
                      (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
            (∃ Small : Set t.Carrier,
              IsCompact Small ∧ IsCompact (Small ∪ G 1 '' Small) ∧
              Small ∪ G 1 '' Small ⊆ (w.right.trans Q).symm '' interior J.space ∧
              step.projection (step.inclusion (initial.map a)) ∈
                (step.projection ∘ step.inclusion) '' Small ∧
              ∀ u, EqOn (G u) id (initial.map '' D \ Small)) ∧
            Nonempty (BoundaryMotionHistory initial.map (w.right.trans Q) c J C₀ B q ε H) ∧
            (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (initial.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
                0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
            (∀ y ∈ Q.source,
              y ∈ (fun z : V2 × V2 ↦
                step.projection (step.inclusion (initial.map z.1))) '' data.exceptional →
              y = step.projection (step.inclusion (initial.map a))) ∧
            ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
              (first : Z.space ≃ₜ E.space),
              Z.faces.Finite ∧ E.faces.Finite ∧
              Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
                step.projection (step.inclusion (new.map z.1)) =
                  step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
              E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
                step.projection (step.inclusion (new.map x)) =
                  step.projection (step.inclusion (new.map y))} ∧
              first.IsFinitePL ∧ first.symm.IsFinitePL ∧
              ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  dsimp only
  intro a b hab haRim hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, hQPL, hbranches, hwhole, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath,
    hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi, hqD, hqrim, hvertices, hcross,
    ⟨history⟩, hregion, holdplane, hnewplane, hbad, relation⟩ :=
    OriginalGeneralPositionData.exists_boundary_crossed_charts_with_history step he hF hopen old
      data a b hab haRim hpair U hU haU ε hε
  have hJT : J.space ⊆ (w.right.trans Q).target := by
    intro z hz
    refine ⟨hJQ hz, ?_⟩
    exact w.right_target.symm.subset ((hQU (Q.map_target (hJQ hz))).2)
  let Small := (w.right.trans Q).symm '' closedBall (0 : V3) history.radius
  obtain ⟨hSmall, hSmallEnd, hSmallInner, hSmallFix⟩ :=
    branch_disk_change_support_with_endpoint (w.right.trans Q) (data.initial.map '' D)
      J.space history.sheet.space C₀.space history.radius history.closed_support hJT
      history.sheet_space history.protected_space H G hformula hGout hGprotected
  have hcenter : step.projection (step.inclusion (data.initial.map a)) ∈
      (step.projection ∘ step.inclusion) '' Small := by
    have hzeroBall : (0 : V3) ∈ closedBall (0 : V3) history.radius :=
      mem_closedBall_self history.radius_pos.le
    have hzeroT := hJT (interior_subset (history.closed_support hzeroBall))
    refine ⟨(w.right.trans Q).symm 0, ⟨0, hzeroBall, rfl⟩, ?_⟩
    have hzeroQ : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
    have hzW : Q.symm 0 ∈ w.right.target := hzeroT.2
    change (step.projection ∘ step.inclusion) (w.right.symm (Q.symm 0)) = _
    rw [← congrFun w.right_eq _, w.right.right_inv hzW, ← hQzero, Q.left_inv haQ]
  refine ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, hQPL, hbranches, hwhole, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath,
    hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi, hqD, hqrim, hvertices, hcross,
    ?_, ⟨Small, hSmall, hSmallEnd, hSmallInner, hcenter, hSmallFix⟩,
    ⟨history⟩, hregion, holdplane, hnewplane, hbad, relation⟩
  intro z hzB hzJ hzR hz0 W hW hzW
  let positive : Set V3 := {x | 0 < (c x).1.1}
  have hpositive : IsOpen positive := isOpen_lt continuous_const (by fun_prop)
  let O := (interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)) ∩ positive
  have hO : IsOpen O :=
    (isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)).inter hpositive
  have hzO : z ∈ O := ⟨⟨hzJ, hJQ (interior_subset hzJ), hzW⟩, hzR⟩
  obtain ⟨T, hzT, hTs, hTz, hTPL, hflat, hTK⟩ :=
    data.boundary_interior_contact_chart step a w c Q J C₀ B q ε H history
      hJQ hQPL hQzero holdplane hbad z hzB hzJ hzR hz0 O hO hzO
  have hpositiveRegion : Q.source ∩ Q ⁻¹' positive ⊆ interior (s.projection ⁻¹' R) := by
    apply interior_maximal _ (Q.isOpen_inter_preimage hpositive)
    intro y hy
    exact (hregion y hy.1).mpr (le_of_lt hy.2)
  apply exists_two_branch_chart_of_local_carrier_chart s.charts
    (step.projection ∘ step.inclusion) w (new.map '' D) Q c J.space B.space
    (interior (s.projection ⁻¹' R)) W (fun _ hy => (hQU hy).2) hQPL hJQ hBs.symm
    hzJ T hzT hTz (fun _ hx => (hTs hx).1) hTPL
  · intro y hy hyT
    exact hpositiveRegion ⟨hy, (hTs hyT).2⟩
  · intro y hy hyT
    rw [hnewplane y hy]
    have hp : 0 ≤ (c (Q y)).1.1 := le_of_lt (hTs hyT).2
    simp only [hp, true_and]
    exact hflat (Q y) hyT
  · exact hTK

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryExceptionRepair
section
set_option maxHeartbeats 1200000
/-!
# A complete boundary exception repair

The original boundary operation supplies its actual small disk support.
Every double point above that support or its endpoint image has the
complete ordinary crossing chart, including interior contacts created
by this same boundary motion.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
  {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
  {old : StageMarkedDisk t R Fmark base Jgroup}

/-- Construct a boundary repair in the prescribed original window,
retaining precisely the fields needed by the finite crossing assembly. -/
theorem OriginalGeneralPositionData.exists_boundary_exception_repair
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    (a b : D2) (hab : a ≠ b) (haRim : (a : V2) ∈ Q2)
    (hpair : step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)))
    (U : Set s.Carrier) (hU : IsOpen U)
    (haU : step.projection (step.inclusion (data.initial.map a)) ∈ U) :
    ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (Small : Set t.Carrier),
      Continuous (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
      Continuous (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
      (∀ x, G 0 x = x) ∧
      (∀ i j, (t.charts i).symm.trans
        ((G 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
      (∀ u, (G u) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark) ∧
      (∀ u, EqOn (G u) id ((step.projection ∘ step.inclusion) ⁻¹' U)ᶜ) ∧
      IsCompact Small ∧ Small ⊆ (step.projection ∘ step.inclusion) ⁻¹' U ∧
      (∀ u, EqOn (G u) id (data.initial.map '' D2 \ Small)) ∧
      step.projection (step.inclusion (data.initial.map a)) ∈
        (step.projection ∘ step.inclusion) '' Small ∧
      ∀ x y : D2, x ≠ y →
        step.projection (step.inclusion (G 1 (data.initial.map x))) =
          step.projection (step.inclusion (G 1 (data.initial.map y))) →
        step.projection (step.inclusion (G 1 (data.initial.map x))) ∈
          (step.projection ∘ step.inclusion) '' (Small ∪ G 1 '' Small) →
        ∃ B : ProjectedDiskCrossing s.charts (step.projection ∘ step.inclusion)
          (G 1 ∘ data.initial.map) (s.projection ⁻¹' R) x y,
          B.chart.source ⊆ U := by
  obtain ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta,
    _ha, _hb, _haQ, _hQzero, hQU, _hJ, hJQ, _hQPL, _hbranches, _hwhole,
    hG, hGinv, hGzero, _hformula, hGout, _hGprotected, _hGleft, hGregion,
    hGPL, hnewmap, _hpath, _hB, _hK, _hKB, hBs, _hKs, hKzero,
    _hqB, _hqi, _hqD, _hqrim, _hvertices, hcross, hinterior,
    ⟨Small, hSmall, _hSmallEnd, hSmallInner, hcenter, hSmallFix⟩,
    _history, _hregion, _holdplane, hnewplane, _hbad, _relation⟩ :=
    data.exists_boundary_operation_crossed_charts step he hF hopen old
      a b hab haRim hpair U hU haU 1 zero_lt_one
  let p := step.projection ∘ step.inclusion
  have hwr : (w.right : t.Carrier → s.Carrier) = p := w.right_eq
  have hQw : Q.source ⊆ w.target := fun _ hz ↦ (hQU hz).2
  have hSmallU : Small ⊆ p ⁻¹' U := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hSmallInner (Or.inl hx)
    have hzQ := hJQ (interior_subset hz)
    have hzW : Q.symm z ∈ w.right.target :=
      w.right_target.symm ▸ hQw (Q.map_target hzQ)
    change p (w.right.symm (Q.symm z)) ∈ U
    rw [← congrFun hwr _, w.right.right_inv hzW]
    exact (hQU (Q.map_target hzQ)).1
  have hnew : new.map = G 1 ∘ data.initial.map := funext hnewmap
  refine ⟨G, Small, hG, hGinv, hGzero, hGPL 1,
    fun u ↦ (hGregion u).1, fun u ↦ (hGregion u).2.2,
    fun u ↦ right_branch_motion_fixed_off_window w Q hJQ hQw
      (fun _ hz ↦ (hQU hz).1) (hGout u), hSmall, hSmallU, hSmallFix, hcenter, ?_⟩
  intro x y hxy hpointpair hpointSmall
  rw [← hnew]
  simp only [← hnewmap] at hpointpair hpointSmall
  change p (new.map x) = p (new.map y) at hpointpair
  obtain ⟨v, hv, hvp⟩ := hpointSmall
  change p v = p (new.map x) at hvp
  obtain ⟨z, hzJ, hzs⟩ := hSmallInner hv
  have hzQt := hJQ (interior_subset hzJ)
  have hzW : Q.symm z ∈ w.right.target :=
    w.right_target.symm ▸ hQw (Q.map_target hzQt)
  have hpoint : p (new.map x) = Q.symm z := by
    rw [← hvp, ← hzs]
    change p (w.right.symm (Q.symm z)) = Q.symm z
    rw [← congrFun hwr _, w.right.right_inv hzW]
  have hxQ : p (new.map x) ∈ Q.source := hpoint.symm ▸ Q.map_target hzQt
  have hne : new.map x ≠ new.map y := fun h ↦ hxy (new.embedding.injective h)
  obtain ⟨hleft, hright⟩ := twoBranchWindow_double_images w
    (mem_image_of_mem new.map x.property) (mem_image_of_mem new.map y.property)
    hne hpointpair (hQw hxQ)
  have hplanes := (hnewplane _ hxQ).mp hleft
  have hzvalue : Q (p (new.map x)) = z := by rw [hpoint, Q.right_inv hzQt]
  rw [hzvalue] at hplanes
  have hzB : z ∈ B.space := by
    rw [hBs]
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := hright
    change p v = p (new.map x) at hvp
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change w.right v ∈ Q.source
      rw [hwr, hvp]
      exact hxQ
    · change Q (w.right v) = z
      rw [hwr, hvp]
      exact hzvalue
  have hzU : Q.symm z ∈ U := (hQU (Q.map_target hzQt)).1
  by_cases hz0 : (c z).1.1 = 0
  · have hzK : z ∈ K.space := hKzero.symm ▸ ⟨hzB, hz0⟩
    obtain ⟨T, hzT, _hT0, hTU, hTPL, _hpre, hreg, hfront, hleftT, hrightT⟩ :=
      hcross z hzK hzJ hplanes.2 U hU hzU
    obtain ⟨D, hDs⟩ := exists_projected_crossing_of_linear_coordinates s.charts p new.map
      (s.projection ⁻¹' R) x y w T (c.trans crossingCoordinates) hne hpointpair
      (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2) hTPL
      (fun v hv ↦ (hleftT v hv).trans (by
        change (0 ≤ (c (T v)).2 ∧ (c (T v)).1.1 = 0) ↔
          (c (T v)).1.1 = 0 ∧ v ∈ s.projection ⁻¹' R
        rw [hreg v hv]
        exact and_comm))
      (fun v hv ↦ (hrightT v hv).trans (by
        change (0 ≤ (c (T v)).2 ∧ (c (T v)).1.2 = 0) ↔
          (c (T v)).1.2 = 0 ∧ v ∈ s.projection ⁻¹' R
        rw [hreg v hv]
        exact and_comm)) (Or.inr ⟨hreg, hfront⟩)
    exact ⟨D, fun v hv ↦ (hTU (hDs ▸ hv)).1⟩
  · have hzpos : 0 < (c z).1.1 := lt_of_le_of_ne hplanes.1 (Ne.symm hz0)
    obtain ⟨T, hzT, _hT0, hTU, hTPL, _hpre, hleftT, hrightT⟩ :=
      hinterior z hzB hzJ hzpos hplanes.2 U hU hzU
    have hTin : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTU hv).2.2
    obtain ⟨D, hDs⟩ := exists_projected_crossing_of_linear_coordinates s.charts p new.map
      (s.projection ⁻¹' R) x y w T (c.trans crossingCoordinatesRightLast) hne hpointpair
      (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2.1) hTPL
      (fun v hv ↦ (hleftT v hv).trans
        ⟨fun h ↦ ⟨h, interior_subset (hTin hv)⟩, And.left⟩)
      (fun v hv ↦ (hrightT v hv).trans
        ⟨fun h ↦ ⟨h, interior_subset (hTin hv)⟩, And.left⟩)
      (Or.inl hTin)
    exact ⟨D, fun v hv ↦ (hTU (hDs ▸ hv)).1⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteExceptionNeighborhoods
section
set_option maxHeartbeats 1200000
/-!
# Disjoint compact supports for a finite set of exceptional target points

Distinct target values are enumerated once, even when several ordered
source pairs have the same value. Every scheduled neighborhood has compact
closure inside its prescribed window and contains no other exceptional
value. This is the support geometry for Dehn039, sections 3--5 and 9.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Construct a finite support schedule from the actual exceptional set.
No local surgery or persistence of crossing charts is asserted here. -/
theorem exists_finite_exception_neighborhoods
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {B : Set X} (hB : B.Finite) (W : B → Set X)
    (hW : ∀ x, IsOpen (W x)) (hxW : ∀ x, (x : X) ∈ W x) :
    ∃ (n : ℕ) (q : Fin n ≃ B) (V : Fin n → Set X),
      (∀ k, IsOpen (V k) ∧ (q k : X) ∈ V k ∧ IsCompact (closure (V k)) ∧
        closure (V k) ⊆ W (q k) ∧ B ∩ closure (V k) = {(q k : X)}) ∧
      Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l))) := by
  classical
  let _ : Fintype B := hB.fintype
  obtain ⟨U, hU, hdis⟩ := hB.t2_separation
  have hex (x : B) : ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
      closure V ⊆ U x ∩ W x ∧ IsCompact (closure V) := by
    obtain ⟨V, hV, hxV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
      (isCompact_singleton (x := (x : X))) ((hU x).2.inter (hW x))
      (singleton_subset_iff.mpr ⟨(hU x).1, hxW x⟩)
    exact ⟨V, hV, singleton_subset_iff.mp hxV, hVU, hVc⟩
  choose V hVo hxV hVU hVc using hex
  let q := (Fintype.equivFin B).symm
  have hVD : Pairwise (fun x y : B ↦ Disjoint (closure (V x)) (closure (V y))) := by
    intro x y hxy
    exact (hdis x.property y.property (fun heq ↦ hxy (Subtype.ext heq))).mono
      (fun _ hx ↦ (hVU x hx).1) (fun _ hy ↦ (hVU y hy).1)
  refine ⟨Fintype.card B, q, V ∘ q, ?_, fun k l hkl ↦ hVD (q.injective.ne hkl)⟩
  intro k
  refine ⟨hVo _, hxV _, hVc _, fun x hx ↦ (hVU _ hx).2, ?_⟩
  ext x
  constructor
  · rintro ⟨hxB, hx⟩
    by_contra hne
    have hne' : (⟨x, hxB⟩ : B) ≠ q k := fun heq ↦ hne (congrArg Subtype.val heq)
    exact disjoint_left.mp (hVD hne') (subset_closure (hxV ⟨x, hxB⟩)) hx
  · rintro rfl
    exact ⟨(q k).property, subset_closure (hxV _)⟩

/-- Full source inverse images of distinct scheduled closed supports are
disjoint, for any actual projection map. -/
theorem pairwise_disjoint_exception_preimages
    {X Y α : Type*} [TopologicalSpace Y] (p : X → Y) (V : α → Set Y)
    (hdis : Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l)))) :
    Pairwise (fun k l ↦ Disjoint (p ⁻¹' closure (V k)) (p ⁻¹' closure (V l))) :=
  fun _ _ hne ↦ (hdis hne).preimage p

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalGeneralPositionSchedule
section
set_option maxHeartbeats 1200000
/-!
# The finite exception schedule of one fixed original face history

The schedule uses the literal initial disk and exceptional relation in
the same constructed data consumed by the local repair companions.
See Dehn039, sections 3--5 and 9.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}

/-- Construct disjoint original branch supports for this same initial disk. -/
theorem OriginalGeneralPositionData.exists_exception_schedule
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old) :
  let B := (fun z : V2 × V2 ↦
    step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional
  ∃ (n : ℕ) (q : Fin n ≃ B)
    (w : Fin n → TwoBranchWindow (step.projection ∘ step.inclusion))
    (V : Fin n → Set s.Carrier),
    (∀ k, IsOpen (V k) ∧ (q k : s.Carrier) ∈ V k ∧
      IsCompact (closure (V k)) ∧ closure (V k) ⊆ (w k).target ∧
      B ∩ closure (V k) = {(q k : s.Carrier)} ∧
      ∃ a b : D2, a ≠ b ∧ ((a : V2), (b : V2)) ∈ data.exceptional ∧
        data.initial.map a ∈ (w k).left.source ∧ data.initial.map b ∈ (w k).right.source ∧
        step.projection (step.inclusion (data.initial.map a)) = (q k : s.Carrier)) ∧
    Pairwise (fun k l ↦ Disjoint (closure (V k)) (closure (V l))) ∧
    Pairwise (fun k l ↦
      Disjoint ((step.projection ∘ step.inclusion) ⁻¹' closure (V k))
        ((step.projection ∘ step.inclusion) ⁻¹' closure (V l))) ∧
    ∀ k a b,
      (t.charts a).symm.trans ((w k).left.trans (s.charts b)) ∈
        piecewiseAffineGroupoid V3 ∧
      (t.charts a).symm.trans ((w k).right.trans (s.charts b)) ∈
        piecewiseAffineGroupoid V3 := by
  classical
  let initial := data.initial
  let E := data.exceptional
  have hE := data.exceptional_finite
  have hEs := data.exceptional_eq
  have hZ := data.relation_space
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let B := (fun z : V2 × V2 ↦ lower z.1) '' E
  have hB : B.Finite := hE.image _
  have hdata (x : B) : ∃ (a b : D2) (w : TwoBranchWindow p),
      a ≠ b ∧ ((a : V2), (b : V2)) ∈ E ∧
      initial.map a ∈ w.left.source ∧ initial.map b ∈ w.right.source ∧
      lower a = (x : s.Carrier) := by
    obtain ⟨z, hzE, hzx⟩ := x.property
    have hz := hZ.subset (hEs.subset hzE).1
    let a : D2 := ⟨z.1, hz.1⟩
    let b : D2 := ⟨z.2, hz.2.1⟩
    have hab : a ≠ b := fun heq ↦ hz.2.2.2 (congrArg Subtype.val heq)
    have hmapne : initial.map a ≠ initial.map b := fun heq ↦
      hab (initial.embedding.injective heq)
    obtain ⟨w, ha, hb⟩ := step.projectionInclusion_local.exists_twoBranchWindow
      (fun y ↦ (step.projectionInclusion_fiber y).1)
      (fun y ↦ (step.projectionInclusion_fiber y).2) hz.2.2.1 hmapne
    exact ⟨a, b, w, hab, hzE, ha, hb, hzx⟩
  choose a b w hab hpair ha hb hvalue using hdata
  have hxW (x : B) : (x : s.Carrier) ∈ (w x).target := by
    rw [← hvalue x, ← (w x).left_target]
    change p (initial.map (a x)) ∈ (w x).left.target
    exact (congrFun (w x).left_eq _) ▸ (w x).left.map_source (ha x)
  obtain ⟨n, q, V, hV, hdis⟩ := exists_finite_exception_neighborhoods hB
    (fun x ↦ (w x).target) (fun x ↦ (w x).open_target) hxW
  refine ⟨n, q, w ∘ q, V,
    ?_, hdis, pairwise_disjoint_exception_preimages p V hdis, ?_⟩
  · intro k
    exact ⟨(hV k).1, (hV k).2.1, (hV k).2.2.1, (hV k).2.2.2.1,
      (hV k).2.2.2.2, a (q k), b (q k), hab _, hpair _, ha _, hb _, hvalue _⟩
  · intro k a b
    exact ⟨step.branch_chart_PL (w (q k)).left
      (fun x _ ↦ congrFun (w (q k)).left_eq x) a b,
      step.branch_chart_PL (w (q k)).right
      (fun x _ ↦ congrFun (w (q k)).right_eq x) a b⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalOldProjectedCrossings
section
set_option maxHeartbeats 1200000
/-!
# Whole projected crossing charts of the original face history

The old two-branch equations construct standard three-coordinate
crossing charts at every nonexceptional double point. The chart can be
restricted to any prescribed open target neighborhood.
-/

set_option autoImplicit false

open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1

private def oldCrossingCoordinates : C3 ≃L[ℝ] V3 where
  toFun z := ![z.2, z.1.1, z.1.2]
  invFun z := ((z 1, z 2), z 0)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro a x; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {M ι : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
  {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
  {old : StageMarkedDisk t R Fmark base Jgroup}

/-- The original constructed history supplies whole crossing charts; no
post-repair crossing or choice of branch charts is assumed. -/
theorem OriginalGeneralPositionData.exists_old_projected_crossing
    (data : OriginalGeneralPositionData step old)
    (a b : D2) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (data.initial.map a)) =
      step.projection (step.inclusion (data.initial.map b)))
    (hex : ((a : V2), (b : V2)) ∉ data.exceptional)
    (W : Set s.Carrier) (hW : IsOpen W)
    (haW : step.projection (step.inclusion (data.initial.map a)) ∈ W) :
    ∃ B : ProjectedDiskCrossing s.charts
      (step.projection ∘ step.inclusion) data.initial.map
      (s.projection ⁻¹' R) a b, B.chart.source ⊆ W := by
  obtain ⟨a', b', w, c, T, hperm, hleft, hright, hpoint, hsource, _hzero,
    hPL, _hbranches, _hpre, hleftEq, hrightEq⟩ :=
    data.crossings a b hab hpair hex W hW haW
  let L := c.trans oldCrossingCoordinates
  let B := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext z; simp [B]
  have hcompat (k : s.Index) : (s.charts k).symm.trans B ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have hcomp := (locallyPiecewiseAffineOn_affine
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hPL k).1
    exact hcomp.mono ((s.charts k).symm.trans B).open_source
      (fun z hz ↦ ⟨⟨hz.1, hBs.subset hz.2⟩, mem_univ _⟩)
  have hlabels :
      (data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source) ∨
      (data.initial.map a ∈ w.right.source ∧ data.initial.map b ∈ w.left.source) := by
    rcases hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hleft, hright⟩
    · exact Or.inr ⟨hright, hleft⟩
  exact ⟨{
    window := w
    chart := B
    labels := hlabels
    point := hBs.symm ▸ hpoint
    source := fun z hz ↦ (hsource (hBs.subset hz)).2.2
    compatible := hcompat
    left_image := fun z hz ↦ (hleftEq z (hBs.subset hz)).trans
      ⟨fun h ↦ ⟨h, interior_subset (hsource (hBs.subset hz)).2.1⟩, And.left⟩
    right_image := fun z hz ↦ (hrightEq z (hBs.subset hz)).trans
      ⟨fun h ↦ ⟨h, interior_subset (hsource (hBs.subset hz)).2.1⟩, And.left⟩
    region := Or.inl (fun z hz ↦ (hsource (hBs.subset hz)).2.1) },
    fun z hz ↦ (hsource (hBs.subset hz)).1⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.DisjointSupportedMotions
section
set_option maxHeartbeats 1200000
/-!
# Finite composition of disjointly supported ambient motions

The explicit finite composite equals each original motion on its own
support and is the identity elsewhere. Both directions are jointly
continuous, so the same construction preserves actual ambient isotopies.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {X T α : Type*} [TopologicalSpace X] [TopologicalSpace T]

theorem supported_homeomorph_mapsTo (H : X ≃ₜ X) {S : Set X}
    (hfix : EqOn H id Sᶜ) : MapsTo H S S := by
  intro x hx
  by_contra h
  have heq : H x = x := H.injective (hfix h)
  exact h (heq.symm ▸ hx)

def composeSupportedMotions (F : α → T → X ≃ₜ X) : List α → T → X ≃ₜ X
  | [], _ => Homeomorph.refl X
  | a :: l, t => (composeSupportedMotions F l t).trans (F a t)

theorem composeSupportedMotions_continuous
    (F : α → T → X ≃ₜ X)
    (hF : ∀ a, Continuous (fun z : T × X => F a z.1 z.2)) (l : List α) :
    Continuous (fun z : T × X => composeSupportedMotions F l z.1 z.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons a l ih =>
    exact (hF a).comp (continuous_fst.prodMk ih)

theorem composeSupportedMotions_inverse_continuous
    (F : α → T → X ≃ₜ X)
    (hF : ∀ a, Continuous (fun z : T × X => (F a z.1).symm z.2)) (l : List α) :
    Continuous (fun z : T × X => (composeSupportedMotions F l z.1).symm z.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons a l ih =>
    exact ih.comp (continuous_fst.prodMk (hF a))

omit [TopologicalSpace T] in
theorem composeSupportedMotions_initial
    (F : α → T → X ≃ₜ X) (t₀ : T) (hF : ∀ a x, F a t₀ x = x) (l : List α) :
    ∀ x, composeSupportedMotions F l t₀ x = x := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih =>
    intro x
    change F a t₀ (composeSupportedMotions F l t₀ x) = x
    rw [hF, ih]

omit [TopologicalSpace T] in
theorem composeSupportedMotions_eqOn_compl
    (F : α → T → X ≃ₜ X) (U : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (U a)ᶜ) (l : List α) (t : T) :
    EqOn (composeSupportedMotions F l t) id (⋃ a ∈ l, U a)ᶜ := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih =>
    intro x hx
    have hxa : x ∉ U a := fun h => hx (mem_iUnion.mpr
      ⟨a, mem_iUnion.mpr ⟨List.mem_cons_self, h⟩⟩)
    have hxl : x ∉ ⋃ b ∈ l, U b := by
      intro h
      obtain ⟨b, hb, hxU⟩ := mem_iUnion₂.mp h
      exact hx (mem_iUnion₂.mpr ⟨b, List.mem_cons_of_mem a hb, hxU⟩)
    change F a t (composeSupportedMotions F l t x) = x
    rw [ih hxl]
    exact hfix a t hxa

omit [TopologicalSpace T] in
theorem composeSupportedMotions_eqOn_support
    (F : α → T → X ≃ₜ X) (U : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (U a)ᶜ)
    (hdis : Pairwise (fun a b => Disjoint (U a) (U b)))
    (l : List α) (hl : l.Nodup) (t : T) :
    ∀ a ∈ l, EqOn (composeSupportedMotions F l t) (F a t) (U a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hal, hln⟩ := List.nodup_cons.mp hl
    intro b hb x hx
    rcases List.mem_cons.mp hb with heq | hb
    · subst b
      have hxl : x ∉ ⋃ b ∈ l, U b := by
        intro h
        obtain ⟨b, hb, hxB⟩ := mem_iUnion₂.mp h
        exact disjoint_left.mp (hdis (show a ≠ b from
          fun heq => hal (heq.symm ▸ hb))) hx hxB
      change F a t (composeSupportedMotions F l t x) = F a t x
      rw [composeSupportedMotions_eqOn_compl F U hfix l t hxl]
      rfl
    · have hba : b ≠ a := fun heq => hal (heq ▸ hb)
      have hm : F b t x ∈ U b := supported_homeomorph_mapsTo (F b t) (hfix b t) hx
      have hnot : F b t x ∉ U a := fun h => disjoint_left.mp (hdis hba) hm h
      change F a t (composeSupportedMotions F l t x) = F b t x
      rw [ih hln b hb hx]
      exact hfix a t hnot

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteBranchMotions
section
set_option maxHeartbeats 1200000
/-!
# Exact branch images under the finite scheduled ambient motion

The actual finite composite agrees with each individual motion on its
scheduled projection preimage. Invariance of that entire preimage upgrades
pointwise agreement to equality of the whole branch images. Thus complete
local crossing equations of the individual repaired maps persist in the
one composite map. See Dehn039, sections 3--5 and 9.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {X T α Y : Type*} [TopologicalSpace X] [TopologicalSpace T]

omit [TopologicalSpace T] in
/-- Agreement with a supported homeomorphism on its entire support
identifies both whole image intersections, including every inverse fiber. -/
theorem homeomorph_image_inter_eq_of_eqOn_support
    (H G : X ≃ₜ X) {U : Set X} (heq : EqOn H G U)
    (hfix : EqOn G id Uᶜ) (A B : Set X) :
    H '' A ∩ (B ∩ U) = G '' A ∩ (B ∩ U) := by
  have hsymm : EqOn G.symm id Uᶜ := by
    intro x hx
    apply G.injective
    rw [G.apply_symm_apply]
    exact (hfix hx).symm
  have hGinv := supported_homeomorph_mapsTo G.symm hsymm
  have hHpre (x : X) (hx : H x ∈ U) : x ∈ U := by
    have hy : G.symm (H x) ∈ U := hGinv hx
    have he : H (G.symm (H x)) = H x := (heq hy).trans (G.apply_symm_apply _)
    exact H.injective he ▸ hy
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨⟨y, hy, (heq (hHpre y hx.2)).symm⟩, hx⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have hyU : y ∈ U := by simpa only [G.symm_apply_apply] using hGinv hx.2
    exact ⟨⟨y, hy, heq hyU⟩, hx⟩

omit [TopologicalSpace T] in
/-- The complete selected branch image of the composite is exactly the
branch image of the individual repair on the same original source. -/
theorem composeSupportedMotions_branch_image
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l) (A B : Set X) :
    p '' (composeSupportedMotions F l t '' A ∩ B) ∩ V a =
      p '' (F a t '' A ∩ B) ∩ V a := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := composeSupportedMotions_eqOn_support F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t a ha
  rw [← image_inter_preimage p (composeSupportedMotions F l t '' A ∩ B) (V a),
    ← image_inter_preimage p (F a t '' A ∩ B) (V a), inter_assoc, inter_assoc,
    homeomorph_image_inter_eq_of_eqOn_support _ _ heq (hfix a t) A B]

omit [TopologicalSpace T] in
/-- Whole local chart equations at every scheduled target point transfer
directly from the actual individual repair to the actual finite composite. -/
theorem composeSupportedMotions_branch_iff
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l)
    (A B : Set X) {y : Y} (hy : y ∈ V a) :
    y ∈ p '' (composeSupportedMotions F l t '' A ∩ B) ↔
      y ∈ p '' (F a t '' A ∩ B) := by
  have h := congrArg (fun S : Set Y ↦ y ∈ S)
    (composeSupportedMotions_branch_image p F V hfix hdis l hl t ha A B)
  exact Eq.to_iff (by simpa only [mem_inter_iff, hy, and_true] using h)

omit [TopologicalSpace T] in
/-- Away from every scheduled target support, the finite composite
preserves the entire original projected branch image. -/
theorem composeSupportedMotions_branch_image_off_supports
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (l : List α) (t : T) (A B : Set X) :
    p '' (composeSupportedMotions F l t '' A ∩ B) \ (⋃ a ∈ l, V a) =
      p '' (A ∩ B) \ (⋃ a ∈ l, V a) := by
  have hfull : EqOn (composeSupportedMotions F l t) id (p ⁻¹' (⋃ a ∈ l, V a))ᶜ := by
    simpa only [preimage_iUnion] using
      composeSupportedMotions_eqOn_compl F (fun a ↦ p ⁻¹' V a) hfix l t
  simpa only [sdiff_eq] using
    OriginalPLTower.motion_projected_branch_image_eq_off_target_support
      (composeSupportedMotions F l t) disjoint_compl_right hfull A B

/-- The actual chart carriers give a finite continuous ambient motion
whose complete branch images agree with each preconstructed repair. -/
theorem exists_finite_scheduled_branch_motion
    [TopologicalSpace Y] {E : Type*} [TopologicalSpace E]
    (p : X → Y) (F : α → T → X ≃ₜ X) (t₀ : T)
    (hF : ∀ a, Continuous (fun z : T × X ↦ F a z.1 z.2))
    (hFinv : ∀ a, Continuous (fun z : T × X ↦ (F a z.1).symm z.2))
    (hzero : ∀ a x, F a t₀ x = x)
    (w : α → Topology.TwoBranchWindow p) (Q : α → OpenPartialHomeomorph Y E)
    (J : α → Set E) (V : α → Set Y)
    (hJ : ∀ a, J a ⊆ (Q a).target)
    (hQw : ∀ a, (Q a).source ⊆ (w a).target)
    (hQV : ∀ a, (Q a).source ⊆ V a)
    (hfix : ∀ a t, EqOn (F a t) id (((w a).right.trans (Q a)).symm '' J a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) :
    ∃ H : T → X ≃ₜ X,
      H = composeSupportedMotions F l ∧
      Continuous (fun z : T × X ↦ H z.1 z.2) ∧
      Continuous (fun z : T × X ↦ (H z.1).symm z.2) ∧
      (∀ x, H t₀ x = x) ∧
      (∀ t, EqOn (H t) id (⋃ a ∈ l, p ⁻¹' V a)ᶜ) ∧
      (∀ t a, a ∈ l → EqOn (H t) (F a t) (p ⁻¹' V a)) ∧
      ∀ t a, a ∈ l → ∀ A B : Set X,
        p '' (H t '' A ∩ B) ∩ V a = p '' (F a t '' A ∩ B) ∩ V a := by
  have hfull (a : α) (t : T) : EqOn (F a t) id (p ⁻¹' V a)ᶜ :=
    OriginalPLTower.right_branch_motion_fixed_off_window
      (w a) (Q a) (hJ a) (hQw a) (hQV a) (hfix a t)
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  exact ⟨composeSupportedMotions F l, rfl,
    composeSupportedMotions_continuous F hF l,
    composeSupportedMotions_inverse_continuous F hFinv l,
    composeSupportedMotions_initial F t₀ hzero l,
    composeSupportedMotions_eqOn_compl F _ hfull l,
    composeSupportedMotions_eqOn_support F _ hfull hpre l hl,
    fun t a ha A B ↦ composeSupportedMotions_branch_image p F V hfull hdis l hl t ha A B⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ScheduledBranchCharts
section
set_option maxHeartbeats 1200000
/-!
# Whole branch charts of a scheduled composite

Closed chart carriers give an open unchanged region, including points on
the boundaries of the larger scheduling windows. Within a window the
complete branch equations agree with its individual repair.
-/

set_option autoImplicit false

open Set Topology

namespace Geometry

variable {X Y E α T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E]

/-- Agreement on a support also gives agreement at every input whose
image under the first homeomorphism belongs to that support. -/
theorem homeomorph_eq_of_image_mem_support
    (H G : X ≃ₜ X) {U : Set X} (heq : EqOn H G U)
    (hfix : EqOn G id Uᶜ) {x : X} (hx : H x ∈ U) : H x = G x := by
  have hi : EqOn G.symm id Uᶜ := by
    intro y hy
    apply G.injective
    rw [G.apply_symm_apply]
    exact (hfix hy).symm
  have hy := supported_homeomorph_mapsTo G.symm hi hx
  have he : H (G.symm (H x)) = H x := (heq hy).trans (G.apply_symm_apply _)
  exact heq (H.injective he ▸ hy)

/-- If the image is outside the support, the input was already fixed. -/
theorem homeomorph_eq_self_of_image_not_mem
    (H : X ≃ₜ X) {U : Set X} (hfix : EqOn H id Uᶜ)
    {x : X} (hx : H x ∉ U) : H x = x :=
  H.injective (hfix hx)

/-- Actual scheduled chart carriers project to compact closed lower
carriers, and the supported motion fixes their full inverse complement. -/
theorem right_branch_motion_closed_support [T2Space Y]
    {p : X → Y} (w : TwoBranchWindow p) (Q : OpenPartialHomeomorph Y E)
    {J : Set E} (hJ : IsCompact J) (hJQ : J ⊆ Q.target)
    (hQw : Q.source ⊆ w.target) {g : X → X}
    (hfix : EqOn g id ((w.right.trans Q).symm '' J)ᶜ) :
    IsClosed (Q.symm '' J) ∧ EqOn g id (p ⁻¹' (Q.symm '' J))ᶜ := by
  refine ⟨(hJ.image_of_continuousOn (Q.continuousOn_symm.mono hJQ)).isClosed, ?_⟩
  intro x hx
  apply hfix
  rintro ⟨z, hz, rfl⟩
  apply hx
  have hzW : Q.symm z ∈ w.right.target :=
    w.right_target.symm ▸ hQw (Q.map_target (hJQ hz))
  change p (w.right.symm (Q.symm z)) ∈ Q.symm '' J
  rw [← congrFun w.right_eq _, w.right.right_inv hzW]
  exact mem_image_of_mem Q.symm hz

/-- Both whole branch equations of an actual individual repair hold for
the finite composite in any chart contained in its scheduling window. -/
theorem composeSupportedMotions_whole_branch_chart
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l)
    (A : Set X) (w : TwoBranchWindow p) (Q : OpenPartialHomeomorph Y E)
    (hQV : Q.source ⊆ V a) (L R : E → Prop)
    (hleft : ∀ y ∈ Q.source, y ∈ p '' (F a t '' A ∩ w.left.source) ↔ L (Q y))
    (hright : ∀ y ∈ Q.source, y ∈ p '' (F a t '' A ∩ w.right.source) ↔ R (Q y)) :
    (∀ y ∈ Q.source,
      y ∈ p '' (composeSupportedMotions F l t '' A ∩ w.left.source) ↔ L (Q y)) ∧
    ∀ y ∈ Q.source,
      y ∈ p '' (composeSupportedMotions F l t '' A ∩ w.right.source) ↔ R (Q y) := by
  exact ⟨fun y hy ↦ (composeSupportedMotions_branch_iff p F V hfix hdis
    l hl t ha A w.left.source (hQV hy)).trans (hleft y hy),
    fun y hy ↦ (composeSupportedMotions_branch_iff p F V hfix hdis
    l hl t ha A w.right.source (hQV hy)).trans (hright y hy)⟩

/-- Away from finitely many closed actual carriers, there is an open
neighborhood on which every complete projected branch image is old. -/
theorem composeSupportedMotions_open_unchanged_neighborhood
    (p : X → Y) (F : α → T → X ≃ₜ X) (C : α → Set Y)
    (hC : ∀ a, IsClosed (C a))
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' C a)ᶜ)
    (l : List α) (t : T) {y : Y} (hy : y ∉ ⋃ a ∈ l, C a) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ W ⊆ (⋃ a ∈ l, C a)ᶜ ∧
      (∀ x, p (composeSupportedMotions F l t x) ∈ W →
        composeSupportedMotions F l t x = x) ∧
      ∀ A B : Set X,
        p '' (composeSupportedMotions F l t '' A ∩ B) ∩ W = p '' (A ∩ B) ∩ W := by
  have hclosed : IsClosed (⋃ a ∈ l, C a) :=
    l.finite_toSet.isClosed_biUnion (fun a _ ↦ hC a)
  have hfull : EqOn (composeSupportedMotions F l t) id
      (p ⁻¹' (⋃ a ∈ l, C a))ᶜ := by
    simpa only [preimage_iUnion] using
      composeSupportedMotions_eqOn_compl F (fun a ↦ p ⁻¹' C a) hfix l t
  refine ⟨(⋃ a ∈ l, C a)ᶜ, hclosed.isOpen_compl, hy, Subset.rfl, ?_, ?_⟩
  · intro x hx
    exact homeomorph_eq_self_of_image_not_mem _ hfull hx
  · intro A B
    exact OriginalPLTower.motion_projected_branch_image_eq_off_target_support
      _ disjoint_compl_right hfull A B

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.DiskChangeImages
section
set_option maxHeartbeats 1200000
/-!
# Whole disk images outside the actual change support

A motion need only fix the original disk off a small set. The union of
that set with its endpoint image contains every change in the whole disk
image. Disjoint scheduling windows give the same exact statement for
the finite composite.
-/

set_option autoImplicit false

open Set

namespace Geometry

variable {X Y α T : Type*} [TopologicalSpace X]

/-- Off the old and new change supports, every complete branch image is
unchanged, even when the ambient homeomorphism moves points off the disk. -/
theorem homeomorph_disk_branch_image_off_change
    (p : X → Y) (H : X ≃ₜ X) (A S : Set X)
    (hfix : EqOn H id (A \ S)) (B : Set X) :
    p '' (H '' A ∩ B) \ p '' (S ∪ H '' S) =
      p '' (A ∩ B) \ p '' (S ∪ H '' S) := by
  ext y
  constructor
  · rintro ⟨⟨_, ⟨⟨x, hx, rfl⟩, hxB⟩, rfl⟩, hy⟩
    have hxS : x ∉ S := fun hs ↦ hy ⟨H x, Or.inr ⟨x, hs, rfl⟩, rfl⟩
    have heq : H x = x := hfix ⟨hx, hxS⟩
    exact ⟨⟨x, ⟨hx, heq ▸ hxB⟩, congrArg p heq.symm⟩, hy⟩
  · rintro ⟨⟨x, ⟨hx, hxB⟩, rfl⟩, hy⟩
    have hxS : x ∉ S := fun hs ↦ hy ⟨x, Or.inl hs, rfl⟩
    have heq : H x = x := hfix ⟨hx, hxS⟩
    exact ⟨⟨x, ⟨⟨x, hx, heq⟩, hxB⟩, rfl⟩, hy⟩

/-- An original disk point whose endpoint lies off the changed image
was fixed by the motion. -/
theorem homeomorph_disk_fixed_of_output_off_change
    (p : X → Y) (H : X ≃ₜ X) (A S : Set X)
    (hfix : EqOn H id (A \ S)) {x : X} (hx : x ∈ A)
    (hy : p (H x) ∉ p '' (S ∪ H '' S)) : H x = x := by
  exact hfix ⟨hx, fun hs ↦ hy ⟨H x, Or.inr ⟨x, hs, rfl⟩, rfl⟩⟩

/-- Finite disjoint supports prevent another repair from changing the
endpoint image of the selected small source support. -/
theorem composeSupportedMotions_agree_of_output_mem
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l) {x : X}
    (hx : p (F a t x) ∈ V a ∨ p (composeSupportedMotions F l t x) ∈ V a) :
    composeSupportedMotions F l t x = F a t x := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := composeSupportedMotions_eqOn_support F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t a ha
  rcases hx with hx | hx
  · apply heq
    by_contra hn
    have hv : F a t x = x := hfix a t hn
    exact hn (hv ▸ hx)
  · exact homeomorph_eq_of_image_mem_support _ _ heq (hfix a t) hx

/-- Finite disjoint supports prevent another repair from changing the
endpoint image of the selected small source support. -/
theorem composeSupportedMotions_change_image
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (l : List α) (hl : l.Nodup) (t : T) :
    composeSupportedMotions F l t '' (⋃ a ∈ l, S a) =
      ⋃ a ∈ l, F a t '' S a := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := composeSupportedMotions_eqOn_support F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hzS⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨a, ha, z, hzS, (heq a ha (hSV a hzS)).symm⟩
  · intro hx
    obtain ⟨a, ha, z, hzS, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨z, mem_iUnion₂.mpr ⟨a, ha, hzS⟩, heq a ha (hSV a hzS)⟩

/-- A finite family fixing the original disk outside its individual
small supports fixes that disk outside their union. -/
theorem composeSupportedMotions_disk_fixed
    (F : α → T → X ≃ₜ X) (A : Set X) (S : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (A \ S a)) (l : List α) (t : T) :
    EqOn (composeSupportedMotions F l t) id (A \ ⋃ a ∈ l, S a) := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons a l ih =>
    intro x hx
    have hxS : x ∉ S a := fun h ↦ hx.2 (mem_iUnion₂.mpr ⟨a, List.mem_cons_self, h⟩)
    have hxl : x ∉ ⋃ b ∈ l, S b := by
      intro h
      obtain ⟨b, hb, hxB⟩ := mem_iUnion₂.mp h
      exact hx.2 (mem_iUnion₂.mpr ⟨b, List.mem_cons_of_mem a hb, hxB⟩)
    change F a t (composeSupportedMotions F l t x) = x
    rw [ih ⟨hx.1, hxl⟩]
    exact hfix a t ⟨hx.1, hxS⟩

/-- The finite composite changes the disk only over the finite union of
the individual old and endpoint supports. -/
theorem composeSupportedMotions_disk_branch_image_off_change
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (A : Set X) (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (hdisk : ∀ a t, EqOn (F a t) id (A \ S a))
    (l : List α) (hl : l.Nodup) (t : T) (B : Set X) :
    p '' (composeSupportedMotions F l t '' A ∩ B) \
        (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) =
      p '' (A ∩ B) \ (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) := by
  have h := homeomorph_disk_branch_image_off_change p (composeSupportedMotions F l t)
    A (⋃ a ∈ l, S a) (composeSupportedMotions_disk_fixed F A S hdisk l t) B
  rw [composeSupportedMotions_change_image p F V hfix hdis S hSV l hl t] at h
  simpa only [image_union, image_iUnion, iUnion_union_distrib] using h

/-- Either old or new membership in the unchanged region forces literal
agreement at an original disk point. -/
theorem composeSupportedMotions_disk_agree_off_change
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (A : Set X) (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (hdisk : ∀ a t, EqOn (F a t) id (A \ S a))
    (l : List α) (hl : l.Nodup) (t : T) {x : X} (hx : x ∈ A)
    (hy : p x ∉ ⋃ a ∈ l, p '' (S a ∪ F a t '' S a) ∨
      p (composeSupportedMotions F l t x) ∉ ⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) :
    composeSupportedMotions F l t x = x := by
  apply composeSupportedMotions_disk_fixed F A S hdisk l t
  refine ⟨hx, ?_⟩
  intro hxS
  obtain ⟨a, ha, hxA⟩ := mem_iUnion₂.mp hxS
  rcases hy with hy | hy
  · exact hy (mem_iUnion₂.mpr ⟨a, ha, x, Or.inl hxA, rfl⟩)
  · have himage := composeSupportedMotions_change_image p F V hfix hdis S hSV l hl t
    have hm := himage.subset (mem_image_of_mem (composeSupportedMotions F l t)
      (mem_iUnion₂.mpr ⟨a, ha, hxA⟩))
    obtain ⟨b, hb, hz⟩ := mem_iUnion₂.mp hm
    exact hy (mem_iUnion₂.mpr ⟨b, hb, _, Or.inr hz, rfl⟩)

/-- Compact old supports and their actual endpoint images give a closed
change set in the target. -/
theorem isClosed_finite_disk_change [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : Continuous p) (F : α → T → X ≃ₜ X)
    (S : α → Set X) (hS : ∀ a, IsCompact (S a)) (l : List α) (t : T) :
    IsClosed (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) :=
  l.finite_toSet.isClosed_biUnion (fun a _ ↦
    ((hS a).union ((hS a).image (F a t).continuous)).image hp |>.isClosed)

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.ScheduledMarkedDisk
section
set_option maxHeartbeats 1200000
/-!
# The marked disk moved by a finite ambient schedule

The endpoint is the literal finite composite. Its full rim homotopy is
the projection of that same composite at every time; the actual trace
extends the basepoint path and preserves the excluded loop class.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

variable {M ι α : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {st : Stage e S f r C} {R Fmark : Set M}
  {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}

/-- Construct the actual composite embedded marked disk and its full
marked rim homotopy from finitely many region-preserving PL motions. -/
theorem StageMarkedDisk.exists_finite_moved_marked_disk
    (old : StageMarkedDisk st R Fmark base Jgroup)
    (F : α → I → st.Carrier ≃ₜ st.Carrier)
    (hF : ∀ a, Continuous (fun z : I × st.Carrier ↦ F a z.1 z.2))
    (hzero : ∀ a x, F a 0 x = x)
    (hPL : ∀ a i j, (st.charts i).symm.trans
      ((F a 1).toOpenPartialHomeomorph.trans (st.charts j)) ∈ piecewiseAffineGroupoid V3)
    (hregion : ∀ a u, (F a u) ⁻¹' (st.projection ⁻¹' R) = st.projection ⁻¹' R)
    (hmark : ∀ a u, (F a u) ⁻¹' (st.projection ⁻¹' Fmark) = st.projection ⁻¹' Fmark)
    (l : List α) :
    ∃ (new : StageMarkedDisk st R Fmark base Jgroup) (eta : old.rim.Homotopy new.rim),
      new.map = composeSupportedMotions F l 1 ∘ old.map ∧
      (∀ u x, (eta (u, x) : M) =
        st.projection (composeSupportedMotions F l u (old.map x))) ∧
      new.basepath = old.basepath.trans (eta.evalAt squareRimBase) := by
  let H := composeSupportedMotions F l
  have hH : Continuous (fun z : I × st.Carrier ↦ H z.1 z.2) :=
    composeSupportedMotions_continuous F hF l
  have hH0 : ∀ x, H 0 x = x := composeSupportedMotions_initial F 0 hzero l
  have hpre (A : Set st.Carrier) (hA : ∀ a u, (F a u) ⁻¹' A = A)
      (u : I) : (H u) ⁻¹' A = A := by
    change (composeSupportedMotions F l u) ⁻¹' A = A
    clear hH hH0 H
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (composeSupportedMotions F l u) ⁻¹' ((F a u) ⁻¹' A) = A
      rw [hA a u, ih]
  obtain ⟨_, _, _, _, _, _, hmodel, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hmodel
  have hnewPL : PolyhedralPLInCharts st.charts (H 1 ∘ old.map) D2 := by
    have holdPL : PolyhedralPLInCharts st.charts old.map K.space := hKD.symm ▸ old.piecewiseAffine
    rw [← hKD]
    change PolyhedralPLInCharts st.charts
      (composeSupportedMotions F l 1 ∘ old.map) K.space
    clear hH hH0 hpre H
    induction l with
    | nil => exact holdPL
    | cons a l ih =>
      exact ih.comp_chart_homeomorph K hK (F a 1) st.cover (hPL a)
  have hQcont : Continuous (fun x : Q2 ↦ old.map x) :=
    old.piecewiseAffine.continuousOn.comp_continuous continuous_subtype_val
      (fun x ↦ sphere_subset_closedBall x.property)
  have hmarked (u : I) (x : Q2) : st.projection (H u (old.map x)) ∈ Fmark := by
    change old.map x ∈ (H u) ⁻¹' (st.projection ⁻¹' Fmark)
    rw [hpre _ hmark u]
    change st.projection (old.map x) ∈ Fmark
    rw [old.boundary_values x]
    exact (old.rim x).property
  let rim : C(Q2, Fmark) :=
    ⟨fun x ↦ ⟨st.projection (H 1 (old.map x)), hmarked 1 x⟩,
      (st.projection.continuous.comp ((H 1).continuous.comp hQcont)).subtype_mk _⟩
  let eta : old.rim.Homotopy rim := {
    toFun := fun z ↦ ⟨st.projection (H z.1 (old.map z.2)), hmarked z.1 z.2⟩
    continuous_toFun := (st.projection.continuous.comp
      (hH.comp (continuous_fst.prodMk (hQcont.comp continuous_snd)))).subtype_mk _
    map_zero_left := by
      intro x
      apply Subtype.ext
      change st.projection (H 0 (old.map x)) = (old.rim x : M)
      rw [hH0, old.boundary_values x]
    map_one_left := fun _ ↦ rfl }
  let new : StageMarkedDisk st R Fmark base Jgroup := {
    map := H 1 ∘ old.map
    rim := rim
    piecewiseAffine := hnewPL
    embedding := (H 1).isEmbedding.comp old.embedding
    inside := by
      intro x hx
      change old.map x ∈ (H 1) ⁻¹' (st.projection ⁻¹' R)
      rw [hpre _ hregion 1]
      exact old.inside hx
    boundary_values := fun _ ↦ rfl
    whole_boundary_iff := by
      intro x
      have hfront : (H 1) ⁻¹' frontier (st.projection ⁻¹' R) =
          frontier (st.projection ⁻¹' R) := by
        rw [(H 1).preimage_frontier, hpre _ hregion 1]
      exact (Set.ext_iff.mp hfront (old.map x)).trans (old.whole_boundary_iff x)
    basepath := old.basepath.trans (eta.evalAt squareRimBase)
    outside := by
      rw [← eta.whiskeredLoopClass_eq old.basepath squareRimLoop]
      exact old.outside }
  exact ⟨new, eta, rfl, fun _ _ ↦ rfl, rfl⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.ScheduledProjectedCrossings
section
set_option maxHeartbeats 1200000
/-!
# Whole crossings after the finite scheduled repairs

Inside an actual old or endpoint change support, the complete branch
images agree with the single repair in its disjoint scheduling window.
Outside their closed union, the original constructed history supplies
the crossing chart. The same finite composite moves the marked disk.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {M ι α : Type*} [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
  {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
  {old : StageMarkedDisk t R Fmark base Jgroup}

/-- The actual finite composite has whole ordinary crossings, from the
constructed single repairs and the same original nonexceptional history. -/
theorem OriginalGeneralPositionData.nonempty_scheduled_projected_crossing
    (data : OriginalGeneralPositionData step old)
    (F : α → I → t.Carrier ≃ₜ t.Carrier) (V : α → Set s.Carrier)
    (hfix : ∀ k u, EqOn (F k u) id ((step.projection ∘ step.inclusion) ⁻¹' V k)ᶜ)
    (hdis : Pairwise (fun k j ↦ Disjoint (V k) (V j)))
    (Small : α → Set t.Carrier) (hSmall : ∀ k, IsCompact (Small k))
    (hSV : ∀ k, Small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' V k)
    (hdisk : ∀ k u, EqOn (F k u) id (data.initial.map '' D2 \ Small k))
    (l : List α) (hl : l.Nodup)
    (hcover : ∀ z ∈ data.exceptional,
      step.projection (step.inclusion (data.initial.map z.1)) ∈
        ⋃ k ∈ l, (step.projection ∘ step.inclusion) '' Small k)
    (hrepair : ∀ k ∈ l, ∀ a b : D2, a ≠ b →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) =
        step.projection (step.inclusion (F k 1 (data.initial.map b))) →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) ∈
        (step.projection ∘ step.inclusion) '' (Small k ∪ F k 1 '' Small k) →
      ∃ B : ProjectedDiskCrossing s.charts (step.projection ∘ step.inclusion)
        (F k 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b,
        B.chart.source ⊆ V k)
    (a b : D2) (hab : a ≠ b)
    (hpair : step.projection (step.inclusion (composeSupportedMotions F l 1 (data.initial.map a))) =
      step.projection (step.inclusion (composeSupportedMotions F l 1 (data.initial.map b)))) :
    Nonempty (ProjectedDiskCrossing s.charts (step.projection ∘ step.inclusion)
      (composeSupportedMotions F l 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b) := by
  classical
  let p := step.projection ∘ step.inclusion
  let H := composeSupportedMotions F l 1
  let Changed := ⋃ k ∈ l, p '' (Small k ∪ F k 1 '' Small k)
  have himage (G : t.Carrier ≃ₜ t.Carrier) :
      (G ∘ data.initial.map) '' D2 = G '' (data.initial.map '' D2) :=
    (image_image G data.initial.map D2).symm
  change p (H (data.initial.map a)) = p (H (data.initial.map b)) at hpair
  have hPV (k : α) : p '' (Small k ∪ F k 1 '' Small k) ⊆ V k := by
    rintro y ⟨x, hx | ⟨z, hz, rfl⟩, rfl⟩
    · exact hSV k hx
    · exact supported_homeomorph_mapsTo (F k 1) (hfix k 1) (hSV k hz)
  by_cases hy : p (H (data.initial.map a)) ∈ Changed
  · obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    have hyV := hPV k hyk
    have hval (x : t.Carrier) (hx : p (F k 1 x) ∈ V k ∨ p (H x) ∈ V k) :
        H x = F k 1 x :=
      composeSupportedMotions_agree_of_output_mem p F V hfix hdis l hl 1 hk hx
    have ha := hval (data.initial.map a) (Or.inr hyV)
    have hb := hval (data.initial.map b) (Or.inr (hpair ▸ hyV))
    have hpairk : p (F k 1 (data.initial.map a)) = p (F k 1 (data.initial.map b)) := by
      simpa only [ha, hb] using hpair
    obtain ⟨B, hBV⟩ := hrepair k hk a b hab hpairk (ha ▸ hyk)
    refine ⟨B.transport ha hb ?_⟩
    intro A z hz
    change z ∈ p '' ((H ∘ data.initial.map) '' D2 ∩ A) ↔
      z ∈ p '' ((F k 1 ∘ data.initial.map) '' D2 ∩ A)
    rw [himage H, himage (F k 1)]
    exact composeSupportedMotions_branch_iff p F V hfix hdis l hl 1 hk
      (data.initial.map '' D2) A (hBV hz)
  · have hclosed : IsClosed Changed := isClosed_finite_disk_change p
      (step.projection.continuous.comp step.inclusion.continuous) F Small hSmall l 1
    have hval (x : V2) (hx : x ∈ D2)
        (hz : p (data.initial.map x) ∉ Changed ∨ p (H (data.initial.map x)) ∉ Changed) :
        H (data.initial.map x) = data.initial.map x :=
      composeSupportedMotions_disk_agree_off_change p F V hfix hdis
        (data.initial.map '' D2) Small hSV hdisk l hl 1
        (mem_image_of_mem data.initial.map hx) hz
    have ha := hval a a.property (Or.inr hy)
    have hb := hval b b.property (Or.inr (hpair ▸ hy))
    have hpairOld : p (data.initial.map a) = p (data.initial.map b) := by
      simpa only [ha, hb] using hpair
    have haOld : p (data.initial.map a) ∉ Changed := ha ▸ hy
    have hex : ((a : V2), (b : V2)) ∉ data.exceptional := by
      intro he
      obtain ⟨k, hk, x, hx, hval⟩ := mem_iUnion₂.mp (hcover _ he)
      exact haOld (mem_iUnion₂.mpr ⟨k, hk, x, Or.inl hx, hval⟩)
    obtain ⟨B, hB⟩ := data.exists_old_projected_crossing a b hab hpairOld hex
      Changedᶜ hclosed.isOpen_compl haOld
    refine ⟨B.transport ha hb ?_⟩
    intro A z hz
    have hzC := hB hz
    change z ∉ ⋃ k ∈ l, p '' (Small k ∪ F k 1 '' Small k) at hzC
    have heq := composeSupportedMotions_disk_branch_image_off_change p F V hfix hdis
      (data.initial.map '' D2) Small hSV hdisk l hl 1 A
    have hm := congrArg (fun Z : Set s.Carrier ↦ z ∈ Z) heq
    change z ∈ p '' ((H ∘ data.initial.map) '' D2 ∩ A) ↔
      z ∈ p '' (data.initial.map '' D2 ∩ A)
    rw [himage H]
    exact Eq.to_iff (by simpa only [mem_sdiff, hzC, not_false_eq_true, and_true] using hm)

/-- Construct the actual final marked disk and its whole crossings from
the finite family of supported repairs of one original face history. -/
theorem OriginalGeneralPositionData.exists_scheduled_crossed_marked_disk
    (data : OriginalGeneralPositionData step old)
    (F : α → I → t.Carrier ≃ₜ t.Carrier)
    (hF : ∀ k, Continuous (fun z : I × t.Carrier ↦ F k z.1 z.2))
    (hzero : ∀ k x, F k 0 x = x)
    (hPL : ∀ k i j, (t.charts i).symm.trans
      ((F k 1).toOpenPartialHomeomorph.trans (t.charts j)) ∈ piecewiseAffineGroupoid V3)
    (hregion : ∀ k u, (F k u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R)
    (hmark : ∀ k u, (F k u) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark)
    (V : α → Set s.Carrier)
    (hfix : ∀ k u, EqOn (F k u) id ((step.projection ∘ step.inclusion) ⁻¹' V k)ᶜ)
    (hdis : Pairwise (fun k j ↦ Disjoint (V k) (V j)))
    (Small : α → Set t.Carrier) (hSmall : ∀ k, IsCompact (Small k))
    (hSV : ∀ k, Small k ⊆ (step.projection ∘ step.inclusion) ⁻¹' V k)
    (hdisk : ∀ k u, EqOn (F k u) id (data.initial.map '' D2 \ Small k))
    (l : List α) (hl : l.Nodup)
    (hcover : ∀ z ∈ data.exceptional,
      step.projection (step.inclusion (data.initial.map z.1)) ∈
        ⋃ k ∈ l, (step.projection ∘ step.inclusion) '' Small k)
    (hrepair : ∀ k ∈ l, ∀ a b : D2, a ≠ b →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) =
        step.projection (step.inclusion (F k 1 (data.initial.map b))) →
      step.projection (step.inclusion (F k 1 (data.initial.map a))) ∈
        (step.projection ∘ step.inclusion) '' (Small k ∪ F k 1 '' Small k) →
      ∃ B : ProjectedDiskCrossing s.charts (step.projection ∘ step.inclusion)
        (F k 1 ∘ data.initial.map) (s.projection ⁻¹' R) a b,
        B.chart.source ⊆ V k) :
    ∃ (new : StageMarkedDisk t R Fmark base Jgroup)
      (eta : data.initial.rim.Homotopy new.rim),
      new.map = composeSupportedMotions F l 1 ∘ data.initial.map ∧
      (∀ u x, (eta (u, x) : M) =
        t.projection (composeSupportedMotions F l u (data.initial.map x))) ∧
      new.basepath = data.initial.basepath.trans (eta.evalAt squareRimBase) ∧
      ∀ a b : D2, a ≠ b →
        step.projection (step.inclusion (new.map a)) =
          step.projection (step.inclusion (new.map b)) →
        Nonempty (ProjectedDiskCrossing s.charts (step.projection ∘ step.inclusion)
          new.map (s.projection ⁻¹' R) a b) := by
  obtain ⟨new, eta, hmap, hvalues, hbase⟩ :=
    data.initial.exists_finite_moved_marked_disk F hF hzero hPL hregion hmark l
  refine ⟨new, eta, hmap, hvalues, hbase, ?_⟩
  intro a b hab hpair
  rw [hmap] at hpair ⊢
  exact data.nonempty_scheduled_projected_crossing F V hfix hdis Small hSmall hSV
    hdisk l hl hcover hrepair a b hab hpair

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Coordinates.Mathlib.CompatibleChartFormula
section
set_option maxHeartbeats 1200000
/-!
# A complete finite source carrier in an actual compatible chart

Restrict the original relative source patches before changing charts.
The same whole finite carrier, including every rim point, receives one
finite PL formula in the specified chart. See Wall010, section3, and
Hudson1969, pp.12--19. Source and chart dimensions are independent.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- A chartwise PL map on a larger set has one finite PL formula on a
contained finite carrier whose entire image lies in an actual compatible
chart. All transition identities are used on their original overlap.
See Wall010, section3. -/
theorem PolyhedralPLInCharts.finitePiecewiseAffineOn_compatible_chart
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F} {f : E → X} {S : Set E}
    (hf : PolyhedralPLInCharts e f S) (B : OpenPartialHomeomorph X F)
    (hcompat : ∀ i, (e i).symm.trans B ∈ piecewiseAffineGroupoid F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKS : K.space ⊆ S)
    (himage : MapsTo f K.space B.source) :
    FinitePiecewiseAffineOn (B ∘ f) K.space := by
  apply K.finitePiecewiseAffineOn_of_relative_local hK
  intro x
  let inc : K.space → S := Set.inclusion hKS
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  obtain ⟨i, N, V, _, _, hV, hxV, hVN, hfi, hcoords⟩ :=
    hf.coordinates (inc x)
  obtain ⟨J, W, hJ, hJK, hW, hxW, hWJ, hJV⟩ :=
    K.exists_relative_polyhedral_neighborhood hK x (hV.preimage hinc) hxV
  have hJN : J.space ⊆ N.space := by
    intro y hy
    have hyV : inc ⟨y, hJK hy⟩ ∈ V := hJV
      (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
    exact hVN ⟨inc ⟨y, hJK hy⟩, hyV, rfl⟩
  have hchange := ((mem_piecewiseAffineGroupoid_iff F _).mp (hcompat i)).1
  have hresult := hchange.comp_finitePiecewiseAffineOn (hcoords.restrict J hJ hJN) (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ B.source
    refine ⟨(e i).mapsTo (hfi (hJN hy)), ?_⟩
    rw [(e i).left_inv (hfi (hJN hy))]
    exact himage (hJK hy))
  have hfixed : FinitePiecewiseAffineOn (B ∘ f) J.space := hresult.congr (by
    intro y hy
    change B ((e i).symm (e i (f y))) = B (f y)
    rw [(e i).left_inv (hfi (hJN hy))])
  obtain ⟨M, hM, hMJ, hformula⟩ := hfixed
  exact ⟨M, W, hM, hW, hxW, fun y hy => hMJ.symm.subset (hWJ hy), hformula⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polyhedra.Mathlib.PolyhedralPLClosedUnion
section
set_option maxHeartbeats 1200000
/-!
# Original-atlas PL formulas on a closed polyhedral union

At a shared point, continuity places one finite relative neighborhood in
one actual target chart. Intersecting with both original carriers and
changing charts on their whole intersections gives the finite PL formula.
This is the seam argument in Dehn039, section 4, for Hatcher's double-arc
surgery, printed p. 47. No injectivity of the target map is required.
-/

set_option autoImplicit false

open Set

namespace Geometry

/-- Chartwise PL formulas on two finite closed carriers paste in the same
original atlas, including every shared boundary point. The finite relative
neighborhood and both chart intersections are constructed in the proof.
See Dehn039, section 4, and Hatcher, printed p. 47. -/
theorem PolyhedralPLInCharts.union_of_finite
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F} {f : E → X}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hfK : PolyhedralPLInCharts e f K.space)
    (hfL : PolyhedralPLInCharts e f L.space) :
    PolyhedralPLInCharts e f (K.space ∪ L.space) := by
  obtain ⟨U, hU, hUs⟩ := K.exists_finite_triangulation_union L hK hL
  suffices PolyhedralPLInCharts e f U.space by simpa only [hUs] using this
  have hfc : ContinuousOn f U.space := by
    rw [hUs]
    exact hfK.continuousOn.union_of_isClosed hfL.continuousOn
      (K.isCompact_space_of_finite hK).isClosed (L.isCompact_space_of_finite hL).isClosed
  refine ⟨hfc, ?_⟩
  intro x
  have hchart : ∃ i, f x ∈ (e i).source := by
    rcases hUs.subset x.property with hxK | hxL
    · obtain ⟨i, J, V, _, _, _, hxV, hVJ, hfJ, _⟩ :=
        hfK.coordinates ⟨x, hxK⟩
      exact ⟨i, hfJ (hVJ ⟨⟨x, hxK⟩, hxV, rfl⟩)⟩
    · obtain ⟨i, J, V, _, _, _, hxV, hVJ, hfJ, _⟩ :=
        hfL.coordinates ⟨x, hxL⟩
      exact ⟨i, hfJ (hVJ ⟨⟨x, hxL⟩, hxV, rfl⟩)⟩
  obtain ⟨i, hxi⟩ := hchart
  let O : Set U.space := (fun y : U.space => f y) ⁻¹' (e i).source
  have hO : IsOpen O := (e i).open_source.preimage hfc.domRestrict
  obtain ⟨J, V, hJ, hJU, hV, hxV, hVJ, hJO⟩ :=
    U.exists_relative_polyhedral_neighborhood hU x hO hxi
  have himage : MapsTo f J.space (e i).source := by
    intro y hy
    exact hJO (show (⟨y, hJU hy⟩ : U.space) ∈ Subtype.val ⁻¹' J.space from hy)
  obtain ⟨P, hP, hPs⟩ := J.exists_finite_triangulation_inter K hJ hK
  obtain ⟨Q, hQ, hQs⟩ := J.exists_finite_triangulation_inter L hJ hL
  have hPK : P.space ⊆ K.space := fun _ hx => (hPs.subset hx).2
  have hQL : Q.space ⊆ L.space := fun _ hx => (hQs.subset hx).2
  have hPJ : P.space ⊆ J.space := fun _ hx => (hPs.subset hx).1
  have hQJ : Q.space ⊆ J.space := fun _ hx => (hQs.subset hx).1
  have hcoordsP := hfK.finitePiecewiseAffineOn_compatible_chart (e i)
    (fun j => hcompat j i) P hP hPK (himage.mono_left hPJ)
  have hcoordsQ := hfL.finitePiecewiseAffineOn_compatible_chart (e i)
    (fun j => hcompat j i) Q hQ hQL (himage.mono_left hQJ)
  have hcover : P.space ∪ Q.space = J.space := by
    rw [hPs, hQs, ← inter_union_distrib_left, ← hUs]
    exact inter_eq_left.mpr hJU
  refine ⟨i, J, V, hJ, hJU, hV, hxV, hVJ, himage, ?_⟩
  rw [← hcover]
  exact finitePiecewiseAffineOn_union hcoordsP hcoordsQ

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.PrescribedIntervalDiskMap
section
set_option maxHeartbeats 1200000
/-!
# Constructing a disk map by a prescribed whole-interval attachment

The two original disks are identified with the fixed opposite triangles.
Their target maps agree on the same closed interval parameter, so their
transported formulas paste. The construction retains each complete source
piece, the full remaining rim, and all target-set preimages. Target maps
may have double curves. See Dehn039, sections 4--5, and Hatcher, p. 47.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

private theorem parameter_mem_endpoints {E : Type*} [TopologicalSpace E]
    {W : Set E} {a b : E} (p : I01 ≃ₜ W)
    (h0 : (p i0 : E) = a) (h1 : (p i1 : E) = b) (x : W) :
    (x : E) ∈ ({a, b} : Set E) ↔ p.symm x = i0 ∨ p.symm x = i1 := by
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (hx | hx)
    · left
      apply p.injective
      rw [p.apply_symm_apply]
      exact Subtype.ext (hx.trans h0.symm)
    · right
      apply p.injective
      rw [p.apply_symm_apply]
      exact Subtype.ext (hx.trans h1.symm)
  · rintro (hx | hx)
    · left
      have h := congrArg (fun t : I01 => (p t : E)) hx
      simpa only [p.apply_symm_apply, h0] using h
    · right
      have h := congrArg (fun t : I01 => (p t : E)) hx
      simpa only [p.apply_symm_apply, h1] using h

private theorem exists_prescribed_disk_identification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {S Q W : Set E} {a b : E} (hS : IsFinitePLBallPair P2 S Q)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hWQ : W ⊆ Q) (hab : a ≠ b)
    (p : I01 ≃ₜ W) (hp : p.IsFinitePL)
    (hp0 : (p i0 : E) = a) (hp1 : (p i1 : E) = b)
    {T C : Set P2} (hT : IsFinitePLBallPair P2 T (C ∪ TE))
    (hC : IsFinitePLBallPair ℝ C {(0, 1), (0, 0)})
    (hCE : C ∩ TE = {(0, 1), (0, 0)})
    (q : I01 ≃ₜ TE) (hq : q.IsFinitePL)
    (hq0 : (q i0 : P2) = (0, 1)) (hq1 : (q i1 : P2) = (0, 0)) :
    ∃ (B : Set E) (H : S ≃ₜ T),
      IsFinitePLBallPair ℝ B {a, b} ∧ W ∪ B = Q ∧ W ∩ B = {a, b} ∧
      H.IsFinitePL ∧
      (∀ t : I01, (H ⟨p t, hS.1 (hWQ (p t).property)⟩ : P2) = q t) ∧
      ∀ x : S, (x : E) ∈ B ↔ (H x : P2) ∈ C := by
  obtain ⟨B, hB, hWB, hWBinter⟩ := hS.exists_boundary_arc_complement hW hWQ hab
  have hS' : IsFinitePLBallPair P2 S (B ∪ W) := by rwa [union_comm, hWB]
  have hBW : B ∩ W = {a, b} := by rwa [inter_comm]
  let d : W ≃ₜ TE := p.symm.trans q
  have hd : d.IsFinitePL := hp.symm.trans hq
  have hdmem (x : W) : (x : E) ∈ ({a, b} : Set E) ↔
      (d x : P2) ∈ ({(0, 1), (0, 0)} : Set P2) := by
    change (x : E) ∈ ({a, b} : Set E) ↔
      (q (p.symm x) : P2) ∈ ({(0, 1), (0, 0)} : Set P2)
    rw [parameter_mem_endpoints p hp0 hp1 x,
      parameter_mem_endpoints q hq0 hq1 (q (p.symm x)), q.symm_apply_apply]
  obtain ⟨H, hH, hHW, hHB, _⟩ :=
    hS'.exists_extension_of_boundary_piece hT hB hC hBW hCE d hd hdmem
  refine ⟨B, H, hB, hWB, hWBinter, hH, ?_, hHB⟩
  intro t
  have h := congrArg (fun y : T => (y : P2)) (hHW (p t))
  change (H ⟨p t, _⟩ : P2) = (q (p.symm (p t)) : P2) at h
  simpa only [p.symm_apply_apply] using h

/-- Construct an actual original-atlas PL disk map by attaching two whole
source disks along their prescribed finite PL interval parameters. Both
source maps, the exact entire image, the complete complementary rim, and
every target-set preimage are retained. No target embedding is assumed.
See Dehn039, sections 4--5, and Hatcher, printed p. 47. -/
theorem exists_prescribed_interval_disk_map
    {E0 E1 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 : Set E1} {a0 b0 : E0} {a1 b1 : E1}
    (hS0 : IsFinitePLBallPair P2 S0 Q0) (hS1 : IsFinitePLBallPair P2 S1 Q1)
    (hW0 : IsFinitePLBallPair ℝ W0 {a0, b0}) (hW1 : IsFinitePLBallPair ℝ W1 {a1, b1})
    (hW0Q : W0 ⊆ Q0) (hW1Q : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
    (hp0 : p0.IsFinitePL) (hp1 : p1.IsFinitePL)
    (hp00 : (p0 i0 : E0) = a0) (hp01 : (p0 i1 : E0) = b0)
    (hp10 : (p1 i0 : E1) = a1) (hp11 : (p1 i1 : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : PolyhedralPLInCharts e f0 S0) (hf1 : PolyhedralPLInCharts e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
      (p : I01 ≃ₜ TE) (g : P2 → X),
      IsFinitePLBallPair ℝ B0 {a0, b0} ∧ IsFinitePLBallPair ℝ B1 {a1, b1} ∧
      W0 ∪ B0 = Q0 ∧ W1 ∪ B1 = Q1 ∧
      W0 ∩ B0 = {a0, b0} ∧ W1 ∩ B1 = {a1, b1} ∧
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      IsFinitePLBallPair P2 (TR ∪ TL)
        ((fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
         (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        (fun x : S0 => (n0 x : P2)) '' {x : S0 | f0 x ∈ Z} ∪
        (fun x : S1 => (n1 x : P2)) '' {x : S1 | f1 x ∈ Z} := by
  classical
  obtain ⟨C0, C1, hR, hL, hC0, hC1, hC0E, hC1E, hwhole⟩ :=
    exists_disk_attachment_model
  obtain ⟨p, hp, hpzero, hpone⟩ :=
    isFinitePLBallPair_common_edge.exists_unitInterval_chart_with_endpoints (by norm_num)
  obtain ⟨B0, n0, hB0, hW0B, hW0Bi, hn0, hn0p, hn0B⟩ :=
    exists_prescribed_disk_identification hS0 hW0 hW0Q hab0 p0 hp0 hp00 hp01
      hR hC0 hC0E p hp hpzero hpone
  obtain ⟨B1, n1, hB1, hW1B, hW1Bi, hn1, hn1p, hn1B⟩ :=
    exists_prescribed_disk_identification hS1 hW1 hW1Q hab1 p1 hp1 hp10 hp11
      hL hC1 hC1E p hp hpzero hpone
  obtain ⟨r0, hr0, hr0val⟩ := hn0.symm
  obtain ⟨r1, hr1, hr1val⟩ := hn1.symm
  have hr0n (x : S0) : r0 (n0 x) = x := by
    have h := hr0val (n0 x)
    rw [n0.symm_apply_apply] at h
    exact h.symm
  have hr1n (x : S1) : r1 (n1 x) = x := by
    have h := hr1val (n1 x)
    rw [n1.symm_apply_apply] at h
    exact h.symm
  have hr0p (t : I01) : r0 (p t) = p0 t := by
    have h := hr0n ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩
    rwa [hn0p t] at h
  have hr1p (t : I01) : r1 (p t) = p1 t := by
    have h := hr1n ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩
    rwa [hn1p t] at h
  have hagree' (x : P2) (hxR : x ∈ TR) (hxL : x ∈ TL) :
      f0 (r0 x) = f1 (r1 x) := by
    have hxE : x ∈ TE := region_inter.subset ⟨hxR, hxL⟩
    let t : I01 := p.symm ⟨x, hxE⟩
    have hpt : (p t : P2) = x := congrArg Subtype.val (p.apply_symm_apply ⟨x, hxE⟩)
    rw [← hpt, hr0p, hr1p]
    exact hagree t
  let g : P2 → X := fun x => if x ∈ TR then f0 (r0 x) else f1 (r1 x)
  have hg0 (x : P2) (hx : x ∈ TR) : g x = f0 (r0 x) := by
    dsimp only [g]
    rw [if_pos hx]
  have hg1 (x : P2) (hx : x ∈ TL) : g x = f1 (r1 x) := by
    by_cases hxR : x ∈ TR
    · exact (hg0 x hxR).trans (hagree' x hxR hx)
    · dsimp only [g]
      rw [if_neg hxR]
  have hkeep0 (x : S0) : g (n0 x) = f0 x := by
    rw [hg0 _ (n0 x).property, hr0n]
  have hkeep1 (x : S1) : g (n1 x) = f1 x := by
    rw [hg1 _ (n1 x).property, hr1n]
  have hmap0 : MapsTo r0 TR S0 := by
    intro x hx
    rw [← hr0val ⟨x, hx⟩]
    exact (n0.symm ⟨x, hx⟩).property
  have hmap1 : MapsTo r1 TL S1 := by
    intro x hx
    rw [← hr1val ⟨x, hx⟩]
    exact (n1.symm ⟨x, hx⟩).property
  have hr0copy := hr0
  have hr1copy := hr1
  obtain ⟨K0, hK0, hK0s, _⟩ := hr0copy
  obtain ⟨K1, hK1, hK1s, _⟩ := hr1copy
  have hreg0 : PolyhedralPLInCharts e g K0.space := by
    have hr : FinitePiecewiseAffineOn r0 K0.space := by simpa only [hK0s] using hr0
    have hm : MapsTo r0 K0.space S0 := by simpa only [hK0s] using hmap0
    exact (hf0.comp_finitePiecewiseAffineOn K0 hK0 hr hm).congr
      (fun x hx => (hg0 x (hK0s.subset hx)).symm)
  have hreg1 : PolyhedralPLInCharts e g K1.space := by
    have hr : FinitePiecewiseAffineOn r1 K1.space := by simpa only [hK1s] using hr1
    have hm : MapsTo r1 K1.space S1 := by simpa only [hK1s] using hmap1
    exact (hf1.comp_finitePiecewiseAffineOn K1 hK1 hr hm).congr
      (fun x hx => (hg1 x (hK1s.subset hx)).symm)
  have hreg : PolyhedralPLInCharts e g (TR ∪ TL) := by
    have h := PolyhedralPLInCharts.union_of_finite hcompat K0 K1 hK0 hK1 hreg0 hreg1
    simpa only [hK0s, hK1s] using h
  have him0 : (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) = C0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hn0B x).mp hx
    · intro hy
      let yR : TR := ⟨y, hR.1 (Or.inl hy)⟩
      refine ⟨n0.symm yR, (hn0B _).mpr ?_, ?_⟩
      · simpa only [n0.apply_symm_apply] using hy
      · exact congrArg Subtype.val (n0.apply_symm_apply yR)
  have him1 : (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1) = C1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hn1B x).mp hx
    · intro hy
      let yL : TL := ⟨y, hL.1 (Or.inl hy)⟩
      refine ⟨n1.symm yL, (hn1B _).mpr ?_, ?_⟩
      · simpa only [n1.apply_symm_apply] using hy
      · exact congrArg Subtype.val (n1.apply_symm_apply yL)
  refine ⟨B0, B1, n0, n1, p, g, hB0, hB1, hW0B, hW1B, hW0Bi, hW1Bi,
    hn0, hn1, hp, hpzero, hpone, hn0p, hn1p, hreg, hkeep0, hkeep1, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hxR | hxL, rfl⟩
      · exact Or.inl ⟨r0 x, hmap0 hxR, (hg0 x hxR).symm⟩
      · exact Or.inr ⟨r1 x, hmap1 hxL, (hg1 x hxL).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨n0 ⟨x, hx⟩, Or.inl (n0 ⟨x, hx⟩).property, hkeep0 ⟨x, hx⟩⟩
      · exact ⟨n1 ⟨x, hx⟩, Or.inr (n1 ⟨x, hx⟩).property, hkeep1 ⟨x, hx⟩⟩
  · rw [him0, him1]
    exact hwhole
  · intro Z
    ext y
    constructor
    · rintro ⟨hyR | hyL, hyZ⟩
      · refine Or.inl ⟨n0.symm ⟨y, hyR⟩, ?_, ?_⟩
        · change f0 (n0.symm ⟨y, hyR⟩) ∈ Z
          rw [← hkeep0, n0.apply_symm_apply]
          exact hyZ
        · exact congrArg Subtype.val (n0.apply_symm_apply ⟨y, hyR⟩)
      · refine Or.inr ⟨n1.symm ⟨y, hyL⟩, ?_, ?_⟩
        · change f1 (n1.symm ⟨y, hyL⟩) ∈ Z
          rw [← hkeep1, n1.apply_symm_apply]
          exact hyZ
        · exact congrArg Subtype.val (n1.apply_symm_apply ⟨y, hyL⟩)
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (n0 x).property, ?_⟩
        change g (n0 x) ∈ Z
        rw [hkeep0]
        exact hx
      · refine ⟨Or.inr (n1 x).property, ?_⟩
        change g (n1 x) ∈ Z
        rw [hkeep1]
        exact hx

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.PrescribedIntervalSourceFibers
section
set_option maxHeartbeats 1200000
/-!
# Exact source identifications in a prescribed interval attachment

The full common-edge parameter returned by the disk-map constructor exhausts
the intersection of the two fixed source triangles. Thus source points are
identified exactly along the prescribed interval, with the same parameter.
This is the source-fiber step needed in Dehn039, sections 4 and 8, before
counting double curves of the target map; see Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- The actual half-triangle maps returned by the prescribed attachment
identify precisely the original interval points with equal parameters.
No assertion about injectivity of their target disk map is needed. -/
theorem prescribed_interval_source_eq_iff
    {E0 E1 : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (hW0S : W0 ⊆ S0) (hW1S : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, hW0S (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, hW1S (p1 t).property⟩ : P2) = p t)
    (x : S0) (y : S1) :
    (n0 x : P2) = n1 y ↔ ∃ t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t := by
  constructor
  · intro hxy
    have hxE : (n0 x : P2) ∈ TE :=
      region_inter.subset ⟨(n0 x).property, hxy ▸ (n1 y).property⟩
    let t : I01 := p.symm ⟨n0 x, hxE⟩
    have hpt : (p t : P2) = n0 x :=
      congrArg Subtype.val (p.apply_symm_apply ⟨n0 x, hxE⟩)
    refine ⟨t, ?_, ?_⟩
    · exact congrArg Subtype.val
        (n0.injective (Subtype.ext ((h0 t).trans hpt).symm))
    · exact congrArg Subtype.val
        (n1.injective (Subtype.ext ((h1 t).trans (hpt.trans hxy)).symm))
  · rintro ⟨t, hx, hy⟩
    have hx' : x = ⟨p0 t, hW0S (p0 t).property⟩ := Subtype.ext hx
    have hy' : y = ⟨p1 t, hW1S (p1 t).property⟩ := Subtype.ext hy
    rw [hx', hy', h0, h1]

/-- Each common source point has a unique interval parameter. This keeps
the entire source fiber, not just the image of the attaching interval. -/
theorem prescribed_interval_source_existsUnique
    {E0 E1 : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (hW0S : W0 ⊆ S0) (hW1S : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, hW0S (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, hW1S (p1 t).property⟩ : P2) = p t)
    (x : S0) (y : S1) (hxy : (n0 x : P2) = n1 y) :
    ∃! t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t := by
  obtain ⟨t, hx, hy⟩ :=
    (prescribed_interval_source_eq_iff hW0S hW1S n0 n1 p0 p1 p h0 h1 x y).mp hxy
  refine ⟨t, ⟨hx, hy⟩, ?_⟩
  intro s hs
  exact p0.injective (Subtype.ext (hs.1.symm.trans hx))

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.PrescribedAttachmentRim
section
set_option maxHeartbeats 1200000
/-!
# The actual complementary rim of a prescribed interval attachment

Restrict the constructed source identifications to their complementary arcs.
The source-fiber theorem gives the exact common endpoints of their images.
See Dehn039, sections 4--5, and Hatcher, printed p. 47.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- Transport an entire prescribed interval chart through a finite PL source
identification, with the target set given by its actual restricted image. -/
theorem exists_prescribed_interval_image_chart
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S W : Set E} {T : Set F} {a b : E}
    (H : S ≃ₜ T) (hH : H.IsFinitePL)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.IsFinitePL) :
    ∃ q : I01 ≃ₜ ((fun x : S ↦ (H x : F)) '' (Subtype.val ⁻¹' W)),
      q.IsFinitePL ∧ ∀ t : I01, (q t : F) = H ⟨p t, hWS (p t).property⟩ := by
  obtain ⟨f, hf, hval⟩ := hH
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : FinitePiecewiseAffineOn f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, hjval⟩ := hfW.exists_homeomorph_image (hinj.mono hWS)
  have himage : f '' W = (fun x : S ↦ (H x : F)) '' (Subtype.val ⁻¹' W) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩
  let j' := j.trans (Homeomorph.setCongr himage)
  have hj' : j'.IsFinitePL := ⟨f, hfW, hjval⟩
  refine ⟨p.trans j', hp.trans hj', ?_⟩
  intro t
  exact (hjval (p t)).trans (hval ⟨p t, hWS (p t).property⟩).symm

/-- The complementary intervals in the two original source disks meet in
their images exactly at the two common-edge endpoints. -/
theorem prescribed_attachment_complement_inter
    {E0 E1 : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 W0 B0 : Set E0} {S1 W1 B1 : Set E1}
    {a0 b0 : E0} {a1 b1 : E1}
    (hW0S : W0 ⊆ S0) (hW1S : W1 ⊆ S1)
    (hB0S : B0 ⊆ S0) (hB1S : B1 ⊆ S1)
    (hWB0 : W0 ∩ B0 = {a0, b0}) (hWB1 : W1 ∩ B1 = {a1, b1})
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (hp00 : (p0 (0 : unitInterval) : E0) = a0)
    (hp01 : (p0 (1 : unitInterval) : E0) = b0)
    (hp10 : (p1 (0 : unitInterval) : E1) = a1)
    (hp11 : (p1 (1 : unitInterval) : E1) = b1)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, hW0S (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, hW1S (p1 t).property⟩ : P2) = p t) :
    ((fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)) ∩
      ((fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) =
        {(p (0 : unitInterval) : P2), (p (1 : unitInterval) : P2)} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    obtain ⟨t, hxt, _⟩ :=
      (prescribed_interval_source_eq_iff hW0S hW1S n0 n1 p0 p1 p h0 h1 x y).mp
        heq.symm
    have htB : (p0 t : E0) ∈ B0 := hxt ▸ hx
    have htend : (p0 t : E0) ∈ ({a0, b0} : Set E0) :=
      hWB0.subset ⟨(p0 t).property, htB⟩
    have hx' : x = ⟨p0 t, hW0S (p0 t).property⟩ := Subtype.ext hxt
    change (n0 x : P2) ∈ {(p (0 : unitInterval) : P2), (p (1 : unitInterval) : P2)}
    rw [hx', h0]
    rcases htend with ht | ht
    · have ht0 : t = 0 := p0.injective (Subtype.ext (ht.trans hp00.symm))
      simp [ht0]
    · have ht1 : t = 1 := p0.injective (Subtype.ext (ht.trans hp01.symm))
      simp [ht1]
  · have hmem (t : I01) (ht : t = 0 ∨ t = 1) :
        (p t : P2) ∈ ((fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)) ∩
          ((fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)) := by
      have hb0 : (p0 t : E0) ∈ B0 := by
        apply (hWB0.symm.subset ?_).2
        rcases ht with rfl | rfl <;> simp [hp00, hp01]
      have hb1 : (p1 t : E1) ∈ B1 := by
        apply (hWB1.symm.subset ?_).2
        rcases ht with rfl | rfl <;> simp [hp10, hp11]
      exact ⟨⟨⟨p0 t, hB0S hb0⟩, hb0, h0 t⟩,
        ⟨⟨p1 t, hB1S hb1⟩, hb1, h1 t⟩⟩
    intro hz
    rcases hz with hz | hz
    · simpa only [hz] using hmem 0 (Or.inl rfl)
    · simpa only [mem_singleton_iff.mp hz] using hmem 1 (Or.inr rfl)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.SquareRimHalves
section
set_option maxHeartbeats 1200000
/-!
# The two parametrized halves of the fixed square rim

The first half follows the bottom and right edges, and the second follows
the left and top edges in reverse cyclic order. Both retain the literal
parameter of `squareRimLoop`; their only common points are opposite corners.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- The two half-loop times, with both intervals ordered from the base corner. -/
noncomputable def squareRimHalfTime (second : Bool) (t : unitInterval) : unitInterval :=
  ⟨if second then 1 - (t : ℝ) / 2 else (t : ℝ) / 2, by
    cases second <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> linarith [t.property.1, t.property.2]⟩

/-- The literal parametrization of either of the two opposite-corner arcs. -/
noncomputable def squareRimHalf (second : Bool) (t : unitInterval) : V2 :=
  squareRimLoop (squareRimHalfTime second t)

/-- The carrier of a parametrized square-rim half. -/
def squareRimHalfCarrier (second : Bool) : Set V2 := range (squareRimHalf second)

theorem squareRimHalf_coordinates (second : Bool) (t : unitInterval) :
    squareRimHalf second t =
      if second then
        if (t : ℝ) ≤ 1 / 2 then ![-1, -1 + 4 * (t : ℝ)]
        else ![-3 + 4 * (t : ℝ), 1]
      else
        if (t : ℝ) ≤ 1 / 2 then ![-1 + 4 * (t : ℝ), -1]
        else ![1, -3 + 4 * (t : ℝ)] := by
  unfold squareRimHalf
  rw [Wall.squareRimLoop_coordinates]
  cases second <;> simp only [squareRimHalfTime, Bool.false_eq_true, if_false, if_true]
  all_goals
    split_ifs <;> ext j <;> fin_cases j <;> norm_num <;>
      linarith [t.property.1, t.property.2]

@[simp] theorem squareRimHalf_zero (second : Bool) :
    squareRimHalf second 0 = (squareRimBase : V2) := by
  rw [squareRimHalf_coordinates]
  cases second <;> norm_num [squareRimBase, squareRimVertex]

@[simp] theorem squareRimHalf_one (second : Bool) :
    squareRimHalf second 1 = (squareRimVertex 2 : V2) := by
  rw [squareRimHalf_coordinates]
  cases second <;> norm_num [squareRimVertex] <;> rfl

theorem squareRimHalf_parameter (second : Bool) (t : unitInterval) :
    (squareRimHalf second t 0 + squareRimHalf second t 1 + 2) / 4 = (t : ℝ) := by
  rw [squareRimHalf_coordinates]
  cases second <;> simp only [Bool.false_eq_true, if_false, if_true]
  all_goals split_ifs <;> norm_num <;> ring

theorem squareRimHalf_injective (second : Bool) :
    Function.Injective (squareRimHalf second) := by
  intro s t h
  apply Subtype.ext
  rw [← squareRimHalf_parameter second s, ← squareRimHalf_parameter second t, h]

theorem continuous_squareRimHalf (second : Bool) : Continuous (squareRimHalf second) := by
  apply continuous_subtype_val.comp (squareRimLoop.continuous.comp _)
  apply Continuous.subtype_mk
  cases second <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact continuous_subtype_val.div_const 2
  · exact continuous_const.sub (continuous_subtype_val.div_const 2)

/-- The two halves are interval charts with exactly their original parameters. -/
noncomputable def squareRimHalfChart (second : Bool) :
    I01 ≃ₜ squareRimHalfCarrier second :=
  ((continuous_squareRimHalf second).isClosedEmbedding
    (squareRimHalf_injective second)).isEmbedding.toHomeomorph

@[simp] theorem squareRimHalfChart_apply (second : Bool) (t : I01) :
    (squareRimHalfChart second t : V2) = squareRimHalf second t := rfl

theorem squareRimHalfChart_finitePL (second : Bool) :
    (squareRimHalfChart second).IsFinitePL := by
  let A : ℝ →ᴬ[ℝ] ℝ := if second then
    ContinuousAffineMap.const ℝ ℝ 1 - (1 / 2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
    else (1 / 2 : ℝ) • ContinuousAffineMap.id ℝ ℝ
  obtain ⟨K, hK, hspace, _⟩ := finitePiecewiseAffineOn_squareRimParameter
  have hA : FinitePiecewiseAffineOn A I01 :=
    ⟨K, hK, hspace, K.affineOnFaces_affine A⟩
  have hmap : MapsTo A I01 I01 := by
    intro t ht
    cases second <;> change _ ≤ _ ∧ _ ≤ _ <;>
      simp only [A, Bool.false_eq_true, if_false, if_true,
        ContinuousAffineMap.coe_sub, ContinuousAffineMap.coe_smul,
        ContinuousAffineMap.coe_const, ContinuousAffineMap.coe_id,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, id_eq, Function.const_apply] <;>
      constructor <;> linarith [ht.1, ht.2]
  refine ⟨squareRimParameter ∘ A,
    finitePiecewiseAffineOn_squareRimParameter.comp hA hmap, ?_⟩
  intro t
  change squareRimHalf second t = squareRimParameter (A t)
  have heq : A t = (squareRimHalfTime second t : ℝ) := by
    cases second <;> simp [A, squareRimHalfTime] <;> ring
  rw [heq, squareRimParameter_apply]
  rfl

theorem squareRimHalfCarrier_subset (second : Bool) : squareRimHalfCarrier second ⊆ Q := by
  rintro x ⟨t, rfl⟩
  exact (squareRimLoop (squareRimHalfTime second t)).property

/-- The two explicit half-loop carriers cover the entire fixed square rim. -/
theorem squareRimHalfCarrier_union :
    squareRimHalfCarrier false ∪ squareRimHalfCarrier true = Q := by
  apply Subset.antisymm
  · exact union_subset (squareRimHalfCarrier_subset false) (squareRimHalfCarrier_subset true)
  · intro x hx
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hb (i : Fin 2) : -1 ≤ x i ∧ x i ≤ 1 := by
      apply abs_le.mp
      simpa only [Real.norm_eq_abs, hn] using norm_le_pi_norm x i
    have he : x 1 = -1 ∨ x 0 = 1 ∨ x 0 = -1 ∨ x 1 = 1 := by
      by_contra! he
      have hlt : ‖x‖ < 1 := (pi_norm_lt_iff (by norm_num)).mpr (by
        intro i
        rw [Real.norm_eq_abs, abs_lt]
        fin_cases i <;> constructor <;> rcases hb 0 with ⟨h00, h01⟩ <;>
          rcases hb 1 with ⟨h10, h11⟩ <;> grind)
      linarith
    let t : unitInterval := ⟨(x 0 + x 1 + 2) / 4,
      ⟨by linarith [(hb 0).1, (hb 1).1], by linarith [(hb 0).2, (hb 1).2]⟩⟩
    have hf (h : x 1 = -1 ∨ x 0 = 1) : squareRimHalf false t = x := by
      rw [squareRimHalf_coordinates]
      simp only [Bool.false_eq_true, if_false]
      rcases h with h | h <;> split_ifs <;> ext i <;> fin_cases i <;>
        norm_num [t] at * <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]
    have ht (h : x 0 = -1 ∨ x 1 = 1) : squareRimHalf true t = x := by
      rw [squareRimHalf_coordinates]
      simp only [if_true]
      rcases h with h | h <;> split_ifs <;> ext i <;> fin_cases i <;>
        norm_num [t] at * <;> linarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]
    rcases he with h | h | h | h
    · exact Or.inl ⟨t, hf (Or.inl h)⟩
    · exact Or.inl ⟨t, hf (Or.inr h)⟩
    · exact Or.inr ⟨t, ht (Or.inl h)⟩
    · exact Or.inr ⟨t, ht (Or.inr h)⟩

/-- The exact overlap consists of the base and opposite corners. -/
theorem squareRimHalfCarrier_inter :
    squareRimHalfCarrier false ∩ squareRimHalfCarrier true =
      {(squareRimBase : V2), (squareRimVertex 2 : V2)} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, t, h⟩
    have hst : s = t := by
      apply Subtype.ext
      rw [← squareRimHalf_parameter false s, ← squareRimHalf_parameter true t, h]
    subst t
    have h0 := congrFun h 0
    rw [squareRimHalf_coordinates, squareRimHalf_coordinates] at h0
    simp only [Bool.false_eq_true, if_false, if_true] at h0
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [if_pos hs, if_pos hs] at h0
      change (-1 : ℝ) = -1 + 4 * (s : ℝ) at h0
      have hs0 : s = 0 := by
        apply Subtype.ext
        change (s : ℝ) = 0
        linarith
      simp [hs0]
    · rw [if_neg hs, if_neg hs] at h0
      change -3 + 4 * (s : ℝ) = (1 : ℝ) at h0
      have hs1 : s = 1 := by
        apply Subtype.ext
        change (s : ℝ) = 1
        linarith
      simp [hs1]
  · intro hx
    rcases hx with hx | hx
    · subst x
      exact ⟨⟨0, squareRimHalf_zero false⟩, ⟨0, squareRimHalf_zero true⟩⟩
    · change x = (squareRimVertex 2 : V2) at hx
      subst x
      exact ⟨⟨1, squareRimHalf_one false⟩, ⟨1, squareRimHalf_one true⟩⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.PrescribedTwoIntervalCircle
section
set_option maxHeartbeats 1200000
/-!+# Whole-circle identifications with two prescribed interval parameters

Glue the two ordered interval charts themselves. Exact endpoint intersections
give the overlap incidence and agreement needed for a finite PL homeomorphism
of the entire unions. Both complete interval parameters survive pointwise.
This supplies the full-rim identification required in Dehn039, sections 5--7;
see Hatcher's double-arc surgery, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

local notation "I01" => Icc (0 : ℝ) 1

private theorem interval_parameter_mem_endpoints
    {E : Type*} [TopologicalSpace E] {U : Set E} {a b : E}
    (p : I01 ≃ₜ U) (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) (t : I01) :
    (p t : E) ∈ ({a, b} : Set E) ↔ t = 0 ∨ t = 1 := by
  rw [← hp0, ← hp1]
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.coe_inj, p.injective.eq_iff]

/-- Two pairs of intervals with exact common endpoint intersections allow
a finite PL homeomorphism that matches both specified whole parameters.
The proof constructs the homeomorphism from the four interval charts. -/
theorem exists_prescribed_two_interval_homeomorph
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} {W Z : Set F} {a b : E} {c d : F}
    (hUV : U ∩ V = {a, b}) (hWZ : W ∩ Z = {c, d})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (q0 : I01 ≃ₜ W) (q1 : I01 ≃ₜ Z)
    (hp0 : p0.IsFinitePL) (hp1 : p1.IsFinitePL)
    (hq0 : q0.IsFinitePL) (hq1 : q1.IsFinitePL)
    (hp00 : (p0 (0 : unitInterval) : E) = a)
    (hp01 : (p0 (1 : unitInterval) : E) = b)
    (hp10 : (p1 (0 : unitInterval) : E) = a)
    (hp11 : (p1 (1 : unitInterval) : E) = b)
    (hq00 : (q0 (0 : unitInterval) : F) = c)
    (hq01 : (q0 (1 : unitInterval) : F) = d)
    (hq10 : (q1 (0 : unitInterval) : F) = c)
    (hq11 : (q1 (1 : unitInterval) : F) = d) :
    ∃ H : (U ∪ V : Set E) ≃ₜ (W ∪ Z : Set F), H.IsFinitePL ∧
      (∀ t : I01, (H ⟨p0 t, Or.inl (p0 t).property⟩ : F) = q0 t) ∧
      (∀ t : I01, (H ⟨p1 t, Or.inr (p1 t).property⟩ : F) = q1 t) := by
  let e := p0.symm.trans q0
  let f := p1.symm.trans q1
  have hoverlap (x : U) : (x : E) ∈ V ↔ (e x : F) ∈ Z := by
    obtain ⟨t, rfl⟩ := p0.surjective x
    have hleft : (p0 t : E) ∈ V ↔ (p0 t : E) ∈ ({a, b} : Set E) := by
      rw [← hUV]
      simp only [mem_inter_iff, (p0 t).property, true_and]
    have hright : (q0 t : F) ∈ Z ↔ (q0 t : F) ∈ ({c, d} : Set F) := by
      rw [← hWZ]
      simp only [mem_inter_iff, (q0 t).property, true_and]
    simpa only [e, Homeomorph.trans_apply, p0.symm_apply_apply] using
      hleft.trans ((interval_parameter_mem_endpoints p0 hp00 hp01 t).trans
        ((interval_parameter_mem_endpoints q0 hq00 hq01 t).symm.trans hright.symm))
  have hagree (x : E) (hxU : x ∈ U) (hxV : x ∈ V) :
      (e ⟨x, hxU⟩ : F) = f ⟨x, hxV⟩ := by
    have hx : x ∈ ({a, b} : Set E) := hUV.subset ⟨hxU, hxV⟩
    rcases hx with hx | hx
    · have h0 : (⟨x, hxU⟩ : U) = p0 0 := Subtype.ext (hx.trans hp00.symm)
      have h1 : (⟨x, hxV⟩ : V) = p1 0 := Subtype.ext (hx.trans hp10.symm)
      simp only [h0, h1, e, f, Homeomorph.trans_apply,
        p0.symm_apply_apply, p1.symm_apply_apply, hq00, hq10]
    · have h0 : (⟨x, hxU⟩ : U) = p0 1 := Subtype.ext (hx.trans hp01.symm)
      have h1 : (⟨x, hxV⟩ : V) = p1 1 := Subtype.ext (hx.trans hp11.symm)
      simp only [h0, h1, e, f, Homeomorph.trans_apply,
        p0.symm_apply_apply, p1.symm_apply_apply, hq01, hq11]
  obtain ⟨H, hH, h0, h1⟩ := Homeomorph.exists_union_finitePL e f
    (hp0.symm.trans hq0) (hp1.symm.trans hq1) hoverlap hagree
  refine ⟨H, hH, ?_, ?_⟩
  · intro t
    simpa only [e, Homeomorph.trans_apply, p0.symm_apply_apply] using h0 (p0 t)
  · intro t
    simpa only [f, Homeomorph.trans_apply, p1.symm_apply_apply] using h1 (p1 t)

/-- Any two paths in the same parametrized interval with the same ordered
endpoints are homotopic in that interval, with both endpoints fixed. This
compares the constructed complementary path with its prescribed old path. -/
theorem homotopic_of_interval_chart
    {X : Type*} [TopologicalSpace X] (e : I01 ≃ₜ X)
    {a b : X} (p q : Path a b) : p.Homotopic q := by
  have h := Path.homotopic_of_convex_range (convex_Icc (0 : ℝ) 1) Subset.rfl
    (p.map e.symm.continuous) (q.map e.symm.continuous)
    (fun t => (e.symm (p t)).property) (fun t => (e.symm (q t)).property)
  have hback := h.map ⟨e, e.continuous⟩
  have hcast := hback.pathCast (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm
  have hp : ((p.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm = p := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (p t)
  have hq : ((q.map e.symm.continuous).map e.continuous).cast
      (e.apply_symm_apply a).symm (e.apply_symm_apply b).symm = q := by
    apply Path.ext
    funext t
    exact e.apply_symm_apply (q t)
  simpa only [hp, hq] using hcast

end PoincareMT.M76.Dehn
end
