-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL013
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL037
import MyMathProject.TopologyPilot.HKPL038
import MyMathProject.TopologyPilot.HKPL039
import MyMathProject.TopologyPilot.HKPL040

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.InteriorContactFaces
section
set_option maxHeartbeats 1200000
/-!
# Exhaustive interior contact faces of a protected motion

The minimal face of the actual endpoint carrier either has a nonzero
height vertex or is fixed in the protected complex. A protected zero
triangle is excluded by the original strict-side accumulation.
-/

set_option autoImplicit false

open Set Metric Geometry Topology unitInterval

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- Strict positive-height accumulation excludes a maximal zero triangle
in a finite carrier with an injective affine planar parameter. -/
theorem zero_face_card_le_two
    (K : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {q : V3 → P2} (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (ell : V3 →L[ℝ] ℝ) {face : Finset V3} (hf : face ∈ K.faces)
    (hzero : ∀ v ∈ face, ell v = 0) {p : V3}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (face : Set V3)))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < ell x})) : face.card ≤ 2 := by
  have hbound (s : Finset V3) (hs : s ∈ K.faces) : s.card ≤ 3 := by
    simpa [Module.finrank_prod] using hq.face_card_le_of_injOn hi hs
  by_contra hnot
  have hcard : face.card = 3 := by have := hbound face hf; omega
  have hmax : ∀ s ∈ K.faces, face ⊆ s → s = face := by
    intro s hs hfs
    exact (Finset.eq_of_subset_of_card_le hfs (by simpa [hcard] using hbound s hs)).symm
  obtain ⟨U, hU, hpU, hKU⟩ := K.exists_open_maximal_face_affine_germ hK hf hmax hp
  obtain ⟨x, hxU, hxK, hxpos⟩ := mem_closure_iff.mp hpos U hU hpU
  have hspan : affineSpan ℝ (face : Set V3) ≤ ell.ker.toAffineSubspace :=
    affineSpan_le.mpr hzero
  have hxzero : ell x = 0 := hspan ((hKU x hxU).mp hxK)
  exact hxpos.ne' hxzero

/-- Every interior zero contact of the same protected endpoint motion is
a protected zero vertex, a protected zero-edge interior point, or an
actual ambient height-preserving crossing of the whole endpoint carrier. -/
theorem exists_protected_motion_interior_contact_cases
    (J K K₀ : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    {P₀ : Set V3} {ε : ℝ} (hprotected : K₀.space = P₀)
    (q : V3 → P2) (hq : K.AffineOnFaces q) (hi : InjOn q K.space)
    (hint : ∀ x ∈ K.space, x ∈ interior J.space → q x ∈ interior (q '' K.space))
    (ell : V3 →L[ℝ] ℝ) (H : PLCarrierMotion J.space P₀ ε)
    (hH : K.AffineOnFaces (H.map 1))
    (hzero : ∀ face ∈ K.faces, (∀ v ∈ face, ell (H.map 1 v) = 0) →
      face ∈ K₀.faces ∧ ∀ v ∈ face, ell v = 0)
    (happroach : ∀ p ∈ P₀, p ∈ interior J.space → ell p = 0 →
      p ∈ closure (K.space ∩ {x | 0 < ell x})) :
    ∃ A : SimplicialComplex ℝ V3,
      A.faces.Finite ∧ A.space = H.map 1 '' K.space ∧
      ∀ p ∈ A.space, p ∈ interior J.space → ell p = 0 →
        (p ∈ K₀.vertices) ∨
        (∃ edge ∈ K₀.faces, edge.card = 2 ∧ (∀ v ∈ edge, ell v = 0) ∧
          p ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3))) ∨
        ∀ O : Set V3, IsOpen O → p ∈ O →
          ∃ T : OpenPartialHomeomorph V3 C3,
            p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
            LocallyPiecewiseAffineOn T T.source ∧
            LocallyPiecewiseAffineOn T.symm T.target ∧
            (∀ x ∈ T.source, x ∈ A.space ↔ (T x).1.1 = 0) ∧
            ∀ x ∈ T.source, ell x = (T x).2 := by
  classical
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let A := hH.embeddedImage hHi
  have hA : A.faces.Finite := hH.embeddedImage_finite hHi hK
  have hAs : A.space = H.map 1 '' K.space := hH.embeddedImage_space hHi
  have hleft : LeftInvOn (H.map 1).symm (H.map 1) K.space :=
    fun x _ ↦ (H.map 1).symm_apply_apply x
  have hparam := hH.comp_inverse_on_embeddedImage hq hHi hleft
  have hparami := hH.injOn_comp_inverse_on_embeddedImage hHi hi hleft
  have hparamimage : (q ∘ (H.map 1).symm) '' A.space = q '' K.space := by
    rw [hAs, image_image]
    congr 1
    funext x
    exact congrArg q ((H.map 1).symm_apply_apply x)
  refine ⟨A, hA, hAs, ?_⟩
  intro p hp hpJ hpzero
  let x := (H.map 1).symm p
  have hxK : x ∈ K.space := by
    obtain ⟨y, hy, rfl⟩ := hAs.subset hp
    simpa only [x, (H.map 1).symm_apply_apply] using hy
  have hxp : H.map 1 x = p := (H.map 1).apply_symm_apply p
  have hxJ : x ∈ interior J.space := by
    have hinterior : H.map 1 '' interior J.space = interior J.space :=
      ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨y, hy, hyp⟩ := hinterior.symm.subset hpJ
    have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
    exact hxy.symm ▸ hy
  obtain ⟨face, hf, hxf⟩ := K.exists_face_intrinsicInterior_of_finite hK hxK
  by_cases hz : ∀ v ∈ face, ell (H.map 1 v) = 0
  · obtain ⟨hf₀, hfzero⟩ := hzero face hf hz
    have hxP₀ : x ∈ P₀ := hprotected.subset
      (K₀.convexHull_subset_space hf₀ (intrinsicInterior_subset hxf))
    have hfix : x = p := (H.fixed_protected 1 x hxP₀).symm.trans hxp
    have hcard := zero_face_card_le_two K hK hq hi ell hf hfzero hxf
      (happroach x hxP₀ hxJ (hfix ▸ hpzero))
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hf)
    by_cases hone : face.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      have hxv : x = v := by
        simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
          intrinsicInterior_subset hxf
      exact Or.inl (hfix ▸ hxv.symm ▸ K₀.face_subset_vertices hf₀ (Finset.mem_singleton_self v))
    · exact Or.inr (Or.inl ⟨face, hf₀, by omega, hfzero, hfix ▸ hxf⟩)
  · right; right
    intro O hO hpO
    have hfree (s : Finset V3) (hs : s ∈ A.faces)
        (hps : p ∈ convexHull ℝ (s : Set V3)) : ∃ v ∈ s, ell v ≠ 0 := by
      change s ∈ (hH.embeddedImage hHi).faces at hs
      rw [hH.embeddedImage_faces hHi] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      rw [Finset.coe_image, ← hH.image_convexHull ht] at hps
      obtain ⟨y, hyt, hyp⟩ := hps
      have hxy : x = y := (H.map 1).injective (hxp.trans hyp.symm)
      have hft := K.subset_of_mem_intrinsicInterior_face hf ht hxf (hxy.symm ▸ hyt)
      push Not at hz
      obtain ⟨v, hv, hvzero⟩ := hz
      exact ⟨H.map 1 v, Finset.mem_image.mpr ⟨v, hft hv, rfl⟩, hvzero⟩
    have hparamint : (q ∘ (H.map 1).symm) p ∈
        interior ((q ∘ (H.map 1).symm) '' A.space) := by
      rw [hparamimage]
      exact hint x hxK hxJ
    exact exists_carrier_height_crossing A hA hparam hparami ell hp hpzero
      hparamint hfree hO hpO

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.FiniteTwoBranchWindows
section
set_option maxHeartbeats 1200000
/-!
# Finite actual branch windows for a projected compact embedding

The compact distinct-point relation is covered by products of the
two actual source branches. A finite subcover retains every whole
target and inverse-image equation in the selected windows.
See Dehn028, section4, preparing Hatcher p.46.
-/

set_option autoImplicit false

open Set Topology

/-- A compact embedded source has finitely many actual two-branch
windows covering every ordered pair of distinct points with the
same projected image. Empty double relations need no nonempty
family. Every selected window retains its entire inverse image.
See Dehn028, sections1--4. -/
theorem IsLocalHomeomorph.exists_finite_twoBranchWindows
    {D X Y : Type*} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace D] [T2Space X] [T2Space Y]
    {r : X → Y} (hr : IsLocalHomeomorph r)
    (hf : ∀ y, (r ⁻¹' {y}).Finite) (hn : ∀ y, (r ⁻¹' {y}).ncard ≤ 2)
    {j : D → X} (hj : IsEmbedding j) :
    ∃ W : Finset (TwoBranchWindow r), ∀ x y : D,
      r (j x) = r (j y) → x ≠ y →
      ∃ w ∈ W, j x ∈ w.left.source ∧ j y ∈ w.right.source := by
  classical
  let B : Set (D × D) := {z | r (j z.1) = r (j z.2) ∧ z.1 ≠ z.2}
  have hlocal : IsLocallyInjective (r ∘ j) :=
    hr.isLocallyInjective.comp_right hj.continuous hj.injective
  have hcompact : IsCompact B :=
    hlocal.isCompact_doubleRelation (hr.continuous.comp hj.continuous)
  have hwindow : ∀ z : B, ∃ w : TwoBranchWindow r,
      j z.val.1 ∈ w.left.source ∧ j z.val.2 ∈ w.right.source := by
    intro z
    exact hr.exists_twoBranchWindow hf hn z.property.1
      (fun h => z.property.2 (hj.injective h))
  choose w hw using hwindow
  let V : B → Set (D × D) := fun z =>
    (j ⁻¹' (w z).left.source) ×ˢ (j ⁻¹' (w z).right.source)
  have hV : ∀ z, IsOpen (V z) := fun z =>
    ((w z).left.open_source.preimage hj.continuous).prod
      ((w z).right.open_source.preimage hj.continuous)
  have hcover : B ⊆ ⋃ z, V z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hw ⟨z, hz⟩⟩
  obtain ⟨T, hT⟩ := hcompact.elim_finite_subcover V hV hcover
  refine ⟨T.image w, ?_⟩
  intro x y he hne
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hT (show (x, y) ∈ B from ⟨he, hne⟩))
  obtain ⟨hzT, hxy⟩ := mem_iUnion.mp hz
  exact ⟨w z, Finset.mem_image.mpr ⟨z, hzT, rfl⟩, hxy⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalTwoBranchWindows
section
set_option maxHeartbeats 1200000
/-!
# Finite original PL windows for the actual projected disk

The actual tower step supplies the local homeomorphism and finite
fiber bounds. Compactness selects finitely many actual paired
branches, and the retained original coordinates prove both branches
PL. See Dehn028, sections2--4, and Hatcher p.46.
-/

set_option autoImplicit false

open Set Topology Geometry

namespace Geometry.OriginalPLTower

/-- The actual step and compact embedded source construct finitely
many original PL windows covering every ordered double pair.
Each window retains disjoint branches, a common full open target,
and the exact whole inverse-image equation. No transverse-curve
or surgery data are assumed. See Dehn028, sections2--4. -/
theorem Step.exists_finite_PL_twoBranchWindows
    {U E M ι D : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [TopologicalSpace D] [CompactSpace D]
    {e : ι → OpenPartialHomeomorph M E} {S : SimplicialComplex ℝ U}
    {f : U → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t)
    {j : D → t.Carrier} (hj : IsEmbedding j) :
    ∃ W : Finset (TwoBranchWindow (step.projection ∘ step.inclusion)),
      (∀ w ∈ W, ∀ k l,
        (t.charts k).symm.trans (w.left.trans (s.charts l)) ∈ piecewiseAffineGroupoid E ∧
        (t.charts k).symm.trans (w.right.trans (s.charts l)) ∈ piecewiseAffineGroupoid E) ∧
      ∀ x y : D,
        step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y)) →
        x ≠ y → ∃ w ∈ W, j x ∈ w.left.source ∧ j y ∈ w.right.source := by
  obtain ⟨W, hW⟩ := step.projectionInclusion_local.exists_finite_twoBranchWindows
    (fun y => (step.projectionInclusion_fiber y).1)
    (fun y => (step.projectionInclusion_fiber y).2) hj
  refine ⟨W, ?_, hW⟩
  intro w _ k l
  exact ⟨step.branch_chart_PL w.left (fun x _ => congrFun w.left_eq x) k l,
    step.branch_chart_PL w.right (fun x _ => congrFun w.right_eq x) k l⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.InteriorBranchCharts
section
set_option maxHeartbeats 1200000
/-!
# Transporting actual carrier crossings into a two-branch window
-/

set_option autoImplicit false

open Set Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

theorem exists_two_branch_chart_of_carrier_chart
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (charts : ι → OpenPartialHomeomorph Y V3) (p : X → Y) (w : TwoBranchWindow p)
    (A : Set X) (Q : OpenPartialHomeomorph Y V3) (c : V3 ≃L[ℝ] C3)
    (J K : Set V3) (region W : Set Y)
    (hQregion : Q.source ⊆ region) (hQw : Q.source ⊆ w.target)
    (hQPL : ∀ k, (charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3)
    (hJ : J ⊆ Q.target)
    (hleft : ∀ y ∈ Q.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (Q y)).2 = 0)
    (hK : (w.right.trans Q) '' (A ∩ (w.right.trans Q).source) ∩ J = K)
    {z : V3} (hzJ : z ∈ interior J)
    (T : OpenPartialHomeomorph V3 C3) (hzT : z ∈ T.source) (hTz : T z = 0)
    (hTs : T.source ⊆ interior J ∩ (Q.target ∩ Q.symm ⁻¹' W))
    (hTPL : LocallyPiecewiseAffineOn T T.source)
    (hTK : ∀ x ∈ T.source, x ∈ K ↔ (T x).1.1 = 0)
    (hheight : ∀ x ∈ T.source, (c x).2 = (T x).2) :
    ∃ B : OpenPartialHomeomorph Y V3,
      Q.symm z ∈ B.source ∧ B (Q.symm z) = 0 ∧
      B.source ⊆ W ∩ (Q.source ∩ region) ∧
      (∀ k, (charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      p ⁻¹' B.source = (w.left.source ∩ p ⁻¹' B.source) ∪
        (w.right.source ∩ p ⁻¹' B.source) ∧
      (∀ y ∈ B.source, y ∈ p '' (A ∩ w.left.source) ↔ (c (B y)).2 = 0) ∧
      ∀ y ∈ B.source, y ∈ p '' (A ∩ w.right.source) ↔ (c (B y)).1.1 = 0 := by
  let B := Q.trans (T.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzB : Q.symm z ∈ B.source := by
    refine ⟨Q.map_target (hJ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ T.source
    rwa [Q.right_inv (hJ (interior_subset hzJ))]
  have hvalue (y : Y) : c (B y) = T (Q y) := c.apply_symm_apply _
  have hsource (y : Y) (hy : y ∈ B.source) : y ∈ W ∩ (Q.source ∩ region) := by
    have hW : Q.symm (Q y) ∈ W := (hTs hy.2.1).2.2
    rw [Q.left_inv hy.1] at hW
    exact ⟨hW, hy.1, hQregion hy.1⟩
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
    rw [hleft y hy.1, hvalue, hheight (Q y) hy.2.1]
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

/-- Exchange the two coordinate planes without changing the chart source. -/
theorem exists_swapped_crossing_chart
    {Y ι : Type*} [TopologicalSpace Y]
    (charts : ι → OpenPartialHomeomorph Y V3) (c : V3 ≃L[ℝ] C3)
    (T : OpenPartialHomeomorph Y V3)
    (hTPL : ∀ k, (charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) :
    ∃ B : OpenPartialHomeomorph Y V3,
      B.source = T.source ∧ (∀ y, T y = 0 → B y = 0) ∧
      (∀ k, (charts k).symm.trans B ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y, (c (B y)).2 = (c (T y)).1.1) ∧
      ∀ y, (c (B y)).1.1 = (c (T y)).2 := by
  let swap : C3 ≃L[ℝ] C3 :=
    { toFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      invFun := fun z ↦ ((z.2, z.1.2), z.1.1)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let L := (c.trans swap).trans c.symm
  let B := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hBs : B.source = T.source := by ext y; simp [B]
  refine ⟨B, hBs, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change L (T y) = 0
    rw [hy, map_zero]
  · intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have hcomp := (locallyPiecewiseAffineOn_affine
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hTPL k).1
    exact hcomp.mono ((charts k).symm.trans B).open_source
      (fun y hy ↦ ⟨⟨hy.1, hBs.subset hy.2⟩, mem_univ _⟩)
  · intro y
    change (c (c.symm (swap (c (T y))))).2 = _
    rw [c.apply_symm_apply]
    rfl
  · intro y
    change (c (c.symm (swap (c (T y))))).1.1 = _
    rw [c.apply_symm_apply]
    rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.OriginalInteriorCrossings
section
set_option maxHeartbeats 1200000
/-!
# Whole interior crossings of one original protected branch motion

One constructed original face history supplies the fixed initial disk.
The same protected motion constructs crossings at every interior contact,
including protected zero vertices, protected zero edges, and the support
frontier. Both whole branch equations and the full upper preimage are kept.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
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

/-- The entire interior contact set of one actual repair has ordinary
crossed charts in every requested neighborhood, with a uniform branch order. -/
theorem OriginalGeneralPositionData.exists_interior_crossed_charts_with_closed_support
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
    ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
      step.projection (step.inclusion (data.initial.map a)) =
        step.projection (step.inclusion (data.initial.map b)) →
      ∀ U : Set s.Carrier, IsOpen U →
        step.projection (step.inclusion (data.initial.map a)) ∈ U →
        ∀ ε : ℝ, 0 < ε →
        ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
          (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
          (J K K₀ : SimplicialComplex ℝ V3)
          (H : PLCarrierMotion J.space K₀.space ε)
          (G : I → t.Carrier ≃ₜ t.Carrier)
          (new : StageMarkedDisk t R Fmark base Jgroup) (ρ : ℝ),
          data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
          step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
          Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
          Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
          (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
          J.faces.Finite ∧ K.faces.Finite ∧ J.space ⊆ Q.target ∧
          (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧
          closedBall (0 : V3) ρ ⊆ interior J.space ∧
          K.space = (w.right.trans Q) ''
            (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
          K₀.space = K.space \ ball (0 : V3) ρ ∧
          IsCompact ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ∧
          (w.right.trans Q).symm '' closedBall (0 : V3) ρ ⊆
            (w.right.trans Q).symm '' interior J.space ∧
          IsCompact ((w.right.trans Q).symm '' closedBall (0 : V3) ρ ∪
            G 1 '' ((w.right.trans Q).symm '' closedBall (0 : V3) ρ)) ∧
          (w.right.trans Q).symm '' closedBall (0 : V3) ρ ∪
            G 1 '' ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ⊆
              (w.right.trans Q).symm '' interior J.space ∧
          step.projection (step.inclusion (data.initial.map a)) ∈
            (step.projection ∘ step.inclusion) ''
              ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ∧
          (∀ u, EqOn (G u) id (data.initial.map '' D \
            (w.right.trans Q).symm '' closedBall (0 : V3) ρ)) ∧
          Continuous (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
          Continuous (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' K₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.basepath data.initial.basepath ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' K.space ∧
          (∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
              (c (Q y)).2 = 0) ∧
          (∀ z ∈ H.map 1 '' K.space, z ∈ interior J.space → (c z).2 = 0 →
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
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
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
  intro a b hab haint hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, _hbranches, hJ, hJQ, hzeroJ,
    hρ, _hball, hclosed, hPs, hP₀s, hK, hKs, _hR₀, _hR₀J, _hKR, hqK, hqi, _hK₀K,
    hK₀s, hparam, _hwhole, _hL, _hLs, _hδ, _hmargin, _holdcharts,
    happroach, hmotions⟩ :=
    data.exists_protected_edge_crossed_charts_with_closed_support he hF hopen
      a b hab haint hpair U hU haU
  obtain ⟨H, hHK, _hsigns, _hzeroVertices, hfaces, _hposition,
    Kamb, Knew, _hKamb, _hKambs, _hKN, _hKnews, _hK₀N, _hqnew, _hqin,
    _hincidence, _hnewlinks, G, new, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGfront, hGregion, hGPL, hnewmap,
    hrim, hnewpath, hrimpoint, hnewimage, hleft, hvertexcharts, hedgecharts, relation⟩ :=
    hmotions ε hε
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  obtain ⟨A, _hA, hAs, hcases⟩ := exists_protected_motion_interior_contact_cases
    J K K₀ hK hK₀s q hqK hqi hparam ell H hHK
      (fun face hf hz ↦ (hfaces face hf).mp hz)
      (fun z hz hzJ hz0 ↦ (happroach z hz hzJ hz0).1)
  let H₀ : PLCarrierMotion J.space K₀.space ε :=
    { H with fixed_protected := fun u x hx ↦ H.fixed_protected u x (hK₀s.subset hx) }
  have hH₀ (u : I) : H₀.map u = H.map u := rfl
  have hKold : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space := hKs.trans hPs
  have hcollar : K₀.space = K.space \ ball (0 : V3) ρ := by
    rw [hK₀s, hP₀s, hKs]
  have hJT : J.space ⊆ (w.right.trans Q).target := by
    intro z hz
    exact ⟨hJQ hz, w.right_target.symm ▸ hQw (Q.map_target (hJQ hz))⟩
  have hprotected : ∀ u, EqOn (G u) id ((w.right.trans Q).symm '' K₀.space) := by
    simpa only [hK₀s] using hGprotected
  obtain ⟨hcompact, hunionCompact, hunionSupport, hdiskfix⟩ :=
    branch_disk_change_support_with_endpoint
    (w.right.trans Q) (data.initial.map '' D) J.space K.space K₀.space ρ
    hclosed hJT hKold hcollar H₀ G hformula hGout hprotected
  have hsupport : (w.right.trans Q).symm '' closedBall (0 : V3) ρ ⊆
      (w.right.trans Q).symm '' interior J.space :=
    subset_union_left.trans hunionSupport
  have hbT : data.initial.map b ∈ (w.right.trans Q).source := by
    refine ⟨hb, ?_⟩
    change w.right (data.initial.map b) ∈ Q.source
    rw [congrFun w.right_eq]
    change step.projection (step.inclusion (data.initial.map b)) ∈ Q.source
    exact hpair ▸ haQ
  have hTb : (w.right.trans Q) (data.initial.map b) = 0 := by
    change Q (w.right (data.initial.map b)) = 0
    rw [congrFun w.right_eq]
    change Q (step.projection (step.inclusion (data.initial.map b))) = 0
    rw [← hpair, hQzero]
  have hbSupport : data.initial.map b ∈
      (w.right.trans Q).symm '' closedBall (0 : V3) ρ := by
    refine ⟨0, mem_closedBall_self hρ.le, ?_⟩
    rw [← hTb]
    exact (w.right.trans Q).left_inv hbT
  have hcenter : step.projection (step.inclusion (data.initial.map a)) ∈
      (step.projection ∘ step.inclusion) ''
        ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) :=
    ⟨data.initial.map b, hbSupport, hpair.symm⟩
  refine ⟨w, c, Q, J, K, K₀, H₀, G, new, ρ,
    ha, hb, haQ, hQzero, hQU, hQw, hQPL, hJ, hK, hJQ, hzeroJ,
    hρ, hclosed, hKold, hcollar, hcompact, hsupport,
    hunionCompact, hunionSupport, hcenter, hdiskfix,
    hG, hGinv, hGzero, ?_, hGout, ?_, hGleft, hGfront, hGregion,
    hGPL, hnewmap, hrim, hnewpath, hrimpoint, ?_, hleft, ?_, relation⟩
  · simpa only [hH₀] using hformula
  · simpa only [hK₀s] using hGprotected
  · rw [hH₀, hKs]
    exact hnewimage
  · intro z hz hzJ hz0 W hW hzW
    rw [hH₀] at hz
    rcases hcases z (hAs.symm.subset hz) hzJ hz0 with hv | he | hfree
    · obtain ⟨T, hzT, hTz, hTs, hTPL, hwhole, hTL, hTR⟩ :=
        hvertexcharts z hv hzJ hz0 W hW hzW
      obtain ⟨B, hBs, hBzero, hBPL, hheight, hfirst⟩ :=
        exists_swapped_crossing_chart s.charts c T hTPL
      refine ⟨B, hBs.symm ▸ hzT, hBzero _ hTz, hBs.subset.trans hTs, hBPL, ?_, ?_, ?_⟩
      · rwa [hBs]
      · intro y hy
        rw [hheight]
        exact hTL y (hBs.subset hy)
      · intro y hy
        rw [hfirst]
        exact hTR y (hBs.subset hy)
    · obtain ⟨edge, hedge, he2, hezero, hzedge⟩ := he
      exact hedgecharts edge hedge he2 hezero z hzedge hzJ W hW hzW
    · let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
      have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
      obtain ⟨T, hzT, hTs, hTz, hTPL, _hTinv, hTK, hheight⟩ :=
        hfree O hO ⟨hzJ, hJQ (interior_subset hzJ), hzW⟩
      apply exists_two_branch_chart_of_carrier_chart s.charts
        (step.projection ∘ step.inclusion) w (new.map '' D) Q c J.space A.space
        (interior (s.projection ⁻¹' R)) W (fun y hy ↦ (hQU hy).2) hQw hQPL hJQ hleft
        ?_ hzJ T hzT hTz hTs hTPL hTK hheight
      rw [hAs, hKs]
      exact hnewimage


theorem OriginalGeneralPositionData.exists_interior_crossed_charts
    {s t : Stage e S f r C} {step : Step s t} {R Fmark : Set M}
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    {old : StageMarkedDisk t R Fmark base Jgroup}
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark)) :
    ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
      step.projection (step.inclusion (data.initial.map a)) =
        step.projection (step.inclusion (data.initial.map b)) →
      ∀ U : Set s.Carrier, IsOpen U →
        step.projection (step.inclusion (data.initial.map a)) ∈ U →
        ∀ ε : ℝ, 0 < ε →
        ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
          (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
          (J K K₀ : SimplicialComplex ℝ V3)
          (H : PLCarrierMotion J.space K₀.space ε)
          (G : I → t.Carrier ≃ₜ t.Carrier)
          (new : StageMarkedDisk t R Fmark base Jgroup),
          data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
          step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
          Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
          Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
          (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
          J.faces.Finite ∧ K.faces.Finite ∧ J.space ⊆ Q.target ∧
          (0 : V3) ∈ interior J.space ∧
          Continuous (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
          Continuous (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' K₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ piecewiseAffineGroupoid V3) ∧
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.basepath data.initial.basepath ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' K.space ∧
          (∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
              (c (Q y)).2 = 0) ∧
          (∀ z ∈ H.map 1 '' K.space, z ∈ interior J.space → (c z).2 = 0 →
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
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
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
  intro a b hab haint hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, K, K₀, H, G, new, ρ, h⟩ :=
    data.exists_interior_crossed_charts_with_closed_support he hF hopen
      a b hab haint hpair U hU haU ε hε
  refine ⟨w, c, Q, J, K, K₀, H, G, new, ?_⟩
  rcases h with ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hJ, hK, hJQ, hzeroJ,
    _hρ, _hclosed, _hKold, _hcollar, _hcompact, _hsupport,
    _hunionCompact, _hunionSupport, _hcenter, _hdiskfix, hrest⟩
  exact ⟨ha, hb, haQ, hQzero, hQU, hQw, hQPL, hJ, hK, hJQ, hzeroJ, hrest⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Annuli.Surgery.Retention.RawChart
section
set_option maxHeartbeats 1200000
set_option autoImplicit false
open Set Geometry Topology

namespace PoincareMT.M76.Dehn.Annuli

local notation "V3" => (Fin 3 → ℝ)

/-- Complete two-branch geometry on the literal source carrier. -/
structure RawSourceCrossing {E X ι : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3) (f : E → X)
    (S : Set E) (R : Set X) (x y : E) where
  chart : OpenPartialHomeomorph X V3
  left : Set E
  right : Set E
  left_subset : left ⊆ S
  right_subset : right ⊆ S
  left_open : IsOpen ((Subtype.val : S → E) ⁻¹' left)
  right_open : IsOpen ((Subtype.val : S → E) ⁻¹' right)
  disjoint : Disjoint left right
  labels : (x ∈ left ∧ y ∈ right) ∨ (x ∈ right ∧ y ∈ left)
  point : f x ∈ chart.source
  left_embedding : IsEmbedding (fun z : left ↦ f z)
  right_embedding : IsEmbedding (fun z : right ↦ f z)
  whole_preimage : S ∩ f ⁻¹' chart.source = left ∪ right
  compatible : ∀ k, (e k).symm.trans chart ∈ piecewiseAffineGroupoid V3
  left_image : ∀ z ∈ chart.source, z ∈ f '' left ↔ chart z 0 = 0 ∧ z ∈ R
  right_image : ∀ z ∈ chart.source, z ∈ f '' right ↔ chart z 1 = 0 ∧ z ∈ R
  region : chart.source ⊆ interior R ∨
    ((∀ z ∈ chart.source, z ∈ R ↔ 0 ≤ chart z 2) ∧
      ∀ z ∈ chart.source, z ∈ frontier R ↔ chart z 2 = 0)

/-- Extract actual source branches from an embedded lift and the whole
two-sheet projection window, with no source-disk assumption. -/
theorem nonempty_rawSourceCrossing_of_twoBranchWindow
    {E X Y ι : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set E} (d : E → Y) (p : Y → X)
    (hd : IsEmbedding (fun z : S ↦ d z))
    {R : Set X} {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : p (d x) = p (d y)) (w : TwoBranchWindow p)
    (T : OpenPartialHomeomorph X V3)
    (hlabels : (d x ∈ w.left.source ∧ d y ∈ w.right.source) ∨
      (d x ∈ w.right.source ∧ d y ∈ w.left.source))
    (hxT : p (d x) ∈ T.source) (hTw : T.source ⊆ w.target)
    (hcompat : ∀ k, (e k).symm.trans T ∈ piecewiseAffineGroupoid V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.left.source) ↔
      T z 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' S ∩ w.right.source) ↔
      T z 1 = 0 ∧ z ∈ R)
    (hregion : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) :
    Nonempty (RawSourceCrossing e (p ∘ d) S R x y) := by
  let L : Set E := (S ∩ d ⁻¹' w.left.source) ∩ (p ∘ d) ⁻¹' T.source
  let U : Set E := (S ∩ d ⁻¹' w.right.source) ∩ (p ∘ d) ⁻¹' T.source
  have hbranch (B : OpenPartialHomeomorph Y X) (hB : (B : Y → X) = p) :
      IsOpen ((Subtype.val : S → E) ⁻¹'
        ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source)) ∧
      IsEmbedding (fun z : ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source : Set E) ↦
        p (d z)) := by
    constructor
    · have heq : (Subtype.val : S → E) ⁻¹'
          ((S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source) =
          (fun z : S ↦ d z) ⁻¹' (B.source ∩ B ⁻¹' T.source) := by
        ext z
        simp only [mem_preimage, mem_inter_iff, z.property, true_and, Function.comp_apply, hB]
      rw [heq]
      exact (B.isOpen_inter_preimage T.open_source).preimage hd.continuous
    · let A : Set E := (S ∩ d ⁻¹' B.source) ∩ (p ∘ d) ⁻¹' T.source
      have hs : A ⊆ S := fun _ h ↦ h.1.1
      have hd' : IsEmbedding (fun z : A ↦ d z) := hd.comp (IsEmbedding.inclusion hs)
      have hdB : IsEmbedding (fun z : A ↦ (⟨d z, z.property.1.2⟩ : B.source)) :=
        hd'.codRestrict _ _
      have hem : IsEmbedding (fun z : A ↦ B (d z)) := B.isEmbedding_restrict.comp hdB
      simpa only [hB] using hem
  have hL := hbranch w.left w.left_eq
  have hU := hbranch w.right w.right_eq
  have hxyT : p (d y) ∈ T.source := hxy ▸ hxT
  refine ⟨⟨T, L, U, fun _ h ↦ h.1.1, fun _ h ↦ h.1.1,
    hL.1, hU.1, ?_, ?_, hxT, hL.2, hU.2, ?_, hcompat, ?_, ?_, hregion⟩⟩
  · exact disjoint_left.mpr (fun z hzL hzU ↦
      disjoint_left.mp w.disjoint hzL.1.2 hzU.1.2)
  · rcases hlabels with ⟨hxL, hyU⟩ | ⟨hxU, hyL⟩
    · exact Or.inl ⟨⟨⟨hx, hxL⟩, hxT⟩, ⟨⟨hy, hyU⟩, hxyT⟩⟩
    · exact Or.inr ⟨⟨⟨hx, hxU⟩, hxT⟩, ⟨⟨hy, hyL⟩, hxyT⟩⟩
  · ext z
    constructor
    · rintro ⟨hz, hzT⟩
      rcases w.whole_preimage.subset (hTw hzT) with hzL | hzU
      · exact Or.inl ⟨⟨hz, hzL⟩, hzT⟩
      · exact Or.inr ⟨⟨hz, hzU⟩, hzT⟩
    · rintro (hz | hz) <;> exact ⟨hz.1.1, hz.2⟩
  · intro z hz
    rw [← hleft z hz]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨d a, ⟨⟨a, ha.1.1, rfl⟩, ha.1.2⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haL⟩, rfl⟩
      exact ⟨a, ⟨⟨ha, haL⟩, hz⟩, rfl⟩
  · intro z hz
    rw [← hright z hz]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨d a, ⟨⟨a, ha.1.1, rfl⟩, ha.1.2⟩, rfl⟩
    · rintro ⟨_, ⟨⟨a, ha, rfl⟩, haU⟩, rfl⟩
      exact ⟨a, ⟨⟨ha, haU⟩, hz⟩, rfl⟩

end PoincareMT.M76.Dehn.Annuli
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Crossings.RawCrossingCharts
section
set_option maxHeartbeats 1200000
/-!
# Raw disk crossing charts

The two branches are relatively open embedded pieces of the source disk.
Their full images are the two coordinate planes in one ambient chart,
with the whole region and frontier model retained. Projection windows
of an actual tower stage construct these raw charts.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

/-- Complete local crossing geometry for a raw disk map. The branches
exhaust the full disk preimage of the ambient chart source. -/
abbrev RawCrossingChart {X ι : Type*} [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3) (f : V2 → X) (R : Set X) (x y : V2) :=
  Annuli.RawSourceCrossing e f D2 R x y

/-- Extract the raw disk branches from an embedded lifted disk and its
actual two-sheet projection window. -/
theorem nonempty_rawCrossingChart_of_twoBranchWindow
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph X V3} (d : V2 → Y) (p : Y → X)
    (hd : IsEmbedding (fun z : D2 ↦ d z))
    {R : Set X} {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2)
    (hxy : p (d x) = p (d y)) (w : TwoBranchWindow p)
    (T : OpenPartialHomeomorph X V3)
    (hlabels : (d x ∈ w.left.source ∧ d y ∈ w.right.source) ∨
      (d x ∈ w.right.source ∧ d y ∈ w.left.source))
    (hxT : p (d x) ∈ T.source) (hTw : T.source ⊆ w.target)
    (hcompat : ∀ k, (e k).symm.trans T ∈ piecewiseAffineGroupoid V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.left.source) ↔
      T z 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.right.source) ↔
      T z 1 = 0 ∧ z ∈ R)
    (hregion : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) :
    Nonempty (RawCrossingChart e (p ∘ d) R x y) := by
  exact Annuli.nonempty_rawSourceCrossing_of_twoBranchWindow d p hd hx hy hxy w T hlabels hxT hTw
    hcompat hleft hright hregion

end PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

open PoincareMT.M76.Dehn

/-- The original stage crossing equations produce raw disk crossing
charts without imposing an embedding on the projected disk map. -/
theorem Step.nonempty_raw_crossing_charts
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)}
    (new : StageMarkedDisk t R Fmark base J)
    (hD2 : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
        (T : OpenPartialHomeomorph s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      (step.projection ∘ step.inclusion ∘ new.map) x =
        (step.projection ∘ step.inclusion ∘ new.map) y →
      Nonempty (RawCrossingChart s.charts (step.projection ∘ step.inclusion ∘ new.map)
        (s.projection ⁻¹' R) x y) := by
  intro x hx y hy hne hxy
  obtain ⟨w, T, hlabels, hxT, hTw, hcompat, hleft, hright, hregion⟩ :=
    hD2 x hx y hy hne hxy
  exact nonempty_rawCrossingChart_of_twoBranchWindow new.map
    (step.projection ∘ step.inclusion) new.embedding hx hy hxy w T hlabels hxT hTw
      hcompat hleft hright hregion

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ProjectedDiskCrossing
section
set_option maxHeartbeats 1200000
/-!
# Whole crossing charts with the actual projection window

These are the complete geometric conclusions of an ordinary crossing:
the source sheet labels, both whole branch images, and the region and
frontier model in a compatible ambient chart.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

structure ProjectedDiskCrossing {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ι → OpenPartialHomeomorph Y V3) (p : X → Y) (d : V2 → X)
    (R : Set Y) (x y : V2) where
  window : TwoBranchWindow p
  chart : OpenPartialHomeomorph Y V3
  labels : (d x ∈ window.left.source ∧ d y ∈ window.right.source) ∨
    (d x ∈ window.right.source ∧ d y ∈ window.left.source)
  point : p (d x) ∈ chart.source
  source : chart.source ⊆ window.target
  compatible : ∀ k, (e k).symm.trans chart ∈ piecewiseAffineGroupoid V3
  left_image : ∀ z ∈ chart.source, z ∈ p '' (d '' D2 ∩ window.left.source) ↔
    chart z 0 = 0 ∧ z ∈ R
  right_image : ∀ z ∈ chart.source, z ∈ p '' (d '' D2 ∩ window.right.source) ↔
    chart z 1 = 0 ∧ z ∈ R
  region : chart.source ⊆ interior R ∨
    ((∀ z ∈ chart.source, z ∈ R ↔ 0 ≤ chart z 2) ∧
      ∀ z ∈ chart.source, z ∈ frontier R ↔ chart z 2 = 0)

/-- Exact whole branch image agreement preserves this same projection
window and target chart, including every frontier equation. -/
def ProjectedDiskCrossing.transport
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph Y V3} {p : X → Y} {d g : V2 → X}
    {R : Set Y} {x y : V2} (B : ProjectedDiskCrossing e p d R x y)
    (hx : g x = d x) (hy : g y = d y)
    (himage : ∀ A : Set X, ∀ z ∈ B.chart.source,
      z ∈ p '' (g '' D2 ∩ A) ↔ z ∈ p '' (d '' D2 ∩ A)) :
    ProjectedDiskCrossing e p g R x y where
  window := B.window
  chart := B.chart
  labels := by simpa only [hx, hy] using B.labels
  point := hx.symm ▸ B.point
  source := B.source
  compatible := B.compatible
  left_image := fun z hz ↦ (himage B.window.left.source z hz).trans (B.left_image z hz)
  right_image := fun z hz ↦ (himage B.window.right.source z hz).trans (B.right_image z hz)
  region := B.region

/-- The projected chart constructs the corresponding actual relatively
open embedded branches in the source disk. -/
theorem ProjectedDiskCrossing.nonempty_raw
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : ι → OpenPartialHomeomorph Y V3} {p : X → Y} {d : V2 → X}
    {R : Set Y} {x y : V2} (B : ProjectedDiskCrossing e p d R x y)
    (hd : IsEmbedding (fun z : D2 ↦ d z)) (hx : x ∈ D2) (hy : y ∈ D2)
    (hxy : p (d x) = p (d y)) : Nonempty (RawCrossingChart e (p ∘ d) R x y) :=
  nonempty_rawCrossingChart_of_twoBranchWindow d p hd hx hy hxy B.window B.chart
    B.labels B.point B.source B.compatible B.left_image B.right_image B.region

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.ProjectedCrossingCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Standard coordinates for actual projected crossings

Whole two-branch windows determine the sheet labels at every double point.
Linear changes of coordinates then preserve the whole images and the
region equations used by the ordinary double-curve constructor.
-/

set_option autoImplicit false

open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1

def crossingCoordinates : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.1.1, z.1.2, z.2]
  invFun := fun z ↦ ((z 0, z 1), z 2)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def crossingCoordinatesLeftLast : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.2, z.1.1, z.1.2]
  invFun := fun z ↦ ((z 1, z 2), z 0)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def crossingCoordinatesRightLast : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.1.1, z.2, z.1.2]
  invFun := fun z ↦ ((z 0, z 2), z 1)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem twoBranchWindow_labels
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (w : TwoBranchWindow p) {x y : X}
    (hne : x ≠ y) (hpair : p x = p y) (hx : p x ∈ w.target) :
    (x ∈ w.left.source ∧ y ∈ w.right.source) ∨
      (x ∈ w.right.source ∧ y ∈ w.left.source) := by
  have hy : p y ∈ w.target := hpair ▸ hx
  rcases w.whole_preimage.subset hx with hxl | hxr <;>
    rcases w.whole_preimage.subset hy with hyl | hyr
  · exact False.elim (hne (w.left.injOn hxl hyl (by simpa only [w.left_eq] using hpair)))
  · exact Or.inl ⟨hxl, hyr⟩
  · exact Or.inr ⟨hxr, hyl⟩
  · exact False.elim (hne (w.right.injOn hxr hyr (by simpa only [w.right_eq] using hpair)))

theorem twoBranchWindow_double_images
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (w : TwoBranchWindow p) {A : Set X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hne : x ≠ y)
    (hpair : p x = p y) (hx : p x ∈ w.target) :
    p x ∈ p '' (A ∩ w.left.source) ∧ p x ∈ p '' (A ∩ w.right.source) := by
  rcases twoBranchWindow_labels w hne hpair hx with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact ⟨⟨x, ⟨hxA, hl⟩, rfl⟩, ⟨y, ⟨hyA, hr⟩, hpair.symm⟩⟩
  · exact ⟨⟨y, ⟨hyA, hl⟩, hpair.symm⟩, ⟨x, ⟨hxA, hr⟩, rfl⟩⟩

theorem exists_projected_crossing_of_linear_coordinates
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ι → OpenPartialHomeomorph Y V3) (p : X → Y) (d : V2 → X)
    (R : Set Y) (x y : V2) (w : TwoBranchWindow p)
    (T : OpenPartialHomeomorph Y V3) (L : V3 ≃L[ℝ] V3)
    (hne : d x ≠ d y) (hpair : p (d x) = p (d y))
    (hpoint : p (d x) ∈ T.source) (hsource : T.source ⊆ w.target)
    (hPL : ∀ k, (e k).symm.trans T ∈ piecewiseAffineGroupoid V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.left.source) ↔
      L (T z) 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.right.source) ↔
      L (T z) 1 = 0 ∧ z ∈ R)
    (hregion : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ L (T z) 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ L (T z) 2 = 0)) :
    ∃ B : ProjectedDiskCrossing e p d R x y, B.chart.source = T.source := by
  let Q := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hQs : Q.source = T.source := by ext z; simp [Q]
  have hQPL : ∀ k, (e k).symm.trans Q ∈ piecewiseAffineGroupoid V3 := by
    intro k
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    have h := (locallyPiecewiseAffineOn_affine
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hPL k).1
    exact h.mono ((e k).symm.trans Q).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  refine ⟨{
    window := w
    chart := Q
    labels := twoBranchWindow_labels w hne hpair (hsource hpoint)
    point := hQs.symm ▸ hpoint
    source := hQs ▸ hsource
    compatible := hQPL
    left_image := ?_
    right_image := ?_
    region := ?_ }, hQs⟩
  · intro z hz
    exact hleft z (hQs ▸ hz)
  · intro z hz
    exact hright z (hQs ▸ hz)
  · rcases hregion with h | ⟨hR, hF⟩
    · exact Or.inl (hQs.symm ▸ h)
    · exact Or.inr ⟨fun z hz ↦ hR z (hQs ▸ hz), fun z hz ↦ hF z (hQs ▸ hz)⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.Mathlib.BranchMotionSupport
section
set_option maxHeartbeats 1200000
/-!
# Scheduled supports and unchanged whole branch images

The actual moving chart carrier lies over the prescribed lower window.
A homeomorphism fixed off that carrier consequently preserves the entire
source and projected branch images over every disjoint scheduled window.
See Dehn039, sections 3--5 and 9, and signed-tube Steps A.4--A.6.
-/

set_option autoImplicit false

open Set Topology

namespace Geometry.OriginalPLTower

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace E] {p : X → Y}

/-- The whole moving right-branch chart carrier lies over the requested
lower support, including its chart boundary. -/
theorem right_branch_chart_support_subset
    (w : TwoBranchWindow p) (Q : OpenPartialHomeomorph Y E)
    {J : Set E} {V : Set Y} (hJ : J ⊆ Q.target)
    (hQw : Q.source ⊆ w.target) (hQV : Q.source ⊆ V) :
    (w.right.trans Q).symm '' J ⊆ p ⁻¹' V := by
  rintro x ⟨z, hz, rfl⟩
  have hzQ : Q.symm z ∈ Q.source := Q.map_target (hJ hz)
  have hzW : Q.symm z ∈ w.right.target := w.right_target.symm ▸ hQw hzQ
  change p (w.right.symm (Q.symm z)) ∈ V
  have heq : p (w.right.symm (Q.symm z)) = Q.symm z :=
    (congrFun w.right_eq _).symm.trans (w.right.right_inv hzW)
  rw [heq]
  exact hQV hzQ

/-- The actual chart-supported operation fixes the full complement of
the scheduled lower-window inverse image. -/
theorem right_branch_motion_fixed_off_window
    (w : TwoBranchWindow p) (Q : OpenPartialHomeomorph Y E)
    {J : Set E} {V : Set Y} (hJ : J ⊆ Q.target)
    (hQw : Q.source ⊆ w.target) (hQV : Q.source ⊆ V)
    {g : X → X} (hfix : EqOn g id ((w.right.trans Q).symm '' J)ᶜ) :
    EqOn g id (p ⁻¹' V)ᶜ := by
  intro x hx
  exact hfix (fun hmem ↦ hx (right_branch_chart_support_subset w Q hJ hQw hQV hmem))

omit [TopologicalSpace Y] in
/-- A supported ambient homeomorphism preserves the exact old source
intersection with any branch over another disjoint scheduled window. -/
theorem motion_image_inter_eq_off_target_support
    (G : X ≃ₜ X) {V W : Set Y} (hVW : Disjoint V W)
    (hfix : EqOn G id (p ⁻¹' V)ᶜ) (A B : Set X) :
    G '' A ∩ (B ∩ p ⁻¹' W) = A ∩ (B ∩ p ⁻¹' W) := by
  have hfixed (x : X) (hx : x ∈ B ∩ p ⁻¹' W) : G x = x :=
    hfix (fun hv ↦ disjoint_left.mp hVW hv hx.2)
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    have heq : y = G y := G.injective (hfixed (G y) hx).symm
    exact ⟨heq ▸ hy, hx⟩
  · rintro ⟨hx, hxB⟩
    exact ⟨⟨x, hx, hfixed x hxB⟩, hxB⟩

omit [TopologicalSpace Y] in
/-- Both whole projected branch equations remain literally unchanged over
every other scheduled target neighborhood. -/
theorem motion_projected_branch_image_eq_off_target_support
    (G : X ≃ₜ X) {V W : Set Y} (hVW : Disjoint V W)
    (hfix : EqOn G id (p ⁻¹' V)ᶜ) (A B : Set X) :
    p '' (G '' A ∩ B) ∩ W = p '' (A ∩ B) ∩ W := by
  have hsplit (C : Set X) : p '' C ∩ W = p '' (C ∩ p ⁻¹' W) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hw⟩
      exact ⟨x, ⟨hx, hw⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hw⟩
  rw [hsplit, hsplit, inter_assoc, inter_assoc,
    motion_image_inter_eq_off_target_support G hVW hfix A B]

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.InteriorExceptionRepair
section
set_option maxHeartbeats 1200000
/-!
# A complete interior exception repair

The actual protected branch motion supplies a compact disk-change support
strictly inside its carrier. Its whole interior crossing charts cover every
double point over that support and its endpoint image.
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

/-- Construct an interior repair of the same original disk, retaining its
actual support and whole normalized crossings for finite composition. -/
theorem OriginalGeneralPositionData.exists_interior_exception_repair
    (data : OriginalGeneralPositionData step old)
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    (a b : D2) (hab : a ≠ b) (haint : (a : V2) ∉ Q2)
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
  obtain ⟨w, c, Q, J, K, K₀, H, G, new, ρ,
    _ha, _hb, _haQ, _hQzero, hQU, hQw, _hQPL, _hJ, _hK, hJQ, _hzeroJ,
    _hρ, _hclosed, _hKold, _hcollar, hSmall, hSmallInner,
    _hSmallEnd, hSmallEndInner, hcenter, hSmallFix,
    hG, hGinv, hGzero, _hformula, hGout, _hGprotected, _hGleft, hGfront, hGregion,
    hGPL, hnewmap, _hrim, _hnewpath, _hrimpoint, hnewimage, hleft, hcross, _relation⟩ :=
    data.exists_interior_crossed_charts_with_closed_support he hF hopen
      a b hab haint hpair U hU haU 1 zero_lt_one
  let p := step.projection ∘ step.inclusion
  have hwr : (w.right : t.Carrier → s.Carrier) = p := w.right_eq
  let Small := (w.right.trans Q).symm '' closedBall (0 : V3) ρ
  have hSmallU : Small ⊆ p ⁻¹' U :=
    hSmallInner.trans (right_branch_chart_support_subset w Q
      (interior_subset.trans hJQ) hQw (fun _ hz ↦ (hQU hz).1))
  have hmark (u : I) : (G u) ⁻¹' (t.projection ⁻¹' Fmark) = t.projection ⁻¹' Fmark := by
    have hfix : EqOn (G u) id (t.projection ⁻¹' Fmark) := by
      apply (hGfront u).mono
      rw [t.frontier_region R]
      exact preimage_mono hF
    ext x
    constructor
    · intro hx
      change G u x ∈ t.projection ⁻¹' Fmark at hx
      have hval : G u x = x := (G u).injective (hfix hx)
      simpa only [hval] using hx
    · intro hx
      change G u x ∈ t.projection ⁻¹' Fmark
      simpa only [hfix hx, id_eq] using hx
  have hnew : new.map = G 1 ∘ data.initial.map := funext hnewmap
  refine ⟨G, Small, hG, hGinv, hGzero, hGPL 1, hGregion, hmark,
    fun u ↦ right_branch_motion_fixed_off_window w Q hJQ hQw
      (fun _ hz ↦ (hQU hz).1) (hGout u), hSmall, hSmallU, hSmallFix, hcenter, ?_⟩
  intro x y hxy hpointpair hpointSmall
  rw [← hnewmap x, ← hnewmap y] at hpointpair
  rw [← hnewmap x] at hpointSmall
  rw [← hnew]
  change p (new.map x) = p (new.map y) at hpointpair
  obtain ⟨v, hv, hvp⟩ := hpointSmall
  change p v = p (new.map x) at hvp
  obtain ⟨z, hzJ, hzs⟩ := hSmallEndInner hv
  have hzQt := hJQ (interior_subset hzJ)
  have hzW : Q.symm z ∈ w.right.target :=
    w.right_target.symm ▸ hQw (Q.map_target hzQt)
  have hpoint : p (new.map x) = Q.symm z := by
    rw [← hvp, ← hzs]
    change p (w.right.symm (Q.symm z)) = Q.symm z
    rw [← hwr, w.right.right_inv hzW]
  have hxQ : p (new.map x) ∈ Q.source := hpoint.symm ▸ Q.map_target hzQt
  have hne : new.map x ≠ new.map y := fun h ↦ hxy (new.embedding.injective h)
  obtain ⟨hleftPoint, hrightPoint⟩ := twoBranchWindow_double_images w
    (mem_image_of_mem new.map x.property) (mem_image_of_mem new.map y.property)
    hne hpointpair (hQw hxQ)
  have hzvalue : Q (p (new.map x)) = z := by rw [hpoint, Q.right_inv hzQt]
  have hz0 : (c z).2 = 0 := by
    have h := (hleft _ hxQ).mp hleftPoint
    rwa [hzvalue] at h
  have hzK : z ∈ H.map 1 '' K.space := by
    apply hnewimage.subset
    obtain ⟨v, ⟨hvD, hvR⟩, hvp⟩ := hrightPoint
    change p v = p (new.map x) at hvp
    refine ⟨⟨v, ⟨hvD, hvR, ?_⟩, ?_⟩, interior_subset hzJ⟩
    · change w.right v ∈ Q.source
      rw [hwr, hvp]
      exact hxQ
    · change Q (w.right v) = z
      rw [hwr, hvp]
      exact hzvalue
  have hzU : Q.symm z ∈ U := (hQU (Q.map_target hzQt)).1
  obtain ⟨T, hzT, _hT0, hTU, hTPL, _hpre, hleftT, hrightT⟩ :=
    hcross z hzK hzJ hz0 U hU hzU
  have hTin : T.source ⊆ interior (s.projection ⁻¹' R) := fun _ hv ↦ (hTU hv).2.2
  obtain ⟨B, hBs⟩ := exists_projected_crossing_of_linear_coordinates s.charts p new.map
    (s.projection ⁻¹' R) x y w T (c.trans crossingCoordinatesLeftLast) hne hpointpair
    (hpoint.symm ▸ hzT) (fun _ hz ↦ hQw (hTU hz).2.1) hTPL
    (fun v hv ↦ (hleftT v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (hTin hv)⟩, And.left⟩)
    (fun v hv ↦ (hrightT v hv).trans
      ⟨fun h ↦ ⟨h, interior_subset (hTin hv)⟩, And.left⟩)
    (Or.inl hTin)
  exact ⟨B, fun v hv ↦ (hTU (hBs ▸ hv)).1⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcSurgeryBoundary
section
set_option maxHeartbeats 1200000
/-!
# The actual boundary branch operation for double-arc surgery

The original rim pair supplies its half-plane chart and entire clipped
rim. The full ambient box, collar and parameter refinement are fixed
before the motion size. Transport the same height-preserving motion to
the upper branch and construct its marked rim homotopy and trace path.
This is Dehn039 section5 and signed-tube Step A.6. Ordinary boundary
cofaces, protected links, the whole tube and surgery counts remain open.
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

set_option maxHeartbeats 800000 in
-- The fixed refinement, actual upper family and both complete image equations stay together.
/-- Construct one original boundary operation, including its entire rim
and exact old support preimage. The actual upper isotopy supplies the
new marked disk, rim homotopy and trace-based whisker. Both branch/rim
images and the new whole double relation are literal. No ordinary-crossing
or surgery-decrease premise is used or conclusion inferred.
See Dehn039 section5 and signed-tube Step A.6. -/
theorem Step.exists_original_boundary_branch_operation_with_closed_support
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haRim : (a : V2) ∈ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {U : Set s.Carrier} (hU : IsOpen U)
    (haU : step.projection (step.inclusion (old.map a)) ∈ U) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J B P C₀ R₀ B₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → V2) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ U ∩ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧
      B.faces.Finite ∧ P.faces.Finite ∧ C₀.faces.Finite ∧
      B.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P.space = B.space ∩ {z | (c z).1.1 = 0} ∧
      P.space = (w.right.trans Q) '' (old.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧ C₀.space = B.space \ ball (0 : V3) ρ ∧
      FinitePiecewiseAffineOn q B.space ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
      (∀ z ∈ B.space, old.map (q z) ∈ (w.right.trans Q).source ∧
        (w.right.trans Q) (old.map (q z)) = z) ∧
      (∀ x ∈ D, old.map x ∈ (w.right.trans Q).source →
        (w.right.trans Q) (old.map x) ∈ J.space → q ((w.right.trans Q) (old.map x)) = x) ∧
      (∀ z ∈ B.space, z ∈ P.space ↔ q z ∈ Rim) ∧
      R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ B₀ ≤ R₀ ∧ B₀.space = B.space ∧
      B₀.AffineOnFaces q ∧ K ≤ B₀ ∧ K.space = P.space ∧ K₀ ≤ K ∧
      K₀.space = P.space ∩ (C₀.space ∪ frontier J.space) ∧
      (∀ face ∈ K.faces, (∀ v ∈ face, v ∈ K₀.vertices) → face ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).1.1 = 0 ∧ (c z).2 = 0} ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space C₀.space ε,
        R₀.AffineOnFaces (H.map 1) ∧
        (∀ u z, (c (H.map u z)).1.1 = (c z).1.1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ B₀.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) →
          ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) =
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
                  c.toContinuousLinearMap)).ker.toAffineSubspace ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ Bnew Knew : SimplicialComplex ℝ V3,
          Bnew.faces.Finite ∧ Knew.faces.Finite ∧ Knew ≤ Bnew ∧ K₀ ≤ Knew ∧
          Bnew.faces = (fun face => face.image (H.map 1)) '' B₀.faces ∧
          Knew.faces = (fun face => face.image (H.map 1)) '' K.faces ∧
          Knew.vertices = H.map 1 '' K.vertices ∧
          Bnew.space = H.map 1 '' B.space ∧ Knew.space = H.map 1 '' P.space ∧
          Bnew.AffineOnFaces (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) Bnew.space ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup)
          (eta : old.rim.Homotopy new.rim),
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
          (∀ x, new.map x = G 1 (old.map x)) ∧
          new.basepath = old.basepath.trans (eta.evalAt squareRimBase) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' B.space ∧
          (w.right.trans Q) '' (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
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
  let p := step.projection ∘ step.inclusion
  obtain ⟨Vmark, hVmark, hFmark⟩ := exists_open_frontier_mark hF hopen
  have haF : t.projection (old.map a) ∈ Fmark := by
    rw [old.boundary_values ⟨a, haRim⟩]
    exact (old.rim ⟨a, haRim⟩).property
  have haMark : p (old.map a) ∈ s.projection ⁻¹' Vmark := by
    change s.projection (step.projection (step.inclusion (old.map a))) ∈ Vmark
    rw [← step.original_eq]
    exact (hFmark.subset haF).2
  obtain ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, hQPL, hbranches, _, hmodel,
    hproper, hclip⟩ := step.exists_original_double_branch_chart he old.piecewiseAffine
      old.embedding old.inside old.whole_boundary_iff a b hab hpair
      (hU.inter (hVmark.preimage s.projection.continuous)) ⟨haU, haMark⟩
  have hQw : Q.source ⊆ w.target := fun _ hz => (hQW hz).2
  obtain ⟨hregion, hfront, hsheet⟩ :
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source, y ∈ p '' (old.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) := by
    rcases hmodel with ⟨hinterior, _⟩ | hboundary
    · exact ((hproper a).mpr haRim).2 (hinterior haQ) |>.elim
    · exact hboundary
  have hzeroQ : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  have hprism : ∃ J : SimplicialComplex ℝ V3,
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space := by
    obtain ⟨d, T, hd, _, hTs, hTQ, _, _⟩ :=
      SimplicialComplex.exists_nested_finite_coordinate_cubes Q.open_target hzeroQ
    let u : V3 := fun _ => -d
    let v : V3 := fun _ => d
    have hu : u ∈ closedBall (0 : V3) (3 * d) := by
      simp only [mem_closedBall, dist_zero_right, u, pi_norm_const, Real.norm_eq_abs, abs_neg]
      rw [abs_of_pos hd]
      linarith
    have hv : v ∈ closedBall (0 : V3) (3 * d) := by
      simpa only [u, v, mem_closedBall, dist_zero_right, pi_norm_const,
        Real.norm_eq_abs, abs_neg] using hu
    have hline (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
        AffineMap.lineMap u v z ∈ Q.target := by
      apply hTQ
      rw [hTs]
      exact (convex_closedBall (0 : V3) (3 * d)).segment_subset hu hv
        (lineMap_mem_segment ℝ u v hz)
    have huv : u ≠ v := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change -d = d at h'
      linarith
    have hu0 : u ≠ 0 := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change -d = 0 at h'
      linarith
    have hv0 : v ≠ 0 := by
      intro h
      have h' := congrFun h (0 : Fin 3)
      change d = 0 at h'
      exact hd.ne' h'
    have huQ : u ∈ Q.target := by simpa using hline 0 (by simp)
    have hvQ : v ∈ Q.target := by simpa using hline 1 (by simp)
    have hun : Q.symm u ∉ ({Q.symm 0} : Set s.Carrier) :=
      fun h => hu0 (Q.symm.injOn huQ hzeroQ h)
    have hvn : Q.symm v ∉ ({Q.symm 0} : Set s.Carrier) :=
      fun h => hv0 (Q.symm.injOn hvQ hzeroQ h)
    obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJQ, _, hcontact, _, _, _⟩ :=
      PoincareMT.M76.exists_original_chart_edge_prism (by simp) Q
        isClosed_singleton Q.open_source u v huv hline hun hvn
        (fun z hz => Q.map_target (hline z ⟨hz.1.le, hz.2.le⟩))
    have hmid : AffineMap.lineMap u v (1 / 2 : ℝ) = 0 := by
      rw [AffineMap.lineMap_apply_module]
      ext i
      change (1 - (1 / 2 : ℝ)) * (-d) + (1 / 2 : ℝ) * d = 0
      ring
    refine ⟨J, hJ, hcv, hJQ, ?_⟩
    have h := (hcontact (1 / 2) (by norm_num) (by rw [hmid]; rfl)).2
    simpa only [hmid] using h
  obtain ⟨J, hJ, hcv, hJQ, hzeroJ⟩ := hprism
  obtain ⟨B, q, hB, hBs, hq, hqi, hqD, hright, hleft, _⟩ := hclip J hJ hJQ
  let height : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    c.toContinuousLinearMap
  obtain ⟨P, hP, hPs⟩ := B.exists_finite_affineLevel_complex hB height.toLinearMap.toAffineMap 0
  have hPB : P.space ⊆ B.space := hPs.subset.trans inter_subset_left
  have hBJ : B.space ⊆ J.space := hBs.subset.trans inter_subset_right
  have hlevel : P.space ⊆ {z | height z = 0} := fun _ hz => (hPs.subset hz).2
  have htransverse : ∃ z : V3, height z = 0 ∧ ell z ≠ 0 := by
    refine ⟨c.symm ((0, 0), 1), ?_, ?_⟩
    · change (c (c.symm ((0, 0), 1))).1.1 = 0
      rw [c.apply_symm_apply]
    · change (c (c.symm ((0, 0), 1))).2 ≠ 0
      rw [c.apply_symm_apply]
      exact one_ne_zero
  let T := w.right.trans Q
  have hTQ : T.target = Q.target := by
    change Q.target ∩ Q.symm ⁻¹' w.right.target = Q.target
    apply inter_eq_left.mpr
    intro z hz
    exact w.right_target.symm.subset (hQw (Q.map_target hz))
  have hJT : J.space ⊆ T.target := hJQ.trans hTQ.symm.subset
  have hTp (x : t.Carrier) : T x = Q (p x) := congrArg Q (congrFun w.right_eq x)
  have hparamRim (z : V3) (hz : z ∈ B.space) : z ∈ P.space ↔ q z ∈ Rim := by
    have hzT := hright z hz
    have hfront' := hfront (p (old.map (q z))) (by
      have h := hzT.1.2
      change w.right (old.map (q z)) ∈ Q.source at h
      rwa [congrFun w.right_eq] at h)
    have hzero : height z = 0 ↔ q z ∈ Rim := by
      change (c z).1.1 = 0 ↔ _
      have hzcoord : Q (p (old.map (q z))) = z := (hTp _).symm.trans hzT.2
      simpa only [hzcoord] using hfront'.symm.trans (hproper ⟨q z, hqD hz⟩)
    rw [hPs]
    exact (and_iff_right hz).trans hzero
  have hPr : P.space = T '' (old.map '' Rim ∩ T.source) ∩ J.space := by
    apply Subset.antisymm
    · intro z hz
      have hzB := hPB hz
      exact ⟨⟨old.map (q z),
        ⟨mem_image_of_mem old.map ((hparamRim z hzB).mp hz), (hright z hzB).1⟩,
        (hright z hzB).2⟩, hBJ hzB⟩
    · rintro z ⟨⟨x, ⟨⟨u, hu, rfl⟩, huT⟩, huz⟩, hzJ⟩
      have huD := sphere_subset_closedBall hu
      have hzB : z ∈ B.space := hBs.symm.subset
        ⟨⟨old.map u, ⟨mem_image_of_mem old.map huD, huT⟩, huz⟩, hzJ⟩
      apply (hparamRim z hzB).mpr
      have hqz : q z = u := by
        rw [← huz]
        exact hleft u huD huT (huz.symm ▸ hzJ)
      exact hqz.symm ▸ hu
  obtain ⟨radius, hradius, hradiusJ⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hzeroJ
  let ρ := radius / 2
  have hρ : 0 < ρ := half_pos hradius
  have hclosed : closedBall (0 : V3) ρ ⊆ interior J.space :=
    (closedBall_subset_ball (half_lt_self hradius)).trans hradiusJ
  have hball : ball (0 : V3) ρ ⊆ interior J.space :=
    ball_subset_closedBall.trans hclosed
  let A (i : Fin 3 × Bool) : V3 →ᵃ[ℝ] ℝ :=
    if i.2 then AffineMap.const ℝ V3 ρ - (LinearMap.proj i.1).toAffineMap
    else AffineMap.const ℝ V3 ρ + (LinearMap.proj i.1).toAffineMap
  choose L₀ hL₀ hL₀s using fun i : Fin 3 × Bool =>
    B.exists_finite_triangulation_inter_halfspaces hB {A i}
  obtain ⟨C₀, hC₀, hC₀s, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion L₀ hL₀
  have hcollar : C₀.space = B.space \ ball (0 : V3) ρ := by
    rw [hC₀s]
    ext x
    simp only [mem_iUnion, hL₀s, mem_inter_iff, mem_ofPred_eq,
      Finset.mem_singleton, forall_eq, mem_sdiff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨i, b⟩, hxB, hxA⟩
      refine ⟨hxB, fun hxnorm => ?_⟩
      have hi := (pi_norm_lt_iff hρ).mp hxnorm i
      rw [Real.norm_eq_abs, abs_lt] at hi
      cases b with
      | false =>
        have hxa : ρ + x i ≤ 0 := by
          simpa only [A, Bool.false_eq_true, if_false, AffineMap.coe_add, Pi.add_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
      | true =>
        have hxa : ρ - x i ≤ 0 := by
          simpa only [A, if_true, AffineMap.coe_sub, Pi.sub_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
    · rintro ⟨hxB, hxnorm⟩
      have hn : ¬ ∀ i : Fin 3, ‖x i‖ < ρ :=
        fun h => hxnorm ((pi_norm_lt_iff hρ).mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : ¬ (-ρ < x i ∧ x i < ρ) := by
        simpa only [Real.norm_eq_abs, abs_lt] using hi
      by_cases hn : x i ≤ -ρ
      · refine ⟨(i, false), hxB, ?_⟩
        change ρ + x i ≤ 0
        linarith
      · refine ⟨(i, true), hxB, ?_⟩
        change ρ - x i ≤ 0
        have hp : ρ ≤ x i := le_of_not_gt (fun h => hi' ⟨lt_of_not_ge hn, h⟩)
        linarith
  have hCB : C₀.space ⊆ B.space := hcollar.subset.trans sdiff_subset
  obtain ⟨u, ⟨N₀, hN₀, hN₀J, huN₀⟩, huq, _, _⟩ :=
    hq.exists_supported_extension J hJ hBJ isOpen_univ (subset_univ _)
  obtain ⟨N, hN, hNJ, hNN₀⟩ := J.exists_common_finite_subdivision N₀ hJ hN₀ hN₀J.symm
  have huN := hNN₀.affineOnFaces huN₀
  have hNs : N.space = J.space := hNJ.space_eq
  have hrepair := exists_protected_boundary_branch_repair N B P C₀ hN hB hP hC₀
    (hNs.symm ▸ hcv) hPB (hBJ.trans hNs.symm.subset)
    (hCB.trans (hBJ.trans hNs.symm.subset)) height ell hlevel htransverse
  rw [hNs] at hrepair
  obtain ⟨R₀, B₀, K, K₀, L, hR₀, hR₀N, hB₀R, hB₀s, hKB₀, hKs,
    hK₀K, hK₀s, hfull, hL, hLs, δ, hδ, hmargin, hmotions⟩ := hrepair
  have hqB₀ : B₀.AffineOnFaces q :=
    (show B₀.AffineOnFaces u from fun face hface =>
      (hR₀N.affineOnFaces huN) face (hB₀R hface)).congr
        (fun x hx => huq (hB₀s.subset hx))
  have hqB₀i : InjOn q B₀.space := hqi.mono hB₀s.subset
  have hwhole : p ⁻¹' (Q.symm '' J.space) =
      (w.left.trans Q).symm '' J.space ∪ T.symm '' J.space := by
    have hbranch (V : OpenPartialHomeomorph t.Carrier s.Carrier)
        (hV : (V : t.Carrier → s.Carrier) = p) (ht : V.target = w.target)
        {z : V3} (hz : z ∈ J.space) :
        p ((V.trans Q).symm z) = Q.symm z :=
      (congrFun hV _).symm.trans
        (V.right_inv (ht.symm.subset (hQw (Q.map_target (hJQ hz)))))
    ext x
    constructor
    · rintro ⟨z, hz, heq⟩
      have hxw := w.whole_preimage.subset (heq ▸ hQw (Q.map_target (hJQ hz)))
      have hside (V : OpenPartialHomeomorph t.Carrier s.Carrier)
          (hV : (V : t.Carrier → s.Carrier) = p) (hxV : x ∈ V.source) :
          x ∈ (V.trans Q).symm '' J.space := by
        refine ⟨z, hz, ?_⟩
        change V.symm (Q.symm z) = x
        rw [heq, ← congrFun hV x]
        exact V.left_inv hxV
      exact hxw.elim (fun hx => Or.inl (hside w.left w.left_eq hx))
        (fun hx => Or.inr (hside w.right w.right_eq hx))
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨z, hz, (hbranch w.left w.left_eq w.left_target hz).symm⟩
      · exact ⟨z, hz, (hbranch w.right w.right_eq w.right_target hz).symm⟩
  have hupper : ∀ z ∈ T.target,
      T.symm z ∈ t.projection ⁻¹' R ↔ 0 ≤ height z := by
    intro z hz
    have hzQ := hTQ.subset hz
    have hzright : Q.symm z ∈ w.right.target :=
      w.right_target.symm.subset (hQw (Q.map_target hzQ))
    have hproj : p (T.symm z) = Q.symm z :=
      (congrFun w.right_eq _).symm.trans (w.right.right_inv hzright)
    rw [step.region_preimage R]
    change p (T.symm z) ∈ s.projection ⁻¹' R ↔ 0 ≤ height z
    rw [hproj, hregion _ (Q.map_target hzQ), Q.right_inv hzQ]
    rfl
  have hFup : t.projection ⁻¹' Fmark =
      frontier (t.projection ⁻¹' R) ∩ t.projection ⁻¹' Vmark := by
    rw [hFmark, preimage_inter, t.frontier_region R]
  have hsupport : T.symm '' J.space ⊆ t.projection ⁻¹' Vmark := by
    rintro x ⟨z, hz, rfl⟩
    have hzQ := hJQ hz
    have hzright := w.right_target.symm.subset (hQw (Q.map_target hzQ))
    change t.projection (w.right.symm (Q.symm z)) ∈ Vmark
    rw [step.original_eq]
    have hp : p (w.right.symm (Q.symm z)) = Q.symm z :=
      (congrFun w.right_eq _).symm.trans (w.right.right_inv hzright)
    change s.projection (p (w.right.symm (Q.symm z))) ∈ Vmark
    rw [hp]
    exact (hQW (Q.map_target hzQ)).1.2
  refine ⟨w, c, Q, J, B, P, C₀, R₀, B₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, fun _ hz => ⟨(hQW hz).1.1, hQw hz⟩,
    hQPL, hbranches, hregion, hfront, hsheet, hJ, hcv, hJQ, hzeroJ,
    hρ, hball, hclosed, hB, hP, hC₀, hBs, hPs, hPr, hcollar, hq, hqi, hqD,
    hright, hleft, hparamRim, hR₀, hR₀N.trans hNJ, hB₀R, hB₀s, hqB₀,
    hKB₀, hKs, hK₀K, hK₀s, hfull, hL, hLs, hwhole, hδ, hmargin, ?_⟩
  intro ε hε
  obtain ⟨H, hHaff, hheight, hsign, hzero, hfaces, hbranchfaces, _, hposition⟩ := hmotions ε hε
  have hHB₀ : B₀.AffineOnFaces (H.map 1) := fun face hface => hHaff face (hB₀R hface)
  have hHK : K.AffineOnFaces (H.map 1) := fun face hface => hHB₀ face (hKB₀ hface)
  have hiB : InjOn (H.map 1) B₀.space := (H.map 1).injective.injOn
  have hiK : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let Bnew := hHB₀.embeddedImage hiB
  let Knew := hHK.embeddedImage hiK
  have hBnew : Bnew.faces.Finite := hHB₀.embeddedImage_finite hiB (hR₀.subset hB₀R)
  have hKnew : Knew.faces.Finite :=
    hHK.embeddedImage_finite hiK (hR₀.subset (hKB₀.trans hB₀R))
  have hnewle : Knew ≤ Bnew := by
    intro face hface
    change face ∈ (hHK.embeddedImage hiK).faces at hface
    change face ∈ (hHB₀.embeddedImage hiB).faces
    rw [hHK.embeddedImage_faces hiK] at hface
    rw [hHB₀.embeddedImage_faces hiB]
    obtain ⟨oldface, holdface, rfl⟩ := hface
    exact ⟨oldface, hKB₀ holdface, rfl⟩
  have hfixK₀ (u : I) (z : V3) (hz : z ∈ K₀.space) : H.map u z = z := by
    rcases (hK₀s.subset hz).2 with hzC | hzfront
    · exact H.fixed_protected u z hzC
    · exact H.outside u z hzfront.2
  have hprotected : K₀ ≤ Knew := hHK.protected_le_embeddedImage hiK hK₀K (hfixK₀ 1)
  have hBnews : Bnew.space = H.map 1 '' B.space := by
    rw [hHB₀.embeddedImage_space hiB, hB₀s]
  have hKnews : Knew.space = H.map 1 '' P.space := by
    rw [hHK.embeddedImage_space hiK, hKs]
  have hinverse : LeftInvOn (H.map 1).symm (H.map 1) B₀.space :=
    fun z _ => (H.map 1).symm_apply_apply z
  have hnewparam : Bnew.AffineOnFaces (q ∘ (H.map 1).symm) :=
    hHB₀.comp_inverse_on_embeddedImage hqB₀ hiB hinverse
  have hnewparami : InjOn (q ∘ (H.map 1).symm) Bnew.space :=
    hHB₀.injOn_comp_inverse_on_embeddedImage hiB hqB₀i hinverse
  obtain ⟨G, hG, hGinv, hGzero, hGT, hGout, hGprotected, _, _, hGregion, hGPL, _⟩ :=
    H.exists_marked_chart_motion J hJ T.symm hJT (hCB.trans (hBJ.trans hJT))
      t.charts t.compatible (fun k => (hbranches k).2) hupper
      (fun u z => by change 0 ≤ height (H.map u z) ↔ 0 ≤ height z; rw [hheight])
      hFup hsupport
  have hformula (u : I) : EqOn (G u) (T.symm ∘ H.map u ∘ T) T.source := hGT u
  have hGleft (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply hGout u
    rintro ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp w.disjoint hx (T.map_target (hJT hz)).1
  obtain ⟨rim', eta, hnewPL, hnewi, hnewR, hnewproper, hrim', hout'⟩ :=
    t.exists_moved_marked_disk G hG hGzero (hGPL 1)
      (fun u => (hGregion u).1) (fun u => (hGregion u).2.2)
      old.piecewiseAffine old.embedding old.inside old.whole_boundary_iff
      old.rim old.boundary_values old.basepath Jgroup old.outside
  let new : StageMarkedDisk t R Fmark base Jgroup := {
    map := G 1 ∘ old.map
    rim := rim'
    piecewiseAffine := hnewPL
    embedding := hnewi
    inside := hnewR
    boundary_values := hrim'
    whole_boundary_iff := hnewproper
    basepath := old.basepath.trans (eta.evalAt squareRimBase)
    outside := hout' }
  have hsource (u : I) (x : t.Carrier) : G u x ∈ T.source ↔ x ∈ T.source := by
    have hout (y : t.Carrier) (hy : y ∉ T.source) : G u y = y := by
      apply hGout u
      rintro ⟨z, hz, rfl⟩
      exact hy (T.map_target (hJT hz))
    constructor
    · intro hx
      by_contra hn
      exact hn (hout x hn ▸ hx)
    · intro hx
      by_contra hn
      have hfix := hout (G u x) hn
      have heq : G u x = x := (G u).injective hfix
      exact hn (heq.symm ▸ hx)
  have hcoord (u : I) (x : t.Carrier) (hx : x ∈ T.source) :
      T (G u x) = H.map u (T x) := by
    rw [hformula u hx]
    change T (T.symm (H.map u (T x))) = H.map u (T x)
    apply T.right_inv
    by_cases hz : T x ∈ J.space
    · exact hJT ((H.carrier u).subset (mem_image_of_mem (H.map u) hz))
    · rw [H.outside u (T x) (fun h => hz (interior_subset h))]
      exact T.map_source hx
  have hJiff (u : I) (z : V3) : H.map u z ∈ J.space ↔ z ∈ J.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (H.carrier u).symm.subset hz
      exact (H.map u).injective heq ▸ hy
    · intro hz
      exact (H.carrier u).subset (mem_image_of_mem (H.map u) hz)
  have himage (A : Set V2) :
      T '' (new.map '' A ∩ T.source) ∩ J.space =
        H.map 1 '' (T '' (old.map '' A ∩ T.source) ∩ J.space) := by
    apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyT⟩, hyz⟩, hzJ⟩
      have hxy' : G 1 (old.map x) = y := hxy
      have hxT : old.map x ∈ T.source :=
        (hsource 1 _).mp ((congrArg (fun v => v ∈ T.source) hxy').mpr hyT)
      have heq : H.map 1 (T (old.map x)) = z :=
        (hcoord 1 _ hxT).symm.trans ((congrArg T hxy).trans hyz)
      exact ⟨T (old.map x),
        ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx, hxT⟩, rfl⟩,
          (hJiff 1 _).mp (heq.symm ▸ hzJ)⟩, heq⟩
    · rintro z ⟨y, ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvT⟩, hvy⟩, hyJ⟩, rfl⟩
      have hxT : old.map x ∈ T.source := hxv.symm ▸ hvT
      have hxy : T (old.map x) = y := (congrArg T hxv).trans hvy
      refine ⟨⟨G 1 (old.map x), ⟨⟨x, hx, rfl⟩, (hsource 1 _).mpr hxT⟩, ?_⟩,
        (hJiff 1 _).mpr hyJ⟩
      rw [hcoord 1 _ hxT, hxy]
  obtain ⟨_, _, _, _, _, _, hmodelD, _⟩ := isFinitePLBallPair_unit_cube (ι := Fin 2)
  obtain ⟨_, ⟨Source, hSource, hSourceD, _⟩, _⟩ := hmodelD
  have hnewSource : PolyhedralPLInCharts t.charts new.map Source.space := by
    rw [hSourceD]
    exact new.piecewiseAffine
  have hnewSourcei : IsEmbedding (fun x : Source.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr hSourceD).isEmbedding
  obtain ⟨Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩ :=
    step.exists_finite_double_source_polyhedron Source hSource hnewSource hnewSourcei
  refine ⟨H, hHaff, hheight, fun v hv hn u => (hsign v hv hn u).2,
    hzero, hfaces, hbranchfaces, hposition,
    Bnew, Knew, hBnew, hKnew, hnewle, hprotected,
    hHB₀.embeddedImage_faces hiB, hHK.embeddedImage_faces hiK,
    hHK.embeddedImage_vertices hiK, hBnews, hKnews,
    hnewparam, hnewparami, G, new, eta, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGregion, hGPL, fun _ => rfl, rfl, ?_, ?_,
    Z, E, first, hZ, hE, ?_, ?_, hfirst, hfirstinv, hfirstval⟩
  · rw [himage D, ← hBs]
  · rw [himage Rim, ← hPr]
  · simpa only [hSourceD] using hZs
  · simpa only [hSourceD] using hEs


/-- The original boundary operation, with its public statement unchanged. -/
theorem Step.exists_original_boundary_branch_operation
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haRim : (a : V2) ∈ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {U : Set s.Carrier} (hU : IsOpen U)
    (haU : step.projection (step.inclusion (old.map a)) ∈ U) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J B P C₀ R₀ B₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → V2) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ U ∩ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      B.faces.Finite ∧ P.faces.Finite ∧ C₀.faces.Finite ∧
      B.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P.space = B.space ∩ {z | (c z).1.1 = 0} ∧
      P.space = (w.right.trans Q) '' (old.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧ C₀.space = B.space \ ball (0 : V3) ρ ∧
      FinitePiecewiseAffineOn q B.space ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
      (∀ z ∈ B.space, old.map (q z) ∈ (w.right.trans Q).source ∧
        (w.right.trans Q) (old.map (q z)) = z) ∧
      (∀ x ∈ D, old.map x ∈ (w.right.trans Q).source →
        (w.right.trans Q) (old.map x) ∈ J.space → q ((w.right.trans Q) (old.map x)) = x) ∧
      (∀ z ∈ B.space, z ∈ P.space ↔ q z ∈ Rim) ∧
      R₀.faces.Finite ∧ R₀.IsSubdivision J ∧ B₀ ≤ R₀ ∧ B₀.space = B.space ∧
      B₀.AffineOnFaces q ∧ K ≤ B₀ ∧ K.space = P.space ∧ K₀ ≤ K ∧
      K₀.space = P.space ∩ (C₀.space ∪ frontier J.space) ∧
      (∀ face ∈ K.faces, (∀ v ∈ face, v ∈ K₀.vertices) → face ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).1.1 = 0 ∧ (c z).2 = 0} ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : PLCarrierMotion J.space C₀.space ε,
        R₀.AffineOnFaces (H.map 1) ∧
        (∀ u z, (c (H.map u z)).1.1 = (c z).1.1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ B₀.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) →
          ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) =
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
                  c.toContinuousLinearMap)).ker.toAffineSubspace ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ Bnew Knew : SimplicialComplex ℝ V3,
          Bnew.faces.Finite ∧ Knew.faces.Finite ∧ Knew ≤ Bnew ∧ K₀ ≤ Knew ∧
          Bnew.faces = (fun face => face.image (H.map 1)) '' B₀.faces ∧
          Knew.faces = (fun face => face.image (H.map 1)) '' K.faces ∧
          Knew.vertices = H.map 1 '' K.vertices ∧
          Bnew.space = H.map 1 '' B.space ∧ Knew.space = H.map 1 '' P.space ∧
          Bnew.AffineOnFaces (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) Bnew.space ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup)
          (eta : old.rim.Homotopy new.rim),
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
          (∀ x, new.map x = G 1 (old.map x)) ∧
          new.basepath = old.basepath.trans (eta.evalAt squareRimBase) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' B.space ∧
          (w.right.trans Q) '' (new.map '' Rim ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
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
  obtain ⟨w, c, Q, J, B, P, C₀, R₀, B₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQPL, hbranches, hregion, hfront, hsheet,
    hJ, hcv, hJQ, hzeroJ, hρ, hball, _hclosed, rest⟩ :=
    step.exists_original_boundary_branch_operation_with_closed_support
      he hF hopen old a b hab haRim hpair hU haU
  exact ⟨w, c, Q, J, B, P, C₀, R₀, B₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQPL, hbranches, hregion, hfront, hsheet,
    hJ, hcv, hJQ, hzeroJ, hρ, hball, rest⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryMotionHistory
section
set_option maxHeartbeats 1200000
/-!
# Triangulation retained by a boundary branch motion

The original boundary operation constructs all these data before moving the
branch. Keeping that same triangulation makes its strict vertex signs and
zero-face condition available for the interior contacts of the endpoint.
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

structure BoundaryMotionHistory {X : Type*} [TopologicalSpace X]
    (g : V2 → X) (T : OpenPartialHomeomorph X V3) (c : V3 ≃L[ℝ] C3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : PLCarrierMotion J.space C₀.space ε) where
  ambient : SimplicialComplex ℝ V3
  sheet : SimplicialComplex ℝ V3
  parameter : V3 → V2
  radius : ℝ
  radius_pos : 0 < radius
  closed_support : closedBall (0 : V3) radius ⊆ interior J.space
  protected_space : C₀.space = sheet.space \ ball (0 : V3) radius
  ambient_finite : ambient.faces.Finite
  ambient_subdivision : ambient.IsSubdivision J
  sheet_subcomplex : sheet ≤ ambient
  sheet_space : sheet.space = T '' (g '' D ∩ T.source) ∩ J.space
  parameter_affine : sheet.AffineOnFaces parameter
  parameter_injective : InjOn parameter sheet.space
  parameter_inside : MapsTo parameter sheet.space D
  parameter_right : ∀ z ∈ sheet.space,
    g (parameter z) ∈ T.source ∧ T (g (parameter z)) = z
  parameter_left : ∀ x ∈ D, g x ∈ T.source → T (g x) ∈ J.space →
    parameter (T (g x)) = x
  parameter_rim : ∀ z ∈ sheet.space, (c z).1.1 = 0 ↔ parameter z ∈ Rim
  motion_affine : ambient.AffineOnFaces (H.map 1)
  region_height : ∀ u z, (c (H.map u z)).1.1 = (c z).1.1
  strict_signs : ∀ v ∈ ambient.vertices, (c v).2 ≠ 0 → ∀ u,
    (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
    ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)
  zero_faces : ∀ face ∈ sheet.faces,
    (∀ v ∈ face, (c (H.map 1 v)).2 = 0) → ∀ v ∈ face, (c v).2 = 0
  endpoint_faces : B.faces = (fun face => face.image (H.map 1)) '' sheet.faces
  endpoint_parameter : q = parameter ∘ (H.map 1).symm

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.BoundaryOperationCofaces
section
set_option maxHeartbeats 1200000
/-!
# Actual boundary cofaces with their motion triangulation

The same endpoint branch has an injective face-affine disk parameter.
Its inverse equations give a whole relative disk neighborhood at every
interior-carrier rim point. Full-face coverage constructs a triangle
coface; paired-facet coverage excludes a second one at the original rim.
The complete local carrier is therefore the single triangle hull.
This is the incidence application in signed-tube Step A.6 and Dehn039.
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

set_option maxHeartbeats 800000 in
-- The actual boundary operation and its parameter image expand in one producer.
/-- Construct the marked boundary operation and the unique complete
triangle coface at every actual rim-edge interior point inside its
ambient support. The parameter's relative disk neighborhood is proved
from the original map and both inverse identities. No incidence or
ordinary-crossing supplier is used. See Dehn039 and signed-tube A.6. -/
theorem Step.exists_boundary_rim_cofaces_with_history
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {Jgroup : Subgroup (FundamentalGroup Fmark base)}
    (old : StageMarkedDisk t R Fmark base Jgroup)
    (a b : D) (hab : a ≠ b) (haRim : (a : V2) ∈ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {U : Set s.Carrier} (hU : IsOpen U)
    (haU : step.projection (step.inclusion (old.map a)) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : TwoBranchWindow (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : OpenPartialHomeomorph s.Carrier V3)
      (J B₀ P C₀ K₀ K₁ B K : SimplicialComplex ℝ V3)
      (q : V3 → V2) (ρ : ℝ) (H : PLCarrierMotion J.space C₀.space ε)
      (G : I → t.Carrier ≃ₜ t.Carrier) (new : StageMarkedDisk t R Fmark base Jgroup)
      (eta : old.rim.Homotopy new.rim),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ U ∩ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ piecewiseAffineGroupoid V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ piecewiseAffineGroupoid V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ piecewiseAffineGroupoid V3) ∧
      (∀ y ∈ Q.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ (c (Q y)).1.1) ∧
      (∀ y ∈ Q.source, y ∈ frontier (s.projection ⁻¹' R) ↔ (c (Q y)).1.1 = 0) ∧
      J.faces.Finite ∧ J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space ∧
      0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      P.space = (w.right.trans Q) '' (old.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧ P.space = B₀.space ∩ {z | (c z).1.1 = 0} ∧
      C₀.space = B₀.space \ ball (0 : V3) ρ ∧ K₀.space = P.space ∧
      K₁.space = P.space ∩ (C₀.space ∪ frontier J.space) ∧
      K.faces = (fun face => face.image (H.map 1)) '' K₀.faces ∧
      K.vertices = H.map 1 '' K₀.vertices ∧
      (∀ v ∈ K₀.vertices,
        (c (H.map 1 v)).2 = 0 ↔ v ∈ K₁.vertices ∧ (c v).2 = 0) ∧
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
      (∀ x, new.map x = G 1 (old.map x)) ∧
      new.basepath = old.basepath.trans (eta.evalAt squareRimBase) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
          0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0) ∧
      B.faces.Finite ∧ K.faces.Finite ∧ K ≤ B ∧
      B.space = (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧
      K.space = (w.right.trans Q) '' (new.map '' Rim ∩ (w.right.trans Q).source) ∩
        J.space ∧
      K.space = B.space ∩ {z | (c z).1.1 = 0} ∧
      B.AffineOnFaces q ∧ InjOn q B.space ∧ MapsTo q B.space D ∧
      (∀ z ∈ B.space, z ∈ K.space ↔ q z ∈ Rim) ∧
      (∀ edge ∈ K.faces, edge.card = 2 → ∀ z,
        z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)) →
        z ∈ interior J.space →
        ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
          (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
          ∀ O : Set V3, IsOpen O → z ∈ O →
            ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior J.space ∧
              ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3)) ∧
      Nonempty (BoundaryMotionHistory old.map (w.right.trans Q) c J C₀ B q ε H) ∧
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
  obtain ⟨w, c, Q, J, B₀, P, C₀, R₀, B₁, K₀, K₁, L, q₀, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQPL, hbranches, hregion, hfront, hsheet,
    hJ, _hcv, hJQ, _hzeroJ, _hρ, _hball, hclosed, _hB₀, _hP, _hC₀, hB₀s, hPs,
    _hPr, _hC₀s, _hq₀, _hq₀i, hq₀D, hright, hleft, hrim,
    _hR₀, _hR₀J, _hB₁R₀, _hB₁s, _hqB₁, _hK₀B₁, _hK₀s, _hK₁K₀,
    _hK₁s, _hfull, _hL, _hLs, hwhole, _hδ, _hmargin, hmotions⟩ :=
    step.exists_original_boundary_branch_operation_with_closed_support
      he hF hopen old a b hab haRim hpair hU haU
  obtain ⟨H, _hH, hheight, _hsigns, _hzero, _hfaces, _hbranchfaces, _hposition,
    B, K, hB, hK, hKB, _hprotected, _hBfaces, hKfaces, hKvertices, hBs, hKs, hqB, hqi,
    G, new, eta, hG, hGinv, hGzero, _hformula, hGout, _hGprotected, hGleft,
    hGregion, hGPL, hnewmap, hpath, himage, hrimimage,
    Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩ := hmotions ε hε
  let T := w.right.trans Q
  let q := q₀ ∘ (H.map 1).symm
  have hqi' : InjOn q B.space := hqi
  have hqB' : B.AffineOnFaces q := hqB
  have hinv (z : V3) (hz : z ∈ B.space) : (H.map 1).symm z ∈ B₀.space := by
    obtain ⟨x, hx, rfl⟩ := hBs.subset hz
    simpa only [(H.map 1).symm_apply_apply] using hx
  have hqD : MapsTo q B.space D := fun _ hz => hq₀D (hinv _ hz)
  have hqimage : q '' B.space = q₀ '' B₀.space := by
    rw [hBs, image_image]
    congr 1
    funext x
    exact congrArg q₀ ((H.map 1).symm_apply_apply x)
  have hKzero : K.space = B.space ∩ {z | (c z).1.1 = 0} := by
    rw [hKs, hPs, hBs]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨mem_image_of_mem (H.map 1) hx, (hheight 1 x).trans hx0⟩
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hheight 1 x).symm.trans hz⟩, rfl⟩
  have hqrim (z : V3) (hz : z ∈ B.space) : z ∈ K.space ↔ q z ∈ Rim := by
    have hmem : z ∈ K.space ↔ (H.map 1).symm z ∈ P.space := by
      rw [hKs]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa only [(H.map 1).symm_apply_apply] using hx
      · intro h
        exact ⟨(H.map 1).symm z, h, (H.map 1).apply_symm_apply z⟩
    exact hmem.trans (hrim _ (hinv z hz))
  have hleftimage : new.map '' D ∩ w.left.source = old.map '' D ∩ w.left.source := by
    ext x
    constructor
    · rintro ⟨⟨y, hy, hyx⟩, hx⟩
      have he : G 1 (old.map y) = x := (hnewmap y).symm.trans hyx
      have hold : old.map y = x := (G 1).injective (he.trans (hGleft 1 hx).symm)
      exact ⟨⟨y, hy, hold⟩, hx⟩
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      exact ⟨⟨y, hy, (hnewmap y).trans (hGleft 1 hx)⟩, hx⟩
  have hcofaces (edge : Finset V3) (hedge : edge ∈ K.faces) (he2 : edge.card = 2)
      (z : V3) (hze : z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
      (hzJ : z ∈ interior J.space) :
      ∃ face ∈ B.faces, edge ⊆ face ∧ face.card = 3 ∧
        (∀ other ∈ B.faces, edge ⊆ other → other ⊆ face) ∧
        ∀ O : Set V3, IsOpen O → z ∈ O →
          ∃ V : Set V3, IsOpen V ∧ z ∈ V ∧ V ⊆ O ∩ interior J.space ∧
            ∀ x ∈ V, x ∈ B.space ↔ x ∈ convexHull ℝ (face : Set V3) := by
    have heB := hKB hedge
    have hzK := K.convexHull_subset_space hedge (intrinsicInterior_subset hze)
    have hzB := SimplicialComplex.space_subset_of_le hKB hzK
    have hzRim : q z ∈ Rim := (hqrim z hzB).mp hzK
    have hinvJ : (H.map 1).symm z ∈ interior J.space := by
      have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
      obtain ⟨x, hx, rfl⟩ := hi.symm.subset hzJ
      simpa only [(H.map 1).symm_apply_apply] using hx
    have hparam := hright _ (hinv z hzB)
    let N := hqB'.embeddedImage hqi'
    have hN : N.faces.Finite := hqB'.embeddedImage_finite hqi' hB
    have hNs : N.space = q₀ '' B₀.space :=
      (hqB'.embeddedImage_space hqi').trans hqimage
    have hND : N.space ⊆ D := by
      rw [hqB'.embeddedImage_space hqi']
      rintro _ ⟨x, hx, rfl⟩
      exact hqD hx
    have hqz : q z ∈ closure (interior N.space) := by
      let V := T.source ∩ T ⁻¹' interior J.space
      have hV : IsOpen V := T.isOpen_inter_preimage isOpen_interior
      have hpre : IsOpen ((fun x : D => old.map x) ⁻¹' V) :=
        hV.preimage old.embedding.continuous
      obtain ⟨O, hO, hOpre⟩ := isOpen_induced_iff.mp hpre
      have hpoint : q z ∈ O := by
        have hxV : (⟨q z, hqD hzB⟩ : D) ∈ (fun x : D => old.map x) ⁻¹' V := by
          change old.map (q z) ∈ V
          refine ⟨hparam.1, ?_⟩
          change T (old.map (q₀ ((H.map 1).symm z))) ∈ interior J.space
          rw [hparam.2]
          exact hinvJ
        exact hOpre.symm.subset hxV
      have hcover : D ∩ O ⊆ N.space := by
        intro x hx
        have hxV : old.map x ∈ V :=
          hOpre.subset (show (⟨x, hx.1⟩ : D) ∈ Subtype.val ⁻¹' O from hx.2)
        have hcoord : T (old.map x) ∈ B₀.space := hB₀s.symm.subset
          ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx.1, hxV.1⟩, rfl⟩,
            interior_subset hxV.2⟩
        rw [hNs]
        exact ⟨T (old.map x), hcoord, hleft x hx.1 hxV.1 (interior_subset hxV.2)⟩
      have hlocal : interior D ∩ O ⊆ interior N.space :=
        interior_maximal (fun x hx => hcover ⟨interior_subset hx.1, hx.2⟩)
          (isOpen_interior.inter hO)
      apply closure_mono hlocal
      apply hO.closure_inter
      refine ⟨?_, hpoint⟩
      rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero]
      exact hqD hzB
    have hface (u : Finset V3) (hu : u ∈ B.faces) : u.image q ∈ N.faces :=
      (hqB'.image_mem_embeddedImage_iff hqi' (B.subset_space hu)).mpr hu
    have hcard (u : Finset V3) (hu : u ∈ B.faces) : (u.image q).card = u.card :=
      Finset.card_image_iff.mpr (hqi'.mono (B.subset_space hu))
    have hqedge : q z ∈ intrinsicInterior ℝ (convexHull ℝ (edge.image q : Set V2)) := by
      obtain ⟨a, ha⟩ := hqB' edge heB
      have hai : InjOn a (convexHull ℝ (edge : Set V3)) := by
        intro x hx y hy hxy
        exact hqi' (B.convexHull_subset_space heB hx) (B.convexHull_subset_space heB hy)
          ((ha hx).trans (hxy.trans (ha hy).symm))
      have hspan := a.toAffineMap.injOn_affineSpan_of_injOn_convex
        (convex_convexHull ℝ (edge : Set V3)) ⟨z, intrinsicInterior_subset hze⟩ hai
      rw [Finset.coe_image, ← hqB'.image_convexHull heB, ha.image_eq,
        ha (intrinsicInterior_subset hze), ← intrinsicClosure_sdiff_intrinsicFrontier]
      refine ⟨subset_intrinsicClosure (mem_image_of_mem a (intrinsicInterior_subset hze)), ?_⟩
      intro hfrontier
      have himagefront := a.toAffineMap.intrinsicFrontier_image_of_injOn
        (convexHull ℝ (edge : Set V3)) hspan
      obtain ⟨y, hy, hyz⟩ := himagefront.subset hfrontier
      have hyspan : y ∈ affineSpan ℝ (convexHull ℝ (edge : Set V3)) :=
        intrinsicClosure_subset_affineSpan (by
          rw [← intrinsicClosure_sdiff_intrinsicInterior] at hy
          exact hy.1)
      have heq : y = z := hspan hyspan
        (subset_affineSpan ℝ _ (intrinsicInterior_subset hze)) hyz
      rw [heq, ← intrinsicClosure_sdiff_intrinsicInterior] at hy
      exact hy.2 hze
    obtain ⟨face', hface', hfacecard, hzface'⟩ :=
      N.exists_full_face_of_mem_closure_interior hN hqz
    change face' ∈ (hqB'.embeddedImage hqi').faces at hface'
    rw [hqB'.embeddedImage_faces hqi'] at hface'
    obtain ⟨face, hfaceB, rfl⟩ := hface'
    have hface3 : face.card = 3 := by
      rw [hcard face hfaceB] at hfacecard
      simpa using hfacecard
    have hzface : z ∈ convexHull ℝ (face : Set V3) := by
      rw [Finset.coe_image, ← hqB'.image_convexHull hfaceB] at hzface'
      obtain ⟨y, hy, hyz⟩ := hzface'
      exact hqi' (B.convexHull_subset_space hfaceB hy) hzB hyz ▸ hy
    have hef : edge ⊆ face := B.subset_of_mem_intrinsicInterior_face heB hfaceB hze hzface
    have hunique (other : Finset V3) (hother : other ∈ B.faces)
        (heo : edge ⊆ other) (ho3 : other.card = 3) : other = face := by
      by_contra hne
      have himagene : other.image q ≠ face.image q := by
        intro heq
        apply hne
        apply Finset.coe_injective
        apply (hqi'.image_eq_image_iff (B.subset_space hother) (B.subset_space hfaceB)).mp
        exact (Finset.coe_image.symm.trans
          (congrArg (fun a : Finset V2 => (a : Set V2)) heq)).trans Finset.coe_image
      have hinterior := N.mem_interior_space_of_paired_facet
        (by rw [hcard edge heB, he2]; simp)
        (hface other hother) (hface face hfaceB)
        (by rw [hcard other hother, ho3]; simp)
        (by rw [hcard face hfaceB, hface3]; simp)
        (Finset.image_subset_image heo) (Finset.image_subset_image hef) himagene hqedge
      have hrimfront : q z ∈ frontier D := by
        rw [frontier_closedBall _ one_ne_zero]
        exact hzRim
      exact hrimfront.2 (interior_mono hND hinterior)
    have hexhaust (other : Finset V3) (hother : other ∈ B.faces)
        (heo : edge ⊆ other) : other ⊆ face := by
      have hupper : other.card ≤ 3 := by
        simpa using hqB'.face_card_le_of_injOn hqi' hother
      have hlower := Finset.card_le_card heo
      by_cases htwo : other.card = 2
      · have heq : edge = other := Finset.eq_of_subset_of_card_le heo (by omega)
        exact heq ▸ hef
      · have hthree : other.card = 3 := by omega
        rw [hunique other hother heo hthree]
    refine ⟨face, hfaceB, hef, hface3, hexhaust, ?_⟩
    intro O hO hzO
    obtain ⟨V, hV, hzV, hcarrier⟩ := B.exists_open_two_coface_carrier_germ
      hB heB hfaceB hfaceB (fun u hu heu => Or.inl (hexhaust u hu heu)) hze
    refine ⟨V ∩ (O ∩ interior J.space), hV.inter (hO.inter isOpen_interior),
      ⟨hzV, hzO, hzJ⟩, inter_subset_right, ?_⟩
    intro x hx
    simpa only [union_self] using hcarrier x hx.1
  refine ⟨w, c, Q, J, B₀, P, C₀, K₀, K₁, B, K, q, ρ, H, G, new, eta,
    ha, hb, haQ, hQzero, hQU, hQPL, hbranches, hregion, hfront,
    hJ, hJQ, _hzeroJ, _hρ, _hball, _hPr, hPs, _hC₀s, _hK₀s, _hK₁s,
    hKfaces, hKvertices, _hzero, hwhole, hG, hGinv, hGzero, _hformula,
    hGout, _hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath, hsheet, ?_, hB, hK, hKB,
    hBs.trans himage.symm, hKs.trans hrimimage.symm, hKzero, hqB', hqi', hqD,
    hqrim, hcofaces, ?_, Z, E, first, hZ, hE, hZs, hEs, hfirst, hfirstinv, hfirstval⟩
  · intro y hy
    rw [hleftimage]
    exact hsheet y hy
  · refine ⟨{
      ambient := R₀
      sheet := B₁
      parameter := q₀
      radius := ρ
      radius_pos := _hρ
      closed_support := hclosed
      protected_space := by rw [_hB₁s]; exact _hC₀s
      ambient_finite := _hR₀
      ambient_subdivision := _hR₀J
      sheet_subcomplex := _hB₁R₀
      sheet_space := _hB₁s.trans hB₀s
      parameter_affine := _hqB₁
      parameter_injective := _hq₀i.mono _hB₁s.subset
      parameter_inside := hq₀D.mono _hB₁s.subset Subset.rfl
      parameter_right := fun z hz => hright z (_hB₁s.subset hz)
      parameter_left := hleft
      parameter_rim := ?_
      motion_affine := _hH
      region_height := hheight
      strict_signs := _hsigns
      zero_faces := _hbranchfaces
      endpoint_faces := _hBfaces
      endpoint_parameter := rfl }⟩
    intro z hz
    have hzB₀ := _hB₁s.subset hz
    rw [← hrim z hzB₀, hPs]
    exact ⟨fun h => ⟨hzB₀, h⟩, fun h => h.2⟩

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.General.FixedBoundaryCrossings
section
set_option maxHeartbeats 1200000
/-!
# Boundary crossings on the shared original general-position disk

The existing boundary repair is performed on the actual initial map and
finite exception set retained by the common constructed face history.
This keeps its marked homotopy and complete branch equations on the same
disk as the other scheduled local operations. See Dehn039 section 5 and
signed-tube Step A.6.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped Topology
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
-- One original operation carries the finite exception, coface and three-coordinate calculation.
/-- Construct ordinary whole boundary crossings for one actual repaired
rim. The old finite exception set and the same selected operation supply
all vertex and coface facts. The actual ambient rim homotopy and trace
path are retained; no surgery homotopy or global tube is asserted.
See Dehn039 section5 and signed-tube Step A.6. -/
theorem OriginalGeneralPositionData.exists_boundary_crossed_charts_with_history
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
  let initial := data.initial
  let As := data.A
  let E₀ := data.exceptional
  have hAsKs := data.boundary_subcomplex
  have hAsRim := data.boundary_space
  have hZ₀s := data.relation_space
  have hE₀ := data.exceptional_finite
  have hE₀s := data.exceptional_eq
  let p := step.projection ∘ step.inclusion
  let lower := p ∘ initial.map
  let bad := (fun z : V2 × V2 => lower z.1) '' E₀
  have hbad : bad.Finite := hE₀.image _
  have hrimPair (x y : D) (hxy : x ≠ y) (hx : (x : V2) ∈ Rim)
      (heq : lower x = lower y) : ((x : V2), (y : V2)) ∈ E₀ := by
    obtain ⟨face, hface, hxface⟩ := mem_space_iff.mp (hAsRim.symm.subset hx)
    have hcard : face.card ≤ 2 := by
      have hint : interior As.space = ∅ := by rw [hAsRim, interior_sphere']
      simpa using As.face_card_le_of_interior_space_eq_empty hint hface
    apply hE₀s.symm.subset
    refine ⟨hZ₀s.symm.subset ⟨x.property, y.property, heq, ?_⟩,
      face, hAsKs hface, hcard, Or.inl hxface⟩
    exact fun h => hxy (Subtype.ext h)
  intro a b hab haRim hpair U hU haU ε hε
  let W₀ := U \ (bad \ {lower a})
  have hW₀ : IsOpen W₀ := hU.sdiff (hbad.subset sdiff_subset).isClosed
  have haW₀ : lower a ∈ W₀ := ⟨haU, fun h => h.2 rfl⟩
  obtain ⟨w, c, Q, J, B₀, P, C₀, K₀, K₁, B, K, q, ρ, H, G, new, eta,
    ha, hb, haQ, hQzero, hQW, hQPL, hbranches, hregion, hfront,
    hJ, hJQ, hzeroJ, hρ, _hball, hPr, hPzero, hC₀s, _hK₀s, hK₁s,
    _hKfaces, hKvertices, hzero, hwhole, hG, hGinv, hGzero, _hformula,
    hGout, _hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath,
    holdplane, hnewplane, hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi,
    hqD, hqrim, hcofaces, history, relation⟩ :=
    step.exists_boundary_rim_cofaces_with_history he hF hopen initial a b hab haRim hpair
      hW₀ haW₀ hε
  have hbadQ (y : s.Carrier) (hy : y ∈ Q.source) (hybad : y ∈ bad) :
      y = lower a := by
    by_contra hn
    exact (hQW hy).1.2 ⟨hybad, hn⟩
  have hprotected (v : V3) (hv : v ∈ K₁.vertices) : (c v).2 ≠ 0 := by
    intro hvzero
    have hvK₁ := hK₁s.subset (K₁.vertices_subset_space hv)
    have hvP := hvK₁.1
    have hvJ := (hPr.subset hvP).2
    have hv0 : v ≠ 0 := by
      intro heq
      rcases hvK₁.2 with hC | hfront
      · exact (hC₀s.subset hC).2 (heq.symm ▸ mem_ball_self hρ)
      · exact hfront.2 (heq.symm ▸ hzeroJ)
    let y := Q.symm v
    have hyQ : y ∈ Q.source := Q.map_target (hJQ hvJ)
    have hQy : Q y = v := Q.right_inv (hJQ hvJ)
    obtain ⟨xr, ⟨⟨ur, hur, hru⟩, hxr⟩, hrv⟩ := (hPr.subset hvP).1
    have hyr : p xr = y := by
      have hxQ : p xr ∈ Q.source := by
        have h : w.right xr ∈ Q.source := hxr.2
        rw [congrFun w.right_eq xr] at h
        exact h
      apply Q.injOn hxQ hyQ
      change Q (w.right xr) = v at hrv
      rw [congrFun w.right_eq xr] at hrv
      exact hrv.trans hQy.symm
    have hyplane : y ∈ p '' (initial.map '' D ∩ w.left.source) :=
      (holdplane y hyQ).mpr ⟨by
          have hvh : (c v).1.1 = 0 := (hPzero.subset hvP).2
          rw [hQy]
          exact le_of_eq hvh.symm,
        by rw [hQy]; exact hvzero⟩
    obtain ⟨xl, ⟨⟨ul, hul, hlu⟩, hxl⟩, hly⟩ := hyplane
    have hurD : ur ∈ D := sphere_subset_closedBall hur
    let ar : D := ⟨ur, hurD⟩
    let al : D := ⟨ul, hul⟩
    have hral : ar ≠ al := by
      intro heq
      have he : xr = xl :=
        hru.symm.trans ((congrArg initial.map (congrArg Subtype.val heq)).trans hlu)
      exact w.disjoint.ne_of_mem hxl hxr.1 he.symm
    have hlower : lower ar = y := (congrArg p hru).trans hyr
    have hlower' : lower al = y := (congrArg p hlu).trans hly
    have hybad : y ∈ bad :=
      ⟨((ar : V2), (al : V2)), hrimPair ar al hral hur (hlower.trans hlower'.symm), hlower⟩
    have hycenter : y = lower a := by
      by_contra hn
      exact (hQW hyQ).1.2 ⟨hybad, hn⟩
    exact hv0 (hQy.symm.trans ((congrArg Q hycenter).trans hQzero))
  have hvertices (v : V3) (hv : v ∈ K.vertices) : (c v).2 ≠ 0 := by
    obtain ⟨u, hu, rfl⟩ := hKvertices.subset hv
    intro hz
    obtain ⟨hu₁, hu0⟩ := (hzero u hu).mp hz
    exact hprotected u hu₁ hu0
  have hqK : K.AffineOnFaces q := fun face hface => hqB face (hKB hface)
  have hqKi : InjOn q K.space := hqi.mono (space_subset_of_le hKB)
  have hqKRim : q '' K.space ⊆ Rim := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hqrim x (space_subset_of_le hKB hx)).mp hx
  have hKcard (face : Finset V3) (hface : face ∈ K.faces) : face.card ≤ 2 := by
    have hint : interior (q '' K.space) = ∅ := by
      apply Set.subset_empty_iff.mp
      simpa only [interior_sphere'] using interior_mono hqKRim
    simpa using hqK.face_card_le_of_injOn_of_empty_interior hqKi hint hface
  let height : V3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hBpositive (z : V3) (hz : z ∈ B.space) : 0 ≤ height z := by
    obtain ⟨⟨u, ⟨⟨x, hx, hxu⟩, huT⟩, huz⟩, _⟩ := hBs.subset hz
    have huQ : p u ∈ Q.source := by
      have h : w.right u ∈ Q.source := huT.2
      rw [congrFun w.right_eq u] at h
      exact h
    have huR : p u ∈ s.projection ⁻¹' R := by
      change s.projection (step.projection (step.inclusion u)) ∈ R
      rw [← step.original_eq]
      exact hxu ▸ new.inside hx
    have hh := (hregion (p u) huQ).mp huR
    change Q (w.right u) = z at huz
    rw [congrFun w.right_eq u] at huz
    exact huz ▸ hh
  refine ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    (fun _ hy => ⟨(hQW hy).1.1, (hQW hy).2⟩), hJ, hJQ, hQPL, hbranches,
    hwhole, hG, hGinv, hGzero, _hformula, hGout, _hGprotected,
    hGleft, hGregion, hGPL, hnewmap, hpath,
    hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi, hqD, hqrim, hvertices, ?_, history, hregion, holdplane, hnewplane, hbadQ, relation⟩
  intro z hzK hzJ hz0 W hW hzW
  have hzh : height z = 0 := (hKzero.subset hzK).2
  have hze : ell z = 0 := hz0
  obtain ⟨edge, hedge, hzeint⟩ := K.exists_face_intrinsicInterior_of_finite hK hzK
  have he2 : edge.card = 2 := by
    have hlo := Finset.card_pos.mpr (K.nonempty_of_mem_faces hedge)
    have hhi := hKcard edge hedge
    by_contra hn
    have hone : edge.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
    have hzv : z = v := by
      simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using
        intrinsicInterior_subset hzeint
    exact hvertices v hedge (hzv ▸ hz0)
  obtain ⟨face, hface, hef, hf3, _hexhaust, hgerm⟩ :=
    hcofaces edge hedge he2 z hzeint hzJ
  obtain ⟨u, v, _huv, heuv, hu, hv⟩ :
      ∃ u v : V3, u ≠ v ∧ edge = {u, v} ∧ ell u < 0 ∧ 0 < ell v := by
    obtain ⟨u, v, huv, heuv⟩ := Finset.card_eq_two.mp he2
    have huK : u ∈ K.vertices := K.face_subset_vertices hedge
      (heuv.symm ▸ Finset.mem_insert_self _ _)
    have hvK : v ∈ K.vertices := K.face_subset_vertices hedge
      (heuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨wt, hwt, _, hval⟩ :=
      (K.indep hedge).exists_positive_weights_of_mem_intrinsicInterior hzeint
    have hwu := hwt u (heuv.symm ▸ Finset.mem_insert_self _ _)
    have hwv := hwt v (heuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hbalance : wt u * ell u + wt v * ell v = 0 := by
      simpa only [heuv, Finset.sum_pair huv, map_add, map_smul, smul_eq_mul, hze]
        using congrArg ell hval
    rcases lt_or_gt_of_ne (show ell u ≠ 0 from hvertices u huK) with hu | hu
    · have hv : 0 < ell v := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwu hu
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hwv.le (not_lt.mp hn)
        linarith
      exact ⟨u, v, huv, heuv, hu, hv⟩
    · have hv : ell v < 0 := by
        by_contra hn
        have h₁ := mul_pos hwu hu
        have h₂ := mul_nonneg hwv.le (not_lt.mp hn)
        linarith
      exact ⟨v, u, huv.symm, heuv.trans (Finset.pair_comm _ _), hv, hu⟩
  have hue : u ∈ edge := heuv.symm ▸ Finset.mem_insert_self _ _
  have hve : v ∈ edge := heuv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have huf : u ∈ face := hef hue
  have hvf : v ∈ face := hef hve
  have huh : height u = 0 := (hKzero.subset (K.subset_space hedge hue)).2
  have hvh : height v = 0 := (hKzero.subset (K.subset_space hedge hve)).2
  obtain ⟨w₃, _hw₃e, hw₃face⟩ := Finset.exists_eq_insert_iff.mpr ⟨hef, by omega⟩
  have hw₃f : w₃ ∈ face := hw₃face ▸ Finset.mem_insert_self _ _
  have hw₃h : 0 < height w₃ := by
    have hnonneg := hBpositive w₃ (B.subset_space hface hw₃f)
    apply lt_of_le_of_ne hnonneg
    intro heq
    have hzeroHull : convexHull ℝ (face : Set V3) ⊆ {x | height x = 0} := by
      apply convexHull_min ?_ ((convex_singleton (0 : ℝ)).linear_preimage height.toLinearMap)
      intro x hx
      rw [← hw₃face, heuv] at hx
      change x ∈ (insert w₃ ({u, v} : Finset V3)) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact heq.symm
      · exact huh
      · exact hvh
    have hne : (convexHull ℝ (face : Set V3)).Nonempty :=
      convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces hface).to_set
    obtain ⟨x, hx⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
    have hxK : x ∈ K.space := hKzero.symm.subset
      ⟨B.convexHull_subset_space hface (intrinsicInterior_subset hx),
        hzeroHull (intrinsicInterior_subset hx)⟩
    obtain ⟨other, hother, hxother⟩ := mem_space_iff.mp hxK
    have hsub := B.subset_of_mem_intrinsicInterior_face hface (hKB hother) hx hxother
    have hlo := Finset.card_le_card hsub
    have hhi := hKcard other hother
    omega
  let plane := affineSpan ℝ (face : Set V3)
  have hzplane : z ∈ plane := convexHull_subset_affineSpan (s := (face : Set V3))
    (convexHull_mono hef (intrinsicInterior_subset hzeint))
  have huplane : u ∈ plane := subset_affineSpan ℝ _ huf
  have hvplane : v ∈ plane := subset_affineSpan ℝ _ hvf
  have hwplane : w₃ ∈ plane := subset_affineSpan ℝ _ hw₃f
  have hdim : Module.finrank ℝ plane.direction = 2 :=
    B.finrank_faceDirection_of_card hface hf3
  obtain ⟨F, hFzero, hFell', hFplane⟩ := plane.exists_centered_height_plane_coordinates
    (by simp) hdim ell.toLinearMap.toAffineMap
    ⟨u, huplane, z, hzplane, by change ell u ≠ ell z; rw [hze]; exact hu.ne⟩ hzplane
  have hFell (x : C3) : ell (F x) = x.1.1 := by
    have h := hFell' x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hze, zero_add] using h
  let ellH : C3 →ₗ[ℝ] ℝ := height.toLinearMap.comp F.toAffineEquiv.linear.toLinearMap
  have hHvalue (x : C3) : ellH x = height (F x) := by
    have hlin := F.toAffineEquiv.toAffineMap.linearMap_vsub x 0
    change F.toAffineEquiv.linear (x - 0) = F x - F 0 at hlin
    rw [sub_zero, hFzero] at hlin
    change height (F.toAffineEquiv.linear x) = height (F x)
    rw [hlin, map_sub, hzh, sub_zero]
  let α := ellH ((1, 0), 0)
  let β := ellH ((0, 1), 0)
  let γ := ellH ((0, 0), 1)
  have hlinear (x : C3) : ellH x = α * x.1.1 + β * x.1.2 + γ * x.2 := by
    have hx : x = x.1.1 • (((1, 0), 0) : C3) +
        x.1.2 • (((0, 1), 0) : C3) + x.2 • (((0, 0), 1) : C3) := by
      ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    change x.1.1 * α + x.1.2 * β + x.2 * γ = _
    ring
  have hFuplane : (F.symm u).2 = 0 := (hFplane _).mp (by simpa using huplane)
  have hFwplane : (F.symm w₃).2 = 0 := (hFplane _).mp (by simpa using hwplane)
  have hFuell : (F.symm u).1.1 = ell u := by simpa using (hFell (F.symm u)).symm
  have hβ : β ≠ 0 := by
    intro hb₀
    have hu₀ : ellH (F.symm u) = 0 := by rw [hHvalue, F.apply_symm_apply, huh]
    have hαu : α * ell u = 0 := by
      simpa only [hlinear, hb₀, hFuplane, hFuell, zero_mul, mul_zero, add_zero] using hu₀
    have hα : α = 0 := (mul_eq_zero.mp hαu).resolve_right hu.ne
    have hw₀ : height w₃ = 0 := calc
      height w₃ = ellH (F.symm w₃) := by
        rw [hHvalue, F.apply_symm_apply]
      _ = 0 := by rw [hlinear, hα, hb₀, hFwplane]; ring
    exact hw₃h.ne' hw₀
  let X := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let Z := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let L := (Z.prod ellH).prod X
  let eL : C3 ≃ₗ[ℝ] C3 :=
    { L with
      invFun := fun x => ((x.2, (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)
      left_inv := by
        intro x
        change ((x.1.1, (ellH x - α * x.1.1 - γ * x.2) / β), x.2) = x
        rw [hlinear]
        ext <;> dsimp
        field_simp [hβ]
        ring
      right_inv := by
        intro x
        change ((x.1.1, ellH ((x.2,
          (x.1.2 - α * x.2 - γ * x.1.1) / β), x.1.1)), x.2) = x
        rw [hlinear]
        ext <;> dsimp
        field_simp [hβ]
        ring }
  let A := F.symm.trans eL.toAffineEquiv.toContinuousAffineEquiv
  have hAzero : A z = 0 := by
    change eL (F.symm z) = 0
    rw [← hFzero, F.symm_apply_apply, map_zero]
  have hAplane (x : V3) : (A x).1.1 = 0 ↔ x ∈ plane := by
    change (F.symm x).2 = 0 ↔ x ∈ plane
    simpa only [F.apply_symm_apply] using (hFplane (F.symm x)).symm
  have hAheight (x : V3) : (A x).1.2 = height x := by
    change ellH (F.symm x) = height x
    rw [hHvalue, F.apply_symm_apply]
  have hAell (x : V3) : (A x).2 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (hFell (F.symm x)).symm
  have hAu : A u = ((0, 0), ell u) :=
    Prod.ext (Prod.ext ((hAplane u).mpr huplane) ((hAheight u).trans huh)) (hAell u)
  have hAv : A v = ((0, 0), ell v) :=
    Prod.ext (Prod.ext ((hAplane v).mpr hvplane) ((hAheight v).trans hvh)) (hAell v)
  have hAw : A w₃ = ((0, height w₃), ell w₃) :=
    Prod.ext (Prod.ext ((hAplane w₃).mpr hwplane) (hAheight w₃)) (hAell w₃)
  have hAhull : A '' convexHull ℝ (face : Set V3) =
      convexHull ℝ ({((0, 0), ell u), ((0, 0), ell v),
        ((0, height w₃), ell w₃)} : Set C3) := by
    change A.toAffineEquiv.toAffineMap '' convexHull ℝ (face : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face : Set V3)) = _
    rw [← hw₃face, heuv]
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq,
      image_singleton, hAu, hAv, hAw]
    congr 1
    ext x
    simp [or_comm, or_assoc]
  have hwout : ((0, height w₃) : ℝ × ℝ) ≠ 0 := by
    intro heq
    exact hw₃h.ne' (congrArg Prod.snd heq)
  obtain ⟨N, hN, hzeroN, htriangle⟩ := exists_open_vertical_triangle_germ hwout hu hv (ell w₃)
  let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  have hzO : z ∈ O := ⟨hzJ, hJQ (interior_subset hzJ), hzW⟩
  obtain ⟨V, hV, hzV, hVO, hBface⟩ := hgerm O hO hzO
  let N₀ := V ∩ A ⁻¹' N
  have hN₀ : IsOpen N₀ := hV.inter (hN.preimage A.continuous)
  have hzN₀ : z ∈ N₀ := ⟨hzV, by change A z ∈ N; rw [hAzero]; exact hzeroN⟩
  have hlocal (x : V3) (hx : x ∈ N₀) :
      x ∈ B.space ↔ 0 ≤ height x ∧ (A x).1.1 = 0 := by
    rw [hBface x hx.1, ← A.injective.mem_set_image, hAhull]
    change A x ∈ convexHull ℝ ({(0, ell u), (0, ell v),
      ((0, height w₃), ell w₃)} : Set C3) ↔ _
    rw [htriangle _ hx.2]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hf := congrArg Prod.fst heq
      have hs := congrArg Prod.snd heq
      refine ⟨?_, ?_⟩
      · rw [← hAheight x, hs]
        exact mul_nonneg hu hw₃h.le
      · simpa using hf
    · rintro ⟨hh, hx0⟩
      refine ⟨height x / height w₃, div_nonneg hh hw₃h.le, ?_⟩
      apply Prod.ext
      · simpa using hx0
      · change (A x).1.2 = height x / height w₃ * height w₃
        rw [hAheight, div_mul_cancel₀ _ hw₃h.ne']
  let perm : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.2, x.1.1), x.1.2)
      invFun := fun x => ((x.1.2, x.2), x.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let coord := (A.trans perm.toAffineEquiv.toContinuousAffineEquiv).trans
    c.symm.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv
  let T := Q.trans (coord.toHomeomorph.toOpenPartialHomeomorph.restrOpen N₀ hN₀)
  have hzT : Q.symm z ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hzJ)), mem_univ _, ?_⟩
    change Q (Q.symm z) ∈ N₀
    rw [Q.right_inv (hJQ (interior_subset hzJ))]
    exact hzN₀
  have hvalue (y : s.Carrier) : c (T y) = ((ell (Q y), (A (Q y)).1.1), height (Q y)) := by
    change c (c.symm (perm (A (Q y)))) = _
    rw [c.apply_symm_apply]
    change (((A (Q y)).2, (A (Q y)).1.1), (A (Q y)).1.2) = _
    rw [hAell, hAheight]
  have hsource (y : s.Carrier) (hy : y ∈ T.source) : y ∈ W ∩ Q.source := by
    have hxO := (hVO hy.2.2.1).1
    have hyW := hxO.2.2
    change Q.symm (Q y) ∈ W at hyW
    rw [Q.left_inv hy.1] at hyW
    exact ⟨hyW, hy.1⟩
  have hTPL (k : s.Index) : (s.charts k).symm.trans T ∈ piecewiseAffineGroupoid V3 := by
    apply (mem_piecewiseAffineGroupoid_iff_forward _).mpr
    exact ((locallyPiecewiseAffineOn_affine coord.toContinuousAffineMap isOpen_univ).comp
      (hQPL k).1).mono ((s.charts k).symm.trans T).open_source
        (fun x hx => ⟨⟨hx.1, hx.2.1⟩, mem_univ _⟩)
  refine ⟨T, hzT, ?_, hsource, hTPL, ?_, ?_, ?_, ?_, ?_⟩
  · change c.symm (perm (A (Q (Q.symm z)))) = 0
    rw [Q.right_inv (hJQ (interior_subset hzJ)), hAzero, map_zero, map_zero]
  · ext x
    constructor
    · intro hx
      rcases w.whole_preimage.subset ((hQW hx.1).2) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun hx => hx.elim And.right And.right
  · intro y hy
    rw [hvalue]
    exact hregion y hy.1
  · intro y hy
    rw [hvalue]
    exact hfront y hy.1
  · intro y hy
    rw [hvalue]
    exact hnewplane y hy.1
  · intro y hy
    have hyJ := interior_subset (hVO hy.2.2.1).2
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ B.space := by
      rw [hBs]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.right_eq x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.right_eq x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : p x ∈ Q.source := by
          have h : w.right x ∈ Q.source := hxT.2
          rw [congrFun w.right_eq x] at h
          exact h
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.right_eq x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact hlocal (Q y) hy.2.2


/-- The original boundary-chart conclusion, retaining its unchanged public shape. -/
theorem OriginalGeneralPositionData.exists_boundary_crossed_charts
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
  dsimp only
  intro a b hab haRim hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, hQPL, hbranches, hwhole, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath,
    hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi, hqD, hqrim, hvertices, hcross,
    _history, _hregion, _holdplane, _hnewplane, _hbad, relation⟩ :=
    OriginalGeneralPositionData.exists_boundary_crossed_charts_with_history step he hF hopen old
      data a b hab haRim hpair U hU haU ε hε
  exact ⟨w, c, Q, J, C₀, B, K, q, H, G, new, eta, ha, hb, haQ, hQzero,
    hQU, hJ, hJQ, hQPL, hbranches, hwhole, hG, hGinv, hGzero, hformula,
    hGout, hGprotected, hGleft, hGregion, hGPL, hnewmap, hpath,
    hB, hK, hKB, hBs, hKs, hKzero, hqB, hqi, hqD, hqrim, hvertices, hcross, relation⟩

end Geometry.OriginalPLTower
end
