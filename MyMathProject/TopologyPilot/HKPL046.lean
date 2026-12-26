-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL043
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL045

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripCutSides
section
set_option maxHeartbeats 1200000
/-!
# Opposite sides of a strip center cut

Connected half strips avoid the center arc and therefore lie on cut sides.
They cannot both lie on one side: in that side's finite PL planar model,
the interior of the whole strip would contain a point of the side's rim.
The original center and both closed endpoint edges are retained. This is
the side-incidence argument of Dehn039, section 3; see Hatcher, pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

private theorem nested_disk_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D R A Q : Set E} (hD : IsFinitePLBallPair P2 D R)
    (hA : IsFinitePLBallPair P2 A Q) (hDA : D ⊆ A) : D ∩ Q ⊆ R := by
  obtain ⟨_, B, _, _, _, H, hH, hHQ⟩ := hA
  obtain ⟨f, hf, hHf⟩ := hH
  have hfi : InjOn f A := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))))
  have himage := hD.image_of_subset hf hDA hfi
  have himageB : f '' D ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hHf ⟨x, hDA hx⟩]
    exact (H ⟨x, hDA hx⟩).property
  intro x hx
  by_contra hxR
  have hxnot : f x ∉ f '' R := by
    rintro ⟨y, hy, hyx⟩
    exact hxR ((hfi (hDA (hD.1 hy)) (hDA hx.1) hyx) ▸ hy)
  have hxint : f x ∈ interior B := interior_mono himageB
    ((himage.interior_eq_sdiff_of_finrank_eq rfl).superset
      ⟨mem_image_of_mem f hx.1, hxnot⟩)
  have hxfront := (hHQ ⟨x, hDA hx.1⟩).mp hx.2
  rw [hHf] at hxfront
  exact hxfront.2 hxint

private theorem strip_not_contained_in_center_boundary_disk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A Q : Set E} (hA : IsFinitePLBallPair P2 A Q) (c : P2 → E)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcenter : c '' arm 0 ⊆ Q) : ¬ c '' source ⊆ A := by
  intro hsub
  have hstrip : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  have himage := hstrip.image hcPL hci
  have hx : ((1 / 2, 0) : P2) ∈ source := by norm_num [source]
  have hxcenter : ((1 / 2, 0) : P2) ∈ arm 0 := by norm_num [arm]
  have hxr := nested_disk_boundary himage hA hsub
    ⟨mem_image_of_mem c hx, hcenter (mem_image_of_mem c hxcenter)⟩
  obtain ⟨y, hy, heq⟩ := hxr
  have hyx := hci (hstrip.1 hy) hx heq
  rw [hyx] at hy
  norm_num [stripRim] at hy

/-- The two closed halves of an embedded old strip occupy opposite sides
of its center cut. All side placement follows from the actual disk pairs,
their exact common center arc, and the old strip embedding. -/
theorem strip_halves_on_opposite_cut_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B QA QB : Set E}
    (hA : IsFinitePLBallPair P2 A QA) (hB : IsFinitePLBallPair P2 B QB)
    (c : P2 → E) (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcAB : c '' source ⊆ A ∪ B) (hinter : A ∩ B = c '' arm 0)
    (hcenterA : c '' arm 0 ⊆ QA) (hcenterB : c '' arm 0 ⊆ QB) :
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ A ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ B) ∨
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ B ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ A) := by
  let L := Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0
  let U := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hLS : L ⊆ source := fun _ hx => ⟨hx.1, hx.2.1, le_trans hx.2.2.le (by norm_num)⟩
  have hUS : U ⊆ source := fun _ hx => ⟨hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2⟩
  have hcenterS : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by change x.2 = 0 at hx0; rw [hx0]; norm_num⟩
  have hLdisj : Disjoint (c '' L) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (hcenterS hy) (hLS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_lt hx.2.2) hx0
  have hUdisj : Disjoint (c '' U) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (hcenterS hy) (hUS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_gt hx.2.1) hx0
  have hLside := isPreconnected_subset_one_cut_piece
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ico (-1 : ℝ) 0)).isPreconnected.image
      c (hcPL.continuousOn.mono hLS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hLS).trans hcAB) hinter hLdisj
  have hUside := isPreconnected_subset_one_cut_piece
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ioc (0 : ℝ) 1)).isPreconnected.image
      c (hcPL.continuousOn.mono hUS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hUS).trans hcAB) hinter hUdisj
  have hwhole {T : Set E} (hL : c '' L ⊆ T) (hU : c '' U ⊆ T)
      (hC : c '' arm 0 ⊆ T) : c '' source ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases lt_trichotomy x.2 0 with hneg | hzero | hpos
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have hLclosed {T : Set E} (hL : c '' L ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.2.eq_or_lt with hzero | hneg
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
  have hUclosed {T : Set E} (hU : c '' U ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.1.eq_or_lt with hzero | hpos
    · exact hC ⟨x, ⟨hx.1, hzero.symm⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have hCA := hcenterA.trans hA.1
  have hCB := hcenterB.trans hB.1
  rcases hLside with hLA | hLB <;> rcases hUside with hUA | hUB
  · exact False.elim (strip_not_contained_in_center_boundary_disk hA c hcPL hci
      hcenterA (hwhole hLA hUA hCA))
  · exact Or.inl ⟨hLclosed hLA hCA, hUclosed hUB hCB⟩
  · exact Or.inr ⟨hLclosed hLB hCB, hUclosed hUA hCA⟩
  · exact False.elim (strip_not_contained_in_center_boundary_disk hB c hcPL hci
      hcenterB (hwhole hLB hUB hCB))

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripCutDecomposition
section
set_option maxHeartbeats 1200000
/-!
# Source cuts with the two middle-facing strip signs

Cut the original source at both strip centers. The entire second strip
lies on the first cut's middle side. The first strip's half on that side
avoids the second center and meets the first center, so it lies in the
middle disk after the second cut. Opposite-side placement then chooses
both transverse signs from the original maps. See Dehn039, section 3,
and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- Construct the three center-cut disks and choose both middle-facing
signs from the two original strip embeddings. Both opposite half-strips
lie in their corresponding outer disks. -/
theorem exists_strip_cut_decomposition
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q) (c0 c1 : P2 → E)
    (hc0PL : FinitePiecewiseAffineOn c0 source)
    (hc1PL : FinitePiecewiseAffineOn c1 source)
    (hc0i : InjOn c0 source) (hc1i : InjOn c1 source)
    (hc0S : MapsTo c0 source S) (hc1S : MapsTo c1 source S)
    (hc0Q : ∀ x ∈ source, c0 x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hc1Q : ∀ x ∈ source, c1 x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hdisj : Disjoint (c0 '' source) (c1 '' source)) :
    let W := c0 '' arm 0
    let Z := c1 '' arm 0
    ∃ (A M C : Set E) (s0 s1 : Bool),
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ W) ∧
      IsFinitePLBallPair P2 M (((M ∩ Q) ∪ W) ∪ Z) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C ∧
      c0 '' halfSource s0 ⊆ M ∧ c0 '' halfSource (!s0) ⊆ A ∧
      c1 '' halfSource s1 ⊆ M ∧ c1 '' halfSource (!s1) ⊆ C := by
  have hcenterS : arm 0 ⊆ source :=
    (arm_zero_subset_halfSource false).trans (halfSource_subset_source false)
  have hzeroCenter : ((0, 0) : P2) ∈ arm 0 := by norm_num [arm]
  have hzeroSource := hcenterS hzeroCenter
  obtain ⟨hW, ha, hb, hab, hproperW⟩ :=
    strip_center_is_proper_arc c0 hc0PL hc0i hc0S hc0Q
  obtain ⟨hZ, hc, hd, hcd, hproperZ⟩ :=
    strip_center_is_proper_arc c1 hc1PL hc1i hc1S hc1Q
  have hcenters : Disjoint (c0 '' arm 0) (c1 '' arm 0) :=
    hdisj.mono (image_mono hcenterS) (image_mono hcenterS)
  obtain ⟨A, M, C, hA, hM, hC, hcover, hAM, hMC, hAC, hB⟩ :=
    exists_two_proper_arc_cuts_with_union hS hW hZ ha hb hc hd hab hcd
      hcenters hproperW hproperZ
  have hAB : A ∩ (M ∪ C) = c0 '' arm 0 := by
    rw [inter_union_distrib_left, hAM, hAC.inter_eq, union_empty]
  have hcover' : A ∪ (M ∪ C) = S := by rwa [← union_assoc]
  have h0cover : c0 '' source ⊆ A ∪ (M ∪ C) := by
    rw [hcover']
    exact image_subset_iff.mpr hc0S
  have h1cover : c1 '' source ⊆ A ∪ (M ∪ C) := by
    rw [hcover']
    exact image_subset_iff.mpr hc1S
  obtain h0sides := strip_halves_on_opposite_cut_sides hA hB c0 hc0PL hc0i
    h0cover hAB subset_union_right subset_union_right
  obtain ⟨s0, h0middleSide, h0outer⟩ : ∃ s0 : Bool,
      c0 '' halfSource s0 ⊆ M ∪ C ∧ c0 '' halfSource (!s0) ⊆ A := by
    rcases h0sides with ⟨hL, hU⟩ | ⟨hL, hU⟩
    · exact ⟨true, hU, hL⟩
    · exact ⟨false, hL, hU⟩
  have hstrip : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  have h1B : c1 '' source ⊆ M ∪ C := by
    have h1connected := hstrip.isConnected.isPreconnected.image c1 hc1PL.continuousOn
    rcases isPreconnected_subset_one_cut_piece h1connected hA.isCompact.isClosed
        hB.isCompact.isClosed h1cover hAB
        (hdisj.symm.mono Subset.rfl (image_mono hcenterS)) with h1A | h1B
    · have hxZ : c1 (0, 0) ∈ c1 '' arm 0 := mem_image_of_mem c1 hzeroCenter
      have hxM : c1 (0, 0) ∈ M := (hMC.symm.subset hxZ).1
      have hxW := hAM.subset ⟨h1A (mem_image_of_mem c1 hzeroSource), hxM⟩
      exact False.elim (Set.disjoint_left.mp hcenters hxW hxZ)
    · exact h1B
  obtain h1sides := strip_halves_on_opposite_cut_sides hM hC c1 hc1PL hc1i
    h1B hMC subset_union_right subset_union_right
  obtain ⟨s1, h1middle, h1outer⟩ : ∃ s1 : Bool,
      c1 '' halfSource s1 ⊆ M ∧ c1 '' halfSource (!s1) ⊆ C := by
    rcases h1sides with ⟨hL, hU⟩ | ⟨hL, hU⟩
    · exact ⟨false, hL, hU⟩
    · exact ⟨true, hU, hL⟩
  have h0middle : c0 '' halfSource s0 ⊆ M := by
    have hhalfConnected : IsPreconnected (halfSource s0) := by
      cases s0
      · exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 0)).isPreconnected
      · exact ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected
    have hconnected := hhalfConnected.image c0
      (hc0PL.continuousOn.mono (halfSource_subset_source s0))
    rcases isPreconnected_subset_one_cut_piece hconnected hM.isCompact.isClosed
        hC.isCompact.isClosed h0middleSide hMC
        (hdisj.mono (image_mono (halfSource_subset_source s0))
          (image_mono hcenterS)) with h0M | h0C
    · exact h0M
    · have hxW := mem_image_of_mem c0 hzeroCenter
      have hxA := (hAM.symm.subset hxW).1
      have hxC := h0C (mem_image_of_mem c0 (arm_zero_subset_halfSource s0 hzeroCenter))
      exact False.elim (Set.disjoint_left.mp hAC hxA hxC)
  exact ⟨A, M, C, s0, s1, hA, hM, hC, hcover, hAM, hMC, hAC,
    h0middle, h0outer, h1middle, h1outer⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.TwoAttachedDiskComplements
section
set_option maxHeartbeats 1200000
/-!
# The complement of two disjoint boundary-attached disks

Remove the first attached disk off its inner arm. Disjointness preserves
the second whole disk and its proper attaching arm. Removing it gives
the literal simultaneous complement, retaining both entire inner arms
and exactly the old boundary portion. This is the middle-disk trimming
in Dehn039, section 3; see Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- The literal complement of two disjoint attached disks is a finite PL
disk. Its full boundary is its old boundary portion and both retained
inner arms, and its contacts with the removed disks are exactly those arms. -/
theorem two_boundary_attached_disks_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : IsFinitePLBallPair (ℝ × ℝ) S Q)
    (D U W : Bool → Set E) (a b : Bool → E)
    (hD : ∀ i, IsFinitePLBallPair (ℝ × ℝ) (D i) (U i ∪ W i))
    (hDS : ∀ i, D i ⊆ S)
    (hU : ∀ i, IsFinitePLBallPair ℝ (U i) {a i, b i}) (hUQ : ∀ i, U i ⊆ Q)
    (hW : ∀ i, IsFinitePLBallPair ℝ (W i) {a i, b i}) (hab : ∀ i, a i ≠ b i)
    (hproper : ∀ i, W i \ {a i, b i} ⊆ S \ Q)
    (hdisj : Disjoint (D false) (D true)) :
    let C := S \ ((D false \ W false) ∪ (D true \ W true))
    IsFinitePLBallPair (ℝ × ℝ) C (((C ∩ Q) ∪ W false) ∪ W true) ∧
      (D false ∪ D true) ∪ C = S ∧ ∀ i, D i ∩ C = W i := by
  obtain ⟨V0, _, hQV0, _, hC0, hcover0, hinter0, _, hcontact0⟩ :=
    hS.exists_boundary_attached_disk_complement (hD false) (hDS false)
      (hU false) (hUQ false) (hW false) (hab false) (hproper false)
  let C0 := S \ (D false \ W false)
  have hWD (i : Bool) : W i ⊆ D i := subset_union_right.trans (hD i).1
  have hD1C0 : D true ⊆ C0 := by
    intro x hx
    exact ⟨hDS true hx, fun h => Set.disjoint_left.mp hdisj h.1 hx⟩
  have hU1Q0 : U true ⊆ W false ∪ V0 := by
    intro x hx
    exact Or.inr (hcontact0.subset ⟨hD1C0 ((hD true).1 (Or.inl hx)), hUQ true hx⟩)
  have hproper1 : W true \ {a true, b true} ⊆ C0 \ (W false ∪ V0) := by
    intro x hx
    refine ⟨hD1C0 (hWD true hx.1), ?_⟩
    rintro (hxW | hxV)
    · exact Set.disjoint_left.mp hdisj (hWD false hxW) (hWD true hx.1)
    · exact (hproper true hx).2 (hQV0.subset (Or.inr hxV))
  obtain ⟨V1, _, _, _, hC1, hcover1, hinter1, _, hcontact1⟩ :=
    hC0.exists_boundary_attached_disk_complement (hD true) hD1C0
      (hU true) hU1Q0 (hW true) (hab true) hproper1
  let C1 := C0 \ (D true \ W true)
  have hW0C1 : W false ⊆ C1 := by
    intro x hx
    exact ⟨hC0.1 (Or.inl hx), fun h => Set.disjoint_left.mp hdisj (hWD false hx) h.1⟩
  have hV1 : V1 = W false ∪ (C1 ∩ Q) := by
    rw [← hcontact1]
    ext x
    constructor
    · rintro ⟨hxC, hxW | hxV⟩
      · exact Or.inl hxW
      · exact Or.inr ⟨hxC, (hcontact0.symm.subset hxV).2⟩
    · rintro (hxW | ⟨hxC, hxQ⟩)
      · exact ⟨hW0C1 hxW, Or.inl hxW⟩
      · exact ⟨hxC, Or.inr (hcontact0.subset ⟨hxC.1, hxQ⟩)⟩
  have hC1full : IsFinitePLBallPair (ℝ × ℝ) C1 (((C1 ∩ Q) ∪ W false) ∪ W true) := by
    simpa only [hV1, union_assoc, union_left_comm, union_comm] using hC1
  have hD0contact : D false ∩ C1 = W false := by
    apply Subset.antisymm
    · exact fun x hx => hinter0.subset ⟨hx.1, hx.2.1⟩
    · exact fun x hx => ⟨hWD false hx, hW0C1 hx⟩
  have hcover : (D false ∪ D true) ∪ C1 = S := by
    rw [union_assoc, hcover1, hcover0]
  have hactual : C1 = S \ ((D false \ W false) ∪ (D true \ W true)) := by
    ext x
    change ((x ∈ S ∧ ¬ (x ∈ D false ∧ x ∉ W false)) ∧
      ¬ (x ∈ D true ∧ x ∉ W true)) ↔
      x ∈ S ∧ ¬ ((x ∈ D false ∧ x ∉ W false) ∨ (x ∈ D true ∧ x ∉ W true))
    tauto
  rw [← hactual]
  refine ⟨hC1full, hcover, ?_⟩
  intro i
  cases i with
  | false => exact hD0contact
  | true => exact hinter1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MiddleStripDiskComplement
section
set_option maxHeartbeats 1200000
/-!
# The middle exterior disk between two original strips

Construct both half-strip attaching intervals in the same middle cut disk.
The other center arc is disjoint from the whole strip, so adjoining it to
the old boundary leaves that strip's boundary preimage unchanged. Remove
both attached halves by the simultaneous complement theorem. Both center
arcs disappear and both whole far arms remain, giving the full original
exterior rim. See Dehn039, section 3, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- Construct the literal middle exterior disk from its two old embedded
half-strips. Its full boundary contains precisely the old rim portion and
the two far arms; the complete center arcs are removed. -/
theorem middle_strip_disk_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M QM Q : Set E} (hM : IsFinitePLBallPair P2 M QM)
    (c : Bool → P2 → E) (positive : Bool → Bool)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hhalfM : ∀ i, c i '' halfSource (positive i) ⊆ M)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hQM : QM = ((M ∩ Q) ∪ c false '' arm 0) ∪ c true '' arm 0) :
    let H := fun i => c i '' halfSource (positive i)
    let W := fun i => c i '' arm (farArmParameter (positive i))
    let C := M \ ((H false \ W false) ∪ (H true \ W true))
    IsFinitePLBallPair P2 C (((C ∩ Q) ∪ W false) ∪ W true) ∧
      (H false ∪ H true) ∪ C = M ∧
      (∀ i, H i ∩ C = W i) ∧
      (∀ i, IsFinitePLBallPair ℝ (W i)
        {c i (0, farArmParameter (positive i)), c i (1, farArmParameter (positive i))}) ∧
      Disjoint C ((c false '' arm 0) ∪ (c true '' arm 0)) := by
  let H := fun i => c i '' halfSource (positive i)
  let W := fun i => c i '' arm (farArmParameter (positive i))
  let C := M \ ((H false \ W false) ∪ (H true \ W true))
  have hcenterS : arm 0 ⊆ source :=
    (arm_zero_subset_halfSource false).trans (halfSource_subset_source false)
  have hcenterM (i : Bool) : c i '' arm 0 ⊆ M :=
    (image_mono (arm_zero_subset_halfSource (positive i))).trans (hhalfM i)
  have hdisjOther (i : Bool) : Disjoint (c i '' source) (c (!i) '' source) := by
    cases i
    · exact hdisj
    · exact hdisj.symm
  have hQaug (i : Bool) (x : P2) (hx : x ∈ source) :
      c i x ∈ Q ∪ c (!i) '' arm 0 ↔ x.1 = 0 ∨ x.1 = 1 := by
    constructor
    · rintro (hxQ | hxC)
      · exact (hcQ i x hx).mp hxQ
      · exact False.elim (Set.disjoint_left.mp (hdisjOther i)
          (mem_image_of_mem (c i) hx) ((image_mono hcenterS) hxC))
    · exact fun h => Or.inl ((hcQ i x hx).mpr h)
  have hQA (i : Bool) : QM = (M ∩ (Q ∪ c (!i) '' arm 0)) ∪ c i '' arm 0 := by
    rw [hQM]
    cases i <;> ext x <;>
      have h0 := hcenterM false (a := x) <;>
      have h1 := hcenterM true (a := x) <;>
      simp only [Bool.not_false, Bool.not_true, mem_union, mem_inter_iff] <;> tauto
  choose U hH hU hUQM hW hab hproper using fun i =>
    exists_half_strip_attaching_arc (c i) (positive i) (hcPL i) (hci i)
      (hQaug i) (hhalfM i) (hQA i)
  have hdisjH : Disjoint (H false) (H true) := hdisj.mono
    (image_mono (halfSource_subset_source (positive false)))
    (image_mono (halfSource_subset_source (positive true)))
  obtain ⟨hC, hcover, hcontact⟩ := two_boundary_attached_disks_complement hM H U W
    (fun i => c i (0, farArmParameter (positive i)))
    (fun i => c i (1, farArmParameter (positive i)))
    hH hhalfM hU hUQM hW hab hproper hdisjH
  have hcenterFar (i : Bool) : Disjoint (c i '' arm 0) (W i) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hyfar : y.2 = farArmParameter (positive i) := hy.2
    have hyS : y ∈ source := by
      refine ⟨hy.1, ?_⟩
      rw [hyfar]
      cases positive i <;> norm_num [farArmParameter]
    have heq := hci i hyS (hcenterS hx) hyx
    have hx0 : x.2 = 0 := hx.2
    exact farArmParameter_ne_zero (positive i)
      (hyfar.symm.trans ((congrArg Prod.snd heq).trans hx0))
  have hnoCenter (i : Bool) : Disjoint C (c i '' arm 0) := by
    apply Set.disjoint_left.mpr
    intro x hxC hxcenter
    have hxH : x ∈ H i := (image_mono (arm_zero_subset_halfSource (positive i))) hxcenter
    exact Set.disjoint_left.mp (hcenterFar i) hxcenter
      ((hcontact i).subset ⟨hxH, hxC⟩)
  have hCQ : C ∩ QM = C ∩ Q := by
    rw [hQM]
    ext x
    constructor
    · rintro ⟨hxC, (⟨_, hxQ⟩ | hx0) | hx1⟩
      · exact ⟨hxC, hxQ⟩
      · exact False.elim (Set.disjoint_left.mp (hnoCenter false) hxC hx0)
      · exact False.elim (Set.disjoint_left.mp (hnoCenter true) hxC hx1)
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inl (Or.inl ⟨hxC.1, hxQ⟩)⟩
  rw [hCQ] at hC
  refine ⟨hC, hcover, hcontact, hW, ?_⟩
  exact Set.disjoint_union_right.mpr ⟨hnoCenter false, hnoCenter true⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripExteriorDisks
section
set_option maxHeartbeats 1200000
/-!
# The three original exterior disks and all strip contacts

Choose the middle-facing signs by the source cuts, trim both outer disks
and the middle disk, and retain their literal old carriers. The three
exterior disks are pairwise disjoint. Along with the two whole strips they
cover the original source, meeting each strip exactly at its prescribed
far arms. See Dehn039, section 3, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

private theorem whole_strip_contact
    {E : Type*} {H K B A T Z F L : Set E}
    (hcover : H ∪ K = L) (hKB : K ⊆ B) (hTA : T ⊆ A)
    (hAB : A ∩ B = Z) (hTZ : Disjoint T Z) (hHT : H ∩ T = F) : L ∩ T = F := by
  apply Subset.antisymm
  · rintro x ⟨hxL, hxT⟩
    rcases hcover.symm.subset hxL with hxH | hxK
    · exact hHT.subset ⟨hxH, hxT⟩
    · exact False.elim (Set.disjoint_left.mp hTZ hxT (hAB.subset ⟨hTA hxT, hKB hxK⟩))
  · intro x hxF
    obtain ⟨hxH, hxT⟩ := hHT.symm.subset hxF
    exact ⟨hcover.subset (Or.inl hxH), hxT⟩

/-- Construct the three disjoint exterior source disks directly from
the two old finite PL strip embeddings. Their complete boundaries, whole
source cover, and every exterior-disk/strip intersection are explicit. -/
theorem exists_strip_exterior_disks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q) (c : Bool → P2 → E)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source)) :
    ∃ (A M C : Set E) (s0 s1 : Bool),
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ c false '' arm (farArmParameter (!s0))) ∧
      IsFinitePLBallPair P2 M
        (((M ∩ Q) ∪ c false '' arm (farArmParameter s0)) ∪
          c true '' arm (farArmParameter s1)) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ c true '' arm (farArmParameter (!s1))) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      (c false '' source) ∩ A = c false '' arm (farArmParameter (!s0)) ∧
      (c false '' source) ∩ M = c false '' arm (farArmParameter s0) ∧
      (c true '' source) ∩ M = c true '' arm (farArmParameter s1) ∧
      (c true '' source) ∩ C = c true '' arm (farArmParameter (!s1)) ∧
      Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) := by
  obtain ⟨A0, M0, C0, s0, s1, hA0, hM0, hC0, hcover0, hAM0, hMC0, hAC0,
      h0middle, h0outer, h1middle, h1outer⟩ :=
    exists_strip_cut_decomposition hS (c false) (c true) (hcPL false) (hcPL true)
      (hci false) (hci true) (hcS false) (hcS true) (hcQ false) (hcQ true) hdisj
  let positive : Bool → Bool := fun i => if i then s1 else s0
  let H := fun i => c i '' halfSource (positive i)
  let W := fun i => c i '' arm (farArmParameter (positive i))
  let L0 := c false '' halfSource (!s0)
  let L1 := c true '' halfSource (!s1)
  let F0 := c false '' arm (farArmParameter (!s0))
  let F1 := c true '' arm (farArmParameter (!s1))
  let A := A0 \ (L0 \ F0)
  let M := M0 \ ((H false \ W false) ∪ (H true \ W true))
  let C := C0 \ (L1 \ F1)
  obtain ⟨hA, hAcover, hAcontact, hAnoCenter, _⟩ :=
    half_strip_disk_complement hA0 (c false) (!s0) (hcPL false) (hci false)
      (hcQ false) h0outer rfl
  obtain ⟨hC, hCcover, hCcontact, hCnoCenter, _⟩ :=
    half_strip_disk_complement hC0 (c true) (!s1) (hcPL true) (hci true)
      (hcQ true) h1outer rfl
  have hhalfM (i : Bool) : c i '' halfSource (positive i) ⊆ M0 := by
    cases i
    · exact h0middle
    · exact h1middle
  obtain ⟨hM, hMcover, hMcontact, _, hMnoCenter⟩ :=
    middle_strip_disk_complement hM0 c positive hcPL hci hcQ hhalfM hdisj rfl
  have hAA0 : A ⊆ A0 := sdiff_subset
  have hMM0 : M ⊆ M0 := sdiff_subset
  have hCC0 : C ⊆ C0 := sdiff_subset
  have hMno0 : Disjoint M (c false '' arm 0) :=
    hMnoCenter.mono Subset.rfl subset_union_left
  have hMno1 : Disjoint M (c true '' arm 0) :=
    hMnoCenter.mono Subset.rfl subset_union_right
  have hAM : Disjoint A M := by
    apply Set.disjoint_left.mpr
    intro x hxA hxM
    exact Set.disjoint_left.mp hAnoCenter hxA (hAM0.subset ⟨hAA0 hxA, hMM0 hxM⟩)
  have hMC : Disjoint M C := by
    apply Set.disjoint_left.mpr
    intro x hxM hxC
    exact Set.disjoint_left.mp hCnoCenter hxC (hMC0.subset ⟨hMM0 hxM, hCC0 hxC⟩)
  have hAC : Disjoint A C := hAC0.mono hAA0 hCC0
  have hstrip0 : H false ∪ L0 = c false '' source := by
    change (c false '' halfSource s0) ∪ (c false '' halfSource (!s0)) = _
    rw [← image_union, halfSource_union]
  have hstrip1 : H true ∪ L1 = c true '' source := by
    change (c true '' halfSource s1) ∪ (c true '' halfSource (!s1)) = _
    rw [← image_union, halfSource_union]
  have hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S := by
    change L0 ∪ A = A0 at hAcover
    change (H false ∪ H true) ∪ M = M0 at hMcover
    change L1 ∪ C = C0 at hCcover
    rw [← hstrip0, ← hstrip1]
    calc
      _ = ((L0 ∪ A) ∪ ((H false ∪ H true) ∪ M)) ∪ (L1 ∪ C) := by ac_rfl
      _ = S := by rw [hAcover, hMcover, hCcover, hcover0]
  have h0A : (c false '' source) ∩ A = F0 :=
    whole_strip_contact (by rwa [union_comm]) h0middle hAA0 hAM0 hAnoCenter hAcontact
  have h0M : (c false '' source) ∩ M = W false :=
    whole_strip_contact hstrip0 h0outer hMM0 (by rwa [inter_comm]) hMno0 (hMcontact false)
  have h1M : (c true '' source) ∩ M = W true :=
    whole_strip_contact hstrip1 h1outer hMM0 hMC0 hMno1 (hMcontact true)
  have h1C : (c true '' source) ∩ C = F1 :=
    whole_strip_contact (by rwa [union_comm]) h1middle hCC0
      (by rwa [inter_comm]) hCnoCenter hCcontact
  have hAstrip1 : Disjoint A (c true '' source) := by
    apply Set.disjoint_left.mpr
    intro x hxA hxstrip
    rcases hstrip1.symm.subset hxstrip with hxH | hxL
    · exact Set.disjoint_left.mp hAnoCenter hxA (hAM0.subset ⟨hAA0 hxA, h1middle hxH⟩)
    · exact Set.disjoint_left.mp hAC0 (hAA0 hxA) (h1outer hxL)
  have hCstrip0 : Disjoint C (c false '' source) := by
    apply Set.disjoint_left.mpr
    intro x hxC hxstrip
    rcases hstrip0.symm.subset hxstrip with hxH | hxL
    · exact Set.disjoint_left.mp hCnoCenter hxC (hMC0.subset ⟨h0middle hxH, hCC0 hxC⟩)
    · exact Set.disjoint_left.mp hAC0 (h0outer hxL) (hCC0 hxC)
  exact ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hAstrip1, hCstrip0⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ThreeDiskChainMap
section
set_option maxHeartbeats 1200000
/-!
# Constructing a three-disk chain map

Attach the first two disks, transport the disjoint second arm of the
middle disk through its actual source identification, and attach the
third disk. Both whole-interval equations and the full final rim survive.
The target maps can retain double curves. This constructs the first
chain in Dehn039, section 6, and is also used for its longer second chain.
See Hatcher's double-arc surgery, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)

private theorem exists_interval_image_parameter
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S W : Set E} {T : Set F} {a b : E}
    (H : S ≃ₜ T) (hH : H.IsFinitePL)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.IsFinitePL)
    (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) :
    ∃ (V : Set F) (q : I01 ≃ₜ V),
      IsFinitePLBallPair ℝ V {(q (0 : unitInterval) : F), (q (1 : unitInterval) : F)} ∧
      q.IsFinitePL ∧
      (∀ t : I01, (q t : F) = H ⟨p t, hWS (p t).property⟩) ∧
      V = (fun x : S => (H x : F)) '' (Subtype.val ⁻¹' W) := by
  obtain ⟨f, hf, hval⟩ := hH
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    have hsub : (⟨x, hx⟩ : S) = ⟨y, hy⟩ :=
      H.injective (Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm)))
    exact congrArg (fun z : S => (z : E)) hsub
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : FinitePiecewiseAffineOn f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, hjval⟩ := hfW.exists_homeomorph_image (hinj.mono hWS)
  let q := p.trans j
  have hqval (t : I01) : (q t : F) = f (p t) := hjval (p t)
  have hball : IsFinitePLBallPair ℝ (f '' W)
      {(q (0 : unitInterval) : F), (q (1 : unitInterval) : F)} := by
    have h := hW.image hfW (hinj.mono hWS)
    rw [image_pair] at h
    simpa only [hqval, hp0, hp1] using h
  refine ⟨f '' W, q, hball, hp.trans hj, ?_, ?_⟩
  · intro t
    exact (hqval t).trans (hval ⟨p t, hWS (p t).property⟩).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩

/-- Construct two successive actual disk attachments. The second middle
arm is disjoint from the first; its entire parameter and membership in
the first output rim are derived, not supplied. The final map retains
all three source pieces and every target-set preimage, without any target
injectivity assumption. See Dehn039, sections 4--6. -/
theorem exists_three_disk_chain_map
    {E0 E1 E2 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S0 Q0 W0 : Set E0} {S1 Q1 L1 R1 : Set E1} {S2 Q2 W2 : Set E2}
    {a0 b0 : E0} {aL bL aR bR : E1} {a2 b2 : E2}
    (hS0 : IsFinitePLBallPair P2 S0 Q0) (hS1 : IsFinitePLBallPair P2 S1 Q1)
    (hS2 : IsFinitePLBallPair P2 S2 Q2)
    (hW0 : IsFinitePLBallPair ℝ W0 {a0, b0})
    (hL1 : IsFinitePLBallPair ℝ L1 {aL, bL})
    (hR1 : IsFinitePLBallPair ℝ R1 {aR, bR})
    (hW2 : IsFinitePLBallPair ℝ W2 {a2, b2})
    (hW0Q : W0 ⊆ Q0) (hL1Q : L1 ⊆ Q1) (hR1Q : R1 ⊆ Q1) (hW2Q : W2 ⊆ Q2)
    (hdisj : Disjoint L1 R1)
    (hab0 : a0 ≠ b0) (habL : aL ≠ bL) (hab2 : a2 ≠ b2)
    (p0 : I01 ≃ₜ W0) (pL : I01 ≃ₜ L1) (pR : I01 ≃ₜ R1) (p2 : I01 ≃ₜ W2)
    (hp0 : p0.IsFinitePL) (hpL : pL.IsFinitePL)
    (hpR : pR.IsFinitePL) (hp2 : p2.IsFinitePL)
    (hp00 : (p0 (0 : unitInterval) : E0) = a0)
    (hp01 : (p0 (1 : unitInterval) : E0) = b0)
    (hpL0 : (pL (0 : unitInterval) : E1) = aL)
    (hpL1 : (pL (1 : unitInterval) : E1) = bL)
    (hpR0 : (pR (0 : unitInterval) : E1) = aR)
    (hpR1 : (pR (1 : unitInterval) : E1) = bR)
    (hp20 : (p2 (0 : unitInterval) : E2) = a2)
    (hp21 : (p2 (1 : unitInterval) : E2) = b2)
    {f0 : E0 → X} {f1 : E1 → X} {f2 : E2 → X}
    (hf0 : PolyhedralPLInCharts e f0 S0) (hf1 : PolyhedralPLInCharts e f1 S1)
    (hf2 : PolyhedralPLInCharts e f2 S2)
    (hagreeL : ∀ t : I01, f0 (p0 t) = f1 (pL t))
    (hagreeR : ∀ t : I01, f1 (pR t) = f2 (p2 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (V D : Set P2) (B2 : Set E2)
      (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (q : I01 ≃ₜ V)
      (m : (TR ∪ TL : Set P2) ≃ₜ TR) (m2 : S2 ≃ₜ TL) (g : P2 → X),
      IsFinitePLBallPair ℝ B0 {a0, b0} ∧
      IsFinitePLBallPair ℝ B1 {aL, bL} ∧
      W0 ∪ B0 = Q0 ∧ W0 ∩ B0 = {a0, b0} ∧
      L1 ∪ B1 = Q1 ∧ L1 ∩ B1 = {aL, bL} ∧
      V = (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' R1) ∧
      q.IsFinitePL ∧
      (∀ t : I01, (q t : P2) = n1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩) ∧
      IsFinitePLBallPair ℝ D
        {(q (0 : unitInterval) : P2), (q (1 : unitInterval) : P2)} ∧
      IsFinitePLBallPair ℝ B2 {a2, b2} ∧
      V ∪ D = (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
        (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1) ∧
      V ∩ D = {(q (0 : unitInterval) : P2), (q (1 : unitInterval) : P2)} ∧
      W2 ∪ B2 = Q2 ∧ W2 ∩ B2 = {a2, b2} ∧
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ m.IsFinitePL ∧ m2.IsFinitePL ∧
      (∀ t : I01,
        (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) =
          n1 ⟨pL t, hS1.1 (hL1Q (pL t).property)⟩) ∧
      (∀ (t : I01) (z : (TR ∪ TL : Set P2)), (z : P2) = q t →
        (m z : P2) = m2 ⟨p2 t, hS2.1 (hW2Q (p2 t).property)⟩) ∧
      (∀ (x : S0) (y : S1), (n0 x : P2) = n1 y ↔
        ∃ t : I01, (x : E0) = p0 t ∧ (y : E1) = pL t) ∧
      (∀ (z : (TR ∪ TL : Set P2)) (y : S2), (m z : P2) = m2 y ↔
        ∃ t : I01, (z : P2) = q t ∧ (y : E2) = p2 t) ∧
      (∀ (x : S0) (y : S2),
        (m ⟨n0 x, Or.inl (n0 x).property⟩ : P2) ≠ m2 y) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (m ⟨n0 x, Or.inl (n0 x).property⟩) = f0 x) ∧
      (∀ x : S1, g (m ⟨n1 x, Or.inr (n1 x).property⟩) = f1 x) ∧
      (∀ x : S2, g (m2 x) = f2 x) ∧
      g '' (TR ∪ TL) = (f0 '' S0 ∪ f1 '' S1) ∪ f2 '' S2 ∧
      IsFinitePLBallPair P2 (TR ∪ TL)
        ((fun x : (TR ∪ TL : Set P2) => (m x : P2)) '' (Subtype.val ⁻¹' D) ∪
         (fun x : S2 => (m2 x : P2)) '' (Subtype.val ⁻¹' B2)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        ((fun x : S0 => (m ⟨n0 x, Or.inl (n0 x).property⟩ : P2)) ''
          {x : S0 | f0 x ∈ Z} ∪
         (fun x : S1 => (m ⟨n1 x, Or.inr (n1 x).property⟩ : P2)) ''
          {x : S1 | f1 x ∈ Z}) ∪
        (fun x : S2 => (m2 x : P2)) '' {x : S2 | f2 x ∈ Z} := by
  obtain ⟨B0, B1, n0, n1, p, g01, hB0, hB1, hW0B, hL1B, hW0Bi, hL1Bi,
      hn0, hn1, _, _, _, hnp0, hnp1, hg01, hkeep0, hkeep1, him01, hball01, hpre01⟩ :=
    exists_prescribed_interval_disk_map e hcompat hS0 hS1 hW0 hL1 hW0Q hL1Q
      hab0 habL p0 pL hp0 hpL hp00 hp01 hpL0 hpL1 hf0 hf1 hagreeL
  let Q01 := (fun x : S0 => (n0 x : P2)) '' (Subtype.val ⁻¹' B0) ∪
    (fun x : S1 => (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
  have hR1B : R1 ⊆ B1 := by
    intro x hx
    have hxQ : x ∈ L1 ∪ B1 := hL1B.symm.subset (hR1Q hx)
    exact hxQ.resolve_left (fun hxL => Set.disjoint_left.mp hdisj hxL hx)
  obtain ⟨V, q, hV, hq, hqval, hVeq⟩ :=
    exists_interval_image_parameter n1 hn1 hR1 (hR1Q.trans hS1.1) pR hpR hpR0 hpR1
  have hVQ : V ⊆ Q01 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hVeq.subset hy
    exact Or.inr ⟨x, hR1B hx, rfl⟩
  have hends : (q (0 : unitInterval) : P2) ≠ (q (1 : unitInterval) : P2) := by
    intro h
    have h01 := congrArg (fun t : unitInterval => (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have hagree (t : I01) : g01 (q t) = f2 (p2 t) := by
    rw [hqval]
    exact (hkeep1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩).trans (hagreeR t)
  obtain ⟨D, B2, m, m2, r, g, hD, hB2, hVD, hW2B, hVDi, hW2Bi,
      hm, hm2, _, _, _, hmr, hm2r, hg, hkeep01, hkeep2, him, hball, hpre⟩ :=
    exists_prescribed_interval_disk_map e hcompat hball01 hS2 hV hW2 hVQ hW2Q
      hends hab2 q p2 hq hp2 rfl rfl hp20 hp21 hg01 hf2 hagree
  have hfinal0 (x : S0) : g (m ⟨n0 x, Or.inl (n0 x).property⟩) = f0 x :=
    (hkeep01 ⟨n0 x, Or.inl (n0 x).property⟩).trans (hkeep0 x)
  have hfinal1 (x : S1) : g (m ⟨n1 x, Or.inr (n1 x).property⟩) = f1 x :=
    (hkeep01 ⟨n1 x, Or.inr (n1 x).property⟩).trans (hkeep1 x)
  refine ⟨B0, B1, V, D, B2, n0, n1, q, m, m2, g,
    hB0, hB1, hW0B, hW0Bi, hL1B, hL1Bi, hVeq, hq, hqval,
    hD, hB2, hVD, hVDi, hW2B, hW2Bi, hn0, hn1, hm, hm2,
    fun t => (hnp0 t).trans (hnp1 t).symm, ?_, ?_, ?_, ?_,
    hg, hfinal0, hfinal1, hkeep2,
    ?_, hball, ?_⟩
  · intro t z hz
    have hzeq : z = ⟨q t, hball01.1 (hVQ (q t).property)⟩ := Subtype.ext hz
    rw [hzeq]
    exact (hmr t).trans (hm2r t).symm
  · exact prescribed_interval_source_eq_iff (hW0Q.trans hS0.1)
      (hL1Q.trans hS1.1) n0 n1 p0 pL p hnp0 hnp1
  · exact prescribed_interval_source_eq_iff (hVQ.trans hball01.1)
      (hW2Q.trans hS2.1) m m2 q p2 r hmr hm2r
  · intro x y hxy
    obtain ⟨t, ht, _⟩ :=
      (prescribed_interval_source_eq_iff (hVQ.trans hball01.1)
        (hW2Q.trans hS2.1) m m2 q p2 r hmr hm2r _ y).mp hxy
    obtain ⟨s, _, hs⟩ :=
      (prescribed_interval_source_eq_iff (hW0Q.trans hS0.1)
        (hL1Q.trans hS1.1) n0 n1 p0 pL p hnp0 hnp1 x
        ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩).mp (ht.trans (hqval t))
    exact Set.disjoint_left.mp hdisj (hs.symm ▸ (pL s).property) (pR t).property
  · rwa [him01] at him
  · intro Z
    ext y
    constructor
    · intro hy
      rcases (hpre Z).subset hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases (hpre01 Z).subset ⟨x.property, hx⟩ with
          ⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩
        · refine Or.inl (Or.inl ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) => (m w : P2)) (Subtype.ext hzx)
        · refine Or.inl (Or.inr ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) => (m w : P2)) (Subtype.ext hzx)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (m ⟨n0 x, Or.inl (n0 x).property⟩).property, ?_⟩
        change g (m ⟨n0 x, Or.inl (n0 x).property⟩) ∈ Z
        rw [hfinal0]
        exact hx
      · refine ⟨Or.inl (m ⟨n1 x, Or.inr (n1 x).property⟩).property, ?_⟩
        change g (m ⟨n1 x, Or.inr (n1 x).property⟩) ∈ Z
        rw [hfinal1]
        exact hx
      · refine ⟨Or.inr (m2 x).property, ?_⟩
        change g (m2 x) ∈ Z
        rw [hkeep2]
        exact hx

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.UpperResolutionDiskMap
section
set_option maxHeartbeats 1200000
/-!
# The actual upper-strip resolution disk map

The two exterior disk maps attach to the explicit upper Dehn038 strip at
width one quarter. Both complete arm equations follow from the old tube
corner equations. Two actual source attachments construct the disk map,
its complete rim and all target preimages. This is the first chain in
Dehn039, section 6, and Hatcher, printed pp. 56--57. No global tube, component
count, or embedding of the resulting target map is inferred.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)

/-- Construct the first actual resolution map from the two old exterior
disks and their whole old tube-arm equations. The source is a disk with
the displayed entire rim; further target double curves are permitted.
See Dehn039, sections 5--6. -/
theorem exists_upper_resolution_disk_map
    {EA EC F X ι : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {SA QA WA : Set EA} {SC QC WC : Set EC} {aA bA : EA} {aC bC : EC}
    (hSA : IsFinitePLBallPair P2 SA QA) (hSC : IsFinitePLBallPair P2 SC QC)
    (hWA : IsFinitePLBallPair ℝ WA {aA, bA})
    (hWC : IsFinitePLBallPair ℝ WC {aC, bC})
    (hWAQ : WA ⊆ QA) (hWCQ : WC ⊆ QC) (habA : aA ≠ bA) (habC : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pC : I01 ≃ₜ WC) (hpA : pA.IsFinitePL) (hpC : pC.IsFinitePL)
    (hpA0 : (pA (0 : unitInterval) : EA) = aA)
    (hpA1 : (pA (1 : unitInterval) : EA) = bA)
    (hpC0 : (pC (0 : unitInterval) : EC) = aC)
    (hpC1 : (pC (1 : unitInterval) : EC) = bC)
    {fA : EA → X} {fC : EC → X} {τ : C3 → X}
    (hfA : PolyhedralPLInCharts e fA SA) (hfC : PolyhedralPLInCharts e fC SC)
    (hτ : PolyhedralPLInCharts e τ tube)
    (hleft : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hright : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3)) :
    ∃ (D : Set P2) (BC : Set EC) (nA : SA ≃ₜ TR) (nS : source ≃ₜ TL)
      (m : (TR ∪ TL : Set P2) ≃ₜ TR) (mC : SC ≃ₜ TL) (g : P2 → X),
      nA.IsFinitePL ∧ nS.IsFinitePL ∧ m.IsFinitePL ∧ mC.IsFinitePL ∧
      IsFinitePLBallPair ℝ BC {aC, bC} ∧ WC ∪ BC = QC ∧ WC ∩ BC = {aC, bC} ∧
      (∀ t : I01,
        (m ⟨nA ⟨pA t, hSA.1 (hWAQ (pA t).property)⟩,
          Or.inl (nA ⟨pA t, hSA.1 (hWAQ (pA t).property)⟩).property⟩ : P2) =
        m ⟨nS ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩,
          Or.inr (nS ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩).property⟩) ∧
      (∀ t : I01,
        (m ⟨nS ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩,
          Or.inr (nS ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩).property⟩ : P2) =
        mC ⟨pC t, hSC.1 (hWCQ (pC t).property)⟩) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : SA, g (m ⟨nA x, Or.inl (nA x).property⟩) = fA x) ∧
      (∀ x : source, g (m ⟨nS x, Or.inr (nS x).property⟩) = τ (strip (1 / 4) true x)) ∧
      (∀ x : SC, g (mC x) = fC x) ∧
      g '' (TR ∪ TL) = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      IsFinitePLBallPair P2 (TR ∪ TL)
        ((fun x : (TR ∪ TL : Set P2) => (m x : P2)) '' (Subtype.val ⁻¹' D) ∪
         (fun x : SC => (mC x : P2)) '' (Subtype.val ⁻¹' BC)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        ((fun x : SA => (m ⟨nA x, Or.inl (nA x).property⟩ : P2)) ''
          {x : SA | fA x ∈ Z} ∪
         (fun x : source => (m ⟨nS x, Or.inr (nS x).property⟩ : P2)) ''
          {x : source | τ (strip (1 / 4) true x) ∈ Z}) ∪
        (fun x : SC => (mC x : P2)) '' {x : SC | fC x ∈ Z} := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hL, pL, hpL, hpLval⟩ := exists_arm_parameter (-1)
  obtain ⟨hR, pR, hpR, hpRval⟩ := exists_arm_parameter 1
  have hLQ : arm (-1) ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hRQ : arm 1 ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisj : Disjoint (arm (-1)) (arm 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hneg : x.2 = -1 := hx.2
    have hpos : x.2 = 1 := hy.2
    linarith
  have hends : ((0, -1) : P2) ≠ (1, -1) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have hs := (finitePiecewiseAffineOn_maps (1 / 4) true).1
  have hsCopy := hs
  obtain ⟨K, hK, hKs, _⟩ := hsCopy
  have hfS : PolyhedralPLInCharts e (τ ∘ strip (1 / 4) true) source := by
    have hreg : FinitePiecewiseAffineOn (strip (1 / 4) true) K.space := by
      simpa only [hKs] using hs
    have hmap : MapsTo (strip (1 / 4) true) K.space tube := by
      simpa only [hKs] using (mapsTo_tube hb.le true).1
    simpa only [hKs] using hτ.comp_finitePiecewiseAffineOn K hK hreg hmap
  have hagreeL (t : I01) : fA (pA t) = (τ ∘ strip (1 / 4) true) (pL t) := by
    change fA (pA t) = τ (strip (1 / 4) true (pL t))
    rw [hpLval, (arm_endpoints hb (t : ℝ)).1]
    exact hleft t
  have hagreeR (t : I01) : (τ ∘ strip (1 / 4) true) (pR t) = fC (pC t) := by
    change τ (strip (1 / 4) true (pR t)) = fC (pC t)
    rw [hpRval, (arm_endpoints hb (t : ℝ)).2.1]
    exact (hright t).symm
  obtain ⟨_, _, V, D, BC, nA, nS, q, m, mC, g,
      _, _, _, _, _, _, _, _, hqval, _, hBC, _, _, hWCB, hWCBi,
      hnA, hnS, hm, hmC, hseamL, hseamR, _, _, _, hg, hgA, hgS, hgC, him, hball, hpre⟩ :=
    exists_three_disk_chain_map e hcompat hSA hrect hSC hWA hL hR hWC
      hWAQ hLQ hRQ hWCQ hdisj habA hends habC pA pL pR pC hpA hpL hpR hpC
      hpA0 hpA1 (hpLval 0) (hpLval 1) (hpRval 0) (hpRval 1) hpC0 hpC1
      hfA hfS hfC hagreeL hagreeR
  have hparamL (t : I01) :
      (⟨pL t, hrect.1 (hLQ (pL t).property)⟩ : source) =
        ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (hpLval t)
  have hparamR (t : I01) :
      (⟨pR t, hrect.1 (hRQ (pR t).property)⟩ : source) =
        ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (hpRval t)
  refine ⟨D, BC, nA, nS, m, mC, g, hnA, hnS, hm, hmC, hBC, hWCB, hWCBi,
    ?_, ?_, hg, hgA, hgS, hgC, ?_, hball, hpre⟩
  · intro t
    have h := hseamL t
    rw [hparamL] at h
    exact congrArg (fun z : (TR ∪ TL : Set P2) => (m z : P2)) (Subtype.ext h)
  · intro t
    apply hseamR t
    exact ((hqval t).trans (congrArg (fun z : source => (nS z : P2)) (hparamR t))).symm
  · simpa only [image_image, Function.comp_def] using him

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.AlternateResolutionDiskMap
section
set_option maxHeartbeats 1200000
/-!
# The five-piece alternate resolution disk

Construct the chain consisting of the first exterior disk, the left resolution
strip, the middle disk, the right resolution strip, and the last exterior disk.
The unused middle arm is transported through the first two attachments before
the last two attachments are made. All four entire arm identifications and all
five target maps survive. See Dehn039, section 6, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

private theorem transport_arm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S W : Set E} {a b : E} (n : S ≃ₜ TL) (hn : n.IsFinitePL)
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.IsFinitePL)
    (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) :
    ∃ (V : Set P2) (q : I01 ≃ₜ V),
      IsFinitePLBallPair ℝ V {(q 0 : P2), (q 1 : P2)} ∧ q.IsFinitePL ∧
      (∀ t : I01, (q t : P2) = n ⟨p t, hWS (p t).property⟩) ∧
      V = (fun x : S ↦ (n x : P2)) '' (Subtype.val ⁻¹' W) := by
  obtain ⟨f, hf, hval⟩ := hn
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (n.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : FinitePiecewiseAffineOn f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, hjval⟩ := hfW.exists_homeomorph_image (hinj.mono hWS)
  let q := p.trans j
  have hqval (t : I01) : (q t : P2) = f (p t) := hjval (p t)
  refine ⟨f '' W, q, ?_, hp.trans hj, ?_, ?_⟩
  · have h := hW.image hfW (hinj.mono hWS)
    rw [image_pair] at h
    simpa only [hqval, hp0, hp1] using h
  · intro t
    exact (hqval t).trans (hval ⟨p t, hWS (p t).property⟩).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩

/-- Four actual attachments construct the alternate resolution from the
three exterior pieces and their old tube-arm values. The middle disk's
second arm remains in the first output rim by disjointness; its transported
parameter is constructed before the next attachment. This is an intermediate
map construction, without an assertion of target injectivity or surgery counts.
See Dehn039, section 6. -/
theorem exists_alternate_resolution_disk_map
    {EA EM EC F X ι : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {SA QA WA : Set EA} {SM QM LM RM : Set EM} {SC QC WC : Set EC}
    {aA bA : EA} {aL bL aR bR : EM} {aC bC : EC}
    (hSA : IsFinitePLBallPair P2 SA QA) (hSM : IsFinitePLBallPair P2 SM QM)
    (hSC : IsFinitePLBallPair P2 SC QC)
    (hWA : IsFinitePLBallPair ℝ WA {aA, bA})
    (hLM : IsFinitePLBallPair ℝ LM {aL, bL})
    (hRM : IsFinitePLBallPair ℝ RM {aR, bR})
    (hWC : IsFinitePLBallPair ℝ WC {aC, bC})
    (hWAQ : WA ⊆ QA) (hLMQ : LM ⊆ QM) (hRMQ : RM ⊆ QM) (hWCQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (habA : aA ≠ bA) (habL : aL ≠ bL) (habC : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.IsFinitePL) (hpL : pL.IsFinitePL)
    (hpR : pR.IsFinitePL) (hpC : pC.IsFinitePL)
    (hpA0 : (pA (0 : unitInterval) : EA) = aA)
    (hpA1 : (pA (1 : unitInterval) : EA) = bA)
    (hpL0 : (pL (0 : unitInterval) : EM) = aL)
    (hpL1 : (pL (1 : unitInterval) : EM) = bL)
    (hpR0 : (pR (0 : unitInterval) : EM) = aR)
    (hpR1 : (pR (1 : unitInterval) : EM) = bR)
    (hpC0 : (pC (0 : unitInterval) : EC) = aC)
    (hpC1 : (pC (1 : unitInterval) : EC) = bC)
    {fA : EA → X} {fM : EM → X} {fC : EC → X} {τ : C3 → X}
    (hfA : PolyhedralPLInCharts e fA SA) (hfM : PolyhedralPLInCharts e fM SM)
    (hfC : PolyhedralPLInCharts e fC SC) (hτ : PolyhedralPLInCharts e τ tube)
    (hA : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hL : ∀ t : I01, fM (pL t) = τ (((-1, -1), (t : ℝ)) : C3))
    (hR : ∀ t : I01, fM (pR t) = τ (((1, -1), (t : ℝ)) : C3))
    (hC : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3)) :
    ∃ (D : Set P2) (BC : Set EC)
      (nA : SA ≃ₜ TR) (nL : source ≃ₜ TL) (mL : T ≃ₜ TR) (nM : SM ≃ₜ TL)
      (nAML : T ≃ₜ TR) (nR : source ≃ₜ TL) (mR : T ≃ₜ TR) (nC : SC ≃ₜ TL)
      (g : P2 → X),
      let k := fun x : T ↦ (mR ⟨nAML x, Or.inl (nAML x).property⟩ : P2)
      let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
        Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
      let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
        Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
      let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
      let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
      nA.IsFinitePL ∧ nL.IsFinitePL ∧ mL.IsFinitePL ∧ nM.IsFinitePL ∧
      nAML.IsFinitePL ∧ nR.IsFinitePL ∧ mR.IsFinitePL ∧ nC.IsFinitePL ∧
      IsFinitePLBallPair ℝ BC {aC, bC} ∧ WC ∪ BC = QC ∧ WC ∩ BC = {aC, bC} ∧
      (∀ t : I01, jA ⟨pA t, hSA.1 (hWAQ (pA t).property)⟩ =
        jL ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩) ∧
      (∀ t : I01, jL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩ =
        jM ⟨pL t, hSM.1 (hLMQ (pL t).property)⟩) ∧
      (∀ t : I01, jM ⟨pR t, hSM.1 (hRMQ (pR t).property)⟩ =
        jR ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩) ∧
      (∀ t : I01, jR ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩ =
        (nC ⟨pC t, hSC.1 (hWCQ (pC t).property)⟩ : P2)) ∧
      PolyhedralPLInCharts e g T ∧
      (∀ x : SA, g (jA x) = fA x) ∧
      (∀ x : source, g (jL x) = τ (alternate (1 / 4) false x)) ∧
      (∀ x : SM, g (jM x) = fM x) ∧
      (∀ x : source, g (jR x) = τ (alternate (1 / 4) true x)) ∧
      (∀ x : SC, g (nC x) = fC x) ∧
      g '' T = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      IsFinitePLBallPair P2 T
        ((fun x : T ↦ (mR x : P2)) '' (Subtype.val ⁻¹' D) ∪
          (fun x : SC ↦ (nC x : P2)) '' (Subtype.val ⁻¹' BC)) ∧
      (∀ Z : Set X, T ∩ g ⁻¹' Z =
        (((jA '' {x : SA | fA x ∈ Z} ∪
          jL '' {x : source | τ (alternate (1 / 4) false x) ∈ Z}) ∪
          jM '' {x : SM | fM x ∈ Z}) ∪
          jR '' {x : source | τ (alternate (1 / 4) true x) ∈ Z}) ∪
          (fun x : SC ↦ (nC x : P2)) '' {x : SC | fC x ∈ Z}) ∧
      ∃ (BA : Set EA) (BL D1 BAML BR V1 V V2 : Set P2) (BM : Set EM)
        (q1 : I01 ≃ₜ V1) (q : I01 ≃ₜ V) (q2 : I01 ≃ₜ V2),
        q1.IsFinitePL ∧ q.IsFinitePL ∧ q2.IsFinitePL ∧
        WA ∪ BA = QA ∧ WA ∩ BA = {aA, bA} ∧
        arm 1 ∪ BL = stripRim ∧ arm 1 ∩ BL = {(0, 1), (1, 1)} ∧
        V1 = (fun x : source ↦ (nL x : P2)) '' (Subtype.val ⁻¹' arm (-1)) ∧
        (∀ t : I01, (q1 t : P2) =
          nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩) ∧
        V1 ∪ D1 = (fun x : SA ↦ (nA x : P2)) '' (Subtype.val ⁻¹' BA) ∪
          (fun x : source ↦ (nL x : P2)) '' (Subtype.val ⁻¹' BL) ∧
        V1 ∩ D1 = {(q1 0 : P2), (q1 1 : P2)} ∧
        LM ∪ BM = QM ∧ LM ∩ BM = {aL, bL} ∧
        V = (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' RM) ∧
        (∀ t : I01, (q t : P2) = nM ⟨pR t, hSM.1 (hRMQ (pR t).property)⟩) ∧
        V ∪ BAML = (fun x : T ↦ (mL x : P2)) '' (Subtype.val ⁻¹' D1) ∪
          (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' BM) ∧
        V ∩ BAML = {(q 0 : P2), (q 1 : P2)} ∧
        arm (-1) ∪ BR = stripRim ∧ arm (-1) ∩ BR = {(0, -1), (1, -1)} ∧
        V2 = (fun x : source ↦ (nR x : P2)) '' (Subtype.val ⁻¹' arm 1) ∧
        (∀ t : I01, (q2 t : P2) =
          nR ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩) ∧
        V2 ∪ D = (fun x : T ↦ (nAML x : P2)) '' (Subtype.val ⁻¹' BAML) ∪
          (fun x : source ↦ (nR x : P2)) '' (Subtype.val ⁻¹' BR) ∧
        V2 ∩ D = {(q2 0 : P2), (q2 1 : P2)} ∧
        (∀ (x : SA) (y : source), (nA x : P2) = nL y ↔
          ∃ t : I01, (x : EA) = pA t ∧ (y : P2) = ((t : ℝ), 1)) ∧
        (∀ (z : T) (y : SM), (mL z : P2) = nM y ↔
          ∃ t : I01, (z : P2) = q1 t ∧ (y : EM) = pL t) ∧
        (∀ (x : SA) (y : SM),
          (mL ⟨nA x, Or.inl (nA x).property⟩ : P2) ≠ nM y) ∧
        (∀ (x : T) (y : source), (nAML x : P2) = nR y ↔
          ∃ t : I01, (x : P2) = q t ∧ (y : P2) = ((t : ℝ), -1)) ∧
        (∀ (z : T) (y : SC), (mR z : P2) = nC y ↔
          ∃ t : I01, (z : P2) = q2 t ∧ (y : EC) = pC t) ∧
        (∀ (x : T) (y : SC),
          (mR ⟨nAML x, Or.inl (nAML x).property⟩ : P2) ≠ nC y) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hminus, pminus, hpminus, hpminusVal⟩ := exists_arm_parameter (-1)
  obtain ⟨hplus, pplus, hpplus, hpplusVal⟩ := exists_arm_parameter 1
  have hminusQ : arm (-1) ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hplusQ : arm 1 ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisjoint : Disjoint (arm (-1)) (arm 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hneg : x.2 = -1 := hx.2
    have hpos : x.2 = 1 := hy.2
    linarith
  have hends (u : ℝ) : ((0, u) : P2) ≠ (1, u) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have hstrip (positive : Bool) :
      PolyhedralPLInCharts e (τ ∘ alternate (1 / 4) positive) source := by
    have hs := (finitePiecewiseAffineOn_maps (1 / 4) positive).2
    have hcopy := hs
    obtain ⟨K, hK, hKs, _⟩ := hcopy
    have hr : FinitePiecewiseAffineOn (alternate (1 / 4) positive) K.space := by
      simpa only [hKs] using hs
    have hm : MapsTo (alternate (1 / 4) positive) K.space tube := by
      simpa only [hKs] using (mapsTo_tube hb.le positive).2
    simpa only [hKs] using hτ.comp_finitePiecewiseAffineOn K hK hr hm
  have hagreeA (t : I01) : fA (pA t) =
      (τ ∘ alternate (1 / 4) false) (pplus t) := by
    change fA (pA t) = τ (alternate (1 / 4) false (pplus t))
    rw [hpplusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  have hagreeL (t : I01) : (τ ∘ alternate (1 / 4) false) (pminus t) = fM (pL t) := by
    change τ (alternate (1 / 4) false (pminus t)) = fM (pL t)
    rw [hpminusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.1]
    exact (hL t).symm
  obtain ⟨BA, BL, V1, D1, BM, nA, nL, q1, mL, nM, gAML,
      _, _, hWAB, hWABi, hplusBL, hplusBLi, hV1, hq1PL, hq1, _, hBM,
      hV1D1, hV1D1i, hLMB, hLMBi,
      hnA, hnL, hmL, hnM, hseamA, hseamL, hfiberAL, hfiberAM, hdisjAM,
      hgAML, hgA, hgL, hgM,
      himAML, hballAML, hpreAML⟩ :=
    exists_three_disk_chain_map e hcompat hSA hrect hSM hWA hplus hminus hLM
      hWAQ hplusQ hminusQ hLMQ hdisjoint.symm habA (hends 1) habL
      pA pplus pminus pL hpA hpplus hpminus hpL
      hpA0 hpA1 (hpplusVal 0) (hpplusVal 1) (hpminusVal 0) (hpminusVal 1)
      hpL0 hpL1 hfA (hstrip false) hfM hagreeA hagreeL
  let QAML := (fun x : T ↦ (mL x : P2)) '' (Subtype.val ⁻¹' D1) ∪
    (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' BM)
  have hRMB : RM ⊆ BM := by
    intro x hx
    exact (hLMB.symm.subset (hRMQ hx)).resolve_left
      (fun hxl ↦ disjoint_left.mp hdisj hxl hx)
  obtain ⟨V, q, hV, hq, hqVal, hVeq⟩ :=
    transport_arm nM hnM hRM (hRMQ.trans hSM.1) pR hpR hpR0 hpR1
  have hVQ : V ⊆ QAML := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hVeq.subset hy
    exact Or.inr ⟨x, hRMB hx, rfl⟩
  have hqEnds : (q 0 : P2) ≠ (q 1 : P2) := by
    intro h
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have hagreeR (t : I01) : gAML (q t) =
      (τ ∘ alternate (1 / 4) true) (pminus t) := by
    rw [hqVal, hgM]
    change fM (pR t) = τ (alternate (1 / 4) true (pminus t))
    rw [hpminusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.1]
    exact hR t
  have hagreeC (t : I01) : (τ ∘ alternate (1 / 4) true) (pplus t) = fC (pC t) := by
    change τ (alternate (1 / 4) true (pplus t)) = fC (pC t)
    rw [hpplusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.1]
    exact (hC t).symm
  obtain ⟨BAML, BR, V2, D, BC, nAML, nR, q2, mR, nC, g,
      _, _, hVBAML, hVBAMLi, hminusBR, hminusBRi, hV2, hq2PL, hq2, _, hBC,
      hV2D, hV2Di, hWCB, hWCBi,
      hnAML, hnR, hmR, hnC, hseamR, hseamC, hfiberR, hfiberC, hdisjC,
      hg, hgOld, hgR, hgC,
      him, hball, hpre⟩ :=
    exists_three_disk_chain_map e hcompat hballAML hrect hSC hV hminus hplus hWC
      hVQ hminusQ hplusQ hWCQ hdisjoint hqEnds (hends (-1)) habC
      q pminus pplus pC hq hpminus hpplus hpC
      rfl rfl (hpminusVal 0) (hpminusVal 1) (hpplusVal 0) (hpplusVal 1)
      hpC0 hpC1 hgAML (hstrip true) hfC hagreeR hagreeC
  let k := fun x : T ↦ (mR ⟨nAML x, Or.inl (nAML x).property⟩ : P2)
  let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
    Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
  let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
    Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
  let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
  let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
  have hparamMinus (t : I01) :
      (⟨pminus t, hrect.1 (hminusQ (pminus t).property)⟩ : source) =
        ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (hpminusVal t)
  have hparamPlus (t : I01) :
      (⟨pplus t, hrect.1 (hplusQ (pplus t).property)⟩ : source) =
        ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (hpplusVal t)
  have hfinalA (x : SA) : g (jA x) = fA x :=
    (hgOld _).trans (hgA x)
  have hfinalL (x : source) : g (jL x) = τ (alternate (1 / 4) false x) :=
    (hgOld _).trans (hgL x)
  have hfinalM (x : SM) : g (jM x) = fM x := (hgOld _).trans (hgM x)
  refine ⟨D, BC, nA, nL, mL, nM, nAML, nR, mR, nC, g,
    hnA, hnL, hmL, hnM, hnAML, hnR, hmR, hnC, hBC, hWCB, hWCBi,
    ?_, ?_, ?_, ?_, hg, hfinalA, hfinalL, hfinalM, hgR, hgC, ?_, hball, ?_, ?_⟩
  · intro t
    have h := hseamA t
    rw [hparamPlus] at h
    exact congrArg (fun z : T ↦ k ⟨mL z, Or.inl (mL z).property⟩) (Subtype.ext h)
  · intro t
    have h := hseamL t
      ⟨nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩,
        Or.inr (nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩).property⟩
      ((hq1 t).trans (congrArg (fun z : source ↦ (nL z : P2)) (hparamMinus t))).symm
    exact congrArg k (Subtype.ext h)
  · intro t
    have h := hseamR t
    have hx : (⟨q t, hballAML.1 (hVQ (q t).property)⟩ : T) =
        ⟨nM ⟨pR t, hSM.1 (hRMQ (pR t).property)⟩,
          Or.inr (nM ⟨pR t, hSM.1 (hRMQ (pR t).property)⟩).property⟩ :=
      Subtype.ext (hqVal t)
    rw [hx, hparamMinus] at h
    exact congrArg (fun z : T ↦ (mR z : P2)) (Subtype.ext h)
  · intro t
    apply hseamC t
    exact ((hq2 t).trans (congrArg (fun z : source ↦ (nR z : P2)) (hparamPlus t))).symm
  · rw [himAML] at him
    simpa only [image_image, Function.comp_def] using him
  · intro Z
    ext y
    constructor
    · intro hy
      rcases (hpre Z).subset hy with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · rcases (hpreAML Z).subset ⟨x.property, hx⟩ with
          (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩) | ⟨z, hz, hzx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz, congrArg k (Subtype.ext hzx)⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, hz, congrArg k (Subtype.ext hzx)⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨z, hz, congrArg k (Subtype.ext hzx)⟩))
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
          ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jA x) ∈ Z
        rwa [hfinalA]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jL x) ∈ Z
        rwa [hfinalL]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jM x) ∈ Z
        rwa [hfinalM]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (mR ⟨nR x, Or.inr (nR x).property⟩) ∈ Z
        rwa [hgR]
      · refine ⟨Or.inr (nC x).property, ?_⟩
        change g (nC x) ∈ Z
        rwa [hgC]
  · refine ⟨BA, BL, D1, BAML, BR, V1, V, V2, BM, q1, q, q2,
      hq1PL, hq, hq2PL, hWAB, hWABi, hplusBL, hplusBLi, hV1, ?_, hV1D1, hV1D1i,
      hLMB, hLMBi, hVeq, hqVal, hVBAML, hVBAMLi, hminusBR, hminusBRi,
      hV2, ?_, hV2D, hV2Di, ?_, hfiberAM, hdisjAM, ?_, hfiberC, hdisjC⟩
    · intro t
      exact (hq1 t).trans (congrArg (fun z : source ↦ (nL z : P2)) (hparamMinus t))
    · intro t
      exact (hq2 t).trans (congrArg (fun z : source ↦ (nR z : P2)) (hparamPlus t))
    · intro x y
      simpa only [hpplusVal] using hfiberAL x y
    · intro x y
      simpa only [hpminusVal] using hfiberR x y

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalStripResolutionMaps
section
set_option maxHeartbeats 1200000
/-!
# Both resolution disk maps from the original strips and tube

Construct all three exterior disks from the old source, derive their
whole-arm parameters, orient the old tube by the selected middle-facing
signs, and perform the two finite attachment chains. The target maps may
retain other double curves. The whole compact tube itself remains an
input to this local surgery construction, as in Dehn039, sections 2--6.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- Restrict the original atlas map to a retained finite PL source disk. -/
theorem polyhedralPL_restrict_disk
    {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] {e : ι → OpenPartialHomeomorph X F}
    {S A B : Set E} {f : E → X} (hf : PolyhedralPLInCharts e f S)
    (hA : IsFinitePLBallPair P2 A B) (hAS : A ⊆ S) :
    PolyhedralPLInCharts e f A := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hA
  simpa only [hKs] using hf.restrict_finite K hK (hKs.subset.trans hAS)

/-- The original source disk, embedded strips and whole old tube formulas
construct both finite resolution maps. The exterior disks, selected signs,
arm charts and four target corner equations are derived in the proof.
All retained source-map values and exact target-set preimages are preserved. -/
theorem exists_original_strip_resolution_maps
    {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q)
    (c : Bool → P2 → E) (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {f : E → X} (hf : PolyhedralPLInCharts e f S)
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1)) :
    ∃ (A M C : Set E) (s0 s1 : Bool) (RU RV : Set P2) (gU gV : P2 → X)
      (jUA : A → P2) (jUS : source → P2) (jUC : C → P2)
      (jVA : A → P2) (jVL : source → P2) (jVM : M → P2)
      (jVR : source → P2) (jVC : C → P2),
      let τ' := τ ∘ tubeArmOrientation s0 s1
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ c false '' arm (farArmParameter (!s0))) ∧
      IsFinitePLBallPair P2 M (((M ∩ Q) ∪ c false '' arm (farArmParameter s0)) ∪
        c true '' arm (farArmParameter s1)) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ c true '' arm (farArmParameter (!s1))) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      IsFinitePLBallPair P2 T RU ∧ IsFinitePLBallPair P2 T RV ∧
      PolyhedralPLInCharts e gU T ∧ PolyhedralPLInCharts e gV T ∧
      (∀ x : A, gU (jUA x) = f x) ∧
      (∀ x : source, gU (jUS x) = τ' (strip (1 / 4) true x)) ∧
      (∀ x : C, gU (jUC x) = f x) ∧
      (∀ x : A, gV (jVA x) = f x) ∧
      (∀ x : source, gV (jVL x) = τ' (alternate (1 / 4) false x)) ∧
      (∀ x : M, gV (jVM x) = f x) ∧
      (∀ x : source, gV (jVR x) = τ' (alternate (1 / 4) true x)) ∧
      (∀ x : C, gV (jVC x) = f x) ∧
      gU '' T = (f '' A ∪ τ' '' (strip (1 / 4) true '' source)) ∪ f '' C ∧
      gV '' T = (((f '' A ∪ τ' '' (alternate (1 / 4) false '' source)) ∪ f '' M) ∪
        τ' '' (alternate (1 / 4) true '' source)) ∪ f '' C ∧
      (∀ Z : Set X, T ∩ gU ⁻¹' Z =
        (jUA '' {x : A | f x ∈ Z} ∪ jUS '' {x : source | τ' (strip (1 / 4) true x) ∈ Z}) ∪
          jUC '' {x : C | f x ∈ Z}) ∧
      (∀ Z : Set X, T ∩ gV ⁻¹' Z =
        (((jVA '' {x : A | f x ∈ Z} ∪
          jVL '' {x : source | τ' (alternate (1 / 4) false x) ∈ Z}) ∪
          jVM '' {x : M | f x ∈ Z}) ∪
          jVR '' {x : source | τ' (alternate (1 / 4) true x) ∈ Z}) ∪
          jVC '' {x : C | f x ∈ Z}) := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
      _, _, _, _, _, _⟩ := exists_strip_exterior_disks hS c hcPL hci hcS hcQ hdisj
  have hAS : A ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : M ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : C ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inr hx))
  have hfA := polyhedralPL_restrict_disk hf hA hAS
  have hfM := polyhedralPL_restrict_disk hf hM hMS
  have hfC := polyhedralPL_restrict_disk hf hC hCS
  have hfar (s : Bool) : farArmParameter s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [farArmParameter]
  obtain ⟨hWA, habA, pA, hpA, hpAval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter (!s0)) (hfar (!s0))
  obtain ⟨hLM, habL, pL, hpL, hpLval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter s1) (hfar s1)
  obtain ⟨hRM, _, pR, hpR, hpRval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter s0) (hfar s0)
  obtain ⟨hWC, habC, pC, hpC, hpCval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter (!s1)) (hfar (!s1))
  have hLMRM := hdisj.symm.mono (image_mono (arm_far_subset_source s1))
    (image_mono (arm_far_subset_source s0))
  let τ' := τ ∘ tubeArmOrientation s0 s1
  have hτ' : PolyhedralPLInCharts e τ' tube := reoriented_tube_polyhedralPL e hτ s0 s1
  have hcorners := reoriented_tube_old_arm_equations f (c false) (c true) τ h0 h1 s0 s1
  have hAeq (t : I01) : f (pA t) = τ' ((-1, 1), t) := by
    rw [hpAval]
    exact (hcorners t).1
  have hLeq (t : I01) : f (pL t) = τ' ((-1, -1), t) := by
    rw [hpLval]
    exact (hcorners t).2.1
  have hReq (t : I01) : f (pR t) = τ' ((1, -1), t) := by
    rw [hpRval]
    exact (hcorners t).2.2.1
  have hCeq (t : I01) : f (pC t) = τ' ((1, 1), t) := by
    rw [hpCval]
    exact (hcorners t).2.2.2
  obtain ⟨DU, BCU, nAU, nSU, mU, nCU, gU, _, _, _, _, _, _, _, _, _,
      hgU, hgUA, hgUS, hgUC, himU, hballU, hpreU⟩ :=
    exists_upper_resolution_disk_map e hcompat hA hC hWA hWC
      subset_union_right subset_union_right habA habC pA pC hpA hpC
      (hpAval 0) (hpAval 1) (hpCval 0) (hpCval 1) hfA hfC hτ' hAeq hCeq
  obtain ⟨DV, BCV, nAV, nLV, mLV, nMV, nAMLV, nRV, mRV, nCV, gV, hdata⟩ :=
    exists_alternate_resolution_disk_map e hcompat hA hM hC hWA hLM hRM hWC
      subset_union_right subset_union_right (subset_union_right.trans subset_union_left)
      subset_union_right hLMRM habA habL habC pA pL pR pC hpA hpL hpR hpC
      (hpAval 0) (hpAval 1) (hpLval 0) (hpLval 1) (hpRval 0) (hpRval 1)
      (hpCval 0) (hpCval 1) hfA hfM hfC hτ' hAeq hLeq hReq hCeq
  dsimp only at hdata
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgV,
      hgVA, hgVL, hgVM, hgVR, hgVC, himV, hballV, hpreV, _⟩ := hdata
  exact ⟨A, M, C, s0, s1, _, _, gU, gV,
    (fun x => (mU ⟨nAU x, Or.inl (nAU x).property⟩ : P2)),
    (fun x => (mU ⟨nSU x, Or.inr (nSU x).property⟩ : P2)),
    (fun x => (nCU x : P2)),
    (fun x => (mRV ⟨nAMLV ⟨mLV ⟨nAV x, Or.inl (nAV x).property⟩,
      Or.inl (mLV ⟨nAV x, Or.inl (nAV x).property⟩).property⟩,
      Or.inl (nAMLV _).property⟩ : P2)),
    (fun x => (mRV ⟨nAMLV ⟨mLV ⟨nLV x, Or.inr (nLV x).property⟩,
      Or.inl (mLV ⟨nLV x, Or.inr (nLV x).property⟩).property⟩,
      Or.inl (nAMLV _).property⟩ : P2)),
    (fun x => (mRV ⟨nAMLV ⟨nMV x, Or.inr (nMV x).property⟩,
      Or.inl (nAMLV _).property⟩ : P2)),
    (fun x => (mRV ⟨nRV x, Or.inr (nRV x).property⟩ : P2)),
    (fun x => (nCV x : P2)),
    hA, hM, hC, hAM, hMC, hAC, hcover, hballU, hballV, hgU, hgV,
    hgUA, hgUS, hgUC, hgVA, hgVL, hgVM, hgVR, hgVC, himU, himV, hpreU, hpreV⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedDiskChain
section
set_option maxHeartbeats 1200000
/-!
# A three-piece disk map with its complete marked boundary

Perform two prescribed whole-interval attachments on the original three
source disks. The complete final boundary is the preimage of the target mark,
and the map retains all three original source maps and target-set preimages.
See Dehn039, section 6, and Hatcher, section 3.1, printed pp. 56--57.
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

/-- Construct a target-marked disk from three original finite PL disk pairs
and four prescribed arm charts. The intermediate outgoing arm and its exact
endpoint contact are constructed by the first actual attachment. -/
theorem exists_three_piece_marked_disk_map
    {E0 E1 E2 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S0 Q0 W0 : Set E0} {S1 Q1 L1 R1 : Set E1} {S2 Q2 W2 : Set E2}
    {a0 b0 : E0} {aL bL aR bR : E1} {a2 b2 : E2}
    (hS0 : IsFinitePLBallPair P2 S0 Q0) (hS1 : IsFinitePLBallPair P2 S1 Q1)
    (hS2 : IsFinitePLBallPair P2 S2 Q2)
    (hW0 : IsFinitePLBallPair ℝ W0 {a0, b0})
    (hL1 : IsFinitePLBallPair ℝ L1 {aL, bL})
    (hR1 : IsFinitePLBallPair ℝ R1 {aR, bR})
    (hW2 : IsFinitePLBallPair ℝ W2 {a2, b2})
    (hW0Q : W0 ⊆ Q0) (hL1Q : L1 ⊆ Q1) (hR1Q : R1 ⊆ Q1) (hW2Q : W2 ⊆ Q2)
    (hdisj : Disjoint L1 R1)
    (hab0 : a0 ≠ b0) (habL : aL ≠ bL) (hab2 : a2 ≠ b2)
    (p0 : I01 ≃ₜ W0) (pL : I01 ≃ₜ L1) (pR : I01 ≃ₜ R1) (p2 : I01 ≃ₜ W2)
    (hp0 : p0.IsFinitePL) (hpL : pL.IsFinitePL)
    (hpR : pR.IsFinitePL) (hp2 : p2.IsFinitePL)
    (hp00 : (p0 i0 : E0) = a0) (hp01 : (p0 i1 : E0) = b0)
    (hpL0 : (pL i0 : E1) = aL) (hpL1 : (pL i1 : E1) = bL)
    (hpR0 : (pR i0 : E1) = aR) (hpR1 : (pR i1 : E1) = bR)
    (hp20 : (p2 i0 : E2) = a2) (hp21 : (p2 i1 : E2) = b2)
    {f0 : E0 → X} {f1 : E1 → X} {f2 : E2 → X}
    (hf0 : PolyhedralPLInCharts e f0 S0) (hf1 : PolyhedralPLInCharts e f1 S1)
    (hf2 : PolyhedralPLInCharts e f2 S2)
    (hagreeL : ∀ t : I01, f0 (p0 t) = f1 (pL t))
    (hagreeR : ∀ t : I01, f1 (pR t) = f2 (p2 t))
    (Z : Set X)
    (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ R1) ∪ L1)
    (hQ2 : Q2 = (S2 ∩ f2 ⁻¹' Z) ∪ W2)
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmarkL : L1 ∩ f1 ⁻¹' Z = {aL, bL})
    (hmarkR : R1 ∩ f1 ⁻¹' Z = {aR, bR})
    (hmark2 : W2 ∩ f2 ⁻¹' Z = {a2, b2}) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL)
      (m : (TR ∪ TL : Set P2) ≃ₜ TR) (n2 : S2 ≃ₜ TL) (g : P2 → X),
      let j0 : S0 → P2 := fun x ↦ m ⟨n0 x, Or.inl (n0 x).property⟩
      let j1 : S1 → P2 := fun x ↦ m ⟨n1 x, Or.inr (n1 x).property⟩
      let j2 : S2 → P2 := fun x ↦ n2 x
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ m.IsFinitePL ∧ n2.IsFinitePL ∧
      (∀ t : I01, j0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ =
        j1 ⟨pL t, hS1.1 (hL1Q (pL t).property)⟩) ∧
      (∀ t : I01, j1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩ =
        j2 ⟨p2 t, hS2.1 (hW2Q (p2 t).property)⟩) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (j0 x) = f0 x) ∧
      (∀ x : S1, g (j1 x) = f1 x) ∧ (∀ x : S2, g (j2 x) = f2 x) ∧
      g '' (TR ∪ TL) = (f0 '' S0 ∪ f1 '' S1) ∪ f2 '' S2 ∧
      IsFinitePLBallPair P2 (TR ∪ TL) ((TR ∪ TL) ∩ g ⁻¹' Z) ∧
      ∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (j0 '' {x : S0 | f0 x ∈ U} ∪ j1 '' {x : S1 | f1 x ∈ U}) ∪
          j2 '' {x : S2 | f2 x ∈ U} := by
  obtain ⟨n0, n1, p, g01, V, q, hn0, hn1, _, _, _, hn0p, hn1p,
    hg01, hkeep0, hkeep1, him01, hpre01, hball01, _, hV, hq, hqval, hmarkV⟩ :=
    exists_marked_interval_disk_map e hcompat hS0 hS1 hW0 hL1 hW0Q hL1Q
      hab0 habL p0 pL hp0 hpL hp00 hp01 hpL0 hpL1 hf0 hf1 hagreeL
      Z hQ0 hmark0 hmarkL hR1 hR1Q (Set.disjoint_iff_inter_eq_empty.mp hdisj)
      pR hpR hpR0 hpR1 hQ1 hmarkR
  have hVQ : V ⊆ ((TR ∪ TL) ∩ g01 ⁻¹' Z) ∪ V := subset_union_right
  have hends : (q i0 : P2) ≠ (q i1 : P2) := by
    intro heq
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext heq))
    norm_num at h01
  have hagree (t : I01) : g01 (q t) = f2 (p2 t) := by
    rw [hqval]
    exact (hkeep1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩).trans (hagreeR t)
  obtain ⟨m, n2, r, g, hm, hn2, _, _, _, hmr, hn2r,
    hg, hkeep01, hkeep2, him, hpre, hball⟩ :=
    exists_terminal_marked_interval_disk_map e hcompat hball01 hS2 hV hW2 hVQ hW2Q
      hends hab2 q p2 hq hp2 rfl rfl hp20 hp21 hg01 hf2 hagree
      Z rfl hmarkV hmark2 hQ2
  have hfinal0 (x : S0) : g (m ⟨n0 x, Or.inl (n0 x).property⟩) = f0 x :=
    (hkeep01 ⟨n0 x, Or.inl (n0 x).property⟩).trans (hkeep0 x)
  have hfinal1 (x : S1) : g (m ⟨n1 x, Or.inr (n1 x).property⟩) = f1 x :=
    (hkeep01 ⟨n1 x, Or.inr (n1 x).property⟩).trans (hkeep1 x)
  refine ⟨n0, n1, m, n2, g, hn0, hn1, hm, hn2, ?_, ?_,
    hg, hfinal0, hfinal1, hkeep2, ?_, hball, ?_⟩
  · intro t
    exact congrArg (fun x : (TR ∪ TL : Set P2) ↦ (m x : P2))
      (Subtype.ext ((hn0p t).trans (hn1p t).symm))
  · intro t
    change (m ⟨n1 ⟨pR t, _⟩, _⟩ : P2) = n2 ⟨p2 t, _⟩
    have heq : (⟨n1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩,
        Or.inr (n1 ⟨pR t, hS1.1 (hR1Q (pR t).property)⟩).property⟩ :
        (TR ∪ TL : Set P2)) = ⟨q t, hball01.1 (hVQ (q t).property)⟩ :=
      Subtype.ext (hqval t).symm
    rw [heq]
    exact (hmr t).trans (hn2r t).symm
  · rwa [him01] at him
  · intro U
    ext y
    constructor
    · intro hy
      rcases (hpre U).subset hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rcases (hpre01 U).subset ⟨x.property, hx⟩ with
          ⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩
        · refine Or.inl (Or.inl ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) ↦ (m w : P2)) (Subtype.ext hzx)
        · refine Or.inl (Or.inr ⟨z, hz, ?_⟩)
          exact congrArg (fun w : (TR ∪ TL : Set P2) ↦ (m w : P2)) (Subtype.ext hzx)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (m ⟨n0 x, Or.inl (n0 x).property⟩).property, ?_⟩
        change g (m ⟨n0 x, Or.inl (n0 x).property⟩) ∈ U
        rw [hfinal0]
        exact hx
      · refine ⟨Or.inl (m ⟨n1 x, Or.inr (n1 x).property⟩).property, ?_⟩
        change g (m ⟨n1 x, Or.inr (n1 x).property⟩) ∈ U
        rw [hfinal1]
        exact hx
      · refine ⟨Or.inr (n2 x).property, ?_⟩
        change g (n2 x) ∈ U
        rw [hkeep2]
        exact hx

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedUpperResolution
section
set_option maxHeartbeats 1200000
/-!
# The complete frontier of the upper resolution disk

Apply the marked attachment construction to the explicit upper strip and
the two original exterior disks. The longitudinal tube condition supplies
the exact strip frontier preimage. See Dehn039, sections 5--6.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- Construct the upper resolution map with its entire frontier preimage,
retaining both exterior maps, the complete replacement strip, and all target
preimages. The old tube and original exterior boundary equations are the inputs. -/
theorem exists_marked_upper_resolution_disk_map
    {EA EC F X ι : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {SA QA WA : Set EA} {SC QC WC : Set EC} {aA bA : EA} {aC bC : EC}
    (hSA : IsFinitePLBallPair P2 SA QA) (hSC : IsFinitePLBallPair P2 SC QC)
    (hWA : IsFinitePLBallPair ℝ WA {aA, bA})
    (hWC : IsFinitePLBallPair ℝ WC {aC, bC})
    (hWAQ : WA ⊆ QA) (hWCQ : WC ⊆ QC) (habA : aA ≠ bA) (habC : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pC : I01 ≃ₜ WC) (hpA : pA.IsFinitePL) (hpC : pC.IsFinitePL)
    (hpA0 : (pA (0 : unitInterval) : EA) = aA)
    (hpA1 : (pA (1 : unitInterval) : EA) = bA)
    (hpC0 : (pC (0 : unitInterval) : EC) = aC)
    (hpC1 : (pC (1 : unitInterval) : EC) = bC)
    {fA : EA → X} {fC : EC → X} {τ : C3 → X}
    (hfA : PolyhedralPLInCharts e fA SA) (hfC : PolyhedralPLInCharts e fC SC)
    (hτ : PolyhedralPLInCharts e τ tube)
    (hleft : ∀ t : I01, fA (pA t) = τ ((-1, 1), t))
    (hright : ∀ t : I01, fC (pC t) = τ ((1, 1), t))
    (Z : Set X) (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA) (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (hmarkA : WA ∩ fA ⁻¹' Z = {aA, bA}) (hmarkC : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (g : P2 → X) (jA : SA → P2) (jS : source → P2) (jC : SC → P2),
      PolyhedralPLInCharts e g T ∧ IsFinitePLBallPair P2 T (T ∩ g ⁻¹' Z) ∧
      (∀ x : SA, g (jA x) = fA x) ∧
      (∀ x : source, g (jS x) = τ (strip (1 / 4) true x)) ∧
      (∀ x : SC, g (jC x) = fC x) ∧
      g '' T = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      ∀ U : Set X, T ∩ g ⁻¹' U =
        (jA '' {x : SA | fA x ∈ U} ∪
          jS '' {x : source | τ (strip (1 / 4) true x) ∈ U}) ∪
          jC '' {x : SC | fC x ∈ U} := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hL, pL, hpL, hpLval⟩ := exists_arm_parameter (-1)
  obtain ⟨hR, pR, hpR, hpRval⟩ := exists_arm_parameter 1
  have hLQ : arm (-1) ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hRQ : arm 1 ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisj : Disjoint (arm (-1)) (arm 1) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hneg : x.2 = -1 := hx.2
    have hpos : x.2 = 1 := hy.2
    linarith
  have hends : ((0, -1) : P2) ≠ (1, -1) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have hs := (finitePiecewiseAffineOn_maps (1 / 4) true).1
  have hsCopy := hs
  obtain ⟨K, hK, hKs, _⟩ := hsCopy
  have hfS : PolyhedralPLInCharts e (τ ∘ strip (1 / 4) true) source := by
    have hreg : FinitePiecewiseAffineOn (strip (1 / 4) true) K.space := by
      simpa only [hKs] using hs
    have hmap : MapsTo (strip (1 / 4) true) K.space tube := by
      simpa only [hKs] using (mapsTo_tube hb.le true).1
    simpa only [hKs] using hτ.comp_finitePiecewiseAffineOn K hK hreg hmap
  have hagreeL (t : I01) : fA (pA t) = (τ ∘ strip (1 / 4) true) (pL t) := by
    change fA (pA t) = τ (strip (1 / 4) true (pL t))
    rw [hpLval, (arm_endpoints hb (t : ℝ)).1]
    exact hleft t
  have hagreeR (t : I01) : (τ ∘ strip (1 / 4) true) (pR t) = fC (pC t) := by
    change τ (strip (1 / 4) true (pR t)) = fC (pC t)
    rw [hpRval, (arm_endpoints hb (t : ℝ)).2.1]
    exact (hright t).symm
  have hQS : stripRim =
      ((source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
    have hpre : source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z = stripEnds :=
      resolution_strip_frontier_preimage τ hτZ hb.le false true
    rw [hpre]
    rw [stripRim_eq_ends_union_arms]
    ac_rfl
  have hmarkL := resolution_strip_arm_frontier_inter τ hτZ hb.le
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  have hmarkR := resolution_strip_arm_frontier_inter τ hτZ hb.le
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  obtain ⟨nA, nS, m, nC, g, _, _, _, _, _, _, hg, hgA, hgS, hgC,
    him, hball, hpre⟩ := exists_three_piece_marked_disk_map e hcompat hSA hrect hSC
      hWA hL hR hWC hWAQ hLQ hRQ hWCQ hdisj habA hends habC
      pA pL pR pC hpA hpL hpR hpC hpA0 hpA1 (hpLval 0) (hpLval 1)
      (hpRval 0) (hpRval 1) hpC0 hpC1 hfA hfS hfC hagreeL hagreeR
      Z hQA hQS hQC hmarkA hmarkL hmarkR hmarkC
  refine ⟨g, _, _, _, hg, hball, hgA, hgS, hgC, ?_, hpre⟩
  simpa only [image_image, Function.comp_def] using him

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedAlternateResolution
section
set_option maxHeartbeats 1200000
/-!
# The alternate five-piece resolution with its complete marked boundary

Construct the first exterior disk, left resolution strip, middle disk, right
resolution strip, and last exterior disk by four actual interval attachments.
The old tube frontier condition determines the new disk's entire marked boundary.
See Dehn039, section 6, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- Construct the actual alternate resolution from its original exterior
pieces and tube. The eight finite PL source identifications, all five map
restrictions, full image and preimages, and complete marked boundary survive. -/
theorem exists_marked_alternate_resolution_disk_map
    {EA EM EC F X ι : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {SA QA WA : Set EA} {SM QM LM RM : Set EM} {SC QC WC : Set EC}
    {aA bA : EA} {aL bL aR bR : EM} {aC bC : EC}
    (hSA : IsFinitePLBallPair P2 SA QA) (hSM : IsFinitePLBallPair P2 SM QM)
    (hSC : IsFinitePLBallPair P2 SC QC)
    (hWA : IsFinitePLBallPair ℝ WA {aA, bA})
    (hLM : IsFinitePLBallPair ℝ LM {aL, bL})
    (hRM : IsFinitePLBallPair ℝ RM {aR, bR})
    (hWC : IsFinitePLBallPair ℝ WC {aC, bC})
    (hWAQ : WA ⊆ QA) (hLMQ : LM ⊆ QM) (hRMQ : RM ⊆ QM) (hWCQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (habA : aA ≠ bA) (habL : aL ≠ bL) (habC : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.IsFinitePL) (hpL : pL.IsFinitePL)
    (hpR : pR.IsFinitePL) (hpC : pC.IsFinitePL)
    (hpA0 : (pA i0 : EA) = aA) (hpA1 : (pA i1 : EA) = bA)
    (hpL0 : (pL i0 : EM) = aL) (hpL1 : (pL i1 : EM) = bL)
    (hpR0 : (pR i0 : EM) = aR) (hpR1 : (pR i1 : EM) = bR)
    (hpC0 : (pC i0 : EC) = aC) (hpC1 : (pC i1 : EC) = bC)
    {fA : EA → X} {fM : EM → X} {fC : EC → X} {τ : C3 → X}
    (hfA : PolyhedralPLInCharts e fA SA) (hfM : PolyhedralPLInCharts e fM SM)
    (hfC : PolyhedralPLInCharts e fC SC) (hτ : PolyhedralPLInCharts e τ tube)
    (hA : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hL : ∀ t : I01, fM (pL t) = τ (((-1, -1), (t : ℝ)) : C3))
    (hR : ∀ t : I01, fM (pR t) = τ (((1, -1), (t : ℝ)) : C3))
    (hC : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3))
    (Z : Set X) (hτF : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (hmarkA : WA ∩ fA ⁻¹' Z = {aA, bA})
    (hmarkL : LM ∩ fM ⁻¹' Z = {aL, bL})
    (hmarkR : RM ∩ fM ⁻¹' Z = {aR, bR})
    (hmarkC : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (nA : SA ≃ₜ TR) (nL : source ≃ₜ TL) (mL : T ≃ₜ TR) (nM : SM ≃ₜ TL)
      (nAML : T ≃ₜ TR) (nR : source ≃ₜ TL) (mR : T ≃ₜ TR) (nC : SC ≃ₜ TL)
      (g : P2 → X),
      let k := fun x : T ↦ (mR ⟨nAML x, Or.inl (nAML x).property⟩ : P2)
      let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
        Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
      let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
        Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
      let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
      let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
      nA.IsFinitePL ∧ nL.IsFinitePL ∧ mL.IsFinitePL ∧ nM.IsFinitePL ∧
      nAML.IsFinitePL ∧ nR.IsFinitePL ∧ mR.IsFinitePL ∧ nC.IsFinitePL ∧
      PolyhedralPLInCharts e g T ∧
      (∀ x : SA, g (jA x) = fA x) ∧
      (∀ x : source, g (jL x) = τ (alternate (1 / 4) false x)) ∧
      (∀ x : SM, g (jM x) = fM x) ∧
      (∀ x : source, g (jR x) = τ (alternate (1 / 4) true x)) ∧
      (∀ x : SC, g (nC x) = fC x) ∧
      g '' T = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      IsFinitePLBallPair P2 T (T ∩ g ⁻¹' Z) ∧
      ∀ U : Set X, T ∩ g ⁻¹' U =
        (((jA '' {x : SA | fA x ∈ U} ∪
          jL '' {x : source | τ (alternate (1 / 4) false x) ∈ U}) ∪
          jM '' {x : SM | fM x ∈ U}) ∪
          jR '' {x : source | τ (alternate (1 / 4) true x) ∈ U}) ∪
          (fun x : SC ↦ (nC x : P2)) '' {x : SC | fC x ∈ U} := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hminus, pminus, hpminus, hpminusVal⟩ := exists_arm_parameter (-1)
  obtain ⟨hplus, pplus, hpplus, hpplusVal⟩ := exists_arm_parameter 1
  have hminusQ : arm (-1) ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hplusQ : arm 1 ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisjoint : Disjoint (arm (-1)) (arm 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hneg : x.2 = -1 := hx.2
    have hpos : x.2 = 1 := hy.2
    linarith
  have hends (u : ℝ) : ((0, u) : P2) ≠ (1, u) := by
    intro heq
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
    norm_num at h01
  have hchartEnds {V : Set P2} (q : I01 ≃ₜ V) : (q i0 : P2) ≠ (q i1 : P2) := by
    intro heq
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext heq))
    norm_num at h01
  have hstrip (positive : Bool) :
      PolyhedralPLInCharts e (τ ∘ alternate (1 / 4) positive) source := by
    have hs := (finitePiecewiseAffineOn_maps (1 / 4) positive).2
    have hcopy := hs
    obtain ⟨K, hK, hKs, _⟩ := hcopy
    have hr : FinitePiecewiseAffineOn (alternate (1 / 4) positive) K.space := by
      simpa only [hKs] using hs
    have hm : MapsTo (alternate (1 / 4) positive) K.space tube := by
      simpa only [hKs] using (mapsTo_tube hb.le positive).2
    simpa only [hKs] using hτ.comp_finitePiecewiseAffineOn K hK hr hm
  have hrim (positive : Bool) : stripRim =
      ((source ∩ (τ ∘ alternate (1 / 4) positive) ⁻¹' Z) ∪ arm (-1)) ∪ arm 1 := by
    have hpre := resolution_strip_frontier_preimage τ hτF hb.le true positive
    simp only [resolutionMap, ↓reduceIte] at hpre
    rw [hpre]
    exact stripRim_eq_ends_union_arms
  have hmark (positive : Bool) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      arm u ∩ (τ ∘ alternate (1 / 4) positive) ⁻¹' Z = {(0, u), (1, u)} := by
    simpa only [resolutionMap, ↓reduceIte] using
      resolution_strip_arm_frontier_inter τ hτF hb.le hu true positive
  have hagreeA (t : I01) : fA (pA t) =
      (τ ∘ alternate (1 / 4) false) (pplus t) := by
    change fA (pA t) = τ (alternate (1 / 4) false (pplus t))
    rw [hpplusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  have hagreeL (t : I01) : (τ ∘ alternate (1 / 4) false) (pminus t) = fM (pL t) := by
    change τ (alternate (1 / 4) false (pminus t)) = fM (pL t)
    rw [hpminusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.1]
    exact (hL t).symm
  obtain ⟨nA, nL, pAL, gAL, V1, q1, hnA, hnL, _, _, _, _, _,
      hgAL, hgA, hgL, himAL, hpreAL, hballAL, _, hV1, hq1, hq1val, hmarkV1⟩ :=
    exists_marked_interval_disk_map e hcompat hSA hrect hWA hplus hWAQ hplusQ
      habA (hends 1) pA pplus hpA hpplus hpA0 hpA1 (hpplusVal 0) (hpplusVal 1)
      hfA (hstrip false) hagreeA Z hQA hmarkA (hmark false 1 (by norm_num))
      hminus hminusQ (Set.disjoint_iff_inter_eq_empty.mp hdisjoint.symm)
      pminus hpminus (hpminusVal 0) (hpminusVal 1) (hrim false)
      (hmark false (-1) (by norm_num))
  have hagreeM (t : I01) : gAL (q1 t) = fM (pL t) := by
    rw [hq1val, hgL]
    exact hagreeL t
  obtain ⟨mL, nM, pAML, gAML, V, q, hmL, hnM, _, _, _, _, _,
      hgAML, hgALkeep, hgM, himAML, hpreAML, hballAML, _, hV, hq, hqval, hmarkV⟩ :=
    exists_marked_interval_disk_map e hcompat hballAL hSM hV1 hLM
      subset_union_right hLMQ (hchartEnds q1) habL q1 pL hq1 hpL rfl rfl hpL0 hpL1
      hgAL hfM hagreeM Z rfl hmarkV1 hmarkL hRM hRMQ
      (Set.disjoint_iff_inter_eq_empty.mp hdisj) pR hpR hpR0 hpR1 hQM hmarkR
  have hagreeR (t : I01) : gAML (q t) =
      (τ ∘ alternate (1 / 4) true) (pminus t) := by
    rw [hqval, hgM]
    change fM (pR t) = τ (alternate (1 / 4) true (pminus t))
    rw [hpminusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.1]
    exact hR t
  have hagreeC (t : I01) : (τ ∘ alternate (1 / 4) true) (pplus t) = fC (pC t) := by
    change τ (alternate (1 / 4) true (pplus t)) = fC (pC t)
    rw [hpplusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.1]
    exact (hC t).symm
  have hrimR : stripRim =
      ((source ∩ (τ ∘ alternate (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
    rw [hrim true]
    ac_rfl
  obtain ⟨nAML, nR, mR, nC, g, hnAML, hnR, hmR, hnC, _, _,
      hg, hgOld, hgR, hgC, him, hball, hpre⟩ :=
    exists_three_piece_marked_disk_map e hcompat hballAML hrect hSC hV hminus hplus hWC
      subset_union_right hminusQ hplusQ hWCQ hdisjoint (hchartEnds q) (hends (-1)) habC
      q pminus pplus pC hq hpminus hpplus hpC rfl rfl
      (hpminusVal 0) (hpminusVal 1) (hpplusVal 0) (hpplusVal 1) hpC0 hpC1
      hgAML (hstrip true) hfC hagreeR hagreeC Z rfl hrimR hQC hmarkV
      (hmark true (-1) (by norm_num)) (hmark true 1 (by norm_num)) hmarkC
  let k := fun x : T ↦ (mR ⟨nAML x, Or.inl (nAML x).property⟩ : P2)
  let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
    Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
  let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
    Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
  let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
  let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
  have hfinalA (x : SA) : g (jA x) = fA x := by
    change g (k _) = _
    rw [hgOld, hgALkeep, hgA]
  have hfinalL (x : source) : g (jL x) = τ (alternate (1 / 4) false x) := by
    change g (k _) = _
    rw [hgOld, hgALkeep, hgL]
    rfl
  have hfinalM (x : SM) : g (jM x) = fM x := by
    change g (k _) = _
    rw [hgOld, hgM]
  refine ⟨nA, nL, mL, nM, nAML, nR, mR, nC, g,
    hnA, hnL, hmL, hnM, hnAML, hnR, hmR, hnC,
    hg, hfinalA, hfinalL, hfinalM, hgR, hgC, ?_, hball, ?_⟩
  · rw [him, himAML, himAL]
    simp only [image_comp]
  · intro U
    ext y
    constructor
    · intro hy
      rcases (hpre U).subset hy with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · rcases (hpreAML U).subset ⟨x.property, hx⟩ with ⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩
        · rcases (hpreAL U).subset ⟨z.property, hz⟩ with ⟨w, hw, hwz⟩ | ⟨w, hw, hwz⟩
          · refine Or.inl (Or.inl (Or.inl (Or.inl ⟨w, hw, ?_⟩)))
            exact congrArg k (Subtype.ext ((congrArg (fun z : T ↦ (mL z : P2))
              (Subtype.ext hwz)).trans hzx))
          · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨w, hw, ?_⟩)))
            exact congrArg k (Subtype.ext ((congrArg (fun z : T ↦ (mL z : P2))
              (Subtype.ext hwz)).trans hzx))
        · exact Or.inl (Or.inl (Or.inr ⟨z, hz, congrArg k (Subtype.ext hzx)⟩))
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
        ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jA x) ∈ U
        rw [hfinalA]
        exact hx
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jL x) ∈ U
        rw [hfinalL]
        exact hx
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jM x) ∈ U
        rw [hfinalM]
        exact hx
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jR x) ∈ U
        rw [hgR]
        exact hx
      · refine ⟨Or.inr (nC x).property, ?_⟩
        change g (nC x) ∈ U
        rw [hgC]
        exact hx

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.OriginalStripProperResolution
section
set_option maxHeartbeats 1200000
/-!
# Proper resolution maps constructed from the original strip neighborhood

Construct the exterior disks, their prescribed arm charts, the required tube
orientation and all marked attachment equations from the original source disk.
Both resulting disk rims are exactly their target-frontier preimages.
See Dehn039, sections 2--6, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- The original source strips and tube construct both resolution maps with
their complete frontier preimages. No exterior decomposition, arm chart,
marked attachment, or candidate map is supplied as an additional premise. -/
theorem exists_original_strip_proper_resolution_maps
    {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q)
    (c : Bool → P2 → E) (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    {f : E → X} (hf : PolyhedralPLInCharts e f S)
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube)
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (Z : Set X) (hfZ : ∀ x ∈ S, f x ∈ Z ↔ x ∈ Q)
    (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    ∃ (A M C : Set E) (s0 s1 : Bool) (gU gV : P2 → X)
      (jUA : A → P2) (jUS : source → P2) (jUC : C → P2)
      (jVA : A → P2) (jVL : source → P2) (jVM : M → P2)
      (jVR : source → P2) (jVC : C → P2),
      let τ' := τ ∘ tubeArmOrientation s0 s1
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ c false '' arm (farArmParameter (!s0))) ∧
      IsFinitePLBallPair P2 M (((M ∩ Q) ∪ c false '' arm (farArmParameter s0)) ∪
        c true '' arm (farArmParameter s1)) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ c true '' arm (farArmParameter (!s1))) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      PolyhedralPLInCharts e gU T ∧ PolyhedralPLInCharts e gV T ∧
      IsFinitePLBallPair P2 T (T ∩ gU ⁻¹' Z) ∧
      IsFinitePLBallPair P2 T (T ∩ gV ⁻¹' Z) ∧
      (∀ x : A, gU (jUA x) = f x) ∧
      (∀ x : source, gU (jUS x) = τ' (strip (1 / 4) true x)) ∧
      (∀ x : C, gU (jUC x) = f x) ∧
      (∀ x : A, gV (jVA x) = f x) ∧
      (∀ x : source, gV (jVL x) = τ' (alternate (1 / 4) false x)) ∧
      (∀ x : M, gV (jVM x) = f x) ∧
      (∀ x : source, gV (jVR x) = τ' (alternate (1 / 4) true x)) ∧
      (∀ x : C, gV (jVC x) = f x) ∧
      gU '' T = (f '' A ∪ τ' '' (strip (1 / 4) true '' source)) ∪ f '' C ∧
      gV '' T = (((f '' A ∪ τ' '' (alternate (1 / 4) false '' source)) ∪ f '' M) ∪
        τ' '' (alternate (1 / 4) true '' source)) ∪ f '' C ∧
      (∀ U : Set X, T ∩ gU ⁻¹' U =
        (jUA '' {x : A | f x ∈ U} ∪ jUS '' {x : source | τ' (strip (1 / 4) true x) ∈ U}) ∪
          jUC '' {x : C | f x ∈ U}) ∧
      (∀ U : Set X, T ∩ gV ⁻¹' U =
        (((jVA '' {x : A | f x ∈ U} ∪
          jVL '' {x : source | τ' (alternate (1 / 4) false x) ∈ U}) ∪
          jVM '' {x : M | f x ∈ U}) ∪
          jVR '' {x : source | τ' (alternate (1 / 4) true x) ∈ U}) ∪
          jVC '' {x : C | f x ∈ U}) := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
      _, _, _, _, _, _⟩ := exists_strip_exterior_disks hS c hcPL hci hcS hcQ hdisj
  have hAS : A ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : M ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : C ⊆ S := fun x hx => hcover.subset (Or.inl (Or.inr hx))
  have hfA := polyhedralPL_restrict_disk hf hA hAS
  have hfM := polyhedralPL_restrict_disk hf hM hMS
  have hfC := polyhedralPL_restrict_disk hf hC hCS
  have hfar (s : Bool) : farArmParameter s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [farArmParameter]
  obtain ⟨hWA, habA, pA, hpA, hpAval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter (!s0)) (hfar (!s0))
  obtain ⟨hLM, habL, pL, hpL, hpLval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter s1) (hfar s1)
  obtain ⟨hRM, _, pR, hpR, hpRval⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter s0) (hfar s0)
  obtain ⟨hWC, habC, pC, hpC, hpCval⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter (!s1)) (hfar (!s1))
  have hLMRM := hdisj.symm.mono (image_mono (arm_far_subset_source s1))
    (image_mono (arm_far_subset_source s0))
  let τ' := τ ∘ tubeArmOrientation s0 s1
  have hτ' : PolyhedralPLInCharts e τ' tube := reoriented_tube_polyhedralPL e hτ s0 s1
  have hτ'Z := reoriented_tube_frontier_iff τ hτZ s0 s1
  have hcorners := reoriented_tube_old_arm_equations f (c false) (c true) τ h0 h1 s0 s1
  have hAeq (t : I01) : f (pA t) = τ' ((-1, 1), t) := by
    rw [hpAval]
    exact (hcorners t).1
  have hLeq (t : I01) : f (pL t) = τ' ((-1, -1), t) := by
    rw [hpLval]
    exact (hcorners t).2.1
  have hReq (t : I01) : f (pR t) = τ' ((1, -1), t) := by
    rw [hpRval]
    exact (hcorners t).2.2.1
  have hCeq (t : I01) : f (pC t) = τ' ((1, 1), t) := by
    rw [hpCval]
    exact (hcorners t).2.2.2
  have hAQ := retained_piece_frontier_preimage f hfZ hAS
  have hMQ := retained_piece_frontier_preimage f hfZ hMS
  have hCQ := retained_piece_frontier_preimage f hfZ hCS
  have hmark (i s : Bool) := original_strip_arm_frontier_inter f (c i) hfZ
    (hcS i) (hcQ i) (farArmParameter s) (hfar s)
  obtain ⟨gU, jUA, jUS, jUC, hgU, hballU, hgUA, hgUS, hgUC, himU, hpreU⟩ :=
    exists_marked_upper_resolution_disk_map e hcompat hA hC hWA hWC
      subset_union_right subset_union_right habA habC pA pC hpA hpC
      (hpAval 0) (hpAval 1) (hpCval 0) (hpCval 1) hfA hfC hτ' hAeq hCeq
      Z hτ'Z (by rw [hAQ]) (by rw [hCQ]) (hmark false (!s0)) (hmark true (!s1))
  obtain ⟨nAV, nLV, mLV, nMV, nAMLV, nRV, mRV, nCV, gV, hdata⟩ :=
    exists_marked_alternate_resolution_disk_map e hcompat hA hM hC hWA hLM hRM hWC
      subset_union_right subset_union_right (subset_union_right.trans subset_union_left)
      subset_union_right hLMRM habA habL habC pA pL pR pC hpA hpL hpR hpC
      (hpAval 0) (hpAval 1) (hpLval 0) (hpLval 1) (hpRval 0) (hpRval 1)
      (hpCval 0) (hpCval 1) hfA hfM hfC hτ' hAeq hLeq hReq hCeq
      Z hτ'Z (by rw [hAQ]) (by rw [hMQ]) (by rw [hCQ])
      (hmark false (!s0)) (hmark true s1) (hmark false s0) (hmark true (!s1))
  dsimp only at hdata
  obtain ⟨_, _, _, _, _, _, _, _, hgV, hgVA, hgVL, hgVM, hgVR, hgVC,
    himV, hballV, hpreV⟩ := hdata
  exact ⟨A, M, C, s0, s1, gU, gV, jUA, jUS, jUC, _, _, _, _, _,
    hA, hM, hC, hAM, hMC, hAC, hcover, hgU, hgV, hballU, hballV,
    hgUA, hgUS, hgUC, hgVA, hgVL, hgVM, hgVR, hgVC, himU, himV, hpreU, hpreV⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.StripEndCharts
section
set_option maxHeartbeats 1200000
/-!
# Whole transverse end intervals of the original strips

The original strip map restricts to finite PL charts of its two complete
end intervals. Exact intersections with its arms and the old rim retain
the literal source endpoints. See Dehn039, sections 3 and 7.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- One complete transverse edge at the prescribed longitudinal value. -/
def stripEnd (t : ℝ) : Set P2 := {t} ×ˢ Icc (-1 : ℝ) 1

theorem stripEnd_subset_source (t : unitInterval) : stripEnd t ⊆ source := by
  rintro x ⟨hx, hy⟩
  exact ⟨hx ▸ t.property, hy⟩

theorem stripEnds_eq_union : stripEnds = stripEnd 0 ∪ stripEnd 1 := by
  ext x
  simp only [stripEnds, stripEnd, mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
  tauto

/-- The affine end chart keeps the whole parameter, including both corners. -/
theorem exists_stripEnd_parameter (t : ℝ) :
    IsFinitePLBallPair ℝ (stripEnd t) {(t, -1), (t, 1)} ∧
      ∃ p : I01 ≃ₜ stripEnd t, p.IsFinitePL ∧
        ∀ s : I01, (p s : P2) = (t, 2 * (s : ℝ) - 1) := by
  let A : ℝ →ᴬ[ℝ] P2 := (ContinuousAffineMap.const ℝ ℝ t).prod
    ((2 : ℝ) • ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ 1)
  have hAval (s : ℝ) : A s = (t, 2 * s - 1) := rfl
  have hinj : InjOn A I01 := by
    intro x _ y _ h
    have heq := congrArg Prod.snd h
    change 2 * x - 1 = 2 * y - 1 at heq
    linarith
  have himage : A '' I01 = stripEnd t := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨rfl, by constructor <;> dsimp [A] <;> linarith [hs.1, hs.2]⟩
    · rintro ⟨hx, hy⟩
      refine ⟨(x.2 + 1) / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [hAval]
      exact Prod.ext hx.symm (by ring)
  have hball : IsFinitePLBallPair ℝ (stripEnd t) {(t, -1), (t, 1)} := by
    have h := isFinitePLBallPair_affine_interval zero_lt_one A hinj
    rw [himage] at h
    simpa only [hAval, mul_zero, zero_sub, mul_one, sub_self,
      show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have hA : FinitePiecewiseAffineOn A I01 :=
    ⟨K, hK, hKs, K.affineOnFaces_affine A⟩
  have hparam := hA.exists_homeomorph_image hinj
  rw [himage] at hparam
  obtain ⟨p, hp, hpval⟩ := hparam
  exact ⟨hball, p, hp, hpval⟩

/-- Restriction of an original strip embedding to a whole end interval. -/
theorem exists_embedded_stripEnd_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : P2 → E) (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (t : unitInterval) :
    IsFinitePLBallPair ℝ (c '' stripEnd t) {c (t, -1), c (t, 1)} ∧
      c (t, -1) ≠ c (t, 1) ∧
      ∃ p : I01 ≃ₜ (c '' stripEnd t), p.IsFinitePL ∧
        ∀ s : I01, (p s : E) = c (t, 2 * (s : ℝ) - 1) := by
  have hsub := stripEnd_subset_source t
  obtain ⟨hW, q, hq, hqval⟩ := exists_stripEnd_parameter t
  have hball : IsFinitePLBallPair ℝ (c '' stripEnd t) {c (t, -1), c (t, 1)} := by
    simpa only [image_pair] using hW.image_of_subset hcPL hsub hci
  have hends : c (t, -1) ≠ c (t, 1) := by
    intro h
    have heq := hci ⟨t.property, by norm_num⟩ ⟨t.property, by norm_num⟩ h
    have h11 := congrArg Prod.snd heq
    norm_num at h11
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hcW : FinitePiecewiseAffineOn c (stripEnd t) := by
    rw [← hKs]
    exact hcPL.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨j, hj, hjval⟩ := hcW.exists_homeomorph_image (hci.mono hsub)
  refine ⟨hball, hends, q.trans j, hq.trans hj, ?_⟩
  intro s
  exact (hjval (q s)).trans (congrArg c (hqval s))

/-- The full old-rim part of a strip is exactly its two complete ends. -/
theorem embedded_strip_inter_old_rim
    {E : Type*} {Q : Set E} (c : P2 → E)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1) :
    (c '' source) ∩ Q = c '' stripEnds := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxQ⟩
    exact ⟨x, ⟨(hcQ x hx).mp hxQ, hx.2⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxS := stripEnds_subset_source hx
    exact ⟨⟨x, hxS, rfl⟩, (hcQ x hxS).mpr hx.1⟩

/-- The strip end and a complete arm meet at their prescribed corner. -/
theorem embedded_stripEnd_inter_arm
    {E : Type*} (c : P2 → E) (hci : InjOn c source)
    (t : unitInterval) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (c '' stripEnd t) ∩ (c '' arm u) = {c (t, u)} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨z, hz, heq⟩⟩
    have hzx := hci (show z ∈ source from ⟨hz.1, hz.2.symm ▸ hu⟩)
      (stripEnd_subset_source t hx) heq
    have hx2 : x.2 = u := by rw [← hzx]; exact hz.2
    exact congrArg c (Prod.ext hx.1 hx2)
  · rintro rfl
    exact ⟨⟨(t, u), ⟨rfl, hu⟩, rfl⟩, ⟨(t, u), ⟨t.property, rfl⟩, rfl⟩⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripExteriorRims
section
set_option maxHeartbeats 1200000
/-!
# The four old rim intervals of the two-strip source decomposition

Construct the three exterior disks and then their four retained old-rim
intervals from the original embedded strips. The middle pair retains its
actual endpoint order, without an orientation or word supplier.
See Dehn039, sections 3 and 7, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- The original strips produce all exterior disks and their actual old-rim
intervals, together with the complete source cover and arm incidence. -/
theorem exists_strip_exterior_disks_with_rim_intervals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : IsFinitePLBallPair P2 S Q) (c : Bool → P2 → E)
    (hcPL : ∀ i, FinitePiecewiseAffineOn (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source)) :
    ∃ (A M C L R : Set E) (s0 s1 : Bool) (u v : E),
      let a0 := c false (0, farArmParameter (!s0))
      let a1 := c false (1, farArmParameter (!s0))
      let l0 := c false (0, farArmParameter s0)
      let l1 := c false (1, farArmParameter s0)
      let r0 := c true (0, farArmParameter s1)
      let r1 := c true (1, farArmParameter s1)
      let c0 := c true (0, farArmParameter (!s1))
      let c1 := c true (1, farArmParameter (!s1))
      let WA := c false '' arm (farArmParameter (!s0))
      let WL := c false '' arm (farArmParameter s0)
      let WR := c true '' arm (farArmParameter s1)
      let WC := c true '' arm (farArmParameter (!s1))
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ WA) ∧
      IsFinitePLBallPair P2 M (((M ∩ Q) ∪ WL) ∪ WR) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ WC) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      (c false '' source) ∩ A = WA ∧ (c false '' source) ∩ M = WL ∧
      (c true '' source) ∩ M = WR ∧ (c true '' source) ∩ C = WC ∧
      Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
      IsFinitePLBallPair ℝ (A ∩ Q) {a0, a1} ∧
      IsFinitePLBallPair ℝ (C ∩ Q) {c0, c1} ∧
      ((u = r0 ∧ v = r1) ∨ (u = r1 ∧ v = r0)) ∧ u ≠ v ∧
      IsFinitePLBallPair ℝ L {l0, u} ∧ IsFinitePLBallPair ℝ R {v, l1} ∧
      Disjoint L R ∧ L ∪ R = M ∩ Q ∧
      L ∩ WL = {l0} ∧ R ∩ WL = {l1} ∧ L ∩ WR = {u} ∧ R ∩ WR = {v} := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0⟩ :=
    exists_strip_exterior_disks hS c hcPL hci hcS hcQ hdisj
  have hfar (s : Bool) : farArmParameter s ∈ Icc (-1 : ℝ) 1 := by
    cases s <;> norm_num [farArmParameter]
  obtain ⟨hWA, hane, _⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter (!s0)) (hfar (!s0))
  obtain ⟨hWL, hlne, _⟩ :=
    exists_embedded_strip_arm_parameter (c false) (hcPL false) (hci false)
      (farArmParameter s0) (hfar s0)
  obtain ⟨hWR, hrne, _⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter s1) (hfar s1)
  obtain ⟨hWC, hcne, _⟩ :=
    exists_embedded_strip_arm_parameter (c true) (hcPL true) (hci true)
      (farArmParameter (!s1)) (hfar (!s1))
  have hWAQ := embedded_strip_arm_inter_old_rim (c false) (hcQ false)
    (farArmParameter (!s0)) (hfar (!s0))
  have hWLQ := embedded_strip_arm_inter_old_rim (c false) (hcQ false)
    (farArmParameter s0) (hfar s0)
  have hWRQ := embedded_strip_arm_inter_old_rim (c true) (hcQ true)
    (farArmParameter s1) (hfar s1)
  have hWCQ := embedded_strip_arm_inter_old_rim (c true) (hcQ true)
    (farArmParameter (!s1)) (hfar (!s1))
  have hAL := outer_disk_old_rim_is_interval hA hWA hane hWAQ
  have hCL := outer_disk_old_rim_is_interval hC hWC hcne hWCQ
  have hWLWR := hdisj.mono (image_mono (arm_far_subset_source s0))
    (image_mono (arm_far_subset_source s1))
  obtain ⟨L, R, u, v, hpair, huv, hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ⟩ :=
    exists_middle_disk_old_rim_intervals hM hWL hWR hlne hrne hWLWR hWLQ hWRQ
  exact ⟨A, M, C, L, R, s0, s1, u, v, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0, hAL, hCL, pair_eq_pair_iff.mp hpair,
    huv, hL, hR, hLR, hLRQ, hLW, hRW, hLZ, hRZ⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalRimComplement
section
set_option maxHeartbeats 1200000
/-!
# The seven-interval complement in the complete original rim

Remove the outer A interval from the old disk boundary. Its complement is
exactly the two middle intervals, the C interval, and all four complete
strip ends. This identifies the carrier of the original complementary
traversal, without a supplied boundary parametrization. See Dehn039,
sections 3 and 7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- The complementary old rim is constructed from the actual exterior
pieces and the complete original strip ends. Its overlap with the A rim
is exactly the original two A-arm endpoints. -/
theorem original_rim_complement_is_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q A M C : Set E} (hS : IsFinitePLBallPair P2 S Q)
    (c : Bool → P2 → E)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hAM : Disjoint A M) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1)
    (h0A : (c false '' source) ∩ A = c false '' arm u)
    (hA1 : Disjoint A (c true '' source))
    (hAI : IsFinitePLBallPair ℝ (A ∩ Q) {c false (0, u), c false (1, u)})
    (hab : c false (0, u) ≠ c false (1, u)) :
    let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' stripEnds) ∪ (c true '' stripEnds))
    IsFinitePLBallPair ℝ V {c false (0, u), c false (1, u)} ∧
      (A ∩ Q) ∪ V = Q ∧
      (A ∩ Q) ∩ V = {c false (0, u), c false (1, u)} := by
  let U := A ∩ Q
  let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' stripEnds) ∪ (c true '' stripEnds))
  have hend (i : Bool) : (c i '' source) ∩ Q = c i '' stripEnds :=
    embedded_strip_inter_old_rim (c i) (hcQ i)
  have hUVcover : U ∪ V = Q := by
    ext x
    constructor
    · rintro (hx | (hx | hx) | hx | hx)
      · exact hx.2
      · exact hx.2
      · exact hx.2
      · exact ((hend false).symm.subset hx).2
      · exact ((hend true).symm.subset hx).2
    · intro hx
      have hxS := hS.1 hx
      rw [← hcover] at hxS
      rcases hxS with ((hxA | hxM) | hxC) | hx0 | hx1
      · exact Or.inl ⟨hxA, hx⟩
      · exact Or.inr (Or.inl (Or.inl ⟨hxM, hx⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨hxC, hx⟩))
      · exact Or.inr (Or.inr (Or.inl ((hend false).subset ⟨hx0, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr ((hend true).subset ⟨hx1, hx⟩)))
  have hUVinter : U ∩ V = {c false (0, u), c false (1, u)} := by
    have harmQ := embedded_strip_arm_inter_old_rim (c false) (hcQ false) u hu
    ext x
    constructor
    · rintro ⟨hxU, (hx | hx) | hx | hx⟩
      · exact (Set.disjoint_left.mp hAM hxU.1 hx.1).elim
      · exact (Set.disjoint_left.mp hAC hxU.1 hx.1).elim
      · exact harmQ.subset ⟨h0A.subset ⟨((hend false).symm.subset hx).1, hxU.1⟩,
          hxU.2⟩
      · exact (Set.disjoint_left.mp hA1 hxU.1 ((hend true).symm.subset hx).1).elim
    · intro hx
      have hxU := hAI.1 hx
      have hxArm := (harmQ.symm.subset hx).1
      exact ⟨hxU, Or.inr (Or.inl ((hend false).subset
        ⟨(h0A.symm.subset hxArm).1, hxU.2⟩))⟩
  obtain ⟨W, hW, hUW, hUWinter⟩ :=
    hS.exists_boundary_arc_complement hAI inter_subset_right hab
  have hWV : W = V := by
    apply Subset.antisymm
    · intro x hxW
      have hxQ := hUW.subset (Or.inr hxW)
      rcases hUVcover.symm.subset hxQ with hxU | hxV
      · exact (hUVinter.symm.subset (hUWinter.subset ⟨hxU, hxW⟩)).2
      · exact hxV
    · intro x hxV
      have hxQ := hUVcover.subset (Or.inr hxV)
      rcases hUW.symm.subset hxQ with hxU | hxW
      · exact (hUWinter.symm.subset (hUVinter.subset ⟨hxU, hxV⟩)).2
      · exact hxW
  refine ⟨?_, hUVcover, hUVinter⟩
  simpa only [hWV] using hW

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalStripEndPaths
section
set_option maxHeartbeats 1200000
/-!
# The literal outer-to-middle paths on original strip ends

Use the original strip map, the selected arm sign, and the affine full
end parameter. These paths supply the four connecting intervals of the
old rim traversal. See Dehn039, section 7.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- The selected outer-to-middle parameter runs along the entire end. -/
def originalStripEndParameter (sign : Bool) (s : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * farArmParameter (!sign) + (s : ℝ) * farArmParameter sign

theorem originalStripEndParameter_mem (sign : Bool) (s : unitInterval) :
    originalStripEndParameter sign s ∈ Icc (-1 : ℝ) 1 := by
  cases sign <;> simp only [originalStripEndParameter, farArmParameter, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg, mul_one] <;>
    constructor <;> linarith [s.property.1, s.property.2]

@[simp] theorem originalStripEndParameter_zero (sign : Bool) :
    originalStripEndParameter sign 0 = farArmParameter (!sign) := by
  simp [originalStripEndParameter]

@[simp] theorem originalStripEndParameter_one (sign : Bool) :
    originalStripEndParameter sign 1 = farArmParameter sign := by
  simp [originalStripEndParameter]

/-- An actual old-source end path, oriented from the outer arm to the middle arm. -/
def originalStripEndPath {E : Type*} [TopologicalSpace E]
    (c : P2 → E) (hc : ContinuousOn c source) (t : unitInterval) (sign : Bool) :
    Path (c (t, farArmParameter (!sign))) (c (t, farArmParameter sign)) where
  toFun s := c (t, originalStripEndParameter sign s)
  continuous_toFun := hc.comp_continuous (by
    dsimp [originalStripEndParameter]
    fun_prop) (fun s ↦ ⟨t.property, originalStripEndParameter_mem sign s⟩)
  source' := by simp
  target' := by simp

theorem originalStripEndPath_val {E : Type*} [TopologicalSpace E]
    (c : P2 → E) (hc : ContinuousOn c source) (t : unitInterval) (sign : Bool)
    (s : unitInterval) :
    originalStripEndPath c hc t sign s = c (t, originalStripEndParameter sign s) := rfl

theorem originalStripEndPath_mem {E : Type*} [TopologicalSpace E]
    (c : P2 → E) (hc : ContinuousOn c source) (t : unitInterval) (sign : Bool)
    (s : unitInterval) :
    originalStripEndPath c hc t sign s ∈ c '' stripEnd t :=
  ⟨(t, originalStripEndParameter sign s),
    ⟨rfl, originalStripEndParameter_mem sign s⟩, rfl⟩

theorem originalStripEndPath_mem_ends {E : Type*} [TopologicalSpace E]
    (c : P2 → E) (hc : ContinuousOn c source) (t : unitInterval) (sign : Bool)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    originalStripEndPath c hc t sign s ∈ c '' stripEnds :=
  ⟨(t, originalStripEndParameter sign s),
    ⟨ht, originalStripEndParameter_mem sign s⟩, rfl⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.TwoIntervalRimTraversal
section
set_option maxHeartbeats 1200000
/-!
# Complete marked rim traversal from two complementary intervals

An actual path through the complementary interval is compared with its
constructed chart inside that interval. The result retains a whole finite
PL rim homeomorphism, its basepoint, and every marked loop value.
-/

set_option autoImplicit false

open Set Metric

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct a complete normalized rim and its homotopy from one original
interval chart and an actual path through its entire complementary interval. -/
theorem exists_marked_two_interval_rim_traversal
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] {Q U V : Set E} {a b : E} {Z : Set X}
    (hab : a ≠ b) (hUV : U ∩ V = {a, b}) (hcover : U ∪ V = Q)
    (hV : IsFinitePLBallPair ℝ V {a, b})
    (p : I01 ≃ₜ U) (hp : p.IsFinitePL)
    (hp0 : (p (0 : unitInterval) : E) = a) (hp1 : (p (1 : unitInterval) : E) = b)
    (f : E → X) (hf : ContinuousOn f Q) (hfZ : MapsTo f Q Z)
    (P : Path a b) (hP : ∀ t, P t ∈ V) {x y : Z} (A B : Path x y)
    (hA : ∀ t : I01, (A t : X) = f (p t))
    (hB : ∀ t : I01, (B t : X) = f (P t)) :
    ∃ (H : Q2 ≃ₜ Q) (R : Path x x), H.IsFinitePL ∧
      (H squareRimBase : E) = a ∧
      (∀ t : I01, (R t : X) = f (H (squareRimLoop t))) ∧
      R.Homotopic (A.trans B.symm) := by
  obtain ⟨q, hq, hq0, hq1⟩ := hV.exists_unitInterval_chart_with_endpoints hab
  obtain ⟨G, hG, _, _, hbase, hloop⟩ :=
    exists_squareRim_two_interval_normalization hab hUV p q hp hq hp0 hp1 hq0 hq1
  let H : Q2 ≃ₜ Q := (Homeomorph.setCongr rfl).trans
    (G.trans (Homeomorph.setCongr hcover))
  have hH : H.IsFinitePL := hG.setCongr rfl hcover
  have hVQ : V ⊆ Q := subset_union_right.trans hcover.subset
  have hx : (x : X) = f a := by simpa only [Path.source] using hB 0
  have hy : (y : X) = f b := by simpa only [Path.target] using hB 1
  let C : Path x y :=
    { toFun t := ⟨f (q t), hfZ (hVQ (q t).property)⟩
      continuous_toFun := (hf.comp_continuous
        (continuous_subtype_val.comp q.continuous) (fun t ↦ hVQ (q t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f hq0).trans hx.symm)
      target' := Subtype.ext ((congrArg f hq1).trans hy.symm) }
  have hhom : C.Homotopic B :=
    marked_interval_paths_homotopic q f (hf.mono hVQ) (hfZ.mono hVQ Subset.rfl)
      ((intervalChartPath q).cast hq0.symm hq1.symm) P
      (fun t ↦ (q t).property) hP C B (fun _ ↦ rfl) hB
  have hval (t : I01) : ((A.trans C.symm) t : X) = f (H (squareRimLoop t)) := by
    have hv := congrArg (fun r : Path a a ↦ r t) hloop
    change (G (squareRimLoop t) : E) =
      (((intervalChartPath p).cast hp0.symm hp1.symm).trans
        ((intervalChartPath q).cast hq0.symm hq1.symm).symm) t at hv
    change ((A.trans C.symm) t : X) = f (G (squareRimLoop t))
    rw [hv]
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hA _
    · rfl
  exact ⟨H, A.trans C.symm, hH, hbase, hval, (Path.Homotopic.refl A).hcomp hhom.symm₂⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OriginalRimTraversal
section
set_option maxHeartbeats 1200000
/-!
# The complete old rim from its actual seven-piece complementary path

Construct the complementary path through the two middle intervals, C,
and the four original strip ends. Normalize the entire original rim and
compare its literal target loop in the original mark. See Dehn039,
section 7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Assemble the actual seven-piece complement and construct its entire
marked rim. Only source paths in the actual exterior intervals are used;
the full-rim homeomorphism and marked homotopy are conclusions. -/
theorem exists_original_rim_traversal_of_exterior_paths
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] {S Q A M C : Set E} (hS : IsFinitePLBallPair P2 S Q)
    (c : Bool → P2 → E) (hc : ∀ i, ContinuousOn (c i) source)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hAM : Disjoint A M) (hAC : Disjoint A C)
    (hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S)
    (s0 s1 : Bool)
    (h0A : (c false '' source) ∩ A = c false '' arm (farArmParameter (!s0)))
    (hA1 : Disjoint A (c true '' source))
    (hAI : IsFinitePLBallPair ℝ (A ∩ Q)
      {c false (0, farArmParameter (!s0)), c false (1, farArmParameter (!s0))})
    (hab : c false (0, farArmParameter (!s0)) ≠ c false (1, farArmParameter (!s0)))
    (pA : I01 ≃ₜ (A ∩ Q : Set E)) (hpA : pA.IsFinitePL)
    (hpA0 : (pA (0 : unitInterval) : E) = c false (0, farArmParameter (!s0)))
    (hpA1 : (pA (1 : unitInterval) : E) = c false (1, farArmParameter (!s0)))
    (s t : unitInterval) (hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (L : Path (c false (0, farArmParameter s0)) (c true (s, farArmParameter s1)))
    (K : Path (c true (s, farArmParameter (!s1))) (c true (t, farArmParameter (!s1))))
    (N : Path (c true (t, farArmParameter s1)) (c false (1, farArmParameter s0)))
    (hL : ∀ r, L r ∈ M ∩ Q) (hK : ∀ r, K r ∈ C ∩ Q) (hN : ∀ r, N r ∈ M ∩ Q)
    {Z : Set X} (f : E → X) (hf : ContinuousOn f Q) (hfZ : MapsTo f Q Z)
    {x y : Z} (a : Path x y) (ha : ∀ r : I01, (a r : X) = f (pA r)) :
    let P := ((((((originalStripEndPath (c false) (hc false) 0 s0).trans L).trans
      (originalStripEndPath (c true) (hc true) s s1).symm).trans K).trans
      (originalStripEndPath (c true) (hc true) t s1)).trans N).trans
      (originalStripEndPath (c false) (hc false) 1 s0).symm
    ∃ (H : Q2 ≃ₜ Q) (R : Path x x) (B : Path x y), H.IsFinitePL ∧
      (H squareRimBase : E) = c false (0, farArmParameter (!s0)) ∧
      (∀ r : I01, (B r : X) = f (P r)) ∧
      (∀ r : I01, (R r : X) = f (H (squareRimLoop r))) ∧
      R.Homotopic (a.trans B.symm) := by
  let V := ((M ∩ Q) ∪ (C ∩ Q)) ∪ ((c false '' stripEnds) ∪ (c true '' stripEnds))
  have hfar : farArmParameter (!s0) ∈ Icc (-1 : ℝ) 1 := by
    cases s0 <;> norm_num [farArmParameter]
  obtain ⟨hV, hUV, hi⟩ := original_rim_complement_is_interval hS c hcQ hAM hAC
    hcover (farArmParameter (!s0)) hfar h0A hA1 hAI hab
  have hVQ : V ⊆ Q := subset_union_right.trans hUV.subset
  let P := ((((((originalStripEndPath (c false) (hc false) 0 s0).trans L).trans
    (originalStripEndPath (c true) (hc true) s s1).symm).trans K).trans
    (originalStripEndPath (c true) (hc true) t s1)).trans N).trans
    (originalStripEndPath (c false) (hc false) 1 s0).symm
  have htrans {a b d : E} (p : Path a b) (q : Path b d)
      (hp : ∀ r, p r ∈ V) (hq : ∀ r, q r ∈ V) : ∀ r, p.trans q r ∈ V := by
    intro r
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  have hEnd0 (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1)
      (r : unitInterval) : originalStripEndPath (c false) (hc false) v s0 r ∈ V :=
    Or.inr (Or.inl (originalStripEndPath_mem_ends (c false) (hc false) v s0 hv r))
  have hEnd1 (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1)
      (r : unitInterval) : originalStripEndPath (c true) (hc true) v s1 r ∈ V :=
    Or.inr (Or.inr (originalStripEndPath_mem_ends (c true) (hc true) v s1 hv r))
  have hPV : ∀ r, P r ∈ V :=
    htrans _ _ (htrans _ _ (htrans _ _ (htrans _ _ (htrans _ _ (htrans _ _
      (hEnd0 0 (by simp)) (fun r ↦ Or.inl (Or.inl (hL r))))
      (fun r ↦ hEnd1 s hs (unitInterval.symm r))) (fun r ↦ Or.inl (Or.inr (hK r))))
      (hEnd1 t ht)) (fun r ↦ Or.inl (Or.inl (hN r))))
      (fun r ↦ hEnd0 1 (by simp) (unitInterval.symm r))
  have hx : (x : X) = f (c false (0, farArmParameter (!s0))) := by
    simpa only [Path.source, hpA0] using ha 0
  have hy : (y : X) = f (c false (1, farArmParameter (!s0))) := by
    simpa only [Path.target, hpA1] using ha 1
  let B : Path x y :=
    { toFun r := ⟨f (P r), hfZ (hVQ (hPV r))⟩
      continuous_toFun := (hf.comp_continuous P.continuous
        (fun r ↦ hVQ (hPV r))).subtype_mk _
      source' := Subtype.ext ((congrArg f P.source).trans hx.symm)
      target' := Subtype.ext ((congrArg f P.target).trans hy.symm) }
  obtain ⟨H, R, hH, hbase, hR, hhom⟩ := exists_marked_two_interval_rim_traversal
    hab hi hUV hV pA hpA hpA0 hpA1 f hf hfZ P hPV a B ha (fun _ ↦ rfl)
  exact ⟨H, R, B, hH, hbase, fun _ ↦ rfl, hR, hhom⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end
