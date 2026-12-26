-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL051

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondStrictPoints
section
set_option maxHeartbeats 1200000
/-!
# Strict-sign points supplied by the prescribed joint map

A point in a source quarter off both radii maps off both coordinate
planes. This constructs the joint witnesses used by the connected
frontier argument in Dehn039d without an affine assumption on the map.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signedTubeQuarter_point_off_radii (eps delta : Bool) :
    ∃ x ∈ signedTubeQuarter eps delta,
      x ∉ signedTubeRadius 0 delta ∧ x ∉ signedTubeRadius 1 eps := by
  let x : P2 := (1 / 2 : ℝ) • signedTubeCorner 1 eps +
    (1 / 2 : ℝ) • signedTubeCorner 0 delta
  have hc₁ : signedTubeCorner 1 eps ∈ signedTubeQuarter eps delta :=
    subset_convexHull ℝ _ ⟨1, rfl⟩
  have hc₀ : signedTubeCorner 0 delta ∈ signedTubeQuarter eps delta :=
    subset_convexHull ℝ _ ⟨2, rfl⟩
  have hx : x ∈ signedTubeQuarter eps delta :=
    (convex_convexHull ℝ _) hc₁ hc₀ (by norm_num) (by norm_num) (by norm_num)
  refine ⟨x, hx, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have he := congrArg Prod.fst heq
    cases eps <;> cases delta <;> norm_num [x, signedTubeCorner] at he
  · rintro ⟨a, b, ha, hb, hab, heq⟩
    have he := congrArg Prod.snd heq
    cases eps <;> cases delta <;> norm_num [x, signedTubeCorner] at he

/-- Exact quarter preimages of the same diamond map construct every
strict local sign combination, including a prescribed chart reflection. -/
theorem exists_strict_point_of_signed_diamond_quarters
    {E : Type*} [TopologicalSpace E] (J : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool)
    (G : signedTubeDiamond ≃ₜ J)
    (hquarter : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector J c eta eps delta)
    (signs : Fin 2 → Bool) :
    ∃ y ∈ J, ∀ i : Fin 2, if signs i then 0 < c i y else c i y < 0 := by
  let eps := signedTubeReindex (eta 0) (signs 0)
  let delta := signedTubeReindex (eta 1) (signs 1)
  obtain ⟨x, hx, hxr₀, hxr₁⟩ := exists_signedTubeQuarter_point_off_radii eps delta
  let xd : signedTubeDiamond := ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩⟩
  have hq := (hquarter eps delta xd).mp hx
  have hn₀ : c 0 (G xd) ≠ 0 := by
    intro hz
    have hother : (G xd : E) ∈ signedCoordinateSector J c eta (!eps) delta := by
      refine ⟨(G xd).property, ?_, hq.2.2⟩
      rw [hz]
      cases signedTubeReindex (eta 0) (!eps) <;> exact le_rfl
    have hi := (signedTube_quarter_inter_eps eps delta).subset
      ⟨hx, (hquarter (!eps) delta xd).mpr hother⟩
    exact hxr₀ hi
  have hn₁ : c 1 (G xd) ≠ 0 := by
    intro hz
    have hother : (G xd : E) ∈ signedCoordinateSector J c eta eps (!delta) := by
      refine ⟨(G xd).property, hq.2.1, ?_⟩
      rw [hz]
      cases signedTubeReindex (eta 1) (!delta) <;> exact le_rfl
    have hi := (signedTube_quarter_inter_delta eps delta).subset
      ⟨hx, (hquarter eps (!delta) xd).mpr hother⟩
    exact hxr₁ hi
  have hcut₀ : signedCoordinateCut (signs 0) (c 0 (G xd)) := by
    simpa only [eps, signedTubeReindex_involutive] using hq.2.1
  have hcut₁ : signedCoordinateCut (signs 1) (c 1 (G xd)) := by
    simpa only [delta, signedTubeReindex_involutive] using hq.2.2
  refine ⟨G xd, (G xd).property, ?_⟩
  intro i
  fin_cases i
  · change if signs 0 then 0 < c 0 (G xd) else c 0 (G xd) < 0
    cases hs : signs 0 <;> simp only [signedCoordinateCut, hs,
      Bool.false_eq_true, ↓reduceIte] at hcut₀ ⊢
    · exact lt_of_le_of_ne hcut₀ hn₀
    · exact lt_of_le_of_ne hcut₀ hn₀.symm
  · change if signs 1 then 0 < c 1 (G xd) else c 1 (G xd) < 0
    cases hs : signs 1 <;> simp only [signedCoordinateCut, hs,
      Bool.false_eq_true, ↓reduceIte] at hcut₁ ⊢
    · exact lt_of_le_of_ne hcut₁ hn₁
    · exact lt_of_le_of_ne hcut₁ hn₁.symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcJointStrictPoints
section
set_option maxHeartbeats 1200000
/-!
# Strict local sector points in actual original joints

The original joint construction supplies every strict-sign point in
either incident vertex chart. The witness uses its actual diamond map
and the sign transport retained by that same construction.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_joint_strict_point
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s) (signs : Fin 2 → Bool) :
    ∃ z ∈ (K.barycentricDualBlock s).space,
      z ∈ ((K.barycentricDualBlock {(v : E)}).link v).space ∧
      ∀ i : Fin 2, if signs i then 0 < B v (g z) i.castSucc
        else B v (g z) i.castSucc < 0 := by
  obtain ⟨p, T, G, hG, hps, hquarter, hradius, hsheetMap, hcenter, hcorners,
    hquarterMap, hradiusMap, hregJ, hmiss, harcJ, hlinks, hne, hgeometry, hchange⟩ :=
    exists_original_signed_tube_joint_restrictions hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard
  obtain ⟨eta, heta, htransport⟩ := hchange v hvs
  have hlocal (eps delta : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector (K.barycentricDualBlock s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta := by
    rw [hquarter]
    change ((G x : E) ∈ (K.barycentricDualBlock s).space ∧
      (if eps then 0 ≤ B p (g (G x)) 0 else B p (g (G x)) 0 ≤ 0) ∧
      (if delta then 0 ≤ B p (g (G x)) 1 else B p (g (G x)) 1 ≤ 0)) ↔ _
    exact and_congr Iff.rfl (and_congr
      (htransport 0 eps (G x) (G x).property)
      (htransport 1 delta (G x) (G x).property))
  obtain ⟨z, hz, hstrict⟩ := exists_strict_point_of_signed_diamond_quarters
    (K.barycentricDualBlock s).space (fun i z => B v (g z) i.castSucc) eta G hlocal signs
  exact ⟨z, hz, hlinks v hvs hz, hstrict⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.StrictCoordinateFrontierPatch
section
set_option maxHeartbeats 1200000
/-!
# Connected strict-sign patches on a convex frontier

Radial normalization identifies each strict coordinate wedge with its
frontier patch. This supplies the connectedness argument in Dehn039d
for a sector bounded by two disjoint interior joints.
-/

set_option autoImplicit false

open Set Metric Filter
open scoped Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

/-- The open wedge determined by the first two coordinate signs. -/
def strictCoordinateWedge (signs : Fin 2 → Bool) : Set V3 :=
  {x | ∀ i : Fin 2, if signs i then 0 < x i.castSucc else x i.castSucc < 0}

theorem strictCoordinateWedge_convex (signs : Fin 2 → Bool) :
    Convex ℝ (strictCoordinateWedge signs) := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  change if signs i then 0 < a * x i.castSucc + b * y i.castSucc
    else a * x i.castSucc + b * y i.castSucc < 0
  cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hxi hyi ⊢
  · have hax := mul_nonpos_of_nonneg_of_nonpos ha hxi.le
    have hby := mul_nonpos_of_nonneg_of_nonpos hb hyi.le
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      have : b = 1 := by linarith
      simpa only [this, zero_mul, one_mul, zero_add] using hyi
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hxi) hby
  · have hax := mul_nonneg ha hxi.le
    have hby := mul_nonneg hb hyi.le
    rcases eq_or_lt_of_le ha with h | h
    · subst a
      have : b = 1 := by linarith
      simpa only [this, zero_mul, one_mul, zero_add] using hyi
    · exact add_pos_of_pos_of_nonneg (mul_pos h hxi) hby

theorem strictCoordinateWedge_nonempty (signs : Fin 2 → Bool) :
    (strictCoordinateWedge signs).Nonempty := by
  refine ⟨![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 0], ?_⟩
  intro i
  fin_cases i
  · change if signs 0 then 0 < (if signs 0 then (1 : ℝ) else -1)
      else (if signs 0 then (1 : ℝ) else -1) < 0
    cases signs 0 <;> norm_num
  · change if signs 1 then 0 < (if signs 1 then (1 : ℝ) else -1)
      else (if signs 1 then (1 : ℝ) else -1) < 0
    cases signs 1 <;> norm_num

theorem strictCoordinateWedge_ne_zero {signs : Fin 2 → Bool}
    {x : V3} (hx : x ∈ strictCoordinateWedge signs) : x ≠ 0 := by
  intro h
  have hx0 := hx 0
  subst x
  cases signs 0 <;> simp at hx0

theorem strictCoordinateWedge_smul {signs : Fin 2 → Bool}
    {x : V3} (hx : x ∈ strictCoordinateWedge signs) {r : ℝ} (hr : 0 < r) :
    r • x ∈ strictCoordinateWedge signs := by
  intro i
  have hxi := hx i
  change if signs i then 0 < r * x i.castSucc else r * x i.castSucc < 0
  cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hxi ⊢
  · exact mul_neg_of_pos_of_neg hr hxi
  · exact mul_pos hr hxi

/-- Strict signs leave a connected, nonempty patch on the same convex frontier. -/
theorem isConnected_strictCoordinate_frontier_patch {C : Set V3}
    (hC : IsCompact C) (hcv : Convex ℝ C) (hzero : (0 : V3) ∈ interior C)
    (signs : Fin 2 → Bool) :
    IsConnected (frontier C ∩ strictCoordinateWedge signs) := by
  let r : V3 → V3 := fun x => (gauge C x)⁻¹ • x
  have hrad (x : V3) (hx : x ∈ strictCoordinateWedge signs) :
      0 < (gauge C x)⁻¹ ∧ r x ∈ frontier C :=
    hC.gauge_inv_smul_mem_frontier hcv hzero (strictCoordinateWedge_ne_zero hx)
  have hr : ContinuousOn r (strictCoordinateWedge signs) := by
    have hginv : ContinuousOn (fun x => (gauge C x)⁻¹) (strictCoordinateWedge signs) := by
      apply (continuous_gauge hcv (mem_interior_iff_mem_nhds.mp hzero)).continuousOn.inv₀
      intro x hx h
      exact (hrad x hx).1.ne' (by simp only [h, inv_zero])
    exact hginv.smul continuous_id.continuousOn
  have himage : r '' strictCoordinateWedge signs =
      frontier C ∩ strictCoordinateWedge signs := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hrad x hx).2, strictCoordinateWedge_smul hx (hrad x hx).1⟩
    · rintro ⟨hy, hys⟩
      refine ⟨y, hys, ?_⟩
      have hg := (gauge_eq_one_iff_mem_frontier hcv
        (mem_interior_iff_mem_nhds.mp hzero)).mpr hy
      simp only [r, hg, inv_one, one_smul]
  rw [← himage]
  exact ((strictCoordinateWedge_convex signs).isConnected
    (strictCoordinateWedge_nonempty signs)).image r hr

/-- Two disjoint closed sets which both meet the strict-sign patch cannot
cover it. The conclusion avoids both whole sets, not just their sectors. -/
theorem exists_strict_frontier_point_outside_two_closed_sets
    {C J₀ J₁ : Set V3} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (signs : Fin 2 → Bool)
    (hJ₀ : IsClosed J₀) (hJ₁ : IsClosed J₁) (hdisj : Disjoint J₀ J₁)
    (hmeet₀ : (frontier C ∩ strictCoordinateWedge signs ∩ J₀).Nonempty)
    (hmeet₁ : (frontier C ∩ strictCoordinateWedge signs ∩ J₁).Nonempty) :
    ∃ y ∈ frontier C, y ∈ strictCoordinateWedge signs ∧ y ∉ J₀ ∧ y ∉ J₁ := by
  by_contra h
  have hcover : frontier C ∩ strictCoordinateWedge signs ⊆ J₀ ∪ J₁ := by
    intro y hy
    by_contra hn
    exact h ⟨y, hy.1, hy.2, fun h₀ => hn (Or.inl h₀), fun h₁ => hn (Or.inr h₁)⟩
  obtain ⟨y, hy, hy₀, hy₁⟩ := isPreconnected_closed_iff.mp
    (isConnected_strictCoordinate_frontier_patch hC hcv hzero signs).isPreconnected
    J₀ J₁ hJ₀ hJ₁ hcover hmeet₀ hmeet₁
  exact Set.disjoint_left.mp hdisj hy₀ hy₁

/-- Transfer the connected-patch construction through one fixed convex
chart. Both compact sets and both witnesses stay in that same chart. -/
theorem exists_strict_chart_frontier_point_outside_two_compact_sets
    {E : Type*} [NormedAddCommGroup E] {V : Set E} {C : Set V3}
    (theta : V ≃ₜ C) (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (J : Bool → Set E)
    (hJ : ∀ j, IsCompact (J j)) (hJV : ∀ j, J j ⊆ V)
    (hdisj : Disjoint (J false) (J true)) (signs : Fin 2 → Bool)
    (hmeet : ∀ j, ∃ z : V, (z : E) ∈ J j ∧
      (theta z : V3) ∈ frontier C ∧ (theta z : V3) ∈ strictCoordinateWedge signs) :
    ∃ z : V, (theta z : V3) ∈ frontier C ∧
      (theta z : V3) ∈ strictCoordinateWedge signs ∧ ∀ j, (z : E) ∉ J j := by
  let f (j : Bool) : J j → V3 := fun x => theta ⟨x, hJV j x.property⟩
  have hf (j : Bool) : Continuous (f j) :=
    continuous_subtype_val.comp (theta.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hc (j : Bool) : IsCompact (range (f j)) := by
    letI : CompactSpace (J j) := isCompact_iff_compactSpace.mp (hJ j)
    exact isCompact_range (hf j)
  have hd : Disjoint (range (f false)) (range (f true)) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨a, ha⟩ ⟨b, hb⟩
    have he : (a : E) = b := congrArg Subtype.val
      (theta.injective (Subtype.ext (ha.trans hb.symm)))
    exact Set.disjoint_left.mp hdisj a.property (he ▸ b.property)
  have hm (j : Bool) : (frontier C ∩ strictCoordinateWedge signs ∩ range (f j)).Nonempty := by
    obtain ⟨z, hz, hfront, hstrict⟩ := hmeet j
    exact ⟨theta z, ⟨hfront, hstrict⟩, ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨y, hy, hs, hn₀, hn₁⟩ := exists_strict_frontier_point_outside_two_closed_sets
    hC hcv hzero signs (hc false).isClosed (hc true).isClosed hd (hm false) (hm true)
  have hyC : y ∈ C := hC.isClosed.closure_eq ▸ frontier_subset_closure hy
  let z : V := theta.symm ⟨y, hyC⟩
  have htheta : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
  refine ⟨z, htheta.symm ▸ hy, htheta.symm ▸ hs, ?_⟩
  intro j hz
  have hfmem : y ∈ range (f j) := ⟨⟨z, hz⟩, htheta⟩
  cases j
  · exact hn₀ hfmem
  · exact hn₁ hfmem

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcInteriorSectorExterior
section
set_option maxHeartbeats 1200000
/-!
# Exterior points of interior signed tube sectors

The same retained convex chart has a connected strict-sign frontier
patch. Each of the two actual adjacent joints meets that patch by its
constructed diamond map. Disjointness prevents the joints from covering
the patch and produces the exterior point required by Dehn039d.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
theorem exists_original_interior_sector_exterior_point
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (C0 : Set V3) (theta : (K.barycentricDualBlock {(v : E)}).space ≃ₜ C0)
    (hC : IsCompact C0) (hcv : Convex ℝ C0) (hzero : (0 : V3) ∈ interior C0)
    (hlink : ∀ z : (K.barycentricDualBlock {(v : E)}).space,
      (z : E) ∈ ((K.barycentricDualBlock {(v : E)}).link v).space ↔
        (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ i : Fin 2, ∀ z : (K.barycentricDualBlock {(v : E)}).space,
      ((theta z : V3) i.castSucc = 0 ↔ B v (g z) i.castSucc = 0) ∧
      (0 ≤ (theta z : V3) i.castSucc ↔ 0 ≤ B v (g z) i.castSucc))
    (signs : Fin 2 → Bool) :
    ∃ z ∈ ((M reg).barycentricDualBlock {(v : E)}).space,
      z ∈ ((K.barycentricDualBlock {(v : E)}).link v).space ∧
      (∀ j, z ∉ (K.barycentricDualBlock (s j)).space) ∧
      z ∉ (M fr).space ∧ (∀ i, z ∉ (M (sheet i)).space) ∧
      ∀ i : Fin 2, if signs i then 0 < B v (g z) i.castSucc
        else B v (g z) i.castSucc < 0 := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  let J := fun j => (K.barycentricDualBlock (s j)).space
  have hJV (j : Bool) : J j ⊆ V.space :=
    space_subset_of_le (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJ (j : Bool) : IsCompact (J j) :=
    (K.barycentricDualBlock (s j)).isCompact_space_of_finite (K.barycentricDualBlock_finite (s j))
  have hm (j : Bool) : ∃ z : V.space, (z : E) ∈ J j ∧
      (theta z : V3) ∈ frontier C0 ∧ (theta z : V3) ∈ strictCoordinateWedge signs := by
    obtain ⟨z, hzJ, hzlink, hzstrict⟩ := exists_original_joint_strict_point
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB (s j) (hs j) (hcard j) v (hvs j) signs
    let zv : V.space := ⟨z, hJV j hzJ⟩
    refine ⟨zv, hzJ, (hlink zv).mp hzlink, ?_⟩
    intro i
    have hi := hzstrict i
    cases hiSign : signs i <;> simp only [hiSign, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i zv).2.mp h))
    · refine lt_of_le_of_ne ((hmarks i zv).2.mpr hi.le) ?_
      intro hz
      exact hi.ne' ((hmarks i zv).1.mp hz.symm)
  obtain ⟨z, hzfront, hzstrict, hzJ⟩ :=
    exists_strict_chart_frontier_point_outside_two_compact_sets theta hC hcv hzero
      J hJ hJV hdisj signs hm
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hvstar : (v : E) ∈ (K.closedStar v).space := by
    apply (K.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hVsource : MapsTo (fun x => (g x : X)) V.space (B v).source := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨u, hu, htu⟩ := K.exists_original_star_face_of_vertex_dual_face hvK ht
    exact (hB v).1 ((K.closedStar v).convexHull_subset_space hu (htu hxt))
  have hvnot : (v : E) ∉ (M fr).vertices := fun h => hvFr
    ((hfr v (K.vertices_subset_space hvK)).mp ((M fr).vertices_subset_space h))
  have hfoot : V.space ∩ (M fr).space = ∅ := by
    rw [K.barycentricDualBlock_space_inter_subcomplex (M fr) (hMK fr) {(v : E)}]
    exact (M fr).barycentricDualBlock_space_eq_empty_of_not_face
      (Finset.singleton_nonempty (v : E)) hvnot
  have hVconn : IsConnected V.space := by
    apply isConnected_iff_connectedSpace.mpr
    exact theta.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp
      (hcv.isConnected ⟨0, interior_subset hzero⟩))
  have hconn := hVconn.isPreconnected.image (fun x => (g x : X))
    (hgPL.continuousOn.mono hVK)
  have havoid : Disjoint (frontier (interior R)) ((fun x => (g x : X)) '' V.space) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨w, hw, rfl⟩
    exact (hfoot.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset hx)⟩).elim
  have hvA : (g v : X) ∈ A := (harc v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hvR : (g v : X) ∈ interior R := by
    by_contra hn
    exact hvFr ⟨subset_closure (hAR hvA), hn⟩
  have hvV : (v : E) ∈ V.space := by
    rw [show V = K.barycentricSubdivision.closedStar v from
      K.barycentricDualBlock_singleton_eq_closedStar hvK]
    apply (K.barycentricSubdivision.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.barycentricSubdivision.faces ∧
      insert (v : E) {(v : E)} ∈ K.barycentricSubdivision.faces
    have hvJs : {(v : E)} ∈ K.barycentricSubdivision.faces :=
      K.barycentricSubdivision_isSubdivision.vertices_subset hvK
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using hvJs
  have hzR : (g z : X) ∈ interior R :=
    hconn.m76_subset_of_disjoint_frontier isOpen_interior havoid
      ⟨g v, mem_image_of_mem _ hvV, hvR⟩ (mem_image_of_mem _ z.property)
  have hzD : (z : E) ∈ ((M reg).barycentricDualBlock {(v : E)}).space := by
    rw [← K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(v : E)}]
    exact ⟨z.property, (hreg z (hVK z.property)).mpr (interior_subset hzR)⟩
  have hstrict (i : Fin 2) :
      if signs i then 0 < B v (g z) i.castSucc else B v (g z) i.castSucc < 0 := by
    have hi := hzstrict i
    cases hiSign : signs i <;> simp only [hiSign, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i z).2.mpr h))
    · refine lt_of_le_of_ne ((hmarks i z).2.mp hi.le) ?_
      intro hz
      exact hi.ne' ((hmarks i z).1.mpr hz.symm)
  refine ⟨z, hzD, (hlink z).mpr hzfront, hzJ, ?_, ?_, hstrict⟩
  · intro hz
    exact (hfoot.subset ⟨z.property, hz⟩).elim
  · intro i hz
    have heq := ((hB v).2.2.2 i (g z) (hVsource z.property)).mp
      ((hsheet i z (hVK z.property)).mp hz)
    have hi := hstrict i
    cases hiSign : signs i <;> simp only [hiSign, Bool.false_eq_true, ↓reduceIte, heq.2] at hi <;>
      exact lt_irrefl 0 hi

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeFeet
section
set_option maxHeartbeats 1200000
/-!
# The whole radii and outer arcs of the original endpoint feet

Call the actual half-face producer once. Its same aligned convex
parameter constructs each complete coordinate-ray interval, and its
finite inverse transports all four radii together. The actual foot
quarters then determine their complete outer arcs. No foot, radius,
endpoint, map or convex parameter is assumed. See signed-tube B4,
section2, Hudson pp.12--19,58--63 and Alexander pp.6--8.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Construct all four complete endpoint radii and outer quarter arcs,
retaining the same aligned parameter and half-faces. The source inputs
are the original model, marks and selected ordinary chart. See the
approved signed-tube B4 application, section2. -/
theorem exists_original_signed_tube_feet
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hpFr : (g p : X) ∈ frontier R) :
    let V := K.barycentricDualBlock {(p : E)}
    let D := (M reg).barycentricDualBlock {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      IsFinitePLBallPair ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
        IsFinitePLBallPair P2 F (Z ∪ O) ∧ IsFinitePLBallPair ℝ O bZ) ∧
      (∀ (i : Fin 2) (sign : Bool),
        a i sign ≠ (p : E) ∧ IsFinitePLBallPair ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign} ∧
        B (g (a i sign)) i.castSucc = 0 ∧
        if sign then 0 < B (g (a i sign)) i.rev.castSucc
          else B (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ i, rad i false ∩ rad i true = {(p : E)}) ∧
      (∀ (eps delta : Bool), rad 0 eps ∩ rad 1 delta = {(p : E)}) ∧
      (∀ signs : Fin 2 → Bool,
        let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let O := foot signs ∩ Lp
        IsFinitePLBallPair P2 (foot signs) (O ∪ U) ∧
        IsFinitePLBallPair ℝ U {a 0 (signs 1), a 1 (signs 0)} ∧
        IsFinitePLBallPair ℝ O {a 0 (signs 1), a 1 (signs 0)} ∧
        U ∩ O = {a 0 (signs 1), a 1 (signs 0)} ∧
        ∀ i, foot signs ∩ (M (sheet i)).space = rad i (signs i.rev)) ∧
      (⋃ signs : Fin 2 → Bool, foot signs) = V.space ∩ (M fr).space := by
  classical
  let V := K.barycentricDualBlock {(p : E)}
  let Lp := (V.link p).space
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  obtain ⟨C0, L, theta, hC, hcv, h0, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hfeet⟩ := exists_original_signed_tube_faces
      hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet
      p B hsource hface haxis hsheets hregion
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpA : (g p : X) ∈ A :=
    (harc p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have hpstar : (p : E) ∈ (K.closedStar p).space := by
    apply (K.closedStar p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hpV : (p : E) ∈ V.space := by
    apply V.vertices_subset_space
    simpa only [Finset.centroid_singleton, id_eq] using
      K.faceCentroid_mem_barycentricDualBlock_vertices (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(p : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.exists_original_star_face_of_vertex_dual_face hpK hv
    exact hsource ((K.closedStar p).convexHull_subset_space ht (hvt hzv))
  obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource hpstar)) hpFr)
  have hBzero : B (g p) = (0 : V3) := by
    have hz := ((haxis (g p) (hsource hpstar)).mp hpA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (hfront (g p) (hsource hpstar)).mp hpFr
  have hmark (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j) := by
    simpa only [hBzero, sub_zero] using hmarks j z
  have hfrtheta (z : V.space) : (z : E) ∈ (M fr).space ↔ (theta z : V3) 2 = 0 :=
    (hfr z (hVK z.property)).trans
      ((hfront (g z) (hVB z.property)).trans (hmark 2 z).1.symm)
  have hsheettheta (i : Fin 2) (z : V.space) (hzFr : (z : E) ∈ (M fr).space) :
      (z : E) ∈ (M (sheet i)).space ↔ (theta z : V3) i.castSucc = 0 := by
    have hzR : (g z : X) ∈ R := (hhalf (g z) (hVB z.property)).mpr
      ((hfront (g z) (hVB z.property)).mp ((hfr z (hVK z.property)).mp hzFr)).ge
    rw [hsheet i z (hVK z.property), hsheets i (g z) (hVB z.property)]
    simp only [hzR, true_and, (hmark i.castSucc z).1]
  have hside (sign : Bool) (j : Fin 3) (z : V.space) :
      (if sign then 0 ≤ (theta z : V3) j else (theta z : V3) j ≤ 0) ↔
        if sign then 0 ≤ B (g z) j else B (g z) j ≤ 0 := by
    cases sign
    · change (theta z : V3) j ≤ 0 ↔ B (g z) j ≤ 0
      constructor
      · intro hn
        by_contra hp
        have hp' := lt_of_not_ge hp
        exact hp'.ne' ((hmark j z).1.mp
          (le_antisymm hn ((hmark j z).2.mpr hp'.le)))
      · intro hn
        by_contra hp
        have hp' := lt_of_not_ge hp
        exact hp'.ne' ((hmark j z).1.mpr
          (le_antisymm hn ((hmark j z).2.mp hp'.le)))
    · exact (hmark j z).2
  have htheta0 : (theta ⟨p, hpV⟩ : V3) = 0 := by
    ext j
    apply (hmark j ⟨p, hpV⟩).1.mpr
    rw [hBzero]
    rfl
  obtain ⟨q, hq, hqval⟩ := hthetaInv
  have hqin (x : V3) (hx : x ∈ C0) : q x ∈ V.space := by
    rw [← hqval ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have hforward (x : V3) (hx : x ∈ C0) : (theta ⟨q x, hqin x hx⟩ : V3) = x := by
    have he : (⟨q x, hqin x hx⟩ : V.space) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (hqval ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have hback (z : V.space) : q (theta z) = z := by
    rw [← hqval (theta z), theta.symm_apply_apply]
  have hq0 : q 0 = (p : E) := by rw [← htheta0]; exact hback ⟨p, hpV⟩
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, hqin x hx⟩ : V.space) = ⟨q y, hqin y hy⟩ := Subtype.ext he
    have h := congrArg (fun z : V.space => (theta z : V3)) he'
    exact (hforward x hx).symm.trans (h.trans (hforward y hy))
  have hqfront (x : V3) (hx : x ∈ C0) : q x ∈ Lp ↔ x ∈ frontier C0 := by
    rw [hlink ⟨q x, hqin x hx⟩, hforward x hx]
  -- Construct each entire signed ray from the extrema of its actual line section.
  have hray (i : Fin 2) (sign : Bool) : ∃ b : V3,
      b ∈ frontier C0 ∧ b ≠ 0 ∧
      IsFinitePLBallPair ℝ (segment ℝ 0 b) {0, b} ∧
      segment ℝ 0 b = {x | x ∈ C0 ∧ x i.castSucc = 0 ∧ x 2 = 0 ∧
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0} ∧
      segment ℝ 0 b ∩ frontier C0 = {b} := by
    let a : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
      if j = i.rev.castSucc then
        (if sign then 1 else -1 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
    let r : V3 →ᴬ[ℝ] ℝ :=
      ((if sign then 1 else -1 : ℝ) • ContinuousLinearMap.proj i.rev.castSucc).toContinuousAffineMap
    have hleft (t : ℝ) : r (a t) = t := by cases sign <;> simp [a, r]
    have ha0 : a 0 = 0 := by ext j; simp [a]
    have har (x : V3) : a (r x) = x ↔ x i.castSucc = 0 ∧ x 2 = 0 := by
      fin_cases i <;> cases sign <;> simp [a, r, funext_iff, Fin.forall_fin_succ, eq_comm]
    have hrpos (x : V3) : 0 ≤ r x ↔
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0 := by
      cases sign <;> simp [r]
    have hclosed : IsClosed (range a) := by
      have he : range a = {x | a (r x) = x} := by
        ext x
        exact ⟨fun ⟨t, ht⟩ => by
          change a (r x) = x
          rw [← ht, hleft t], fun h => ⟨r x, h⟩⟩
      rw [he]
      exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
    have him : r '' (C0 ∩ range a) = a ⁻¹' C0 := by
      ext t
      constructor
      · rintro ⟨x, ⟨hx, u, rfl⟩, rfl⟩
        change a (r (a u)) ∈ C0
        rwa [hleft]
      · exact fun ht => ⟨a t, ⟨ht, mem_range_self t⟩, hleft t⟩
    have hc : IsCompact (a ⁻¹' C0) := him ▸ (hC.inter_right hclosed).image r.continuous
    have hcv' : Convex ℝ (a ⁻¹' C0) := hcv.affine_preimage a.toAffineMap
    have h0' : (0 : ℝ) ∈ interior (a ⁻¹' C0) := by
      apply preimage_interior_subset_interior_preimage a.continuous
      change a 0 ∈ interior C0
      rwa [ha0]
    let lo := sInf (a ⁻¹' C0)
    let hi := sSup (a ⁻¹' C0)
    have hI : a ⁻¹' C0 = Icc lo hi :=
      eq_Icc_of_connected_compact (hcv'.isConnected ⟨0, interior_subset h0'⟩) hc
    have hh : lo < 0 ∧ 0 < hi := by
      rw [hI, interior_Icc] at h0'
      exact h0'
    have hseg : a '' Icc 0 hi = segment ℝ 0 (a hi) := by
      rw [← segment_eq_Icc hh.2.le]
      have he : a '' segment ℝ 0 hi = segment ℝ (a 0) (a hi) :=
        image_segment ℝ a.toAffineMap 0 hi
      simpa only [ha0] using he
    have hbody : segment ℝ 0 (a hi) = {x | x ∈ C0 ∧ x i.castSucc = 0 ∧ x 2 = 0 ∧
        if sign then 0 ≤ x i.rev.castSucc else x i.rev.castSucc ≤ 0} := by
      rw [← hseg]
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        have haC : a t ∈ C0 := hI.symm.subset ⟨hh.1.le.trans ht.1, ht.2⟩
        have haz := (har (a t)).mp (by rw [hleft])
        exact ⟨haC, haz.1, haz.2, (hrpos (a t)).mp (by
          simpa only [hleft t] using ht.1)⟩
      · rintro ⟨hx, hz, hz2, hs⟩
        have harx := (har x).mpr ⟨hz, hz2⟩
        refine ⟨r x, ⟨(hrpos x).mpr hs, ?_⟩, harx⟩
        have ht : r x ∈ a ⁻¹' C0 := by change a (r x) ∈ C0; rwa [harx]
        exact (hI.subset ht).2
    have hfront : a ⁻¹' frontier C0 = ({lo, hi} : Set ℝ) := by
      rw [← a.frontier_preimage_convex hC.isClosed hcv ⟨0, ha0.symm ▸ h0⟩,
        hI, frontier_Icc (hh.1.trans hh.2).le]
    have hhi : a hi ∈ frontier C0 := hfront.symm.subset (Or.inr rfl)
    have hne : a hi ≠ 0 := by
      intro he
      have ht := congrArg r he
      rw [← ha0, hleft, hleft] at ht
      exact hh.2.ne' ht
    have hb := isFinitePLBallPair_affine_interval hh.2 a
      (show Function.LeftInverse r a from hleft).injective.injOn
    refine ⟨a hi, hhi, hne, ?_, hbody, ?_⟩
    · simpa only [hseg, ha0] using hb
    · apply Subset.antisymm
      · rintro x ⟨hx, hxf⟩
        obtain ⟨t, ht, rfl⟩ := hseg.symm.subset hx
        rcases hfront.subset hxf with htlo | hthi
        · exact (not_le_of_gt hh.1 (htlo ▸ ht.1)).elim
        · exact congrArg a hthi
      · rintro x rfl
        exact ⟨right_mem_segment ℝ _ _, hhi⟩
  choose b hb using hray
  let a : Fin 2 → Bool → E := fun i sign => q (b i sign)
  have hbC (i : Fin 2) (sign : Bool) : b i sign ∈ C0 :=
    hC.isClosed.closure_eq.subset (hb i sign).1.1
  have hsegC (i : Fin 2) (sign : Bool) : segment ℝ 0 (b i sign) ⊆ C0 :=
    fun _ hx => ((hb i sign).2.2.2.1.subset hx).1
  have himage (i : Fin 2) (sign : Bool) : q '' segment ℝ 0 (b i sign) = rad i sign := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxC, hxi, hx2, hxs⟩ := (hb i sign).2.2.2.1.subset hx
      have hzFr : q x ∈ (M fr).space := (hfrtheta ⟨q x, hqin x hxC⟩).mpr
        (by rwa [hforward x hxC])
      refine ⟨hqin x hxC, hzFr, (hsheettheta i ⟨q x, hqin x hxC⟩ hzFr).mpr ?_, ?_⟩
      · rwa [hforward x hxC]
      · apply (hside sign i.rev.castSucc ⟨q x, hqin x hxC⟩).mp
        rwa [hforward x hxC]
    · rintro ⟨hzV, hzFr, hzS, hzs⟩
      refine ⟨theta ⟨z, hzV⟩, (hb i sign).2.2.2.1.symm.subset ?_, hback ⟨z, hzV⟩⟩
      exact ⟨(theta ⟨z, hzV⟩).property, (hsheettheta i ⟨z, hzV⟩ hzFr).mp hzS,
        (hfrtheta ⟨z, hzV⟩).mp hzFr, (hside sign i.rev.castSucc ⟨z, hzV⟩).mpr hzs⟩
  have hrad (i : Fin 2) (sign : Bool) :
      a i sign ≠ (p : E) ∧ IsFinitePLBallPair ℝ (rad i sign) {(p : E), a i sign} ∧
      rad i sign ∩ Lp = {a i sign} ∧
      B (g (a i sign)) i.castSucc = 0 ∧
      if sign then 0 < B (g (a i sign)) i.rev.castSucc
        else B (g (a i sign)) i.rev.castSucc < 0 := by
    have han : a i sign ≠ (p : E) := fun he => (hb i sign).2.1
      (hqi (hbC i sign) (interior_subset h0) (he.trans hq0.symm))
    have hball := (hb i sign).2.2.1.image_of_subset hq (hsegC i sign) hqi
    have hball' : IsFinitePLBallPair ℝ (rad i sign) {(p : E), a i sign} := by
      simpa only [himage, image_pair, hq0] using hball
    have haR : a i sign ∈ rad i sign := hball'.1 (Or.inr rfl)
    have haV : a i sign ∈ V.space := haR.1
    have hazi : B (g (a i sign)) i.castSucc = 0 :=
      (hmark i.castSucc ⟨a i sign, haV⟩).1.mp
        ((hsheettheta i ⟨a i sign, haV⟩ haR.2.1).mp haR.2.2.1)
    have haz2 : B (g (a i sign)) 2 = 0 :=
      (hmark 2 ⟨a i sign, haV⟩).1.mp ((hfrtheta ⟨a i sign, haV⟩).mp haR.2.1)
    have hother : B (g (a i sign)) i.rev.castSucc ≠ 0 := by
      intro hz
      have he : (theta ⟨a i sign, haV⟩ : V3) = 0 := by
        ext j
        apply (hmark j ⟨a i sign, haV⟩).1.mpr
        fin_cases i <;> fin_cases j <;> assumption
      have he' : theta ⟨a i sign, haV⟩ = theta ⟨p, hpV⟩ := Subtype.ext (he.trans htheta0.symm)
      exact han (congrArg Subtype.val (theta.injective he'))
    refine ⟨han, hball', ?_, hazi, ?_⟩
    · apply Subset.antisymm
      · rintro z ⟨hz, hzL⟩
        obtain ⟨x, hx, rfl⟩ := (himage i sign).symm.subset hz
        have he := (hb i sign).2.2.2.2.subset
          ⟨hx, (hqfront x (hsegC i sign hx)).mp hzL⟩
        exact congrArg q he
      · rintro z rfl
        exact ⟨haR, (hqfront _ (hbC i sign)).mpr (hb i sign).1⟩
    · cases sign
      · exact lt_of_le_of_ne haR.2.2.2 hother
      · exact lt_of_le_of_ne haR.2.2.2 hother.symm
  have hpRad (i : Fin 2) (sign : Bool) : (p : E) ∈ rad i sign :=
    (hrad i sign).2.1.1 (Or.inl rfl)
  have hcenter {z : E} (hz : z ∈ V.space) (hzF : z ∈ (M fr).space)
      (hz0 : z ∈ (M (sheet 0)).space) (hz1 : z ∈ (M (sheet 1)).space) : z = p := by
    have he : (theta ⟨z, hz⟩ : V3) = 0 := by
      ext j
      fin_cases j
      · exact (hsheettheta 0 ⟨z, hz⟩ hzF).mp hz0
      · exact (hsheettheta 1 ⟨z, hz⟩ hzF).mp hz1
      · exact (hfrtheta ⟨z, hz⟩).mp hzF
    exact congrArg Subtype.val (theta.injective (Subtype.ext (he.trans htheta0.symm)))
  have hcross (eps delta : Bool) : rad 0 eps ∩ rad 1 delta = {(p : E)} := by
    apply Subset.antisymm
    · exact fun z hz => hcenter hz.1.1 hz.1.2.1 hz.1.2.2.1 hz.2.2.2.1
    · rintro z rfl
      exact ⟨hpRad 0 eps, hpRad 1 delta⟩
  have hopp (i : Fin 2) : rad i false ∩ rad i true = {(p : E)} := by
    apply Subset.antisymm
    · rintro z ⟨hn, hp⟩
      have ho : B (g z) i.rev.castSucc = 0 := le_antisymm hn.2.2.2 hp.2.2.2
      have hother : z ∈ (M (sheet i.rev)).space :=
        (hsheettheta i.rev ⟨z, hn.1⟩ hn.2.1).mpr ((hmark _ ⟨z, hn.1⟩).1.mpr ho)
      fin_cases i
      · exact hcenter hn.1 hn.2.1 hn.2.2.1 hother
      · exact hcenter hn.1 hn.2.1 hother hn.2.2.1
    · rintro z rfl
      exact ⟨hpRad i false, hpRad i true⟩
  have hFsheet (signs : Fin 2 → Bool) (i : Fin 2) :
      foot signs ∩ (M (sheet i)).space = rad i (signs i.rev) := by
    apply Subset.antisymm
    · exact fun z hz => ⟨hz.1.1, hz.1.2.1, hz.2, hz.1.2.2 i.rev⟩
    · rintro z ⟨hz, hzF, hzS, hzs⟩
      have hzi : B (g z) i.castSucc = 0 :=
        (hmark _ ⟨z, hz⟩).1.mp ((hsheettheta i ⟨z, hz⟩ hzF).mp hzS)
      refine ⟨⟨hz, hzF, ?_⟩, hzS⟩
      intro j
      by_cases hj : j = i
      · subst j
        cases signs i <;> simp [hzi]
      · have hj' : j = i.rev := by
          fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim
        simpa only [hj'] using hzs
  refine ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, htheta, htheta.symm,
    hlink, hmarks, hZ, hfaces, hrad, hopp, hcross, ?_, ?_⟩
  · intro signs
    let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
    let O := foot signs ∩ Lp
    have hUQ : U ⊆ foot signs := by
      rintro z (hz | hz)
      · exact ((hFsheet signs 0).symm.subset hz).1
      · exact ((hFsheet signs 1).symm.subset hz).1
    have hQ : IsFinitePLBallPair P2 (foot signs) (O ∪ U) := by
      convert hfeet hpFr signs using 1
      ext z
      constructor
      · rintro (hz | hz)
        · exact ⟨hz.1, Or.inl hz.2⟩
        · rcases hz with hz | hz
          · have h := (hFsheet signs 0).symm.subset hz
            exact ⟨h.1, Or.inr (Or.inl h.2)⟩
          · have h := (hFsheet signs 1).symm.subset hz
            exact ⟨h.1, Or.inr (Or.inr h.2)⟩
      · rintro ⟨hz, hzL | hzS | hzS⟩
        · exact Or.inl ⟨hz, hzL⟩
        · exact Or.inr (Or.inl ((hFsheet signs 0).subset ⟨hz, hzS⟩))
        · exact Or.inr (Or.inr ((hFsheet signs 1).subset ⟨hz, hzS⟩))
    have hcoordcross : segment ℝ (b 0 (signs 1)) 0 ∩
        segment ℝ 0 (b 1 (signs 0)) = ({0} : Set V3) := by
      apply Subset.antisymm
      · intro x hx
        have hx0 := (hb 0 (signs 1)).2.2.2.1.subset (by
          simpa only [segment_symm (𝕜 := ℝ) (b 0 (signs 1)) 0] using hx.1)
        have hx1 := (hb 1 (signs 0)).2.2.2.1.subset hx.2
        change x = 0
        ext j
        fin_cases j
        · exact hx0.2.1
        · exact hx1.2.1
        · exact hx0.2.2.1
      · rintro x rfl
        exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
    have hUball0 := isFinitePLBallPair_two_segments
      (hb 0 (signs 1)).2.1 (hb 1 (signs 0)).2.1.symm hcoordcross
    have hUball : IsFinitePLBallPair ℝ U {a 0 (signs 1), a 1 (signs 0)} := by
      have hsub : segment ℝ (b 0 (signs 1)) 0 ∪ segment ℝ 0 (b 1 (signs 0)) ⊆ C0 := by
        rintro x (hx | hx)
        · exact hsegC 0 _ (by rwa [segment_symm] at hx)
        · exact hsegC 1 _ hx
      have hb' := hUball0.image_of_subset hq hsub hqi
      simpa only [image_union, segment_symm (𝕜 := ℝ) (b 0 (signs 1)) 0,
        himage, image_pair] using hb'
    have hends : a 0 (signs 1) ≠ a 1 (signs 0) := by
      intro he
      have hx : a 0 (signs 1) ∈ rad 0 (signs 1) ∩ rad 1 (signs 0) :=
        ⟨(hrad 0 _).2.1.1 (Or.inr rfl), he.symm ▸ (hrad 1 _).2.1.1 (Or.inr rfl)⟩
      exact (hrad 0 _).1 ((hcross _ _).subset hx)
    have hUO : U ∩ O = {a 0 (signs 1), a 1 (signs 0)} := by
      apply Subset.antisymm
      · rintro z ⟨hz | hz, _, hzL⟩
        · exact Or.inl ((hrad 0 _).2.2.1.subset ⟨hz, hzL⟩)
        · exact Or.inr ((hrad 1 _).2.2.1.subset ⟨hz, hzL⟩)
      · rintro z (rfl | rfl)
        · have hz := (hrad 0 (signs 1)).2.2.1.symm.subset (mem_singleton _)
          exact ⟨Or.inl hz.1, hUQ (Or.inl hz.1), hz.2⟩
        · have hz := (hrad 1 (signs 0)).2.2.1.symm.subset (mem_singleton _)
          exact ⟨Or.inr hz.1, hUQ (Or.inr hz.1), hz.2⟩
    obtain ⟨O', hO', hwhole, hinter⟩ :=
      hQ.exists_boundary_arc_complement hUball subset_union_right hends
    have hOeq : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzU : z ∈ U
        · exact (hUO.symm.subset (hinter.subset ⟨hzU, hz⟩)).2
        · exact (hwhole.subset (Or.inr hz)).resolve_right hzU
      · intro z hz
        by_cases hzU : z ∈ U
        · exact hO'.1 (hUO.subset ⟨hzU, hz⟩)
        · exact (hwhole.symm.subset (Or.inl hz)).resolve_left hzU
    exact ⟨hQ, hUball, by simpa only [hOeq] using hO', hUO, hFsheet signs⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨signs, hz⟩ := mem_iUnion.mp hz
      exact ⟨hz.1, hz.2.1⟩
    · rintro ⟨hz, hzF⟩
      let signs : Fin 2 → Bool := fun i => decide (0 ≤ B (g z) i.castSucc)
      refine mem_iUnion.mpr ⟨signs, hz, hzF, ?_⟩
      intro i
      by_cases hi : 0 ≤ B (g z) i.castSucc
      · simp [signs, hi]
      · simp [signs, hi, (lt_of_not_ge hi).le]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcFootMaps
section
set_option maxHeartbeats 1200000
/-!
# One prescribed map of an original endpoint foot

Consume the original feet construction once and retain its same convex
chart, radii, endpoints, faces, and quarters. Construct one diamond map
by choosing four endpoint-ordered radius maps and extending them across
the four actual foot quarters. The maps are retained for later half-face
and sector extensions.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_signed_tube_foot_maps
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hpFr : (g p : X) ∈ frontier R) :
    let V := K.barycentricDualBlock {(p : E)}
    let D := (M reg).barycentricDualBlock {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      IsFinitePLBallPair ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
        IsFinitePLBallPair P2 F (Z ∪ O) ∧ IsFinitePLBallPair ℝ O bZ) ∧
      (∀ (i : Fin 2) (sign : Bool),
        a i sign ≠ (p : E) ∧ IsFinitePLBallPair ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign} ∧
        B (g (a i sign)) i.castSucc = 0 ∧
        if sign then 0 < B (g (a i sign)) i.rev.castSucc
          else B (g (a i sign)) i.rev.castSucc < 0) ∧
      (∀ i, rad i false ∩ rad i true = {(p : E)}) ∧
      (∀ (eps delta : Bool), rad 0 eps ∩ rad 1 delta = {(p : E)}) ∧
      (∀ signs : Fin 2 → Bool,
        let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let O := foot signs ∩ Lp
        IsFinitePLBallPair P2 (foot signs) (O ∪ U) ∧
        IsFinitePLBallPair ℝ U {a 0 (signs 1), a 1 (signs 0)} ∧
        IsFinitePLBallPair ℝ O {a 0 (signs 1), a 1 (signs 0)} ∧
        U ∩ O = {a 0 (signs 1), a 1 (signs 0)} ∧
        ∀ i, foot signs ∩ (M (sheet i)).space = rad i (signs i.rev)) ∧
      (⋃ signs : Fin 2 → Bool, foot signs) = V.space ∩ (M fr).space ∧
      ∃ G : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space), G.IsFinitePL ∧
        ∃ (quarter : ∀ eps delta : Bool, signedTubeQuarter eps delta ≃ₜ foot ![eps, delta])
          (radius : ∀ i sign, signedTubeRadius i sign ≃ₜ rad i sign),
          (∀ eps delta, (quarter eps delta).IsFinitePL) ∧
          (∀ i sign, (radius i sign).IsFinitePL) ∧
          (∀ eps delta (x : signedTubeQuarter eps delta),
            (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
              quarter eps delta x) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = radius i sign x) ∧
          (∀ eps delta (x : signedTubeDiamond),
            (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ foot ![eps, delta]) ∧
          (∀ i sign (x : signedTubeDiamond),
            (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (radius i sign x : E) = (p : E) ↔ (x : P2) = (0, 0)) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (radius i sign x : E) = a i sign ↔ (x : P2) = signedTubeCorner i sign) ∧
          ∀ eps delta (x : signedTubeQuarter eps delta),
            (x : P2) ∈ signedTubeOuterArc eps delta ↔
              (quarter eps delta x : E) ∈ foot ![eps, delta] ∩ Lp := by
  classical
  let V := K.barycentricDualBlock {(p : E)}
  let Lp := (V.link p).space
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  let Q := fun eps delta : Bool => foot ![eps, delta]
  obtain ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hrad, hopposite, hcross, hfeet, hcover⟩ :=
    exists_original_signed_tube_feet hAC hAR S K H g hg hgPL M hMK reg fr arc
      sheet hreg hfr harc hsheet p B hsource hface haxis hsheets hregion hpFr
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpstar : (p : E) ∈ (K.closedStar p).space := by
    apply (K.closedStar p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(p : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.exists_original_star_face_of_vertex_dual_face hpK hv
    exact hsource ((K.closedStar p).convexHull_subset_space ht (hvt hzv))
  obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource hpstar)) hpFr)
  have hSheet (i : Fin 2) {z : E} (hzV : z ∈ V.space) (hzFr : z ∈ (M fr).space) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    have hz2 := (hfront (g z) (hVB hzV)).mp ((hfr z (hVK hzV)).mp hzFr)
    have hzR : (g z : X) ∈ R := (hhalf (g z) (hVB hzV)).mpr (by rw [hz2])
    rw [hsheet i z (hVK hzV), hsheets i (g z) (hVB hzV)]
    exact and_iff_right hzR
  have hQmem (eps delta : Bool) (z : E) : z ∈ Q eps delta ↔
      z ∈ V.space ∧ z ∈ (M fr).space ∧
      (if eps then 0 ≤ B (g z) 0 else B (g z) 0 ≤ 0) ∧
      (if delta then 0 ≤ B (g z) 1 else B (g z) 1 ≤ 0) := by
    constructor
    · intro hz
      exact ⟨hz.1, hz.2.1, hz.2.2 0, hz.2.2 1⟩
    · rintro ⟨hzV, hzF, h0, h1⟩
      refine ⟨hzV, hzF, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
  have hQsheet0 (eps delta : Bool) : Q eps delta ∩ (M (sheet 0)).space = rad 0 delta :=
    (hfeet ![eps, delta]).2.2.2.2 0
  have hQsheet1 (eps delta : Bool) : Q eps delta ∩ (M (sheet 1)).space = rad 1 eps :=
    (hfeet ![eps, delta]).2.2.2.2 1
  have hQrad0 (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hz => ((hQsheet0 eps delta).superset hz).1
  have hQrad1 (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hz => ((hQsheet1 eps delta).superset hz).1
  have hpQ (eps delta : Bool) : (p : E) ∈ Q eps delta :=
    hQrad0 eps delta ((hrad 0 delta).2.1.1 (by simp))
  have hzero (sign : Bool) (x : ℝ)
      (h : if sign then 0 ≤ x else x ≤ 0)
      (hn : if !sign then 0 ≤ x else x ≤ 0) : x = 0 := by
    cases sign <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hn <;>
      exact le_antisymm (by assumption) (by assumption)
  have hInter (eps delta : Bool) :
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {(p : E)} := by
    refine ⟨?_, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        apply (hQsheet1 eps delta).subset
        refine ⟨hz, (hSheet 1 hz.1 hz.2.1).mpr ?_⟩
        exact hzero delta _ ((hQmem eps delta z).mp hz).2.2.2
          ((hQmem eps (!delta) z).mp hz').2.2.2
      · intro hz
        exact ⟨hQrad1 eps delta hz, hQrad1 eps (!delta) hz⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        apply (hQsheet0 eps delta).subset
        refine ⟨hz, (hSheet 0 hz.1 hz.2.1).mpr ?_⟩
        exact hzero eps _ ((hQmem eps delta z).mp hz).2.2.1
          ((hQmem (!eps) delta z).mp hz').2.2.1
      · intro hz
        exact ⟨hQrad0 eps delta hz, hQrad0 (!eps) delta hz⟩
    · ext z
      constructor
      · rintro ⟨hz, hz'⟩
        have h0 := hzero eps _ ((hQmem eps delta z).mp hz).2.2.1
          ((hQmem (!eps) (!delta) z).mp hz').2.2.1
        have h1 := hzero delta _ ((hQmem eps delta z).mp hz).2.2.2
          ((hQmem (!eps) (!delta) z).mp hz').2.2.2
        exact (hcross delta eps).subset
          ⟨(hQsheet0 eps delta).subset ⟨hz, (hSheet 0 hz.1 hz.2.1).mpr h0⟩,
            (hQsheet1 eps delta).subset ⟨hz, (hSheet 1 hz.1 hz.2.1).mpr h1⟩⟩
      · rintro rfl
        exact ⟨hpQ eps delta, hpQ (!eps) (!delta)⟩
  have hQcover : (⋃ eps, ⋃ delta, Q eps delta) = V.space ∩ (M fr).space := by
    ext z
    constructor
    · intro hz
      obtain ⟨eps, delta, hz⟩ := mem_iUnion.mp hz |>.imp fun _ h => mem_iUnion.mp h
      exact hcover.subset (mem_iUnion.mpr ⟨![eps, delta], hz⟩)
    · intro hz
      obtain ⟨signs, hs⟩ := mem_iUnion.mp (hcover.superset hz)
      refine mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, ?_⟩⟩
      have he : ![signs 0, signs 1] = signs := by ext i; fin_cases i <;> rfl
      simpa only [Q, he] using hs
  have hMaps := exists_signed_diamond_map_on_radii (p : E) a rad Q Lp
    (V.space ∩ (M fr).space) (fun i sign => (hrad i sign).2.1)
    (fun i sign => (hrad i sign).1)
    (fun eps delta => ⟨(hfeet ![eps, delta]).1, (hfeet ![eps, delta]).2.2.1,
      (hfeet ![eps, delta]).2.2.2.1, hcross delta eps⟩) hInter hQcover
  exact ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hrad, hopposite, hcross, hfeet, hcover, hMaps⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointSectorBoundary
section
set_option maxHeartbeats 1200000
/-!
# The sheet and foot boundary disk of an endpoint sector

Construct the two actual sheet half-faces along their common axis, then
attach the actual foot quarter along its complete pair of radii. The
result is a PL disk in the literal sector boundary. This is the first
boundary assembly in signed-tube B4; the opposite joint and the remaining
boundary disk are separate constructions.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- The actual sheet half-faces and endpoint foot form one boundary disk.
All pieces are constructed from the original model and ordinary chart. -/
theorem exists_original_endpoint_sector_boundary_disk
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar p).space B.source)
    (hface : (K.closedStar p).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hpFr : (g p : X) ∈ frontier R) :
    let V := K.barycentricDualBlock {(p : E)}
    let D := (M reg).barycentricDualBlock {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let F := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let O := fun i sign => {z | z ∈ F i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    let sectorBoundary := fun signs : Fin 2 → Bool =>
      {z | z ∈ D.space ∧
        (∀ i : Fin 2, if signs i then 0 ≤ B (g z) i.castSucc
          else B (g z) i.castSucc ≤ 0) ∧
        (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
    ∃ (C0 : Set V3) (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E)
      (G : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space)),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j)) ∧
      IsFinitePLBallPair ℝ Z bZ ∧
      (∀ i sign, IsFinitePLBallPair P2 (F i sign) (Z ∪ O i sign) ∧
        IsFinitePLBallPair ℝ (O i sign) bZ) ∧
      (∀ i sign, a i sign ≠ (p : E) ∧
        IsFinitePLBallPair ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign}) ∧
      (∀ i sign, rad i sign ⊆ D.space) ∧
      G.IsFinitePL ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ foot ![eps, delta]) ∧
      (∀ i sign (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign) ∧
      (∀ i sign (x : signedTubeRadius i sign),
        ((G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = (p : E) ↔
          (x : P2) = (0, 0)) ∧
        ((G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = a i sign ↔
          (x : P2) = signedTubeCorner i sign)) ∧
      (∀ eps delta (x : signedTubeQuarter eps delta),
        (x : P2) ∈ signedTubeOuterArc eps delta ↔
          (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            foot ![eps, delta] ∩ Lp) ∧
      ∀ signs : Fin 2 → Bool,
      let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
      let T := (F 0 (signs 1) ∪ F 1 (signs 0)) ∪ foot signs
      let rim := ((O 0 (signs 1) ∪ O 1 (signs 0)) ∪ ((foot signs ∩ Lp) ∪ U)) \
        (U \ {a 0 (signs 1), a 1 (signs 0)})
      IsFinitePLBallPair P2 T rim ∧
      T ⊆ sectorBoundary signs ∧ (sectorBoundary signs \ T).Nonempty ∧
      F 0 (signs 1) ∩ F 1 (signs 0) = Z ∧
      ∀ i, foot signs ∩ F i (signs i.rev) = rad i (signs i.rev) := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(p : E)}
  let D := (M reg).barycentricDualBlock {(p : E)}
  let Lp := (V.link p).space
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let F := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let O := fun i sign => {z | z ∈ F i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  obtain ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, aRad, hopposite, hcross, hfeet, hcover, hFootMaps⟩ :=
    exists_original_signed_tube_foot_maps hAC hAR S K H g hg hgPL M hMK reg fr arc
      sheet hreg hfr harc hsheet p B hsource hface haxis hsheets hregion hpFr
  obtain ⟨G, hG, quarter, radius, hquarter, hradius, hkeepQ, hkeepR,
    hGquarter, hGradius, hcenter, hcorner, houter⟩ := hFootMaps
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpstar : (p : E) ∈ (K.closedStar p).space := by
    apply (K.closedStar p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(p : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.exists_original_star_face_of_vertex_dual_face hpK hv
    exact hsource ((K.closedStar p).convexHull_subset_space ht (hvt hzv))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(p : E)}).symm
  have hDV : D.space ⊆ V.space := by rw [hD]; exact inter_subset_left
  have hDR {z : E} (hz : z ∈ D.space) : (g z : X) ∈ R :=
    (hreg z (hVK (hDV hz))).mp ((hD.subset hz).2)
  have hcoord (i : Fin 2) {z : E} (hz : z ∈ D.space)
      (hs : z ∈ (M (sheet i)).space) : B (g z) i.castSucc = 0 :=
    ((hsheets i (g z) (hVB (hDV hz))).mp
      ((hsheet i z (hVK (hDV hz))).mp hs)).2
  obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource hpstar)) hpFr)
  have hpA : (g p : X) ∈ A :=
    (harc p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have hBzero : B (g p) = (0 : V3) := by
    have hz := ((haxis (g p) (hsource hpstar)).mp hpA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (hfront (g p) (hsource hpstar)).mp hpFr
  have hfootD (signs : Fin 2 → Bool) : foot signs ⊆ D.space := by
    intro z hz
    apply hD.superset
    refine ⟨hz.1, (hreg z (hVK hz.1)).mpr ?_⟩
    apply (hhalf (g z) (hVB hz.1)).mpr
    rw [(hfront (g z) (hVB hz.1)).mp ((hfr z (hVK hz.1)).mp hz.2.1)]
  have hZF (i : Fin 2) (sign : Bool) : Z ⊆ F i sign :=
    fun _ hz => (hfaces i sign).1.1 (Or.inl hz)
  have hOZ (i : Fin 2) (sign : Bool) : O i sign ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF i sign h.1, h.2⟩, h.1⟩⟩
  have hradD (i : Fin 2) (sign : Bool) : rad i sign ⊆ D.space := by
    fin_cases i
    · exact (((hfeet ![false, sign]).2.2.2.2 0).symm.subset.trans inter_subset_left).trans
        (hfootD ![false, sign])
    · exact (((hfeet ![sign, false]).2.2.2.2 1).symm.subset.trans inter_subset_left).trans
        (hfootD ![sign, false])
  refine ⟨C0, theta, a, G, hC, hcv, h0, htheta, hthetaInv, hlink,
    (fun j z => by simpa only [hBzero, sub_zero] using hmarks j z), hZ, hfaces,
    (fun i sign => ⟨(aRad i sign).1, (aRad i sign).2.1, (aRad i sign).2.2.1⟩), hradD, hG,
    hGquarter, hGradius, ?_, ?_, ?_⟩
  · intro i sign x
    rw [hkeepR]
    exact ⟨hcenter i sign x, hcorner i sign x⟩
  · intro eps delta x
    rw [hkeepQ]
    exact houter eps delta x
  intro signs
  let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
  have hFF : F 0 (signs 1) ∩ F 1 (signs 0) = Z := by
    ext z
    constructor
    · intro hz
      refine ⟨hDV hz.1.1, (harc z (hVK (hDV hz.1.1))).mpr ?_⟩
      exact (haxis (g z) (hVB (hDV hz.1.1))).mpr
        ⟨hDR hz.1.1, hcoord 0 hz.1.1 hz.1.2.1, hcoord 1 hz.2.1 hz.2.2.1⟩
    · intro hz
      exact ⟨hZF 0 (signs 1) hz, hZF 1 (signs 0) hz⟩
  have hsheetDisk : IsFinitePLBallPair P2 (F 0 (signs 1) ∪ F 1 (signs 0))
      (O 0 (signs 1) ∪ O 1 (signs 0)) := by
    apply IsFinitePLBallPair.union_of_interval_attachment
      (d := Z) (q := bZ)
    · simpa only [union_comm] using (hfaces 0 (signs 1)).1
    · simpa only [union_comm] using (hfaces 1 (signs 0)).1
    · exact (hfaces 0 (signs 1)).2
    · exact (hfaces 1 (signs 0)).2
    · exact hZ
    · exact hOZ 0 (signs 1)
    · exact hOZ 1 (signs 0)
    · exact hFF
  have hradF (i : Fin 2) : rad i (signs i.rev) ⊆ F i (signs i.rev) := by
    intro z hz
    have hf : z ∈ foot signs := ((hfeet signs).2.2.2.2 i).superset hz |>.1
    exact ⟨hfootD signs hf, hz.2.2.1, hz.2.2.2⟩
  have hcontact (i : Fin 2) : foot signs ∩ F i (signs i.rev) = rad i (signs i.rev) := by
    ext z
    exact ⟨fun h => ((hfeet signs).2.2.2.2 i).subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨(((hfeet signs).2.2.2.2 i).superset h).1, hradF i h⟩⟩
  have hcontact0 : foot signs ∩ F 0 (signs 1) = rad 0 (signs 1) := hcontact 0
  have hcontact1 : foot signs ∩ F 1 (signs 0) = rad 1 (signs 0) := hcontact 1
  have hmeet : (F 0 (signs 1) ∪ F 1 (signs 0)) ∩ foot signs = U := by
    rw [inter_comm, inter_union_distrib_left, hcontact0, hcontact1]
  have hUO : U ⊆ O 0 (signs 1) ∪ O 1 (signs 0) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl ⟨hradF 0 hz, Or.inr hz.2.1⟩
    · exact Or.inr ⟨hradF 1 hz, Or.inr hz.2.1⟩
  have hends : a 0 (signs 1) ≠ a 1 (signs 0) := by
    intro heq
    have h0rad : a 0 (signs 1) ∈ rad 0 (signs 1) :=
      (aRad 0 (signs 1)).2.1.1 (by simp)
    have h1rad : a 0 (signs 1) ∈ rad 1 (signs 0) := by
      rw [heq]
      exact (aRad 1 (signs 0)).2.1.1 (by simp)
    exact (aRad 0 (signs 1)).1 ((hcross (signs 1) (signs 0)).subset ⟨h0rad, h1rad⟩)
  refine ⟨?_, ?_, ?_, hFF, hcontact⟩
  · exact hsheetDisk.union_of_boundary_interval (hfeet signs).1
      (hfeet signs).2.1 hUO (fun _ h => Or.inr h) hends hmeet
  · intro z hz
    rcases hz with (hz | hz) | hz
    · refine ⟨hz.1, ?_, Or.inr (Or.inr ⟨0, hz.2.1⟩)⟩
      intro i
      fin_cases i
      · have hc := hcoord 0 hz.1 hz.2.1
        change B (g z) 0 = 0 at hc
        change if signs 0 then 0 ≤ B (g z) 0 else B (g z) 0 ≤ 0
        simp only [hc, le_refl, ite_self]
      · exact hz.2.2
    · refine ⟨hz.1, ?_, Or.inr (Or.inr ⟨1, hz.2.1⟩)⟩
      intro i
      fin_cases i
      · exact hz.2.2
      · have hc := hcoord 1 hz.1 hz.2.1
        change B (g z) 1 = 0 at hc
        change if signs 1 then 0 ≤ B (g z) 1 else B (g z) 1 ≤ 0
        simp only [hc, le_refl, ite_self]
    · exact ⟨hfootD signs hz, hz.2.2, Or.inr (Or.inl hz.2.1)⟩
  · let w : V3 := ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 1]
    have hw : w ≠ 0 := by
      intro h
      have h2 := congrFun h 2
      change (1 : ℝ) = 0 at h2
      exact one_ne_zero h2
    let r := (gauge C0 w)⁻¹
    obtain ⟨hr, hrfront⟩ := hC.gauge_inv_smul_mem_frontier hcv h0 hw
    change 0 < r at hr
    let y := r • w
    have hyC : y ∈ C0 := hC.isClosed.closure_eq ▸ frontier_subset_closure hrfront
    let z : V.space := theta.symm ⟨y, hyC⟩
    have hthetaZ : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
    have hmark (j : Fin 3) :
        (y j = 0 ↔ B (g z) j = 0) ∧ (0 ≤ y j ↔ 0 ≤ B (g z) j) := by
      simpa only [hthetaZ, hBzero, sub_zero] using hmarks j z
    have hpos (j : Fin 3) (hy : 0 < y j) : 0 < B (g z) j := by
      refine lt_of_le_of_ne ((hmark j).2.mp hy.le) ?_
      intro h
      exact hy.ne' ((hmark j).1.mpr h.symm)
    have hneg (j : Fin 3) (hy : y j < 0) : B (g z) j < 0 :=
      lt_of_not_ge (fun h => not_le_of_gt hy ((hmark j).2.mpr h))
    have hwi (i : Fin 2) : w i.castSucc = if signs i then 1 else -1 := by
      fin_cases i <;> rfl
    have hstrict (i : Fin 2) :
        if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
      cases hs : signs i
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        apply hneg
        have hn : -r < 0 := by linarith
        simpa only [y, Pi.smul_apply, smul_eq_mul, hwi, hs, Bool.false_eq_true,
          ↓reduceIte, mul_neg, mul_one] using hn
      · simp only [hs, ↓reduceIte]
        apply hpos
        simpa only [y, Pi.smul_apply, smul_eq_mul, hwi, hs, ↓reduceIte, mul_one] using hr
    have hheight : 0 < B (g z) 2 := by
      apply hpos
      change 0 < r * 1
      simpa only [mul_one] using hr
    have hzD : (z : E) ∈ D.space := by
      apply hD.superset
      exact ⟨z.property, (hreg z (hVK z.property)).mpr
        ((hhalf (g z) (hVB z.property)).mpr hheight.le)⟩
    have hweak (i : Fin 2) :
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
      have h := hstrict i
      cases hs : signs i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        exact h.le
    have hzlink : (z : E) ∈ Lp := (hlink z).mpr (hthetaZ.symm ▸ hrfront)
    have hnSheet (i : Fin 2) : (z : E) ∉ (M (sheet i)).space := by
      intro hs
      have hc := hcoord i hzD hs
      have h := hstrict i
      cases hi : signs i <;> simp only [hi, Bool.false_eq_true, ↓reduceIte, hc] at h <;>
        exact (lt_irrefl 0 h)
    have hnFr : (z : E) ∉ (M fr).space := by
      intro hf
      exact hheight.ne' ((hfront (g z) (hVB z.property)).mp
        ((hfr z (hVK z.property)).mp hf))
    refine ⟨z, ⟨hzD, hweak, Or.inl hzlink⟩, ?_⟩
    rintro ((hz | hz) | hz)
    · exact hnSheet 0 hz.2.1
    · exact hnSheet 1 hz.2.1
    · exact hnFr hz.2.1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointSectorExterior
section
set_option maxHeartbeats 1200000
/-!
# Inward radial points avoiding an endpoint joint

Perturb a strict-sign direction in the foot plane toward the interior,
normalize it onto the same convex boundary, and avoid the entire closed
joint by continuity. The chart version retains the chosen convex chart.
These are the endpoint outside-point constructions in Dehn039d.
-/

set_option autoImplicit false

open Set Metric Filter Geometry Geometry.SimplicialComplex
open scoped Topology

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

/-- A closed set strictly above the coordinate plane cannot cover the
inward perturbations of a signed radial foot-boundary point. -/
theorem exists_signed_frontier_point_avoiding_closed_positive_set
    {C J : Set V3} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (hJ : IsClosed J)
    (hJpos : ∀ x ∈ J, 0 < x 2) (signs : Fin 2 → Bool) :
    ∃ y ∈ frontier C, y ∉ J ∧ 0 < y 2 ∧
      ∀ i : Fin 2, if signs i then 0 < y i.castSucc else y i.castSucc < 0 := by
  let w : ℝ → V3 := fun t => ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, t]
  have hw (t : ℝ) : w t ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    change (if signs 0 then (1 : ℝ) else -1) = 0 at h0
    cases hs : signs 0 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h0 <;> norm_num at h0
  let r : ℝ → V3 := fun t => (gauge C (w t))⁻¹ • w t
  have hrad (t : ℝ) : 0 < (gauge C (w t))⁻¹ ∧ r t ∈ frontier C :=
    hC.gauge_inv_smul_mem_frontier hcv hzero (hw t)
  have hr02 : r 0 2 = 0 := by change (gauge C (w 0))⁻¹ * 0 = 0; exact mul_zero _
  have hr0 : r 0 ∉ J := by
    intro hj
    have hp := hJpos (r 0) hj
    rw [hr02] at hp
    exact lt_irrefl 0 hp
  have hwc : Continuous w := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> fun_prop
  have hgc : Continuous (fun t => gauge C (w t)) :=
    (continuous_gauge hcv (mem_interior_iff_mem_nhds.mp hzero)).comp hwc
  have hgne : gauge C (w 0) ≠ 0 := by
    intro h
    exact (hrad 0).1.ne' (by simp only [h, inv_zero])
  have hrc : ContinuousAt r 0 := (hgc.continuousAt.inv₀ hgne).smul hwc.continuousAt
  have hn : r ⁻¹' Jᶜ ∈ 𝓝 (0 : ℝ) := hrc.preimage_mem_nhds (hJ.isOpen_compl.mem_nhds hr0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  have hwi (i : Fin 2) : w t i.castSucc = if signs i then 1 else -1 := by
    fin_cases i <;> rfl
  refine ⟨r t, (hrad t).2, hball htball, ?_, ?_⟩
  · change 0 < (gauge C (w t))⁻¹ * t
    exact mul_pos (hrad t).1 ht
  · intro i
    cases hs : signs i
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      change (gauge C (w t))⁻¹ * w t i.castSucc < 0
      rw [hwi]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      exact neg_neg_of_pos (hrad t).1
    · simp only [hs, ↓reduceIte]
      change 0 < (gauge C (w t))⁻¹ * w t i.castSucc
      rw [hwi]
      simpa only [hs, ↓reduceIte, mul_one] using (hrad t).1

/-- Transfer the radial construction through the already chosen convex
chart, avoiding the whole compact joint in its original carrier. -/
theorem exists_signed_chart_frontier_point_avoiding_compact_joint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V J : Set E} {C : Set V3} (theta : V ≃ₜ C)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hzero : (0 : V3) ∈ interior C)
    (hJ : IsCompact J) (hJV : J ⊆ V)
    (hJpos : ∀ x : J, 0 < (theta ⟨x, hJV x.property⟩ : V3) 2)
    (signs : Fin 2 → Bool) :
    ∃ z : V, (theta z : V3) ∈ frontier C ∧ (z : E) ∉ J ∧
      0 < (theta z : V3) 2 ∧
      ∀ i : Fin 2, if signs i then 0 < (theta z : V3) i.castSucc
        else (theta z : V3) i.castSucc < 0 := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let u : J → V := fun x => ⟨x, hJV x.property⟩
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  let f : J → V3 := fun x => theta (u x)
  have hf : Continuous f := continuous_subtype_val.comp (theta.continuous.comp hu)
  have hfc : IsCompact (range f) := isCompact_range hf
  have hfpos : ∀ y ∈ range f, 0 < y 2 := by
    rintro _ ⟨x, rfl⟩
    exact hJpos x
  obtain ⟨y, hyfront, hynot, hy2, hysigns⟩ :=
    exists_signed_frontier_point_avoiding_closed_positive_set
      hC hcv hzero hfc.isClosed hfpos signs
  have hyC : y ∈ C := hC.isClosed.closure_eq ▸ frontier_subset_closure hyfront
  let z : V := theta.symm ⟨y, hyC⟩
  have htheta : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
  refine ⟨z, htheta.symm ▸ hyfront, ?_, htheta.symm ▸ hy2, ?_⟩
  · intro hz
    apply hynot
    refine ⟨⟨z, hz⟩, ?_⟩
    exact htheta
  · intro i
    simpa only [htheta] using hysigns i

open Classical in
/-- The original endpoint chart converts the radial point into a literal
outer-link point outside the joint, both sheets, and the endpoint foot.
The convex chart is the retained one from the actual face construction. -/
theorem exists_original_endpoint_sector_exterior_point
    {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (g : E → X) (R : Set X) (S : Fin 2 → Set X)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ g z ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ g z ∈ frontier R)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ g z ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo g (K.closedStar v).space B.source)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hvFr : g v ∈ frontier R)
    (C0 : Set V3) (theta : (K.barycentricDualBlock {(v : E)}).space ≃ₜ C0)
    (hC : IsCompact C0) (hcv : Convex ℝ C0) (hzero : (0 : V3) ∈ interior C0)
    (hlink : ∀ z : (K.barycentricDualBlock {(v : E)}).space,
      (z : E) ∈ ((K.barycentricDualBlock {(v : E)}).link v).space ↔
        (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : (K.barycentricDualBlock {(v : E)}).space),
      ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j))
    (J : Set E) (hJ : IsCompact J)
    (hJV : J ⊆ (K.barycentricDualBlock {(v : E)}).space)
    (hJD : J ⊆ ((M reg).barycentricDualBlock {(v : E)}).space)
    (hmiss : Disjoint J (M fr).space) (signs : Fin 2 → Bool) :
    ∃ z : E, z ∈ ((M reg).barycentricDualBlock {(v : E)}).space ∧
      z ∈ ((K.barycentricDualBlock {(v : E)}).link v).space ∧ z ∉ J ∧
      z ∉ (M fr).space ∧ (∀ i, z ∉ (M (sheet i)).space) ∧
      ∀ i : Fin 2, if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hvstar : (v : E) ∈ (K.closedStar v).space := by
    apply (K.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo g V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.exists_original_star_face_of_vertex_dual_face hvK ht
    exact hsource ((K.closedStar v).convexHull_subset_space hu (htu hzt))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(v : E)}).symm
  obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource hvstar)) hvFr)
  have hJpos (x : J) : 0 < (theta ⟨x, hJV x.property⟩ : V3) 2 := by
    have hxR : g x ∈ R := (hreg x (hVK (hJV x.property))).mp
      ((hD.subset (hJD x.property)).2)
    have hnonneg := (hmarks 2 ⟨x, hJV x.property⟩).2.mpr
      ((hhalf (g x) (hVB (hJV x.property))).mp hxR)
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have hBzero := (hmarks 2 ⟨x, hJV x.property⟩).1.mp heq.symm
    exact disjoint_left.mp hmiss x.property
      ((hfr x (hVK (hJV x.property))).mpr
        ((hfront (g x) (hVB (hJV x.property))).mpr hBzero))
  obtain ⟨z, hzfront, hzJ, hz2, hzsigns⟩ :=
    exists_signed_chart_frontier_point_avoiding_compact_joint theta hC hcv hzero
      hJ hJV hJpos signs
  have hpos (j : Fin 3) (hy : 0 < (theta z : V3) j) : 0 < B (g z) j := by
    refine lt_of_le_of_ne ((hmarks j z).2.mp hy.le) ?_
    intro h
    exact hy.ne' ((hmarks j z).1.mpr h.symm)
  have hheight : 0 < B (g z) 2 := hpos 2 hz2
  have hzD : (z : E) ∈ D.space := by
    apply hD.superset
    exact ⟨z.property, (hreg z (hVK z.property)).mpr
      ((hhalf (g z) (hVB z.property)).mpr hheight.le)⟩
  have hstrict (i : Fin 2) :
      if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
    have hi := hzsigns i
    cases hs : signs i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i.castSucc z).2.mpr h))
    · exact hpos i.castSucc hi
  refine ⟨z, hzD, (hlink z).mpr hzfront, hzJ, ?_, ?_, hstrict⟩
  · intro hf
    exact hheight.ne' ((hfront (g z) (hVB z.property)).mp ((hfr z (hVK z.property)).mp hf))
  · intro i hs
    have hc := ((hsheets i (g z) (hVB z.property)).mp
      ((hsheet i z (hVK z.property)).mp hs)).2
    have hi := hstrict i
    cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte, hc] at hi <;>
      exact lt_irrefl 0 hi

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointSectorBalls
section
set_option maxHeartbeats 1200000
/-!
# Actual endpoint sector balls

Cut the original vertex dual by its two signed sheet planes and the
inward frontier halfspace in the given ordinary chart. The resulting
ball has exactly the original link, frontier, and sheet traces as rim.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
/-- The literal endpoint sector is a finite PL three-ball, constructed
directly from the original chart and model. -/
theorem isFinitePLBallPair_original_endpoint_sector
    {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {R C A : Set X} (hAC : A ⊆ interior C) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R) (signs : Fin 2 → Bool) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    IsFinitePLBallPair V3 (D.space ∩ cuts)
      {z | z ∈ D.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let J := K.barycentricSubdivision
  have hJs : J.space = K.space := K.barycentricSubdivision_isSubdivision.space_eq
  let H' : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) :=
    hg ⟨z, hJs.subset z.property⟩
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hvJ : (v : E) ∈ J.vertices := K.barycentricSubdivision_isSubdivision.vertices_subset hvK
  have hvA : (g v : X) ∈ A := (harc v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hVeq : V = J.closedStar v := K.barycentricDualBlock_singleton_eq_closedStar hvK
  have hVfin : V.faces.Finite := K.barycentricDualBlock_finite {(v : E)}
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans hJs.subset
  have hcontain : ∀ s ∈ V.faces, ∃ t ∈ (K.closedStar v).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.exists_original_star_face_of_vertex_dual_face hvK hs
  have hVstar : V.space ⊆ (K.closedStar v).space := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := hcontain s hs
    exact (K.closedStar v).convexHull_subset_space ht (hst hzs)
  have hvV : (v : E) ∈ V.vertices := by
    rw [hVeq]
    change {(v : E)} ∈ J.faces ∧ insert (v : E) {(v : E)} ∈ J.faces
    exact ⟨hvJ, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E))]
      using (show {(v : E)} ∈ J.faces from hvJ)⟩
  have hVself : V.closedStar v = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert (v : E) s ∈ J.faces) ∧
      insert (v : E) s ∈ J.faces ∧ insert (v : E) (insert (v : E) s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert (v : E) s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := fun _ hz => hsource (hVstar hz)
  have hVface : V.AffineOnFaces (fun z => B (g z)) := hface.of_face_containment hcontain
  have hnb := J.exists_original_open_neighborhood_inside_closedStar
    K.barycentricSubdivision_finite H' g hg' hvJ (hAC hvA) B (hVeq ▸ hVB)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  have hvB : (g v : X) ∈ B.source := hVB (V.vertices_subset_space hvV)
  obtain ⟨hhalf, hfront⟩ := hregion.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h hvB) hvFr)
  have hBzero : B (g v) = (0 : V3) := by
    have hz := ((haxis (g v) hvB).mp hvA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (hfront (g v) hvB).mp hvFr
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(v : E)}).symm
  have hDV : D.space ⊆ V.space := hD.subset.trans inter_subset_left
  have hDR (z : E) (hz : z ∈ V.space) : z ∈ D.space ↔ (g z : X) ∈ R := by
    rw [hD]
    exact ⟨fun h => (hreg z (hVK hz)).mp h.2,
      fun h => ⟨hz, (hreg z (hVK hz)).mpr h⟩⟩
  have hDs (i : Fin 2) (z : E) (hz : z ∈ D.space) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    rw [hsheet i z (hVK (hDV hz)), hsheets i (g z) (hVB (hDV hz))]
    exact and_iff_right ((hDR z (hDV hz)).mp hz)
  have hFr (z : E) (hz : z ∈ V.space) : z ∈ (M fr).space ↔ B (g z) 2 = 0 :=
    (hfr z (hVK hz)).trans (hfront (g z) (hVB hz))
  let cuts : (Fin 2 ⊕ Unit) → V3 →ₗ[ℝ] ℝ := Sum.elim
    (fun i => if signs i then LinearMap.proj i.castSucc else -(LinearMap.proj i.castSucc))
    (fun _ => LinearMap.proj 2)
  have hpositive : ∃ w : V3, ∀ j, 0 < cuts j w := by
    let w : V3 := ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 1]
    refine ⟨w, ?_⟩
    rintro (i | u)
    · fin_cases i
      · cases hs : signs 0 <;> norm_num [cuts, w, hs]
      · cases hs : signs 1 <;> norm_num [cuts, w, hs]
    · change (0 : ℝ) < 1
      exact zero_lt_one
  have hcutmem (z : E) : (∀ j, 0 ≤ cuts j (B (g z))) ↔
      0 ≤ B (g z) 2 ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
    constructor
    · intro h
      refine ⟨h (Sum.inr ()), ?_⟩
      intro i
      cases hs : signs i <;> simpa [cuts, hs] using h (Sum.inl i)
    · rintro ⟨h2, hi⟩ (i | u)
      · cases hs : signs i <;> simpa [cuts, hs] using hi i
      · exact h2
  have hcutzero (z : E) : (∃ j, cuts j (B (g z)) = 0) ↔
      B (g z) 2 = 0 ∨ ∃ i : Fin 2, B (g z) i.castSucc = 0 := by
    have hi (i : Fin 2) : cuts (Sum.inl i) (B (g z)) = 0 ↔ B (g z) i.castSucc = 0 := by
      cases hs : signs i <;> simp [cuts, hs]
    simp only [Sum.exists, hi, cuts, Sum.elim_inr, LinearMap.proj_apply, exists_const, or_comm]
  have hbody : V.space ∩ {z | ∀ j, 0 ≤ cuts j (B (g z))} =
      D.space ∩ {z | ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0} := by
    ext z
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨(hDR z hz).mpr ((hhalf (g z) (hVB hz)).mpr ((hcutmem z).mp hc).1),
        ((hcutmem z).mp hc).2⟩
    · rintro ⟨hz, hc⟩
      exact ⟨hDV hz, (hcutmem z).mpr
        ⟨(hhalf (g z) (hVB (hDV hz))).mp ((hDR z (hDV hz)).mp hz), hc⟩⟩
  have hrim : {z | z ∈ V.space ∧ (∀ j, 0 ≤ cuts j (B (g z))) ∧
      (z ∈ (V.link v).space ∨ ∃ j, cuts j (B (g z)) = 0)} =
      {z | z ∈ D.space ∧ (∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0) ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
    ext z
    constructor
    · rintro ⟨hz, hc, hr⟩
      have hd := hbody.subset ⟨hz, hc⟩
      refine ⟨hd.1, hd.2, ?_⟩
      rcases hr with hl | hh
      · exact Or.inl hl
      · rcases (hcutzero z).mp hh with hf | ⟨i, hi⟩
        · exact Or.inr (Or.inl ((hFr z hz).mpr hf))
        · exact Or.inr (Or.inr ⟨i, (hDs i z hd.1).mpr hi⟩)
    · rintro ⟨hz, hc, hr⟩
      have hv := hbody.superset ⟨hz, hc⟩
      refine ⟨hv.1, hv.2, ?_⟩
      rcases hr with hl | hf | ⟨i, hi⟩
      · exact Or.inl hl
      · exact Or.inr ((hcutzero z).mpr (Or.inl ((hFr z hv.1).mp hf)))
      · exact Or.inr ((hcutzero z).mpr (Or.inr ⟨i, (hDs i z hz).mp hi⟩))
  have hball := hVface.isFinitePLBallPair_conical_halfspaces hVfin hinj hvV hVself
    hBzero (hBzero ▸ hint) (ContinuousLinearEquiv.refl ℝ V3) cuts hpositive
  simpa only [hbody, hrim, mem_setOf_eq] using hball

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcEndpointJointBoundary
section
set_option maxHeartbeats 1200000
/-!
# The full geometric boundary disk of an endpoint sector

Attach the opposite joint quarter to the actual sheet-and-foot disk.
The joint map, centroid radii, and endpoint chart-sign transport are
retained from one construction. This supplies the geometric four-piece
disk of Dehn039d; compatible maps on the sheet half-faces and the
complementary sector boundary remain separate constructions.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Attach the actual opposite joint quarter, using its constructed sign
transport at the endpoint and preserving the same joint map. -/
theorem exists_original_endpoint_joint_boundary_disk
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (hvFr : (g v : X) ∈ frontier R) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let Lp := (V.link v).space
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign => {z | z ∈ face i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let footRadius := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    ∃ (C0 : Set V3) (theta : V.space ≃ₜ C0)
      (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E)
      (G : signedTubeDiamond ≃ₜ J.space) (eta : Fin 2 → Bool) (b : Fin 2 → Bool → E)
      (footMap : signedTubeDiamond ≃ₜ ↥(V.space ∩ (M fr).space)),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      theta.IsFinitePL ∧ theta.symm.IsFinitePL ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ B v (g z) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ B v (g z) j)) ∧
      Disjoint J.space (M fr).space ∧ J.space ⊆ V.space ∧
      J.space ∩ (M arc).space = {m} ∧ J.space ⊆ Lp ∧
      (v : E) ≠ m ∧ bZ = {(v : E), m} ∧
      IsFinitePLBallPair ℝ Z bZ ∧
      (∀ i sign, IsFinitePLBallPair P2 (face i sign) (Z ∪ outer i sign) ∧
        IsFinitePLBallPair ℝ (outer i sign) bZ) ∧
      (∀ i sign, b i sign ≠ (v : E) ∧
        IsFinitePLBallPair ℝ (footRadius i sign) {(v : E), b i sign} ∧
        footRadius i sign ∩ Lp = {b i sign}) ∧
      (∀ i sign, footRadius i sign ⊆ D.space) ∧
      (∀ i sign,
        let localSign := signedTubeReindex (eta i.rev) sign
        IsFinitePLBallPair ℝ (rad i sign) {m, a i sign} ∧
        rad i sign ⊆ outer i localSign ∧
        footRadius i localSign ⊆ outer i localSign ∧
        Disjoint (footRadius i localSign) (rad i sign) ∧
        Z ∩ outer i localSign = {(v : E), m} ∧ a i sign ≠ m ∧ rad i sign ⊆ J.space) ∧
      G.IsFinitePL ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q eps delta) ∧
      (∀ i sign (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign) ∧
      (G ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = m ∧
      (∀ i sign,
        (G ⟨signedTubeCorner i sign,
          signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E) = a i sign) ∧
      footMap.IsFinitePL ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔ (footMap x : E) ∈ foot ![eps, delta]) ∧
      (∀ i sign (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeRadius i sign ↔ (footMap x : E) ∈ footRadius i sign) ∧
      (∀ i sign (x : signedTubeRadius i sign),
        ((footMap ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = (v : E) ↔
          (x : P2) = (0, 0)) ∧
        ((footMap ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = b i sign ↔
          (x : P2) = signedTubeCorner i sign)) ∧
      (∀ eps delta (x : signedTubeQuarter eps delta),
        (x : P2) ∈ signedTubeOuterArc eps delta ↔
          (footMap ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            foot ![eps, delta] ∩ Lp) ∧
      ((signedTubeDiamondReflection eta).trans footMap).IsFinitePL ∧
      (∀ eps delta (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeQuarter eps delta ↔
          ((signedTubeDiamondReflection eta).trans footMap x : E) ∈
            foot ![signedTubeReindex (eta 0) eps, signedTubeReindex (eta 1) delta]) ∧
      (∀ i sign (x : signedTubeDiamond),
        (x : P2) ∈ signedTubeRadius i sign ↔
          ((signedTubeDiamondReflection eta).trans footMap x : E) ∈
            footRadius i (signedTubeReindex (eta i.rev) sign)) ∧
      ∀ signs : Fin 2 → Bool,
        let localSigns := fun i => if eta i then signs i else !(signs i)
        let Ufoot := footRadius 0 (localSigns 1) ∪ footRadius 1 (localSigns 0)
        let three := (face 0 (localSigns 1) ∪ face 1 (localSigns 0)) ∪ foot localSigns
        let rim := ((outer 0 (localSigns 1) ∪ outer 1 (localSigns 0)) ∪
          ((foot localSigns ∩ Lp) ∪ Ufoot)) \ (Ufoot \ {b 0 (localSigns 1), b 1 (localSigns 0)})
        let Ujoint := rad 0 (signs 1) ∪ rad 1 (signs 0)
        let Qj := Q (signs 0) (signs 1)
        let fullRim := (rim ∪ ((Qj ∩ q) ∪ Ujoint)) \ (Ujoint \ {a 0 (signs 1), a 1 (signs 0)})
        let sectorBoundary := {z | z ∈ D.space ∧
          (∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0) ∧
          (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
        IsFinitePLBallPair P2 (three ∪ Qj) fullRim ∧
        three ∩ Qj = Ujoint ∧ three ∪ Qj ⊆ sectorBoundary ∧
        (sectorBoundary \ (three ∪ Qj)).Nonempty ∧
        IsFinitePLBallPair V3
          (D.space ∩ {z | ∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc
            else B v (g z) i.castSucc ≤ 0}) sectorBoundary ∧
        IsFinitePLBallPair P2 (sectorBoundary \ ((three ∪ Qj) \ fullRim)) fullRim ∧
        face 0 (localSigns 1) ∩ face 1 (localSigns 0) = Z ∧
        (∀ i, foot localSigns ∩ face i (localSigns i.rev) = footRadius i (localSigns i.rev)) ∧
        (∀ i, Qj ∩ face i (localSigns i.rev) = rad i (signs i.rev)) ∧
        Disjoint Qj (foot localSigns) := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Lp := (V.link v).space
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign => {z | z ∈ face i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let footRadius := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  obtain ⟨p, T, G, hG, hps, hGquarters, hGradii, hGsheets, hGcenter,
    hGcorners, hGquarterMaps, hGradiusMaps, hJreg, hmiss, hJarc, hlinks, hANe,
    hQuarter, hchange⟩ := exists_original_signed_tube_joint_restrictions
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB s hs hcard
  obtain ⟨eta, hetaEnds, heta⟩ := hchange v hvs
  obtain ⟨C0, theta, b, footMap, hC, hcv, hzero, htheta, hthetaInv, hlink, hmarks,
    hZ, hfaces, hFootGeometry, hFootRegion, hFoot, hFootQuarter, hFootRadius, hFootEnds,
    hFootOuter, hb⟩ :=
    exists_original_endpoint_sector_boundary_disk
    hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet
    v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 hregion hvFr
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad := fun i sign => segment ℝ m (a i sign)
  let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
    (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
    if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  have hJD : J.space ⊆ D.space := by
    rw [hJreg]
    exact space_subset_of_le ((M reg).barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hvs))
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hvV : (v : E) ∈ V.space := by
    have h := V.vertices_subset_space (K.faceCentroid_mem_barycentricDualBlock_vertices hvK)
    simpa only [Finset.centroid_singleton, id_eq] using h
  have hvArc : (v : E) ∈ (M arc).space := (M arc).vertices_subset_space v.property
  have hvFront : (v : E) ∈ (M fr).space :=
    (hfr v (K.vertices_subset_space hvK)).mpr hvFr
  have hmBoth : m ∈ J.space ∩ (M arc).space := hJarc.superset rfl
  have hJV : J.space ⊆ V.space := space_subset_of_le
    (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hvs))
  have hvm : (v : E) ≠ m := fun heq =>
    disjoint_left.mp hmiss (heq ▸ hmBoth.1) hvFront
  have hZboundary : {z | z ∈ V.space ∩ (M arc).space ∧
      (z ∈ Lp ∨ z ∈ (M fr).space)} = {(v : E), m} := by
    obtain ⟨x, y, hxy, hpair⟩ := hZ.exists_boundary_eq_pair
    have hv : (v : E) ∈ ({x, y} : Set E) :=
      hpair.subset ⟨⟨hvV, hvArc⟩, Or.inr hvFront⟩
    have hm : m ∈ ({x, y} : Set E) :=
      hpair.subset ⟨⟨hJV hmBoth.1, hmBoth.2⟩, Or.inl (hlinks v hvs hmBoth.1)⟩
    rw [hpair]
    rcases hv with hv | hv <;> rcases hm with hm | hm
    · exact False.elim (hvm (hv.trans hm.symm))
    · simp only [hv, show m = y from hm]
    · rw [hv, show m = x from hm, pair_comm]
    · exact False.elim (hvm (hv.trans hm.symm))
  have hJointRadiusData (i : Fin 2) (sign : Bool) :
      rad i sign ⊆ J.space ∩ (M (sheet i)).space ∧
      ∀ z ∈ rad i sign,
        if sign then 0 ≤ B p (g z) i.rev.castSucc else B p (g z) i.rev.castSucc ≤ 0 := by
    fin_cases i
    · have h := (hQuarter false sign).2.2.2.2.1
      exact ⟨fun z hz => ⟨(h.symm.subset hz).1.1, (h.symm.subset hz).2⟩,
        fun z hz => (h.symm.subset hz).1.2.2⟩
    · have h := (hQuarter sign false).2.2.2.2.2.1
      exact ⟨fun z hz => ⟨(h.symm.subset hz).1.1, (h.symm.subset hz).2⟩,
        fun z hz => (h.symm.subset hz).1.2.1⟩
  have hJointOuter (i : Fin 2) (sign : Bool) :
      rad i sign ⊆ outer i (signedTubeReindex (eta i.rev) sign) := by
    intro z hz
    have hj := (hJointRadiusData i sign).1 hz
    exact ⟨⟨hJD hj.1, hj.2, (heta i.rev sign z hj.1).mp ((hJointRadiusData i sign).2 z hz)⟩,
      Or.inl (hlinks v hvs hj.1)⟩
  have hFootOuterGeometry (i : Fin 2) (sign : Bool) : footRadius i sign ⊆ outer i sign :=
    fun z hz => ⟨⟨hFootRegion i sign hz, hz.2.2.1, hz.2.2.2⟩, Or.inr hz.2.1⟩
  have hOuterAxis (i : Fin 2) (sign : Bool) :
      (V.space ∩ (M arc).space) ∩ outer i sign = {(v : E), m} := by
    rw [← hZboundary]
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, hz.2.2⟩
    · intro hz
      exact ⟨hz.1, (hfaces i sign).1.1 (Or.inl hz.1), hz.2⟩
  refine ⟨C0, theta, p, T, G, eta, b, footMap, hC, hcv, hzero, htheta, hthetaInv,
    hlink, hmarks, hmiss,
    space_subset_of_le (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr hvs)),
    hJarc, hlinks v hvs, hvm, hZboundary, hZ, hfaces, hFootGeometry, hFootRegion, ?_,
    hG, hGquarters, hGradii, hGcenter, hGcorners,
    hFoot, hFootQuarter, hFootRadius, hFootEnds, hFootOuter,
    signedTubeDiamondReflection_trans_isFinitePL hFoot eta,
    signedTubeDiamondReflection_trans_quarter footMap (fun eps delta => foot ![eps, delta])
      hFootQuarter eta,
    signedTubeDiamondReflection_trans_radius footMap footRadius hFootRadius eta, ?_⟩
  · intro i sign
    refine ⟨?_, hJointOuter i sign, hFootOuterGeometry i _, ?_, hOuterAxis i _, hANe i sign,
      (hJointRadiusData i sign).1.trans inter_subset_left⟩
    · have h := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
        (ContinuousAffineMap.lineMap m (a i sign))
        (AffineMap.lineMap_injective ℝ (hANe i sign).symm).injOn
      change IsFinitePLBallPair ℝ
        ((AffineMap.lineMap m (a i sign)) '' Icc (0 : ℝ) 1)
        ((AffineMap.lineMap m (a i sign)) '' ({0, 1} : Set ℝ)) at h
      rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] at h
      exact h
    · exact disjoint_left.mpr (fun z hf hj => disjoint_left.mp hmiss
        ((hJointRadiusData i sign).1 hj).1 hf.2.1)
  intro signs
  let localSigns := fun i => if eta i then signs i else !(signs i)
  let Ufoot := footRadius 0 (localSigns 1) ∪ footRadius 1 (localSigns 0)
  let three := (face 0 (localSigns 1) ∪ face 1 (localSigns 0)) ∪ foot localSigns
  let rim := ((outer 0 (localSigns 1) ∪ outer 1 (localSigns 0)) ∪
    ((foot localSigns ∩ Lp) ∪ Ufoot)) \ (Ufoot \ {b 0 (localSigns 1), b 1 (localSigns 0)})
  let Ujoint := rad 0 (signs 1) ∪ rad 1 (signs 0)
  let Qj := Q (signs 0) (signs 1)
  have hQside {z : E} (hz : z ∈ Qj) (i : Fin 2) :
      if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
    apply (heta i (signs i) z hz.1).mp
    fin_cases i
    · exact hz.2.1
    · exact hz.2.2
  have hradQ (i : Fin 2) : rad i (signs i.rev) ⊆ Qj := by
    fin_cases i
    · exact fun _ hz => ((hQuarter (signs 0) (signs 1)).2.2.2.2.1.superset hz).1
    · exact fun _ hz => ((hQuarter (signs 0) (signs 1)).2.2.2.2.2.1.superset hz).1
  have hradSheet (i : Fin 2) : rad i (signs i.rev) ⊆ (M (sheet i)).space := by
    fin_cases i
    · exact fun _ hz => ((hQuarter (signs 0) (signs 1)).2.2.2.2.1.superset hz).2
    · exact fun _ hz => ((hQuarter (signs 0) (signs 1)).2.2.2.2.2.1.superset hz).2
  have hradFace (i : Fin 2) : rad i (signs i.rev) ⊆ face i (localSigns i.rev) := by
    intro z hz
    exact ⟨hJD (hradQ i hz).1, hradSheet i hz, hQside (hradQ i hz) i.rev⟩
  have hQcontact0 : Qj ∩ face 0 (localSigns 1) = rad 0 (signs 1) := by
    ext z
    exact ⟨fun h => (hQuarter (signs 0) (signs 1)).2.2.2.2.1.subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨hradQ 0 h, hradFace 0 h⟩⟩
  have hQcontact1 : Qj ∩ face 1 (localSigns 0) = rad 1 (signs 0) := by
    ext z
    exact ⟨fun h => (hQuarter (signs 0) (signs 1)).2.2.2.2.2.1.subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨hradQ 1 h, hradFace 1 h⟩⟩
  have hQfoot : Disjoint Qj (foot localSigns) := disjoint_left.mpr
    (fun z hz hf => disjoint_left.mp hmiss hz.1 hf.2.1)
  have hmeet : three ∩ Qj = Ujoint := by
    ext z
    constructor
    · rintro ⟨(hz | hz) | hz, hq⟩
      · exact Or.inl (hQcontact0.subset ⟨hq, hz⟩)
      · exact Or.inr (hQcontact1.subset ⟨hq, hz⟩)
      · exact (disjoint_left.mp hQfoot hq hz).elim
    · rintro (hz | hz)
      · exact ⟨Or.inl (Or.inl (hradFace 0 hz)), hradQ 0 hz⟩
      · exact ⟨Or.inl (Or.inr (hradFace 1 hz)), hradQ 1 hz⟩
  have hUQ : Ujoint ⊆ Qj := fun _ hz => hz.elim (fun h => hradQ 0 h) (fun h => hradQ 1 h)
  have hUouter : Ujoint ⊆ outer 0 (localSigns 1) ∪ outer 1 (localSigns 0) := by
    intro z hz
    have hl : z ∈ Lp := hlinks v hvs (hUQ hz).1
    rcases hz with hz | hz
    · exact Or.inl ⟨hradFace 0 hz, Or.inl hl⟩
    · exact Or.inr ⟨hradFace 1 hz, Or.inl hl⟩
  have hUrim : Ujoint ⊆ rim := by
    intro z hz
    refine ⟨Or.inl (hUouter hz), ?_⟩
    rintro ⟨huf, _⟩
    have hf : z ∈ (M fr).space := huf.elim (fun h => h.2.1) (fun h => h.2.1)
    exact disjoint_left.mp hmiss (hUQ hz).1 hf
  have hends : a 0 (signs 1) ≠ a 1 (signs 0) := by
    intro heq
    have h0 : a 0 (signs 1) ∈ rad 0 (signs 1) := right_mem_segment ℝ _ _
    have h1 : a 0 (signs 1) ∈ rad 1 (signs 0) := heq ▸ right_mem_segment ℝ _ _
    exact hANe 0 (signs 1)
      ((hQuarter (signs 0) (signs 1)).2.2.2.2.2.2.subset ⟨h0, h1⟩)
  let fullRim := (rim ∪ ((Qj ∩ q) ∪ Ujoint)) \ (Ujoint \ {a 0 (signs 1), a 1 (signs 0)})
  let sectorBoundary := {z | z ∈ D.space ∧
    (∀ i : Fin 2, if localSigns i then 0 ≤ B v (g z) i.castSucc
      else B v (g z) i.castSucc ≤ 0) ∧
    (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  have hfullDisk : IsFinitePLBallPair P2 (three ∪ Qj) fullRim :=
    (hb localSigns).1.union_of_boundary_interval
    (hQuarter (signs 0) (signs 1)).1 (hQuarter (signs 0) (signs 1)).2.1
      hUrim (fun _ hz => Or.inr hz) hends hmeet
  have hfullSub : three ∪ Qj ⊆ sectorBoundary := by
    intro z hz
    rcases hz with hz | hz
    · exact (hb localSigns).2.1 hz
    · exact ⟨hJD hz.1, hQside hz, Or.inl (hlinks v hvs hz.1)⟩
  have hfullOut : (sectorBoundary \ (three ∪ Qj)).Nonempty := by
    obtain ⟨z, hzD, hzlink, hzJ, hzfr, hzsheets, hzstrict⟩ :=
      exists_original_endpoint_sector_exterior_point K M hMK reg fr arc sheet
        (fun z => (g z : X)) R S hreg hfr hsheet v (B v) (hB v).1 (hB v).2.2.2
        hregion hvFr C0 theta hC hcv hzero hlink hmarks J.space
        (J.isCompact_space_of_finite (K.barycentricDualBlock_finite s))
        (space_subset_of_le (K.barycentricDualBlock_antitone
          (Finset.singleton_subset_iff.mpr hvs))) hJD hmiss localSigns
    have hzweak (i : Fin 2) :
        if localSigns i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
      have hi := hzstrict i
      cases hs : localSigns i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        exact hi.le
    refine ⟨z, ⟨hzD, hzweak, Or.inl hzlink⟩, ?_⟩
    rintro (((hz | hz) | hz) | hz)
    · exact hzsheets 0 hz.2.1
    · exact hzsheets 1 hz.2.1
    · exact hzfr hz.2.1
    · exact hzJ hz.1
  have hball := isFinitePLBallPair_original_endpoint_sector hAC S K H g hg M hMK
    reg fr arc sheet hreg hfr harc hsheet v (B v) (hB v).1 (hB v).2.1
    (hB v).2.2.1 (hB v).2.2.2 hregion hvFr localSigns
  refine ⟨hfullDisk, hmeet, hfullSub, hfullOut, hball,
    hball.boundary_disk_complement (by simp) hfullDisk hfullSub hfullOut,
    (hb localSigns).2.2.2.1, (hb localSigns).2.2.2.2, ?_, hQfoot⟩
  intro i
  fin_cases i
  · exact hQcontact0
  · exact hQcontact1

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.TwoEndedSectorBoundary
section
set_option maxHeartbeats 1200000
/-!
# Prescribed sector disks with two disjoint joint ends

Attach the two joint quarters successively to the half-face disk. The
whole joints are disjoint, so the second radial attaching interval
survives the first attachment in the new boundary.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem isFinitePLBallPair_two_ended_sector_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F rF : Set E}
    (Q O U : Bool → Set E) (a b : Bool → E)
    (hF : IsFinitePLBallPair P2 F rF)
    (hQ : ∀ j, IsFinitePLBallPair P2 (Q j) (O j ∪ U j))
    (hU : ∀ j, IsFinitePLBallPair ℝ (U j) {a j, b j})
    (hne : ∀ j, a j ≠ b j) (hUrim : ∀ j, U j ⊆ rF)
    (hcontact : ∀ j, F ∩ Q j = U j) (hdisj : Disjoint (Q false) (Q true)) :
    let r₀ := (rF ∪ (O false ∪ U false)) \ (U false \ {a false, b false})
    let rim := (r₀ ∪ (O true ∪ U true)) \ (U true \ {a true, b true})
    IsFinitePLBallPair P2 ((F ∪ Q false) ∪ Q true) rim := by
  let r₀ := (rF ∪ (O false ∪ U false)) \ (U false \ {a false, b false})
  have hfirst : IsFinitePLBallPair P2 (F ∪ Q false) r₀ :=
    hF.union_of_boundary_interval (hQ false) (hU false) (hUrim false)
      (fun _ hz => Or.inr hz) (hne false) (hcontact false)
  have hUQ (j : Bool) : U j ⊆ Q j := (hcontact j).symm.subset.trans inter_subset_right
  have hremains : U true ⊆ r₀ := by
    intro z hz
    refine ⟨Or.inl (hUrim true hz), ?_⟩
    rintro ⟨hu, _⟩
    exact Set.disjoint_left.mp hdisj (hUQ false hu) (hUQ true hz)
  have hsecond : (F ∪ Q false) ∩ Q true = U true := by
    rw [union_inter_distrib_right, hcontact true, hdisj.inter_eq, union_empty]
  exact hfirst.union_of_boundary_interval (hQ true) (hU true) hremains
    (fun _ hz => Or.inr hz) (hne true) hsecond

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcInteriorSectorBoundary
section
set_option maxHeartbeats 1200000
/-!
# The actual prescribed boundary disk of an interior sector

Glue the two actual sheet half-faces and the two literal adjacent joint
quarters. Their canonical contacts determine the disk, and the same
convex chart supplies an exterior point and hence the complementary disk.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_interior_sector_boundary_disk
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hgPL : PolyhedralPLInCharts e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (hfull : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.closedStar p).space (B p).source ∧
      (K.closedStar p).AffineOnFaces (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (hvFr : (g v : X) ∉ frontier R)
    (hregion : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space) (signs : Fin 2 → Bool) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let faces := fun i : Fin 2 => {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if signs i.rev then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let Q := fun j => (K.barycentricDualBlock (s j)).space ∩ cuts
    let prescribed := (faces 0 ∪ faces 1) ∪ (Q false ∪ Q true)
    let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
      (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
    ∃ rim, IsFinitePLBallPair P2 prescribed rim ∧ prescribed ⊆ boundary ∧
      (boundary \ prescribed).Nonempty ∧ IsFinitePLBallPair V3 (D.space ∩ cuts) boundary ∧
      IsFinitePLBallPair P2 (boundary \ (prescribed \ rim)) rim ∧
      faces 0 ∩ faces 1 = V.space ∩ (M arc).space ∧
      (∀ j i, Q j ∩ faces i = Q j ∩ (M (sheet i)).space) ∧ Disjoint (Q false) (Q true) := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Lp := (V.link v).space
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let cuts := {z | ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  let faces := fun i : Fin 2 => {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
    if signs i.rev then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let outer := fun i => {z | z ∈ faces i ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let Q := fun j => (K.barycentricDualBlock (s j)).space ∩ cuts
  let U := fun j => (Q j ∩ (M (sheet 0)).space) ∪ (Q j ∩ (M (sheet 1)).space)
  let O := fun j => Q j ∩ ((K.barycentricDualBlock (s j)).link ((s j).centroid ℝ id)).space
  let prescribed := (faces 0 ∪ faces 1) ∪ (Q false ∪ Q true)
  let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
    (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hfeet⟩ := exists_original_signed_tube_faces
      hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet v (B v)
      (hB v).1 (hB v).2.1 (hB v).2.2.1 (hB v).2.2.2 hregion
  have hgeometry (j : Bool) := exists_original_incident_joint_sector_geometry
    hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB (s j) (hs j) (hcard j) v (hvs j) signs
  choose a b hab hQball hUball hQD hQlink using hgeometry
  obtain ⟨hD, hmiss, hinside⟩ := original_interior_vertex_region_eq hAC hAR K H g hg hgPL
    M hMK reg fr arc hreg hfr harc v (B v) (hB v).1 (hB v).2.1 hvFr
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space (B v).source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.exists_original_star_face_of_vertex_dual_face hvK ht
    exact (hB v).1 ((K.closedStar v).convexHull_subset_space hu (htu hzt))
  have hcoord (z : E) (hz : z ∈ D.space) (i : Fin 2) :
      z ∈ (M (sheet i)).space ↔ B v (g z) i.castSucc = 0 := by
    rw [hsheet i z (hVK (hD.subset hz)), (hB v).2.2.2 i (g z) (hVB (hD.subset hz))]
    exact and_iff_right (interior_subset (hinside z (hD.subset hz)))
  have hZF (i : Fin 2) : Z ⊆ faces i :=
    fun z hz => (hfaces i (signs i.rev)).1.1 (Or.inl hz)
  have hOZ (i : Fin 2) : outer i ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF i h.1, h.2⟩, h.1⟩⟩
  have hFF : faces 0 ∩ faces 1 = Z := by
    ext z
    constructor
    · rintro ⟨h₀, h₁⟩
      refine ⟨hD.subset h₀.1, (harc z (hVK (hD.subset h₀.1))).mpr ?_⟩
      exact ((hB v).2.2.1 (g z) (hVB (hD.subset h₀.1))).mpr
        ⟨interior_subset (hinside z (hD.subset h₀.1)),
          (hcoord z h₀.1 0).mp h₀.2.1, (hcoord z h₁.1 1).mp h₁.2.1⟩
    · exact fun hz => ⟨hZF 0 hz, hZF 1 hz⟩
  have hsheetDisk : IsFinitePLBallPair P2 (faces 0 ∪ faces 1) (outer 0 ∪ outer 1) := by
    apply IsFinitePLBallPair.union_of_interval_attachment (d := Z) (q := bZ)
    · simpa [faces, outer, Z, V, D, Lp, Fin.rev, Fin.last, union_comm] using (hfaces 0 (signs 1)).1
    · simpa [faces, outer, Z, V, D, Lp, Fin.rev, Fin.last, union_comm] using (hfaces 1 (signs 0)).1
    · exact (hfaces 0 (signs 1)).2
    · exact (hfaces 1 (signs 0)).2
    · exact hZ
    · exact hOZ 0
    · exact hOZ 1
    · exact hFF
  have hcontact (j : Bool) (i : Fin 2) : Q j ∩ faces i = Q j ∩ (M (sheet i)).space := by
    ext z
    exact ⟨fun hz => ⟨hz.1, hz.2.2.1⟩,
      fun hz => ⟨hz.1, hQD j hz.1, hz.2, hz.1.2 i.rev⟩⟩
  have hmeet (j : Bool) : (faces 0 ∪ faces 1) ∩ Q j = U j := by
    rw [inter_comm, inter_union_distrib_left, hcontact j 0, hcontact j 1]
  have hUrim (j : Bool) : U j ⊆ outer 0 ∪ outer 1 := by
    rintro z (hz | hz)
    · exact Or.inl ⟨((hcontact j 0).superset hz).2, Or.inl (hQlink j hz.1)⟩
    · exact Or.inr ⟨((hcontact j 1).superset hz).2, Or.inl (hQlink j hz.1)⟩
  have hQdisj : Disjoint (Q false) (Q true) :=
    hdisj.mono inter_subset_left inter_subset_left
  have hjoined := isFinitePLBallPair_two_ended_sector_boundary Q O U a b hsheetDisk
    hQball hUball hab hUrim hmeet hQdisj
  obtain ⟨rim, hdisk⟩ : ∃ rim, IsFinitePLBallPair P2 prescribed rim :=
    ⟨_, by simpa only [prescribed, union_assoc] using hjoined⟩
  have hfaceCut (i : Fin 2) {z : E} (hz : z ∈ faces i) : z ∈ cuts := by
    intro j
    have hzero := (hcoord z hz.1 i).mp hz.2.1
    fin_cases i <;> fin_cases j
    · change if signs 0 then 0 ≤ B v (g z) 0 else B v (g z) 0 ≤ 0
      change B v (g z) 0 = 0 at hzero
      rw [hzero]
      cases signs 0 <;> exact le_rfl
    · exact hz.2.2
    · exact hz.2.2
    · change if signs 1 then 0 ≤ B v (g z) 1 else B v (g z) 1 ≤ 0
      change B v (g z) 1 = 0 at hzero
      rw [hzero]
      cases signs 1 <;> exact le_rfl
  have hsub : prescribed ⊆ boundary := by
    rintro z ((hz | hz) | hz | hz)
    · exact ⟨hz.1, hfaceCut 0 hz, Or.inr (Or.inr ⟨0, hz.2.1⟩)⟩
    · exact ⟨hz.1, hfaceCut 1 hz, Or.inr (Or.inr ⟨1, hz.2.1⟩)⟩
    · exact ⟨hQD false hz, hz.2, Or.inl (hQlink false hz)⟩
    · exact ⟨hQD true hz, hz.2, Or.inl (hQlink true hz)⟩
  have hvstar : (v : E) ∈ (K.closedStar v).space := by
    apply (K.closedStar v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hvA : (g v : X) ∈ A := (harc v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hvzero (i : Fin 2) : B v (g v) i.castSucc = 0 := by
    have hz := (((hB v).2.2.1 (g v) ((hB v).1 hvstar)).mp hvA).2
    fin_cases i
    · exact hz.1
    · exact hz.2
  have hmarks' (i : Fin 2) (z : V.space) :
      ((theta z : V3) i.castSucc = 0 ↔ B v (g z) i.castSucc = 0) ∧
      (0 ≤ (theta z : V3) i.castSucc ↔ 0 ≤ B v (g z) i.castSucc) := by
    simpa only [Pi.sub_apply, hvzero i, sub_zero] using hmarks i.castSucc z
  have hout : (boundary \ prescribed).Nonempty := by
    obtain ⟨z, hzD, hzlink, hzJ, hzfr, hzsheet, hzstrict⟩ :=
      exists_original_interior_sector_exterior_point hAC hAR hAF S K F hF H hH g hg hgPL
        M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB v hvFr s hs hcard hvs
        hdisj C0 theta hC hcv hzero hlink hmarks' signs
    have hweak (i : Fin 2) :
        if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
      have hi := hzstrict i
      cases hiSign : signs i <;> simp only [hiSign, Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;>
        exact hi.le
    refine ⟨z, ⟨hzD, hweak, Or.inl hzlink⟩, ?_⟩
    rintro ((hz | hz) | hz | hz)
    · exact hzsheet 0 hz.2.1
    · exact hzsheet 1 hz.2.1
    · exact hzJ false hz.1
    · exact hzJ true hz.1
  have hball := isFinitePLBallPair_original_interior_sector hAC hAR S K H g hg hgPL M hMK
    reg fr arc sheet hreg hfr harc hsheet v (B v) (hB v).1 (hB v).2.1
    (hB v).2.2.1 (hB v).2.2.2 hvFr signs
  exact ⟨rim, hdisk, hsub, hout, hball,
    hball.boundary_disk_complement (by simp) hdisk hsub hout, hFF, hcontact, hQdisj⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcBlockCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Literal sheet and axis equations on an original vertex block

Restrict the retained original chart to the same vertex dual and region
subcomplex. Its two zero coordinate sets are the actual sheets and arc.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)

open Classical in
theorem original_vertex_block_coordinate_marks
    {E X κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {R A : Set X}
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (g : E → X) (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ g z ∈ R)
    (harc : ∀ z ∈ K.space, z ∈ (M arc).space ↔ g z ∈ A)
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ g z ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo g (K.closedStar v).space B.source)
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0)) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    (∀ i z, z ∈ D.space → (z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0)) ∧
    {z | z ∈ D.space ∧ B (g z) 0 = 0 ∧ B (g z) 1 = 0} = V.space ∩ (M arc).space := by
  classical
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo g V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := K.exists_original_star_face_of_vertex_dual_face hvK hs
    exact hsource ((K.closedStar v).convexHull_subset_space ht (hst hzs))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.barycentricDualBlock_space_inter_subcomplex (M reg) (hMK reg) {(v : E)}).symm
  have hDV : D.space ⊆ V.space := hD.subset.trans inter_subset_left
  have hDR {z : E} (hz : z ∈ D.space) : g z ∈ R :=
    (hreg z (hVK (hDV hz))).mp (hD.subset hz).2
  refine ⟨?_, ?_⟩
  · intro i z hz
    rw [hsheet i z (hVK (hDV hz)), hsheets i (g z) (hVB (hDV hz))]
    exact and_iff_right (hDR hz)
  · ext z
    constructor
    · rintro ⟨hz, h0, h1⟩
      exact ⟨hDV hz, (harc z (hVK (hDV hz))).mpr
        ((haxis (g z) (hVB (hDV hz))).mpr ⟨hDR hz, h0, h1⟩)⟩
    · rintro ⟨hzV, hzA⟩
      have h := (haxis (g z) (hVB hzV)).mp ((harc z (hVK hzV)).mp hzA)
      exact ⟨hD.superset ⟨hzV, (hreg z (hVK hzV)).mpr h.1⟩, h.2⟩

end PoincareMT.M76.Dehn
end
