-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL066
import MyMathProject.TopologyPilot.HKPL068

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalProductRescaling
section
/-!
# Rescale an original disk product on the whole closed source

Positive affine time scaling retains the original parameter, all
end disks and the exact original-frontier preimage. The original
chart certificates are composed on actual finite patches.
See Hudson1969, pp.15--19 and rigidity035, section4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- A positive time restriction is another complete original-chart
product, with the literal formula retained everywhere. See035. -/
theorem OriginalDiskProduct.exists_rescaled_product (P : OriginalDiskProduct e R j)
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1) :
    ∃ Q : OriginalDiskProduct e R j, ∀ x : V2 × ℝ, Q.map x = P.map (x.1, δ * x.2) := by
  let r : (V2 × ℝ) →ᴬ[ℝ] (V2 × ℝ) :=
    (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap.prod
      (δ • (ContinuousLinearMap.snd ℝ V2 ℝ).toContinuousAffineMap)
  have hrmap : MapsTo r (D ×ˢ I) (D ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -1 ≤ δ * x.2 ∧ δ * x.2 ≤ 1
    have hlo := mul_le_mul_of_nonneg_left hx.2.1 hδ.le
    have hhi := mul_le_mul_of_nonneg_left hx.2.2 hδ.le
    constructor <;> nlinarith
  have hri : Function.Injective r := by
    intro x y hxy
    have hfirst := congrArg (fun z : V2 × ℝ => z.1) hxy
    have hsecond := congrArg (fun z : V2 × ℝ => z.2) hxy
    exact Prod.ext hfirst (mul_left_cancel₀ hδ.ne' hsecond)
  have hball := (isFinitePLBallPair_unit_cube (ι := Fin 2)).prod
    (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hr : FinitePiecewiseAffineOn r K.space :=
    ⟨K, hK, rfl, K.affineOnFaces_affine r⟩
  let f : V2 × ℝ → X := P.map ∘ r
  have hf : PolyhedralPLInCharts e f (D ×ˢ I) := by
    have h := P.polyhedral.comp_finitePiecewiseAffineOn K hK hr
      (fun x hx => hrmap (hKs.subset hx))
    exact hKs ▸ h
  have hfi : InjOn f (D ×ˢ I) := fun x hx y hy hxy =>
    hri (P.injective (hrmap hx) (hrmap hy) hxy)
  let : CompactSpace (D ×ˢ I : Set (V2 × ℝ)) :=
    isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc)
  let Q : OriginalDiskProduct e R j := {
    map := f
    polyhedral := hf
    injective := hfi
    embedding := hf.continuousOn.domRestrict.isClosedEmbedding
      (fun x y hxy => Subtype.ext (hfi x.property y.property hxy))
    inside := P.inside.comp hrmap
    central := by
      intro z hz
      change P.map (z, δ * 0) = j z
      rw [mul_zero]
      exact P.central z hz
    proper := fun x hx => P.proper (r x) (hrmap hx) }
  exact ⟨Q, fun _ => rfl⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalProductLateralOpenness
section
/-!
# Whole lateral openness from exact original properness

The old-frontier intersection of an entire open strip is exactly
its whole lateral cylinder. Relative openness restricts along the
literal frontier inclusion. See rigidity035, section4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- Restrict whole-strip openness to the entire original frontier,
using the full properness iff. See rigidity035, section4. -/
theorem OriginalDiskProduct.isOpen_lateral_image (P : OriginalDiskProduct e R j)
    (hR : IsClosed R) {ε : ℝ} (hε : ε ≤ 1)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε)))) :
    IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  let v : frontier R → R := Set.inclusion hR.frontier_subset
  have hv : Continuous v := continuous_subtype_val.subtype_mk _
  have heq : v ⁻¹' ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) =
      (Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε)) := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      have hzI : z.2 ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have hzQ : z.1 ∈ Q := (P.proper z ⟨hz.1, hzI⟩).mp (hzy.symm ▸ y.property)
      exact ⟨z, ⟨hzQ, hz.2⟩, hzy⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨z, ⟨sphere_subset_closedBall hz.1, hz.2⟩, hzy⟩
  exact heq ▸ hopen.preimage hv

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalSmallDiskProduct
section
/-!
# A small original disk product with complete relative-open strips

The actual derived-neighborhood image supplies openness. Compactness
then restricts the whole closed product inside any prescribed original
open neighborhood. See Hudson1969, pp.58--63 and rigidity035.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- The same original retained disk model constructs a uniformly
small product with every whole open strip relatively open, including
its entire old-frontier cylinder. See rigidity035, sections1--4. -/
theorem OriginalProperDiskTriangulation.exists_small_disk_product
    (T : OriginalProperDiskTriangulation e R j) {U : Set X}
    (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : OriginalDiskProduct e R j, MapsTo P.map (D ×ˢ I) U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨P, W, hW, hcenter, hWimage⟩ := T.exists_disk_product_with_neighborhood
  let V : Set R := W ∩ (Subtype.val : R → X) ⁻¹' U
  have hV : IsOpen V := hW.inter (hU.preimage continuous_subtype_val)
  have hzero (z : D) :
      (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) ∈ V := by
    have heq : (⟨P.map ((z : V2), 0), P.inside ⟨z.property, by norm_num⟩⟩ : R) =
        ⟨j z, T.disk_in_region z.property⟩ := Subtype.ext (P.central z z.property)
    rw [heq]
    exact ⟨hcenter z z.property, hDU ⟨z, z.property, rfl⟩⟩
  have hVimage : (Subtype.val : R → X) '' V ⊆ P.map '' (D ×ˢ I) :=
    (image_mono inter_subset_left).trans hWimage
  obtain ⟨δ, hδ, hδsmall, hthin, hopen⟩ := P.exists_thin_open_strips hV hzero hVimage
  obtain ⟨P', hP'⟩ := P.exists_rescaled_product hδ (by linarith)
  have hclosed : P'.map '' (D ×ˢ I) = P.map '' (D ×ˢ Icc (-δ) δ) := by
    calc
      P'.map '' (D ×ˢ I) = (P.map ∘ Prod.map id (fun t : ℝ => δ * t)) '' (D ×ˢ I) :=
        image_congr (fun x _ => hP' x)
      _ = P.map '' (D ×ˢ Icc (-δ) δ) := by
        rw [Set.image_comp, prodMap_image_prod, image_id, image_mul_left_Icc' hδ]
        simp only [mul_neg, mul_one]
  have hVinside : (Subtype.val : R → X) '' V ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  have hinside : MapsTo P'.map (D ×ˢ I) U := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hclosed.subset ⟨x, hx, rfl⟩
    rw [← hxy]
    exact hVinside (hthin hy)
  refine ⟨P', hinside, ?_⟩
  intro ε hε hεsmall
  have hopen' : IsOpen ((Subtype.val : R → X) ⁻¹' (P'.map '' (D ×ˢ Ioo (-ε) ε))) := by
    have heq : P'.map '' (D ×ˢ Ioo (-ε) ε) =
        P.map '' (D ×ˢ Ioo (-(δ * ε)) (δ * ε)) := by
      calc
        P'.map '' (D ×ˢ Ioo (-ε) ε) =
            (P.map ∘ Prod.map id (fun t : ℝ => δ * t)) '' (D ×ˢ Ioo (-ε) ε) :=
          image_congr (fun x _ => hP' x)
        _ = P.map '' (D ×ˢ Ioo (-(δ * ε)) (δ * ε)) := by
          rw [Set.image_comp, prodMap_image_prod, image_id, image_mul_left_Ioo hδ, mul_neg]
    rw [heq]
    exact hopen (δ * ε) (mul_pos hδ hε) (by nlinarith)
  exact ⟨hopen', P'.isOpen_lateral_image T.isClosed_region hεsmall hopen'⟩

/-- An actual original proper PL disk has a whole small product in
its given atlas. All model and openness data are produced internally;
the complete given disk parameter is retained. See rigidity035. -/
theorem exists_small_original_disk_product
    (hR : IsCompact R) (he : PLDomain e R)
    (hj : PolyhedralPLInCharts e j D)
    (hemb : Topology.IsEmbedding (fun z : D => j z))
    (hDR : MapsTo j D R)
    (hproper : ∀ z : D, j z ∈ frontier R ↔ (z : V2) ∈ Q)
    {U : Set X} (hU : IsOpen U) (hDU : j '' D ⊆ U) :
    ∃ P : OriginalDiskProduct e R j, MapsTo P.map (D ×ˢ I) U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        IsOpen ((Subtype.val : R → X) ⁻¹' (P.map '' (D ×ˢ Ioo (-ε) ε))) ∧
        IsOpen ((Subtype.val : frontier R → X) ⁻¹' (P.map '' (Q ×ˢ Ioo (-ε) ε))) := by
  obtain ⟨T⟩ := exists_original_proper_disk_triangulation hR he hj hemb hDR hproper
  exact T.exists_small_disk_product hU hDU

end PoincareMT.M76
end
