-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL027
import MyMathProject.TopologyPilot.HKPL043

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.SquareTwoIntervalNormalization
section
set_option maxHeartbeats 1200000
/-!
# Normalizing two prescribed intervals by the fixed square rim

The whole-rim homeomorphism is constructed from the two interval charts.
Its two half-loop parameters are exact, and the mapped fixed square loop
is the first prescribed interval path followed by the reverse second path.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- The ambient path of an interval chart, with its literal endpoint values. -/
def intervalChartPath {E : Type*} [TopologicalSpace E] {U : Set E}
    (p : I01 ≃ₜ U) : Path (p (0 : unitInterval) : E) (p (1 : unitInterval) : E) where
  toFun t := p t
  continuous_toFun := continuous_subtype_val.comp p.continuous
  source' := rfl
  target' := rfl

/-- Construct a finite PL identification of the fixed square rim with two
prescribed intervals. Both full parameters and the actual concatenated path
are retained, including the casts at the common basepoint. -/
theorem exists_squareRim_two_interval_normalization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {a b : E} (_hab : a ≠ b) (hUV : U ∩ V = {a, b})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (hp0 : p0.IsFinitePL) (hp1 : p1.IsFinitePL)
    (hp00 : (p0 (0 : unitInterval) : E) = a)
    (hp01 : (p0 (1 : unitInterval) : E) = b)
    (hp10 : (p1 (0 : unitInterval) : E) = a)
    (hp11 : (p1 (1 : unitInterval) : E) = b) :
    ∃ H : Q ≃ₜ (U ∪ V : Set E), H.IsFinitePL ∧
      (∀ t : I01, (H (squareRimLoop (squareRimHalfTime false t)) : E) = p0 t) ∧
      (∀ t : I01, (H (squareRimLoop (squareRimHalfTime true t)) : E) = p1 t) ∧
      ∃ hbase : (H squareRimBase : E) = a,
        ((squareRimLoop.map (continuous_subtype_val.comp H.continuous)).cast
          hbase.symm hbase.symm) =
          ((intervalChartPath p0).cast hp00.symm hp01.symm).trans
            ((intervalChartPath p1).cast hp10.symm hp11.symm).symm := by
  obtain ⟨G, hG, hG0, hG1⟩ := exists_prescribed_two_interval_homeomorph
    squareRimHalfCarrier_inter hUV (squareRimHalfChart false) (squareRimHalfChart true)
    p0 p1 (squareRimHalfChart_finitePL false) (squareRimHalfChart_finitePL true) hp0 hp1
    (by simp) (by simp) (by simp) (by simp) hp00 hp01 hp10 hp11
  let H := (Homeomorph.setCongr squareRimHalfCarrier_union.symm).trans G
  have hH : H.IsFinitePL := by
    obtain ⟨f, hf, hGf⟩ := hG
    refine ⟨f, ?_, fun x ↦ hGf _⟩
    simpa only [squareRimHalfCarrier_union] using hf
  have h0 (t : I01) :
      (H (squareRimLoop (squareRimHalfTime false t)) : E) = p0 t := hG0 t
  have h1 (t : I01) :
      (H (squareRimLoop (squareRimHalfTime true t)) : E) = p1 t := hG1 t
  have hbase : (H squareRimBase : E) = a := by
    have heq : squareRimLoop (squareRimHalfTime false 0) = squareRimBase :=
      Subtype.ext (squareRimHalf_zero false)
    simpa only [heq, hp00] using h0 0
  refine ⟨H, hH, h0, h1, hbase, ?_⟩
  apply Path.ext
  funext t
  change (H (squareRimLoop t) : E) =
    (((intervalChartPath p0).cast hp00.symm hp01.symm).trans
      ((intervalChartPath p1).cast hp10.symm hp11.symm).symm) t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I01 := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
    have hs : squareRimHalfTime false s = t := by
      apply Subtype.ext
      change (2 * (t : ℝ)) / 2 = (t : ℝ)
      ring
    change (H (squareRimLoop t) : E) = p0 s
    rw [← hs]
    exact h0 s
  · let s : I01 := ⟨1 - (2 * (t : ℝ) - 1),
      ⟨by linarith [t.property.2], by linarith⟩⟩
    have hs : squareRimHalfTime true s = t := by
      apply Subtype.ext
      change 1 - (1 - (2 * (t : ℝ) - 1)) / 2 = (t : ℝ)
      ring
    change (H (squareRimLoop t) : E) = p1 s
    rw [← hs]
    exact h1 s

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.TwoIntervalDiskNormalization
section
set_option maxHeartbeats 1200000
/-!
# Extending the actual two-interval rim over a square disk

The whole boundary identification is constructed from its two interval
charts and extended over the given PL disk. It retains both entire
parameters, the literal rim traversal, the complete disk image, and both
directions of boundary membership. See Dehn039, sections 5--7.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1

/-- Construct the full square normalization directly from the two ordered
boundary intervals of the original disk. No boundary equivalence is an input. -/
theorem exists_two_interval_disk_normalization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S U V : Set E} {a b : E} (hS : IsFinitePLBallPair (ℝ × ℝ) S (U ∪ V))
    (hab : a ≠ b) (hUV : U ∩ V = {a, b})
    (p0 : I01 ≃ₜ U) (p1 : I01 ≃ₜ V)
    (hp0 : p0.IsFinitePL) (hp1 : p1.IsFinitePL)
    (hp00 : (p0 (0 : unitInterval) : E) = a)
    (hp01 : (p0 (1 : unitInterval) : E) = b)
    (hp10 : (p1 (0 : unitInterval) : E) = a)
    (hp11 : (p1 (1 : unitInterval) : E) = b) :
    ∃ (H : Q ≃ₜ (U ∪ V : Set E)) (d : V2 → E),
      H.IsFinitePL ∧ FinitePiecewiseAffineOn d D ∧
      Topology.IsEmbedding (fun x : D => d x) ∧ d '' D = S ∧
      (∀ x : Q, d x = (H x : E)) ∧
      (∀ x : D, d x ∈ U ∪ V ↔ (x : V2) ∈ Q) ∧
      (∀ t : I01, d (squareRimLoop (squareRimHalfTime false t)) = p0 t) ∧
      (∀ t : I01, d (squareRimLoop (squareRimHalfTime true t)) = p1 t) ∧
      ∃ hbase : (H squareRimBase : E) = a,
        ((squareRimLoop.map (continuous_subtype_val.comp H.continuous)).cast
          hbase.symm hbase.symm) =
          ((intervalChartPath p0).cast hp00.symm hp01.symm).trans
            ((intervalChartPath p1).cast hp10.symm hp11.symm).symm := by
  obtain ⟨H, hH, h0, h1, hbase, hloop⟩ :=
    exists_squareRim_two_interval_normalization hab hUV p0 p1 hp0 hp1 hp00 hp01 hp10 hp11
  obtain ⟨G, hG, hrim, hiff⟩ :=
    (isFinitePLBallPair_unit_cube (ι := Fin 2)).exists_extension hS H hH
  obtain ⟨d, hd, hval⟩ := hG
  have hemb : Topology.IsEmbedding (fun x : D => d x) := by
    have heq : (fun x : D => d x) = fun x : D => (G x : E) := funext fun x => (hval x).symm
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal.comp G.isEmbedding
  have himage : d '' D = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hval ⟨x, hx⟩ ▸ (G ⟨x, hx⟩).property
    · intro hy
      refine ⟨G.symm ⟨y, hy⟩, (G.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, G.apply_symm_apply]
  have hdH (x : Q) : d x = (H x : E) := by
    have h := congrArg Subtype.val (hrim x)
    rwa [hval] at h
  refine ⟨H, d, hH, hd, hemb, himage, hdH, ?_, ?_, ?_, hbase, hloop⟩
  · intro x
    have h := hiff x
    rw [hval] at h
    exact h.symm
  · intro t
    exact (hdH _).trans (h0 t)
  · intro t
    exact (hdH _).trans (h1 t)

/-- Precomposition by the constructed finite PL square normalization
preserves the original target atlas and the exact whole target image. -/
theorem polyhedralPL_square_normalization
    {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    {S : Set E} {f : E → X} (hf : PolyhedralPLInCharts e f S)
    {d : V2 → E} (hd : FinitePiecewiseAffineOn d D) (himage : d '' D = S) :
    PolyhedralPLInCharts e (f ∘ d) D ∧ (f ∘ d) '' D = f '' S := by
  have hcopy := hd
  obtain ⟨K, hK, hKs, _⟩ := hcopy
  have hdK : FinitePiecewiseAffineOn d K.space := by simpa only [hKs] using hd
  have hmaps : MapsTo d K.space S := fun x hx => himage.subset ⟨x, hKs.subset hx, rfl⟩
  refine ⟨?_, ?_⟩
  · simpa only [hKs] using hf.comp_finitePiecewiseAffineOn K hK hdK hmaps
  · rw [image_comp, himage]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedIntervalAttachment
section
set_option maxHeartbeats 1200000
/-!
# Square-normalized maps of actual interval attachments

Construct the attachment from its two original disks and target maps, then
normalize its actual complementary rim. The target boundary traversal uses
continuity only on the original disks, and retains every rim parameter.
See Dehn039, sections 4--5, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- Map the fixed rim loop by a map continuous only on the closed square disk. -/
noncomputable def squareDiskRimPath {X : Type*} [TopologicalSpace X] (f : V2 → X)
    (hf : ContinuousOn f D) : Path (f squareRimBase) (f squareRimBase) where
  toFun t := f (squareRimLoop t)
  continuous_toFun := hf.comp_continuous
    (continuous_subtype_val.comp squareRimLoop.continuous)
    (fun t ↦ sphere_subset_closedBall (squareRimLoop t).property)
  source' := congrArg (fun x : Q ↦ f x) squareRimLoop.source
  target' := congrArg (fun x : Q ↦ f x) squareRimLoop.target

/-- Construct the attached original-atlas disk map, its square normalization,
and its literal two-complementary-interval target boundary path. -/
theorem exists_normalized_prescribed_interval_disk_map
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
    (hp00 : (p0 (0 : unitInterval) : E0) = a0)
    (hp01 : (p0 (1 : unitInterval) : E0) = b0)
    (hp10 : (p1 (0 : unitInterval) : E1) = a1)
    (hp11 : (p1 (1 : unitInterval) : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : PolyhedralPLInCharts e f0 S0) (hf1 : PolyhedralPLInCharts e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (hB0S : B0 ⊆ S0) (hB1S : B1 ⊆ S1)
      (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X)
      (q0 : I01 ≃ₜ B0) (q1 : I01 ≃ₜ B1) (d : V2 → P2),
      let U := (fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)
      let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
      IsFinitePLBallPair ℝ B0 {a0, b0} ∧ IsFinitePLBallPair ℝ B1 {a1, b1} ∧
      W0 ∪ B0 = Q0 ∧ W1 ∪ B1 = Q1 ∧
      W0 ∩ B0 = {a0, b0} ∧ W1 ∩ B1 = {a1, b1} ∧
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
      (p (0 : unitInterval) : P2) = (0, 1) ∧
      (p (1 : unitInterval) : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
      q0.IsFinitePL ∧ q1.IsFinitePL ∧
      (q0 (0 : unitInterval) : E0) = a0 ∧ (q0 (1 : unitInterval) : E0) = b0 ∧
      (q1 (0 : unitInterval) : E1) = a1 ∧ (q1 (1 : unitInterval) : E1) = b1 ∧
      U ∩ V = {(0, 1), (0, 0)} ∧ IsFinitePLBallPair P2 (TR ∪ TL) (U ∪ V) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ Z} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ Z}) ∧
      FinitePiecewiseAffineOn d D ∧ Topology.IsEmbedding (fun x : D ↦ d x) ∧
      d '' D = TR ∪ TL ∧ (∀ x : D, d x ∈ U ∪ V ↔ (x : V2) ∈ Q) ∧
      (∀ t : I01, d (squareRimLoop (squareRimHalfTime false t)) =
        n0 ⟨q0 t, hB0S (q0 t).property⟩) ∧
      (∀ t : I01, d (squareRimLoop (squareRimHalfTime true t)) =
        n1 ⟨q1 t, hB1S (q1 t).property⟩) ∧
      PolyhedralPLInCharts e (g ∘ d) D ∧
      (g ∘ d) '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ t : I01, (g ∘ d) (squareRimLoop (squareRimHalfTime false t)) = f0 (q0 t)) ∧
      (∀ t : I01, (g ∘ d) (squareRimLoop (squareRimHalfTime true t)) = f1 (q1 t)) ∧
      ∃ (r0 r1 : Path (f0 a0) (f0 b0)) (hcont : ContinuousOn (g ∘ d) D)
        (hbase : (g ∘ d) squareRimBase = f0 a0),
        (∀ t : I01, r0 t = f0 (q0 t)) ∧ (∀ t : I01, r1 t = f1 (q1 t)) ∧
        (squareDiskRimPath (g ∘ d) hcont).cast hbase.symm hbase.symm =
          r0.trans r1.symm := by
  obtain ⟨B0, B1, n0, n1, p, g, hB0, hB1, hWB0, hWB1, hi0, hi1,
    hn0, hn1, hp, hpzero, hpone, hn0p, hn1p, hg, hg0, hg1, hgimage, hball, hpre⟩ :=
    exists_prescribed_interval_disk_map e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q
      hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree
  have hB0S : B0 ⊆ S0 := (subset_union_right.trans hWB0.subset).trans hS0.1
  have hB1S : B1 ⊆ S1 := (subset_union_right.trans hWB1.subset).trans hS1.1
  obtain ⟨q0, hq0, hq00, hq01⟩ := hB0.exists_unitInterval_chart_with_endpoints hab0
  obtain ⟨q1, hq1, hq10, hq11⟩ := hB1.exists_unitInterval_chart_with_endpoints hab1
  let U := (fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)
  let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
  obtain ⟨v0, hv0, hv0val⟩ := exists_prescribed_interval_image_chart n0 hn0 hB0 hB0S q0 hq0
  obtain ⟨v1, hv1, hv1val⟩ := exists_prescribed_interval_image_chart n1 hn1 hB1 hB1S q1 hq1
  have hinter : U ∩ V = {(0, 1), (0, 0)} := by
    have h := prescribed_attachment_complement_inter (hW0Q.trans hS0.1)
      (hW1Q.trans hS1.1) hB0S hB1S hi0 hi1 n0 n1 p0 p1 p
      hp00 hp01 hp10 hp11 hn0p hn1p
    simpa only [hpzero, hpone] using h
  have hv00 : (v0 (0 : unitInterval) : P2) = (0, 1) := by
    calc
      _ = (n0 ⟨q0 0, hB0S (q0 0).property⟩ : P2) := hv0val 0
      _ = (n0 ⟨p0 0, hS0.1 (hW0Q (p0 0).property)⟩ : P2) :=
        congrArg (fun x : S0 ↦ (n0 x : P2)) (Subtype.ext (hq00.trans hp00.symm))
      _ = (0, 1) := (hn0p 0).trans hpzero
  have hv01 : (v0 (1 : unitInterval) : P2) = (0, 0) := by
    calc
      _ = (n0 ⟨q0 1, hB0S (q0 1).property⟩ : P2) := hv0val 1
      _ = (n0 ⟨p0 1, hS0.1 (hW0Q (p0 1).property)⟩ : P2) :=
        congrArg (fun x : S0 ↦ (n0 x : P2)) (Subtype.ext (hq01.trans hp01.symm))
      _ = (0, 0) := (hn0p 1).trans hpone
  have hv10 : (v1 (0 : unitInterval) : P2) = (0, 1) := by
    calc
      _ = (n1 ⟨q1 0, hB1S (q1 0).property⟩ : P2) := hv1val 0
      _ = (n1 ⟨p1 0, hS1.1 (hW1Q (p1 0).property)⟩ : P2) :=
        congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hq10.trans hp10.symm))
      _ = (0, 1) := (hn1p 0).trans hpzero
  have hv11 : (v1 (1 : unitInterval) : P2) = (0, 0) := by
    calc
      _ = (n1 ⟨q1 1, hB1S (q1 1).property⟩ : P2) := hv1val 1
      _ = (n1 ⟨p1 1, hS1.1 (hW1Q (p1 1).property)⟩ : P2) :=
        congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hq11.trans hp11.symm))
      _ = (0, 0) := (hn1p 1).trans hpone
  obtain ⟨H, d, hH, hd, hdemb, hdimage, hdH, hdiff, hd0, hd1, _⟩ :=
    exists_two_interval_disk_normalization hball (by norm_num) hinter
      v0 v1 hv0 hv1 hv00 hv01 hv10 hv11
  have hd0' (t : I01) : d (squareRimLoop (squareRimHalfTime false t)) =
      n0 ⟨q0 t, hB0S (q0 t).property⟩ := (hd0 t).trans (hv0val t)
  have hd1' (t : I01) : d (squareRimLoop (squareRimHalfTime true t)) =
      n1 ⟨q1 t, hB1S (q1 t).property⟩ := (hd1 t).trans (hv1val t)
  obtain ⟨hgd, hgdimage⟩ := polyhedralPL_square_normalization e hg hd hdimage
  have hgd0 (t : I01) :
      (g ∘ d) (squareRimLoop (squareRimHalfTime false t)) = f0 (q0 t) := by
    change g (d _) = _
    rw [hd0']
    exact hg0 _
  have hgd1 (t : I01) :
      (g ∘ d) (squareRimLoop (squareRimHalfTime true t)) = f1 (q1 t) := by
    change g (d _) = _
    rw [hd1']
    exact hg1 _
  have ha : f0 a0 = f1 a1 := by simpa only [hp00, hp10] using hagree 0
  have hb : f0 b0 = f1 b1 := by simpa only [hp01, hp11] using hagree 1
  let r0 : Path (f0 a0) (f0 b0) :=
    { toFun := fun t ↦ f0 (q0 t)
      continuous_toFun := hf0.continuousOn.comp_continuous
        (continuous_subtype_val.comp q0.continuous) (fun t ↦ hB0S (q0 t).property)
      source' := congrArg f0 hq00
      target' := congrArg f0 hq01 }
  let r1 : Path (f0 a0) (f0 b0) :=
    { toFun := fun t ↦ f1 (q1 t)
      continuous_toFun := hf1.continuousOn.comp_continuous
        (continuous_subtype_val.comp q1.continuous) (fun t ↦ hB1S (q1 t).property)
      source' := (congrArg f1 hq10).trans ha.symm
      target' := (congrArg f1 hq11).trans hb.symm }
  have hbase : (g ∘ d) squareRimBase = f0 a0 := by
    have heq : squareRimLoop (squareRimHalfTime false 0) = squareRimBase :=
      Subtype.ext (squareRimHalf_zero false)
    simpa only [heq] using (hgd0 0).trans (congrArg f0 hq00)
  refine ⟨B0, B1, hB0S, hB1S, n0, n1, p, g, q0, q1, d,
    hB0, hB1, hWB0, hWB1, hi0, hi1, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hq0, hq1, hq00, hq01, hq10, hq11, hinter, hball, hg, hg0, hg1, hgimage, hpre,
    hd, hdemb, hdimage, hdiff, hd0', hd1', hgd, hgdimage.trans hgimage, hgd0, hgd1,
    r0, r1, hgd.continuousOn, hbase, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  apply Path.ext
  funext t
  change (g ∘ d) (squareRimLoop t) = (r0.trans r1.symm) t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I01 := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
    have hs : squareRimHalfTime false s = t := by
      apply Subtype.ext
      change (2 * (t : ℝ)) / 2 = (t : ℝ)
      ring
    change (g ∘ d) (squareRimLoop t) = f0 (q0 s)
    rw [← hs]
    exact hgd0 s
  · let s : I01 := ⟨1 - (2 * (t : ℝ) - 1),
      ⟨by linarith [t.property.2], by linarith⟩⟩
    have hs : squareRimHalfTime true s = t := by
      apply Subtype.ext
      change 1 - (1 - (2 * (t : ℝ) - 1)) / 2 = (t : ℝ)
      ring
    change (g ∘ d) (squareRimLoop t) = f1 (q1 s)
    rw [← hs]
    exact hgd1 s

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedIntervalDiskAttachment
section
set_option maxHeartbeats 1200000
/-!
# Prescribed disk attachment with a marked target boundary

Derive the complete new rim from the original target-mark preimages and the
complementary intervals returned by the actual attachment construction.
The outgoing arm, when present, retains its prescribed finite PL parameter.
See Dehn039, sections 4--6, and Hatcher, section 3.1, printed pp. 56--57.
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

private theorem complement_eq_of_union_inter {E : Type*} {W B U Q P : Set E}
    (hWB : W ∪ B = Q) (hWiB : W ∩ B = P)
    (hQ : Q = U ∪ W) (hWiU : W ∩ U = P) : B = U := by
  ext x
  have h1 := congrArg (fun A : Set E ↦ x ∈ A) hWB
  have h2 := congrArg (fun A : Set E ↦ x ∈ A) hWiB
  have h3 := congrArg (fun A : Set E ↦ x ∈ A) hQ
  have h4 := congrArg (fun A : Set E ↦ x ∈ A) hWiU
  simp only [mem_union, mem_inter_iff] at h1 h2 h3 h4
  tauto

/-- Identify the full returned rim of an already constructed attachment from
the original target-mark boundary equations and its exact marked preimage.
This applies to the same source identifications and map supplied by a caller. -/
theorem marked_attachment_rim_eq
    {E0 E1 Y X : Type*} {S0 Q0 W0 B0 P0 : Set E0} {S1 Q1 W1 B1 V1 P1 : Set E1}
    {f0 : E0 → X} {f1 : E1 → X} {g : Y → X} {T : Set Y} {Z : Set X}
    (j0 : S0 → Y) (j1 : S1 → Y)
    (hW0S : W0 ⊆ S0) (hW1S : W1 ⊆ S1)
    (hWB0 : W0 ∪ B0 = Q0) (hWB1 : W1 ∪ B1 = Q1)
    (hi0 : W0 ∩ B0 = P0) (hi1 : W1 ∩ B1 = P1)
    (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hmark0 : W0 ∩ f0 ⁻¹' Z = P0) (hmark1 : W1 ∩ f1 ⁻¹' Z = P1)
    (hdisj : W1 ∩ V1 = ∅)
    (hpre : T ∩ g ⁻¹' Z = j0 '' {x : S0 | f0 x ∈ Z} ∪
      j1 '' {x : S1 | f1 x ∈ Z}) :
    j0 '' (Subtype.val ⁻¹' B0) ∪ j1 '' (Subtype.val ⁻¹' B1) =
      (T ∩ g ⁻¹' Z) ∪ j1 '' (Subtype.val ⁻¹' V1) := by
  have hWi0 : W0 ∩ (S0 ∩ f0 ⁻¹' Z) = P0 := by
    rw [← hmark0]
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hW0S h.1, h.2⟩⟩
  have hWi1 : W1 ∩ ((S1 ∩ f1 ⁻¹' Z) ∪ V1) = P1 := by
    rw [inter_union_distrib_left, hdisj, union_empty, ← hmark1]
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hW1S h.1, h.2⟩⟩
  rw [complement_eq_of_union_inter hWB0 hi0 hQ0 hWi0,
    complement_eq_of_union_inter hWB1 hi1 hQ1 hWi1, hpre, preimage_union, image_union]
  have h0 : (Subtype.val ⁻¹' (S0 ∩ f0 ⁻¹' Z) : Set S0) =
      {x : S0 | f0 x ∈ Z} := by ext x; simp
  have h1 : (Subtype.val ⁻¹' (S1 ∩ f1 ⁻¹' Z) : Set S1) =
      {x : S1 | f1 x ∈ Z} := by ext x; simp
  rw [h0, h1, union_assoc]

section Attachment

variable {E0 E1 F X ι : Type*}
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
  (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
  (Z : Set X)
  (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
  (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
  (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1})

include hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q hab0 hab1 hp0 hp1 hp00 hp01
  hp10 hp11 hf0 hf1 hagree hQ0 hmark0 hmark1

private theorem exists_marked_attachment
    {V1 : Set E1} (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hdisj : W1 ∩ V1 = ∅) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X),
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
      IsFinitePLBallPair P2 (TR ∪ TL) (((TR ∪ TL) ∩ g ⁻¹' Z) ∪
        (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1)) := by
  obtain ⟨B0, B1, n0, n1, p, g, hB0, hB1, hWB0, hWB1, hi0, hi1,
    hn0, hn1, hp, hpzero, hpone, hn0p, hn1p, hg, hg0, hg1, hgimage, hball, hpre⟩ :=
    exists_prescribed_interval_disk_map e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q
      hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree
  have hrim := marked_attachment_rim_eq (fun x : S0 ↦ (n0 x : P2))
    (fun x : S1 ↦ (n1 x : P2)) (hW0Q.trans hS0.1) (hW1Q.trans hS1.1)
    hWB0 hWB1 hi0 hi1 hQ0 hQ1 hmark0 hmark1 hdisj (hpre Z)
  exact ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hg, hg0, hg1, hgimage, hpre, hrim ▸ hball⟩

/-- Attach the actual original disks and retain a prescribed disjoint outgoing
arm. The new entire boundary and its exact target-mark contact are derived
from the original source boundary equations. -/
theorem exists_marked_interval_disk_map
    {V1 : Set E1} {c1 d1 : E1}
    (hV1 : IsFinitePLBallPair ℝ V1 {c1, d1}) (hV1Q : V1 ⊆ Q1)
    (hdisj : W1 ∩ V1 = ∅) (pV : I01 ≃ₜ V1) (hpV : pV.IsFinitePL)
    (hpV0 : (pV i0 : E1) = c1) (hpV1 : (pV i1 : E1) = d1)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hmarkV : V1 ∩ f1 ⁻¹' Z = {c1, d1}) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X)
      (V : Set P2) (q : I01 ≃ₜ V),
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
      IsFinitePLBallPair P2 (TR ∪ TL) (((TR ∪ TL) ∩ g ⁻¹' Z) ∪ V) ∧
      V = (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1) ∧
      IsFinitePLBallPair ℝ V {(q i0 : P2), (q i1 : P2)} ∧ q.IsFinitePL ∧
      (∀ t : I01, (q t : P2) = n1 ⟨pV t, hS1.1 (hV1Q (pV t).property)⟩) ∧
      V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} := by
  obtain ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hg, hg0, hg1, hgimage, hpre, hball⟩ :=
    exists_marked_attachment e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q hab0 hab1
      p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree Z hQ0 hmark0 hmark1 hQ1 hdisj
  let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1)
  obtain ⟨q, hq, hqval⟩ :=
    exists_prescribed_interval_image_chart n1 hn1 hV1 (hV1Q.trans hS1.1) pV hpV
  have hVball : IsFinitePLBallPair ℝ V {(q i0 : P2), (q i1 : P2)} := by
    apply (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).of_homeomorph
      (by intro x hx; rcases hx with rfl | hx; exact (q i0).property
          simpa only [mem_singleton_iff.mp hx] using (q i1).property) q.symm hq.symm
    intro x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · left
        have heq : x = q i0 := Subtype.ext hx
        simp [heq]
      · right
        have heq : x = q i1 := Subtype.ext hx
        simp [heq]
    · rintro (hx | hx)
      · left
        have heq : q.symm x = i0 := Subtype.ext hx
        exact congrArg Subtype.val ((q.apply_symm_apply x).symm.trans (congrArg q heq))
      · right
        have heq : q.symm x = i1 := Subtype.ext hx
        exact congrArg Subtype.val ((q.apply_symm_apply x).symm.trans (congrArg q heq))
  have hcontact : V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hm : (x : E1) ∈ ({c1, d1} : Set E1) := by
        apply hmarkV.subset
        exact ⟨hx, by simpa only [mem_preimage, hg1] using hy⟩
      rcases hm with hx0 | hx1
      · left
        rw [hqval]
        exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hx0.trans hpV0.symm))
      · right
        rw [mem_singleton_iff, hqval]
        exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hx1.trans hpV1.symm))
    · intro hy
      have hend (t : I01) (ht : (pV t : E1) ∈ ({c1, d1} : Set E1)) :
          (q t : P2) ∈ V ∩ g ⁻¹' Z := by
        refine ⟨(q t).property, ?_⟩
        change g (q t) ∈ Z
        rw [hqval, hg1]
        exact (hmarkV.symm.subset ht).2
      rcases hy with rfl | hy
      · exact hend i0 (by simp [hpV0])
      · rw [mem_singleton_iff] at hy
        subst y
        exact hend i1 (by simp [hpV1])
  exact ⟨n0, n1, p, g, V, q, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hg, hg0, hg1, hgimage, hpre, hball, rfl, hVball, hq, hqval, hcontact⟩

/-- The terminal attachment of two single-arm disks has entire boundary
equal to the preimage of the original target mark. -/
theorem exists_terminal_marked_interval_disk_map
    (hQ1 : Q1 = (S1 ∩ f1 ⁻¹' Z) ∪ W1) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X),
      n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
      IsFinitePLBallPair P2 (TR ∪ TL) ((TR ∪ TL) ∩ g ⁻¹' Z) := by
  obtain ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hg, hg0, hg1, hgimage, hpre, hball⟩ :=
    exists_marked_attachment e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q hab0 hab1
      p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree Z hQ0 hmark0 hmark1
      (V1 := ∅) (by simpa only [union_empty] using hQ1) (by simp)
  exact ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, hpone, hn0p, hn1p,
    hg, hg0, hg1, hgimage, hpre, by simpa only [preimage_empty, image_empty, union_empty]
      using hball⟩

end Attachment

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedMarkedAttachment
section
set_option maxHeartbeats 1200000
/-!
# Proper square maps from the actual terminal interval attachment

The two original marked-boundary equations identify the entire rim of the
constructed attachment. Its square normalization therefore avoids the target
frontier everywhere in the disk interior while retaining both complete
complementary boundary parameters. See Dehn039, sections 5--7.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)

/-- Construct a square disk map with its exact frontier preimage and literal
two-interval rim traversal from the original terminal attachment data. -/
theorem exists_normalized_terminal_marked_disk_map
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
    (hp00 : (p0 (0 : unitInterval) : E0) = a0)
    (hp01 : (p0 (1 : unitInterval) : E0) = b0)
    (hp10 : (p1 (0 : unitInterval) : E1) = a1)
    (hp11 : (p1 (1 : unitInterval) : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : PolyhedralPLInCharts e f0 S0) (hf1 : PolyhedralPLInCharts e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
    (Z : Set X) (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = (S1 ∩ f1 ⁻¹' Z) ∪ W1)
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1}) :
    ∃ (B0 : Set E0) (B1 : Set E1) (q0 : I01 ≃ₜ B0) (q1 : I01 ≃ₜ B1)
      (g : V2 → X),
      IsFinitePLBallPair ℝ B0 {a0, b0} ∧ IsFinitePLBallPair ℝ B1 {a1, b1} ∧
      W0 ∪ B0 = Q0 ∧ W1 ∪ B1 = Q1 ∧
      W0 ∩ B0 = {a0, b0} ∧ W1 ∩ B1 = {a1, b1} ∧
      q0.IsFinitePL ∧ q1.IsFinitePL ∧
      (q0 (0 : unitInterval) : E0) = a0 ∧ (q0 (1 : unitInterval) : E0) = b0 ∧
      (q1 (0 : unitInterval) : E1) = a1 ∧ (q1 (1 : unitInterval) : E1) = b1 ∧
      PolyhedralPLInCharts e g D ∧ g '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, g (squareRimLoop (squareRimHalfTime false t)) = f0 (q0 t)) ∧
      (∀ t : I01, g (squareRimLoop (squareRimHalfTime true t)) = f1 (q1 t)) ∧
      ∃ (r0 r1 : Path (f0 a0) (f0 b0)) (hcont : ContinuousOn g D)
        (hbase : g squareRimBase = f0 a0),
        (∀ t : I01, r0 t = f0 (q0 t)) ∧ (∀ t : I01, r1 t = f1 (q1 t)) ∧
        (squareDiskRimPath g hcont).cast hbase.symm hbase.symm = r0.trans r1.symm := by
  obtain ⟨B0, B1, hB0S, hB1S, n0, n1, p, g, q0, q1, d, hdata⟩ :=
    exists_normalized_prescribed_interval_disk_map e hcompat hS0 hS1 hW0 hW1
      hW0Q hW1Q hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree
  dsimp only at hdata
  obtain ⟨hB0, hB1, hWB0, hWB1, hi0, hi1, _, _, _, _, _, _, _,
    hq0, hq1, hq00, hq01, hq10, hq11, _, _, _, _, _, _, hpre,
    _, _, hdimage, hdiff, _, _, hgd, hgdimage, hgd0, hgd1, hpaths⟩ := hdata
  have hrim := marked_attachment_rim_eq (fun x : S0 ↦ (n0 x : P2))
    (fun x : S1 ↦ (n1 x : P2)) (hW0Q.trans hS0.1) (hW1Q.trans hS1.1)
    hWB0 hWB1 hi0 hi1 hQ0
    (show Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ (∅ : Set E1)) ∪ W1 by simpa only [union_empty] using hQ1)
    hmark0 hmark1 (inter_empty W1) (hpre Z)
  simp only [preimage_empty, image_empty, union_empty] at hrim
  refine ⟨B0, B1, q0, q1, g ∘ d, hB0, hB1, hWB0, hWB1, hi0, hi1,
    hq0, hq1, hq00, hq01, hq10, hq11, hgd, hgdimage, ?_, hgd0, hgd1, hpaths⟩
  intro x hx
  have hdT : d x ∈ TR ∪ TL := hdimage.subset ⟨x, hx, rfl⟩
  have h := hdiff ⟨x, hx⟩
  rw [hrim] at h
  simpa only [mem_inter_iff, mem_preimage, hdT, true_and, Function.comp_apply] using h

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedAttachmentSources
section
set_option maxHeartbeats 1200000
/-!
# Source copies under the actual square normalization

Recover the finite PL normalization homeomorphism from its returned ambient
map, then transport the two original disk copies. The copies cover the whole
square, and their only identifications are the prescribed interval fibers.
See Dehn039, sections 4 and 8, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- Recover the actual finite PL homeomorphism represented by the returned
normalization map, without making another normalization choice. -/
theorem exists_normalization_homeomorph_of_map
    {d : V2 → P2} (hd : FinitePiecewiseAffineOn d D)
    (hemb : Topology.IsEmbedding (fun x : D ↦ d x)) (him : d '' D = T) :
    ∃ H : D ≃ₜ T, H.IsFinitePL ∧ ∀ x : D, (H x : P2) = d x := by
  have hinj : InjOn d D := by
    intro x hx y hy heq
    exact congrArg Subtype.val
      (hemb.injective (show d (⟨x, hx⟩ : D) = d (⟨y, hy⟩ : D) from heq))
  obtain ⟨H, hH, hval⟩ := hd.exists_homeomorph_image hinj
  let H' := H.trans (Homeomorph.setCongr him)
  exact ⟨H', ⟨d, hd, hval⟩, hval⟩

/-- The two transported copies exhaust the normalized disk and retain
exact attaching fibers and all target-set preimages for its actual map. -/
theorem normalized_attachment_source_properties
    {E0 E1 X : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 W0 : Set E0} {S1 W1 : Set E1}
    (hW0S : W0 ⊆ S0) (hW1S : W1 ⊆ S1)
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (H : D ≃ₜ T)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1) (p : I01 ≃ₜ TE)
    (h0 : ∀ t : I01, (n0 ⟨p0 t, hW0S (p0 t).property⟩ : P2) = p t)
    (h1 : ∀ t : I01, (n1 ⟨p1 t, hW1S (p1 t).property⟩ : P2) = p t)
    {f0 : E0 → X} {f1 : E1 → X} {f : P2 → X} {g : V2 → X}
    (hg : ∀ x : D, g x = f (H x))
    (hf0 : ∀ x : S0, f (n0 x) = f0 x) (hf1 : ∀ x : S1, f (n1 x) = f1 x) :
    let j0 := fun x : S0 ↦ (H.symm ⟨n0 x, Or.inl (n0 x).property⟩ : V2)
    let j1 := fun x : S1 ↦ (H.symm ⟨n1 x, Or.inr (n1 x).property⟩ : V2)
    Topology.IsEmbedding j0 ∧ Topology.IsEmbedding j1 ∧ range j0 ∪ range j1 = D ∧
    (∀ x : S0, g (j0 x) = f0 x) ∧ (∀ x : S1, g (j1 x) = f1 x) ∧
    (∀ (x : S0) (y : S1), j0 x = j1 y ↔
      ∃! t : I01, (x : E0) = p0 t ∧ (y : E1) = p1 t) ∧
    ∀ U : Set X, D ∩ g ⁻¹' U =
      j0 '' {x : S0 | f0 x ∈ U} ∪ j1 '' {x : S1 | f1 x ∈ U} := by
  let j0 := fun x : S0 ↦ (H.symm ⟨n0 x, Or.inl (n0 x).property⟩ : V2)
  let j1 := fun x : S1 ↦ (H.symm ⟨n1 x, Or.inr (n1 x).property⟩ : V2)
  have hj0 : Topology.IsEmbedding j0 := Topology.IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp ((Topology.IsEmbedding.inclusion subset_union_left).comp n0.isEmbedding))
  have hj1 : Topology.IsEmbedding j1 := Topology.IsEmbedding.subtypeVal.comp
    (H.symm.isEmbedding.comp ((Topology.IsEmbedding.inclusion subset_union_right).comp n1.isEmbedding))
  have hcover : range j0 ∪ range j1 = D := by
    ext y
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact (H.symm _).property
    · intro hy
      rcases (H ⟨y, hy⟩).property with hR | hL
      · refine Or.inl ⟨n0.symm ⟨H ⟨y, hy⟩, hR⟩, ?_⟩
        dsimp only [j0]
        simp only [n0.apply_symm_apply]
        exact congrArg Subtype.val (H.symm_apply_apply ⟨y, hy⟩)
      · refine Or.inr ⟨n1.symm ⟨H ⟨y, hy⟩, hL⟩, ?_⟩
        dsimp only [j1]
        simp only [n1.apply_symm_apply]
        exact congrArg Subtype.val (H.symm_apply_apply ⟨y, hy⟩)
  have hkeep0 (x : S0) : g (j0 x) = f0 x := by
    rw [hg (H.symm _), H.apply_symm_apply]
    exact hf0 x
  have hkeep1 (x : S1) : g (j1 x) = f1 x := by
    rw [hg (H.symm _), H.apply_symm_apply]
    exact hf1 x
  refine ⟨hj0, hj1, hcover, hkeep0, hkeep1, ?_, ?_⟩
  · intro x y
    have heq : j0 x = j1 y ↔ (n0 x : P2) = n1 y := by
      constructor
      · intro hxy
        exact congrArg Subtype.val (H.symm.injective (Subtype.ext hxy))
      · intro hxy
        exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext hxy)
    rw [heq]
    constructor
    · exact prescribed_interval_source_existsUnique hW0S hW1S n0 n1 p0 p1 p h0 h1 x y
    · rintro ⟨t, ht, _⟩
      exact (prescribed_interval_source_eq_iff hW0S hW1S n0 n1 p0 p1 p h0 h1 x y).mpr
        ⟨t, ht⟩
  · intro U
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      rcases hcover.symm.subset hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl ⟨x, by simpa only [mem_preimage, mem_ofPred_eq, hkeep0] using hyU, rfl⟩
      · exact Or.inr ⟨x, by simpa only [mem_preimage, mem_ofPred_eq, hkeep1] using hyU, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(H.symm _).property, by
          change g (j0 x) ∈ U
          simpa only [hkeep0, mem_ofPred_eq] using hx⟩
      · exact ⟨(H.symm _).property, by
          change g (j1 x) ∈ U
          simpa only [hkeep1, mem_ofPred_eq] using hx⟩

def rightDiskCopy {E : Type*} [TopologicalSpace E] {S : Set E}
    (n : S ≃ₜ TR) (x : S) : T := ⟨n x, Or.inl (n x).property⟩

def leftDiskCopy {E : Type*} [TopologicalSpace E] {S : Set E}
    (n : S ≃ₜ TL) (x : S) : T := ⟨n x, Or.inr (n x).property⟩

theorem rightDiskCopy_isEmbedding {E : Type*} [TopologicalSpace E] {S : Set E}
    (n : S ≃ₜ TR) : Topology.IsEmbedding (rightDiskCopy n) :=
  (Topology.IsEmbedding.inclusion subset_union_left).comp n.isEmbedding

theorem leftDiskCopy_isEmbedding {E : Type*} [TopologicalSpace E] {S : Set E}
    (n : S ≃ₜ TL) : Topology.IsEmbedding (leftDiskCopy n) :=
  (Topology.IsEmbedding.inclusion subset_union_right).comp n.isEmbedding

theorem diskCopies_cover {E0 E1 : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    {S0 : Set E0} {S1 : Set E1} (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (z : T) :
    (∃ x, rightDiskCopy n0 x = z) ∨ (∃ y, leftDiskCopy n1 y = z) := by
  rcases z.property with hz | hz
  · exact Or.inl ⟨n0.symm ⟨z, hz⟩, Subtype.ext (congrArg (fun x : TR ↦ (x : P2))
      (n0.apply_symm_apply ⟨z, hz⟩))⟩
  · exact Or.inr ⟨n1.symm ⟨z, hz⟩, Subtype.ext (congrArg (fun x : TL ↦ (x : P2))
      (n1.apply_symm_apply ⟨z, hz⟩))⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.MarkedIntervalHomotopy
section
set_option maxHeartbeats 1200000
/-!
# Comparing actual target paths through one marked source interval

Two source paths with the same endpoints inside the constructed complementary
interval give endpoint-relative homotopic paths in the target mark. Only
continuity on that interval is used. See Dehn039, sections 5--7.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- Compare two literal target paths by their actual lifts to the same source
interval. No homotopy or target simple-connectedness hypothesis is needed. -/
theorem marked_interval_paths_homotopic
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {B : Set E} {Z : Set X} (c : Icc (0 : ℝ) 1 ≃ₜ B)
    (f : E → X) (hf : ContinuousOn f B) (hfZ : MapsTo f B Z)
    {a b : E} (p q : Path a b)
    (hp : ∀ t, p t ∈ B) (hq : ∀ t, q t ∈ B)
    {x y : Z} (P Q : Path x y)
    (hP : ∀ t, (P t : X) = f (p t)) (hQ : ∀ t, (Q t : X) = f (q t)) :
    P.Homotopic Q := by
  have ha : a ∈ B := by simpa only [Path.source] using hp 0
  have hb : b ∈ B := by simpa only [Path.target] using hp 1
  let pB : Path (⟨a, ha⟩ : B) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qB : Path (⟨a, ha⟩ : B) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let F : C(B, Z) :=
    ⟨fun z ↦ ⟨f z, hfZ z.property⟩, hf.domRestrict.subtype_mk _⟩
  have hx : x = F ⟨a, ha⟩ := by
    apply Subtype.ext
    change (x : X) = f a
    simpa only [Path.source] using hP 0
  have hy : y = F ⟨b, hb⟩ := by
    apply Subtype.ext
    change (y : X) = f b
    simpa only [Path.target] using hP 1
  have h := ((homotopic_of_interval_chart c pB qB).map F).pathCast hx hy
  have hPeq : (pB.map F.continuous).cast hx hy = P := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hP t).symm
  have hQeq : (qB.map F.continuous).cast hx hy = Q := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hQ t).symm
  simpa only [hPeq, hQeq] using h

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedMarkedTraversal
section
set_option maxHeartbeats 1200000
/-!
# Comparing an actual normalized marked disk with its original rim paths

Construct the normalized disk from the original terminal attachment data.
Its returned complementary intervals are the actual target-mark preimages.
Compare their ordered chart paths with the original marked source paths to
obtain the boundary-loop homotopy inside the mark, with every normalized
boundary value retained. See Dehn039, sections 5--7, and Hatcher, section 3.1,
printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- The complementary interval returned by an attachment is precisely the
old disk's marked preimage when its incoming arm has only marked endpoints. -/
theorem attachment_complement_eq_marked_preimage
    {E X : Type*} {S C W B P : Set E} {Z : Set X} {f : E → X}
    (hWS : W ⊆ S) (hWB : W ∪ B = C) (hi : W ∩ B = P)
    (hQ : C = (S ∩ f ⁻¹' Z) ∪ W) (hmark : W ∩ f ⁻¹' Z = P) :
    B = S ∩ f ⁻¹' Z := by
  ext x
  have h1 := congrArg (fun A : Set E ↦ x ∈ A) hWB
  have h2 := congrArg (fun A : Set E ↦ x ∈ A) hi
  have h3 := congrArg (fun A : Set E ↦ x ∈ A) hQ
  have h4 := congrArg (fun A : Set E ↦ x ∈ A) hmark
  have hs : x ∈ W → x ∈ S := fun hx ↦ hWS hx
  simp only [mem_union, mem_inter_iff, mem_preimage] at h1 h2 h3 h4 ⊢
  tauto

/-- Construct the actual normalized terminal disk and compare its entire
literal rim loop with two original marked source paths. No candidate disk
map or boundary homotopy is supplied as an assumption. -/
theorem exists_normalized_marked_traversal_with_sources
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
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
    (Z : Set X) (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = (S1 ∩ f1 ⁻¹' Z) ∪ W1)
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (P0 : Path a0 b0) (P1 : Path a1 b1)
    (hP0S : ∀ t : I01, P0 t ∈ S0) (hP1S : ∀ t : I01, P1 t ∈ S1)
    (hP0Z : ∀ t : I01, f0 (P0 t) ∈ Z) (hP1Z : ∀ t : I01, f1 (P1 t) ∈ Z)
    (x y : Z) (U V : Path x y)
    (hU : ∀ t : I01, (U t : X) = f0 (P0 t))
    (hV : ∀ t : I01, (V t : X) = f1 (P1 t)) :
    ∃ (g : V2 → X) (R : Path x x),
      PolyhedralPLInCharts e g D ∧ g '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ z ∈ D, g z ∈ Z ↔ z ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      R.Homotopic (U.trans V.symm) ∧
      ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (H : D ≃ₜ T) (p : I01 ≃ₜ TE),
        let j0 := fun z : S0 ↦ (H.symm ⟨n0 z, Or.inl (n0 z).property⟩ : V2)
        let j1 := fun z : S1 ↦ (H.symm ⟨n1 z, Or.inr (n1 z).property⟩ : V2)
        n0.IsFinitePL ∧ n1.IsFinitePL ∧ H.IsFinitePL ∧ p.IsFinitePL ∧
        (∀ t : I01, (n0 ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩ : P2) = p t) ∧
        (∀ t : I01, (n1 ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩ : P2) = p t) ∧
        Topology.IsEmbedding j0 ∧ Topology.IsEmbedding j1 ∧ range j0 ∪ range j1 = D ∧
        (∀ z : S0, g (j0 z) = f0 z) ∧ (∀ z : S1, g (j1 z) = f1 z) ∧
        (∀ (z : S0) (w : S1), j0 z = j1 w ↔
          ∃! t : I01, (z : E0) = p0 t ∧ (w : E1) = p1 t) ∧
        ∀ A : Set X, D ∩ g ⁻¹' A =
          j0 '' {z : S0 | f0 z ∈ A} ∪ j1 '' {z : S1 | f1 z ∈ A} := by
  obtain ⟨B0, B1, hB0S', hB1S', n0, n1, p, f, q0, q1, d, hdata⟩ :=
    exists_normalized_prescribed_interval_disk_map e hcompat hS0 hS1 hW0 hW1
      hW0Q hW1Q hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree
  dsimp only at hdata
  obtain ⟨_, _, hWB0, hWB1, hi0, hi1, hn0, hn1, hp, _, _, hn0p, hn1p,
    _, _, hq00, hq01, hq10, hq11, _, _, _, hfcopy0, hfcopy1, _, hpre,
    hd, hdemb, hdimage, hdiff, _, _, hg, himage, _, _,
    r0, r1, hcont, hbase, hr0, hr1, hloop⟩ := hdata
  let g := f ∘ d
  have hrim := marked_attachment_rim_eq (fun z : S0 ↦ (n0 z : P2))
    (fun z : S1 ↦ (n1 z : P2)) (hW0Q.trans hS0.1) (hW1Q.trans hS1.1)
    hWB0 hWB1 hi0 hi1 hQ0
    (show Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ (∅ : Set E1)) ∪ W1 by
      simpa only [union_empty] using hQ1)
    hmark0 hmark1 (inter_empty W1) (hpre Z)
  simp only [preimage_empty, image_empty, union_empty] at hrim
  have hfrontier (z : V2) (hz : z ∈ D) : g z ∈ Z ↔ z ∈ Q := by
    have hdT : d z ∈ T := hdimage.subset ⟨z, hz, rfl⟩
    have h := hdiff ⟨z, hz⟩
    rw [hrim] at h
    simpa only [g, mem_inter_iff, mem_preimage, hdT, true_and, Function.comp_apply] using h
  obtain ⟨H, hH, hHval⟩ := exists_normalization_homeomorph_of_map hd hdemb hdimage
  have hsource := normalized_attachment_source_properties
    (hW0Q.trans hS0.1) (hW1Q.trans hS1.1) n0 n1 H p0 p1 p hn0p hn1p
    (g := g) (fun z ↦ congrArg f (hHval z).symm) hfcopy0 hfcopy1
  have hB0eq := attachment_complement_eq_marked_preimage
    (hW0Q.trans hS0.1) hWB0 hi0 hQ0 hmark0
  have hB1eq := attachment_complement_eq_marked_preimage
    (hW1Q.trans hS1.1) hWB1 hi1 hQ1 hmark1
  have hB0S : B0 ⊆ S0 := hB0eq.subset.trans inter_subset_left
  have hB1S : B1 ⊆ S1 := hB1eq.subset.trans inter_subset_left
  have hB0Z : MapsTo f0 B0 Z := fun _ hx ↦ (hB0eq.subset hx).2
  have hB1Z : MapsTo f1 B1 Z := fun _ hx ↦ (hB1eq.subset hx).2
  have hx0 : (x : X) = f0 a0 := by simpa only [U.source, P0.source] using hU i0
  have hy0 : (y : X) = f0 b0 := by simpa only [U.target, P0.target] using hU i1
  have hx1 : (x : X) = f1 a1 := by simpa only [V.source, P1.source] using hV i0
  have hy1 : (y : X) = f1 b1 := by simpa only [V.target, P1.target] using hV i1
  let C0 : Path x y :=
    { toFun t := ⟨f0 (q0 t), hB0Z (q0 t).property⟩
      continuous_toFun := (hf0.continuousOn.comp_continuous
        (continuous_subtype_val.comp q0.continuous)
        (fun t ↦ hB0S (q0 t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f0 hq00).trans hx0.symm)
      target' := Subtype.ext ((congrArg f0 hq01).trans hy0.symm) }
  let C1 : Path x y :=
    { toFun t := ⟨f1 (q1 t), hB1Z (q1 t).property⟩
      continuous_toFun := (hf1.continuousOn.comp_continuous
        (continuous_subtype_val.comp q1.continuous)
        (fun t ↦ hB1S (q1 t).property)).subtype_mk _
      source' := Subtype.ext ((congrArg f1 hq10).trans hx1.symm)
      target' := Subtype.ext ((congrArg f1 hq11).trans hy1.symm) }
  have hC0 (t : I01) : (C0 t : X) = f0 (q0 t) := rfl
  have hC1 (t : I01) : (C1 t : X) = f1 (q1 t) := rfl
  have hhom0 : C0.Homotopic U := by
    apply marked_interval_paths_homotopic q0 f0 (hf0.continuousOn.mono hB0S) hB0Z
      ((intervalChartPath q0).cast hq00.symm hq01.symm) P0
      (fun t ↦ (q0 t).property) _ C0 U (fun t ↦ hC0 t) hU
    intro t
    exact hB0eq.symm.subset ⟨hP0S t, hP0Z t⟩
  have hhom1 : C1.Homotopic V := by
    apply marked_interval_paths_homotopic q1 f1 (hf1.continuousOn.mono hB1S) hB1Z
      ((intervalChartPath q1).cast hq10.symm hq11.symm) P1
      (fun t ↦ (q1 t).property) _ C1 V (fun t ↦ hC1 t) hV
    intro t
    exact hB1eq.symm.subset ⟨hP1S t, hP1Z t⟩
  have hloopval (t : I01) : g (squareRimLoop t) = (r0.trans r1.symm) t :=
    congrArg (fun p : Path (f0 a0) (f0 a0) ↦ p t) hloop
  have hval (t : I01) : ((C0.trans C1.symm) t : X) = (r0.trans r1.symm) t := by
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (hC0 _).trans (hr0 _).symm
    · exact (hC1 _).trans (hr1 _).symm
  exact ⟨g, C0.trans C1.symm, hg, himage, hfrontier,
    fun t ↦ (hval t).trans (hloopval t).symm, hhom0.hcomp hhom1.symm₂,
    n0, n1, H, p, hn0, hn1, hH, hp, hn0p, hn1p, hsource⟩

/-- Construct the actual normalized terminal disk and compare its entire
literal rim loop with two original marked source paths. No candidate disk
map or boundary homotopy is supplied as an assumption. -/
theorem exists_normalized_marked_traversal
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
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
    (Z : Set X) (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = (S1 ∩ f1 ⁻¹' Z) ∪ W1)
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (P0 : Path a0 b0) (P1 : Path a1 b1)
    (hP0S : ∀ t : I01, P0 t ∈ S0) (hP1S : ∀ t : I01, P1 t ∈ S1)
    (hP0Z : ∀ t : I01, f0 (P0 t) ∈ Z) (hP1Z : ∀ t : I01, f1 (P1 t) ∈ Z)
    (x y : Z) (U V : Path x y)
    (hU : ∀ t : I01, (U t : X) = f0 (P0 t))
    (hV : ∀ t : I01, (V t : X) = f1 (P1 t)) :
    ∃ (g : V2 → X) (R : Path x x),
      PolyhedralPLInCharts e g D ∧ g '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ z ∈ D, g z ∈ Z ↔ z ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      R.Homotopic (U.trans V.symm)  := by
  obtain ⟨g, R, hg, himage, hfrontier, hRval, hRhom, _⟩ :=
    exists_normalized_marked_traversal_with_sources e hcompat hS0 hS1 hW0 hW1
      hW0Q hW1Q hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree
      Z hQ0 hQ1 hmark0 hmark1 P0 P1 hP0S hP1S hP0Z hP1Z x y U V hU hV
  exact ⟨g, R, hg, himage, hfrontier, hRval, hRhom⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.TwoProperArcCuts
section
set_option maxHeartbeats 1200000
/-!+# Three source disks cut by two disjoint proper arcs

Cut along the first arc. Connectedness puts the disjoint second arc in
one closed piece. Cut that piece along the second arc; connectedness now
puts the entire first arc in one of its two pieces. These choices identify
the middle disk and the two outer disks without a planar ordering premise.
This is the first source construction of Dehn039, section 3; see Hatcher's
double-arc surgery, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

/-- A connected set avoiding the whole cut lies in one of its two closed pieces. -/
theorem isPreconnected_subset_one_cut_piece
    {X : Type*} [TopologicalSpace X] {K A B W : Set X}
    (hK : IsPreconnected K) (hA : IsClosed A) (hB : IsClosed B)
    (hsub : K ⊆ A ∪ B) (hinter : A ∩ B = W) (hdisj : Disjoint K W) :
    K ⊆ A ∨ K ⊆ B := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x, hxK, hxA⟩ := Set.not_subset.mp h.1
  obtain ⟨y, hyK, hyB⟩ := Set.not_subset.mp h.2
  obtain ⟨z, hzK, hzAB⟩ := isPreconnected_closed_iff.mp hK A B hA hB hsub
    ⟨y, hyK, (hsub hyK).resolve_right hyB⟩
    ⟨x, hxK, (hsub hxK).resolve_left hxA⟩
  exact Set.disjoint_left.mp hdisj hzK (hinter.subset hzAB)

private theorem exists_cut_away_from_connected_set
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q W K : Set E} {a b : E}
    (hS : IsFinitePLBallPair (ℝ × ℝ) S Q)
    (hW : IsFinitePLBallPair ℝ W {a, b})
    (ha : a ∈ Q) (hb : b ∈ Q) (hab : a ≠ b)
    (hproper : W \ {a, b} ⊆ S \ Q)
    (hK : IsPreconnected K) (hKS : K ⊆ S) (hKW : Disjoint K W) :
    ∃ A B U V : Set E,
      IsFinitePLBallPair (ℝ × ℝ) A (U ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) B (W ∪ V) ∧
      A ∪ B = S ∧ A ∩ B = W ∧ A ∩ Q = U ∧ B ∩ Q = V ∧ K ⊆ B := by
  obtain ⟨U, V, hU, hV, hUV, hUVi⟩ := hS.exists_boundary_arcs ha hb hab
  obtain ⟨A, B, hA, hB, hAB, hABi, hAQ, hBQ⟩ :=
    hS.exists_proper_arc_cut hU hV hW hab hUVi.subset hUV hproper
  rcases isPreconnected_subset_one_cut_piece hK hA.isCompact.isClosed hB.isCompact.isClosed
      (hKS.trans hAB.symm.subset) hABi hKW with hKA | hKB
  · refine ⟨B, A, V, U, ?_, ?_, ?_, ?_, hBQ, hAQ, hKA⟩
    · simpa only [union_comm] using hB
    · simpa only [union_comm] using hA
    · simpa only [union_comm] using hAB
    · simpa only [inter_comm] using hABi
  · exact ⟨A, B, U, V, hA, hB, hAB, hABi, hAQ, hBQ, hKB⟩

/-- Two disjoint proper finite PL intervals cut a finite PL disk into
three disks. The selected arcs are the entire adjacent intersections;
the outer disks are disjoint, and every new rim is its old rim portion
together with its adjacent cutting arcs. See Dehn039, section 3. -/
theorem exists_two_proper_arc_cuts_with_union
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q W Z : Set E} {a b c d : E}
    (hS : IsFinitePLBallPair (ℝ × ℝ) S Q)
    (hW : IsFinitePLBallPair ℝ W {a, b})
    (hZ : IsFinitePLBallPair ℝ Z {c, d})
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hab : a ≠ b) (hcd : c ≠ d) (hdisj : Disjoint W Z)
    (hproperW : W \ {a, b} ⊆ S \ Q)
    (hproperZ : Z \ {c, d} ⊆ S \ Q) :
    ∃ A M C : Set E,
      IsFinitePLBallPair (ℝ × ℝ) A ((A ∩ Q) ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) M (((M ∩ Q) ∪ W) ∪ Z) ∧
      IsFinitePLBallPair (ℝ × ℝ) C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C ∧
      IsFinitePLBallPair (ℝ × ℝ) (M ∪ C) (((M ∪ C) ∩ Q) ∪ W) := by
  have hZS : Z ⊆ S := by
    intro x hx
    by_cases hmem : x ∈ ({c, d} : Set E)
    · rcases hmem with rfl | rfl
      · exact hS.1 hc
      · exact hS.1 hd
    · exact (hproperZ ⟨hx, hmem⟩).1
  obtain ⟨A, B, U, V, hA, hB, hAB, hABi, hAQ, hBQ, hZB⟩ :=
    exists_cut_away_from_connected_set hS hW ha hb hab hproperW
      hZ.isConnected.isPreconnected hZS hdisj.symm
  have hWB : W ⊆ B := hABi.symm.subset.trans inter_subset_right
  have hcV : c ∈ V := hBQ.subset ⟨hZB (hZ.1 (by simp)), hc⟩
  have hdV : d ∈ V := hBQ.subset ⟨hZB (hZ.1 (by simp)), hd⟩
  have hproperZB : Z \ {c, d} ⊆ B \ (W ∪ V) := by
    intro x hx
    refine ⟨hZB hx.1, ?_⟩
    rintro (hxW | hxV)
    · exact Set.disjoint_left.mp hdisj hxW hx.1
    · exact (hproperZ hx).2 (hBQ.symm.subset hxV).2
  obtain ⟨C, M, R, T, hC, hM, hCM, hCMi, hCR, hMT, hWM⟩ :=
    exists_cut_away_from_connected_set hB hZ (Or.inr hcV) (Or.inr hdV)
      hcd hproperZB hW.isConnected.isPreconnected hWB hdisj
  have hMB : M ⊆ B := subset_union_right.trans hCM.subset
  have hCB : C ⊆ B := subset_union_left.trans hCM.subset
  have hAM : A ∩ M = W := by
    apply Subset.antisymm
    · exact fun x hx => hABi.subset ⟨hx.1, hMB hx.2⟩
    · exact fun x hx => ⟨(hABi.symm.subset hx).1, hWM hx⟩
  have hAC : Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro x hxA hxC
    have hxW := hABi.subset ⟨hxA, hCB hxC⟩
    have hxZ := hCMi.subset ⟨hxC, hWM hxW⟩
    exact Set.disjoint_left.mp hdisj hxW hxZ
  have hT : T = (M ∩ Q) ∪ W := by
    rw [← hMT]
    ext x
    constructor
    · rintro ⟨hxM, hxW | hxV⟩
      · exact Or.inr hxW
      · exact Or.inl ⟨hxM, (hBQ.symm.subset hxV).2⟩
    · rintro (⟨hxM, hxQ⟩ | hxW)
      · exact ⟨hxM, Or.inr (hBQ.subset ⟨hMB hxM, hxQ⟩)⟩
      · exact ⟨hWM hxW, Or.inl hxW⟩
  have hR : R = C ∩ Q := by
    rw [← hCR]
    ext x
    constructor
    · rintro ⟨hxC, hxW | hxV⟩
      · exact False.elim (Set.disjoint_left.mp hAC (hABi.symm.subset hxW).1 hxC)
      · exact ⟨hxC, (hBQ.symm.subset hxV).2⟩
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inr (hBQ.subset ⟨hCB hxC, hxQ⟩)⟩
  refine ⟨A, M, C, ?_, ?_, ?_, ?_, hAM, ?_, hAC, ?_⟩
  · rwa [hAQ]
  · simpa only [hT, union_comm] using hM
  · rwa [hR] at hC
  · rw [union_assoc, union_comm M C, hCM, hAB]
  · simpa only [inter_comm] using hCMi
  · have hMC : M ∪ C = B := by rwa [union_comm]
    rw [hMC, hBQ]
    simpa only [union_comm] using hB

/-- Two disjoint proper arcs cut the original disk into the two outer
disks and the middle disk, with the complete prescribed rim identities. -/
theorem exists_two_proper_arc_cuts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q W Z : Set E} {a b c d : E}
    (hS : IsFinitePLBallPair (ℝ × ℝ) S Q)
    (hW : IsFinitePLBallPair ℝ W {a, b})
    (hZ : IsFinitePLBallPair ℝ Z {c, d})
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q)
    (hab : a ≠ b) (hcd : c ≠ d) (hdisj : Disjoint W Z)
    (hproperW : W \ {a, b} ⊆ S \ Q)
    (hproperZ : Z \ {c, d} ⊆ S \ Q) :
    ∃ A M C : Set E,
      IsFinitePLBallPair (ℝ × ℝ) A ((A ∩ Q) ∪ W) ∧
      IsFinitePLBallPair (ℝ × ℝ) M (((M ∩ Q) ∪ W) ∪ Z) ∧
      IsFinitePLBallPair (ℝ × ℝ) C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C := by
  obtain ⟨A, M, C, hA, hM, hC, hcover, hAM, hMC, hAC, _⟩ :=
    exists_two_proper_arc_cuts_with_union hS hW hZ ha hb hc hd hab hcd
      hdisj hproperW hproperZ
  exact ⟨A, M, C, hA, hM, hC, hcover, hAM, hMC, hAC⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.PolygonalCrossingResolution
section
set_option maxHeartbeats 1200000
/-!
# Concrete polygonal resolutions with the entire outer collar

The graphs of plus and minus `max |u| b` separate the two paired sheets.
Transverse interchange gives the alternate pairing. Both constructions
retain every outer-arm value and the longitudinal coordinate. No global
tube, source gluing, or double-component count is asserted here.
See Dehn038 and Hatcher, p. 47, Figures 3.1 and 3.3.
-/

set_option autoImplicit false

open Set Geometry Topology

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The complete closed longitudinal/transverse parameter rectangle. -/
def source : Set P2 := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The normalized closed tube, including both longitudinal end planes. -/
def tube : Set C3 := (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1

/-- The complete old diagonal crossing inside the closed tube. -/
def crossing : Set C3 := {z | z ∈ tube ∧ (z.1.2 = z.1.1 ∨ z.1.2 = -z.1.1)}

/-- A closed transverse outer collar, without a longitudinal restriction. -/
def outer (r : ℝ) : Set C3 := {z | r ≤ max |z.1.1| |z.1.2|}

/-- The positive polygonal replacement height, with a flat middle segment. -/
noncomputable def height (b u : ℝ) : ℝ := max |u| b

/-- The two signed replacement heights. -/
noncomputable def signedHeight (b : ℝ) (positive : Bool) (u : ℝ) : ℝ :=
  if positive then height b u else -height b u

/-- The upper/lower resolution, parametrized on the entire source plane. -/
noncomputable def strip (b : ℝ) (positive : Bool) (p : P2) : C3 :=
  ((p.2, signedHeight b positive p.2), p.1)

/-- The right/left resolution obtained by interchanging transverse coordinates. -/
noncomputable def alternate (b : ℝ) (positive : Bool) (p : P2) : C3 :=
  ((signedHeight b positive p.2, p.2), p.1)

/-- Horizontal reflection of each transverse section. -/
def horizontalReflection (z : C3) : C3 := ((z.1.1, -z.1.2), z.2)

/-- Vertical reflection of each transverse section. -/
def verticalReflection (z : C3) : C3 := ((-z.1.1, z.1.2), z.2)

/-- Transverse interchange, preserving the longitudinal coordinate. -/
def swapTransverse (z : C3) : C3 := ((z.1.2, z.1.1), z.2)

/-- Both complete images in the upper/lower resolution. -/
def resolved (b : ℝ) : Set C3 := strip b true '' source ∪ strip b false '' source

/-- Both complete images in the alternate right/left resolution. -/
def alternateResolved (b : ℝ) : Set C3 :=
  alternate b true '' source ∪ alternate b false '' source

private theorem height_nonneg (b u : ℝ) : 0 ≤ height b u :=
  (abs_nonneg u).trans (le_max_left _ _)

private theorem abs_signedHeight (b : ℝ) (positive : Bool) (u : ℝ) :
    |signedHeight b positive u| = height b u := by
  cases positive <;> simp [signedHeight, abs_of_nonneg (height_nonneg b u)]

private theorem height_eq_one_iff {b u : ℝ} (hb : b < 1) (hu : |u| ≤ 1) :
    height b u = 1 ↔ |u| = 1 := by
  constructor
  · intro h
    by_contra hn
    have hlt : height b u < 1 := max_lt (lt_of_le_of_ne hu hn) hb
    exact (ne_of_lt hlt) h
  · intro h
    change max |u| b = 1
    rw [h, max_eq_left hb.le]

/-- Both actual resolution maps are continuous on the entire plane. -/
theorem continuous_maps (b : ℝ) (positive : Bool) :
    Continuous (strip b positive) ∧ Continuous (alternate b positive) := by
  constructor
  · cases positive with
    | false =>
      change Continuous (fun p : P2 => ((p.2, -max |p.2| b), p.1))
      fun_prop
    | true =>
      change Continuous (fun p : P2 => ((p.2, max |p.2| b), p.1))
      fun_prop
  · cases positive with
    | false =>
      change Continuous (fun p : P2 => ((-max |p.2| b, p.2), p.1))
      fun_prop
    | true =>
      change Continuous (fun p : P2 => ((max |p.2| b, p.2), p.1))
      fun_prop

/-- Coordinate projection is a continuous left inverse to each map, so each
sheet is embedded before restriction to the closed parameter rectangle. -/
theorem embedding_maps (b : ℝ) (positive : Bool) :
    IsEmbedding (strip b positive) ∧ IsEmbedding (alternate b positive) := by
  have hs : Function.LeftInverse (fun z : C3 => (z.2, z.1.1)) (strip b positive) :=
    fun _ => rfl
  have ha : Function.LeftInverse (fun z : C3 => (z.2, z.1.2)) (alternate b positive) :=
    fun _ => rfl
  exact ⟨hs.isEmbedding (by fun_prop) (continuous_maps b positive).1,
    ha.isEmbedding (by fun_prop) (continuous_maps b positive).2⟩

/-- The rectangle triangulation and scalar maxima construct finite PL
formulas for both resolutions on their complete closed source. -/
theorem finitePiecewiseAffineOn_maps (b : ℝ) (positive : Bool) :
    FinitePiecewiseAffineOn (strip b positive) source ∧
      FinitePiecewiseAffineOn (alternate b positive) source := by
  have hrect := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
    (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, e, he, _⟩ := hrect
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := he
  have ht := (K.affineOnFaces_affine
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hu := (K.affineOnFaces_affine
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hn := (K.affineOnFaces_affine
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have habs : FinitePiecewiseAffineOn (fun p : P2 => |p.2|) K.space := by
    apply (hu.max hn).congr
    intro p _
    exact (abs_eq_max_neg (a := p.2)).symm
  have hb := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ P2 b)).finitePiecewiseAffineOn hK
  have hh : FinitePiecewiseAffineOn (fun p : P2 => height b p.2) K.space := habs.max hb
  have hsign : FinitePiecewiseAffineOn
      (fun p : P2 => signedHeight b positive p.2) K.space := by
    cases positive with
    | false => exact (hh.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
    | true => exact hh
  change K.space = source at hKs
  rw [← hKs]
  exact ⟨(hu.prod_mk hsign).prod_mk ht, (hsign.prod_mk hu).prod_mk ht⟩

/-- A coordinate gap of at least twice the positive width separates each
pair. This asserts disjointness within a pairing, not among all four maps. -/
theorem separated_pairs {b : ℝ} (hb : 0 < b) :
    (∀ p q : P2, 2 * b ≤ (strip b true p).1.2 - (strip b false q).1.2) ∧
      Disjoint (range (strip b true)) (range (strip b false)) ∧
      Disjoint (range (alternate b true)) (range (alternate b false)) := by
  have hgap (p q : P2) : 2 * b ≤ height b p.2 - -height b q.2 := by
    have hp : b ≤ height b p.2 := le_max_right _ _
    have hq : b ≤ height b q.2 := le_max_right _ _
    linarith
  have hne (p q : P2) : height b p.2 ≠ -height b q.2 := by
    intro heq
    have hbound := hgap p q
    linarith
  refine ⟨hgap, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · rintro z ⟨p, hp⟩ ⟨q, hq⟩
    exact hne p q (congrArg (fun w : C3 => w.1.2) (hp.trans hq.symm))
  · rintro z ⟨p, hp⟩ ⟨q, hq⟩
    exact hne p q (congrArg (fun w : C3 => w.1.1) (hp.trans hq.symm))

/-- Every point of each closed outer parameter strip retains its old paired
sheet value, including the complete arm endpoints. -/
theorem eq_zero_of_outer {b : ℝ} (positive : Bool) (p : P2) (hp : b ≤ |p.2|) :
    strip b positive p = strip 0 positive p ∧
      alternate b positive p = alternate 0 positive p := by
  have h : height b p.2 = height 0 p.2 := by
    rw [height, height, max_eq_left hp, max_eq_left (abs_nonneg p.2)]
  constructor
  · simp only [strip, signedHeight, h]
  · simp only [alternate, signedHeight, h]

/-- All eight arm endpoint values agree exactly with their old crossing
values at every longitudinal parameter, for both pairings. -/
theorem arm_endpoints {b : ℝ} (hb : b < 1) (t : ℝ) :
    strip b true (t, -1) = ((-1, 1), t) ∧
      strip b true (t, 1) = ((1, 1), t) ∧
      strip b false (t, -1) = ((-1, -1), t) ∧
      strip b false (t, 1) = ((1, -1), t) ∧
      alternate b true (t, -1) = ((1, -1), t) ∧
      alternate b true (t, 1) = ((1, 1), t) ∧
      alternate b false (t, -1) = ((-1, -1), t) ∧
      alternate b false (t, 1) = ((-1, 1), t) := by
  simp [strip, alternate, signedHeight, height, max_eq_left hb.le]

/-- The longitudinal coordinate is preserved numerically. This preserves
both endpoint planes and halfspaces, without fixing their middle arcs. -/
theorem longitudinal_coordinate (b : ℝ) (positive : Bool) (p : P2) :
    (strip b positive p).2 = p.1 ∧ (alternate b positive p).2 = p.1 :=
  ⟨rfl, rfl⟩

/-- Each whole closed parameter rectangle maps into the same closed tube. -/
theorem mapsTo_tube {b : ℝ} (hb : b ≤ 1) (positive : Bool) :
    MapsTo (strip b positive) source tube ∧ MapsTo (alternate b positive) source tube := by
  have hsign (p : P2) (hp : p ∈ source) : signedHeight b positive p.2 ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_signedHeight]
    exact max_le (abs_le.mpr hp.2) hb
  exact ⟨fun p hp => ⟨⟨hp.2, hsign p hp⟩, hp.1⟩,
    fun p hp => ⟨⟨hsign p hp, hp.2⟩, hp.1⟩⟩

/-- A resolved strip meets the transverse tube boundary precisely at its
two complete arm endpoints. -/
theorem transverse_boundary_iff {b : ℝ} (hb : b < 1) (positive : Bool)
    {p : P2} (hp : p ∈ source) :
    (|(strip b positive p).1.1| = 1 ∨ |(strip b positive p).1.2| = 1 ↔ |p.2| = 1) ∧
      (|(alternate b positive p).1.1| = 1 ∨ |(alternate b positive p).1.2| = 1 ↔
        |p.2| = 1) := by
  have hh := height_eq_one_iff hb (abs_le.mpr hp.2)
  constructor
  · change (|p.2| = 1 ∨ |signedHeight b positive p.2| = 1) ↔ |p.2| = 1
    rw [abs_signedHeight, hh, or_self]
  · change (|signedHeight b positive p.2| = 1 ∨ |p.2| = 1) ↔ |p.2| = 1
    rw [abs_signedHeight, hh, or_self]

private theorem mem_frontier_tube_iff {z : C3} (hz : z ∈ tube) :
    z ∈ frontier tube ↔ z.2 = 0 ∨ z.2 = 1 ∨ (|z.1.1| = 1 ∨ |z.1.2| = 1) := by
  change z ∈ frontier ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ↔ _
  simp only [frontier_prod_eq, closure_prod_eq, isClosed_Icc.closure_eq,
    frontier_Icc (show (-1 : ℝ) ≤ 1 by norm_num),
    frontier_Icc (show (0 : ℝ) ≤ 1 from zero_le_one),
    mem_union, mem_prod, mem_insert_iff, mem_singleton_iff,
    hz.1.1, hz.1.2, hz.2, true_and, and_true,
    abs_eq (show (0 : ℝ) ≤ 1 from zero_le_one)]
  tauto

/-- Properness against the full tube frontier includes both entire end
planes and all four arm endpoints. -/
theorem whole_boundary_iff {b : ℝ} (hb : b < 1) (positive : Bool)
    {p : P2} (hp : p ∈ source) :
    (strip b positive p ∈ frontier tube ↔ p.1 = 0 ∨ p.1 = 1 ∨ |p.2| = 1) ∧
      (alternate b positive p ∈ frontier tube ↔ p.1 = 0 ∨ p.1 = 1 ∨ |p.2| = 1) := by
  have hm := mapsTo_tube hb.le positive
  have ht := transverse_boundary_iff hb positive hp
  exact ⟨(mem_frontier_tube_iff (hm.1 hp)).trans
      (or_congr Iff.rfl (or_congr Iff.rfl ht.1)),
    (mem_frontier_tube_iff (hm.2 hp)).trans
      (or_congr Iff.rfl (or_congr Iff.rfl ht.2))⟩

private theorem mem_resolved_iff {b : ℝ} {z : C3} :
    z ∈ resolved b ↔ z.2 ∈ Icc (0 : ℝ) 1 ∧ z.1.1 ∈ Icc (-1 : ℝ) 1 ∧
      (z.1.2 = height b z.1.1 ∨ z.1.2 = -height b z.1.1) := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨hp.1, hp.2, Or.inl rfl⟩
    · exact ⟨hp.1, hp.2, Or.inr rfl⟩
  · rintro ⟨ht, hu, hy | hy⟩
    · exact Or.inl ⟨(z.2, z.1.1), ⟨ht, hu⟩, Prod.ext (Prod.ext rfl hy.symm) rfl⟩
    · exact Or.inr ⟨(z.2, z.1.1), ⟨ht, hu⟩, Prod.ext (Prod.ext rfl hy.symm) rfl⟩

private theorem mem_alternateResolved_iff {b : ℝ} {z : C3} :
    z ∈ alternateResolved b ↔ swapTransverse z ∈ resolved b := by
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · have h' := congrArg swapTransverse h
      change alternate b true p = z at h'
      exact Or.inl ⟨p, hp, h'⟩
    · have h' := congrArg swapTransverse h
      change alternate b false p = z at h'
      exact Or.inr ⟨p, hp, h'⟩

private theorem swap_crossing_iff (z : C3) :
    swapTransverse z ∈ crossing ↔ z ∈ crossing := by
  have hdiag : (z.1.1 = z.1.2 ∨ z.1.1 = -z.1.2) ↔
      (z.1.2 = z.1.1 ∨ z.1.2 = -z.1.1) := by
    constructor <;> rintro (h | h)
    · exact Or.inl h.symm
    · right; linarith
    · exact Or.inl h.symm
    · right; linarith
  change (((z.1.2 ∈ Icc (-1 : ℝ) 1 ∧ z.1.1 ∈ Icc (-1 : ℝ) 1) ∧
    z.2 ∈ Icc (0 : ℝ) 1) ∧ (z.1.1 = z.1.2 ∨ z.1.1 = -z.1.2)) ↔
      (((z.1.1 ∈ Icc (-1 : ℝ) 1 ∧ z.1.2 ∈ Icc (-1 : ℝ) 1) ∧
        z.2 ∈ Icc (0 : ℝ) 1) ∧ (z.1.2 = z.1.1 ∨ z.1.2 = -z.1.1))
  rw [hdiag]
  tauto

private theorem swap_outer_iff (r : ℝ) (z : C3) :
    swapTransverse z ∈ outer r ↔ z ∈ outer r := by
  change r ≤ max |z.1.2| |z.1.1| ↔ r ≤ max |z.1.1| |z.1.2|
  rw [max_comm |z.1.2| |z.1.1|]

/-- The full upper/lower image agrees with the old crossing throughout
every closed collar strictly outside the replacement width. -/
theorem resolved_outer_collar {b r : ℝ} (hbr : b < r) :
    resolved b ∩ outer r = crossing ∩ outer r := by
  ext z
  constructor
  · rintro ⟨hz, ho⟩
    obtain ⟨ht, hu, hy⟩ := mem_resolved_iff.mp hz
    have hyabs : |z.1.2| = height b z.1.1 := by
      rcases hy with h | h
      · rw [h, abs_of_nonneg (height_nonneg b z.1.1)]
      · rw [h, abs_neg, abs_of_nonneg (height_nonneg b z.1.1)]
    have hrh : r ≤ height b z.1.1 := by
      change r ≤ max |z.1.1| |z.1.2| at ho
      rw [hyabs] at ho
      exact ho.trans (max_le (le_max_left _ _) le_rfl)
    have hru : r ≤ |z.1.1| := by
      by_contra hn
      exact (not_lt_of_ge hrh) (max_lt (lt_of_not_ge hn) hbr)
    have hh : height b z.1.1 = |z.1.1| := max_eq_left (hbr.le.trans hru)
    have hyu : |z.1.2| = |z.1.1| := hyabs.trans hh
    have hv : z.1.2 ∈ Icc (-1 : ℝ) 1 :=
      abs_le.mp (hyu.le.trans (abs_le.mpr hu))
    exact ⟨⟨⟨⟨hu, hv⟩, ht⟩, abs_eq_abs.mp hyu⟩, ho⟩
  · rintro ⟨⟨hz, hdiag⟩, ho⟩
    have hyu : |z.1.2| = |z.1.1| := abs_eq_abs.mpr hdiag
    have hru : r ≤ |z.1.1| := by
      change r ≤ max |z.1.1| |z.1.2| at ho
      rwa [hyu, max_self] at ho
    have hh : height b z.1.1 = |z.1.1| := max_eq_left (hbr.le.trans hru)
    have hy : z.1.2 = height b z.1.1 ∨ z.1.2 = -height b z.1.1 := by
      rw [hh]
      exact (abs_eq (abs_nonneg z.1.1)).mp hyu
    exact ⟨mem_resolved_iff.mpr ⟨hz.2, hz.1.1, hy⟩, ho⟩

/-- Transverse interchange gives the same complete outer-collar agreement
for the alternate right/left pairing. -/
theorem alternate_outer_collar {b r : ℝ} (hbr : b < r) :
    alternateResolved b ∩ outer r = crossing ∩ outer r := by
  ext z
  have h := Set.ext_iff.mp (resolved_outer_collar hbr) (swapTransverse z)
  change (z ∈ alternateResolved b ∧ z ∈ outer r) ↔
    (z ∈ crossing ∧ z ∈ outer r)
  rw [mem_alternateResolved_iff, ← swap_outer_iff r z]
  simpa only [mem_inter_iff, swap_crossing_iff] using h

/-- Horizontal reflection exchanges the upper/lower sheets, vertical
reflection exchanges the alternate sheets, and the other reflections
reverse the transverse parameter. All equations are pointwise and global. -/
theorem reflection_equations (b : ℝ) (positive : Bool) (p : P2) :
    horizontalReflection (strip b positive p) = strip b (!positive) p ∧
      verticalReflection (strip b positive p) = strip b positive (p.1, -p.2) ∧
      verticalReflection (alternate b positive p) = alternate b (!positive) p ∧
      horizontalReflection (alternate b positive p) = alternate b positive (p.1, -p.2) ∧
      swapTransverse (strip b positive p) = alternate b positive p ∧
      swapTransverse (alternate b positive p) = strip b positive p := by
  cases positive <;>
    simp [strip, alternate, signedHeight, height, horizontalReflection,
      verticalReflection, swapTransverse]

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.PolygonalStripDiskAttachment
section
set_option maxHeartbeats 1200000
/-!
# Attaching the actual polygonal resolution strips

The horizontal source-arm chart is constructed with its literal parameter.
The explicit Dehn038 map agrees with the old arm at every closed parameter,
so the Dehn039 attachment constructs a new original-atlas disk map. Its
entire image, remaining rim and target preimages are retained. This is one
geometric attachment in Hatcher's double-arc surgery, p. 47; it does not
construct the whole selected tube or assert a double-component count.
-/

set_option autoImplicit false

open Set Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)

/-- Select one of the four concrete Dehn038 maps, retaining its formula. -/
noncomputable def resolutionMap (b : ℝ) (alternatePair positive : Bool) : P2 → C3 :=
  if alternatePair then alternate b positive else strip b positive

/-- The entire source rim, including both end intervals and both arms. -/
def stripRim : Set P2 :=
  ({0, 1} ×ˢ Icc (-1 : ℝ) 1) ∪ (Icc (0 : ℝ) 1 ×ˢ {-1, 1})

/-- A complete arm with its original longitudinal parameter. -/
def arm (u : ℝ) : Set P2 := Icc (0 : ℝ) 1 ×ˢ {u}

/-- Construct the actual arm interval chart with the literal value `(t,u)`
at every closed parameter. See Dehn039, section 5. -/
theorem exists_arm_parameter (u : ℝ) :
    IsFinitePLBallPair ℝ (arm u) {(0, u), (1, u)} ∧
      ∃ p : I01 ≃ₜ arm u, p.IsFinitePL ∧ ∀ t : I01, (p t : P2) = ((t : ℝ), u) := by
  let A : ℝ →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ u)
  have hinj : InjOn A I01 := by
    intro x _ y _ h
    exact congrArg Prod.fst h
  have himage : A '' I01 = arm u := by
    change (fun x : ℝ => (x, u)) '' I01 = I01 ×ˢ {u}
    exact (prod_singleton (s := I01) (b := u)).symm
  have hball : IsFinitePLBallPair ℝ (arm u) {(0, u), (1, u)} := by
    have h := isFinitePLBallPair_affine_interval zero_lt_one A hinj
    rw [himage] at h
    exact h
  have hI := isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hI
  have hA : FinitePiecewiseAffineOn A I01 :=
    ⟨K, hK, hKs, K.affineOnFaces_affine A⟩
  have hparam := hA.exists_homeomorph_image hinj
  rw [himage] at hparam
  obtain ⟨p, hp, hpval⟩ := hparam
  exact ⟨hball, p, hp, hpval⟩

/-- An old disk arm and any of the four explicit polygonal strips give an
actual attached disk map. Agreement is assumed only with the OLD arm;
the equality for the resolved strip, its PL certificate, interval chart,
and the entire new map are constructed. See Dehn039, sections 4--6. -/
theorem exists_disk_map_of_resolution_arm
    {E F X ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S Q W : Set E} {a z : E} (hS : IsFinitePLBallPair P2 S Q)
    (hW : IsFinitePLBallPair ℝ W {a, z}) (hWQ : W ⊆ Q) (haz : a ≠ z)
    (p0 : I01 ≃ₜ W) (hp0 : p0.IsFinitePL)
    (hp00 : (p0 (0 : unitInterval) : E) = a)
    (hp01 : (p0 (1 : unitInterval) : E) = z)
    {f : E → X} (hf : PolyhedralPLInCharts e f S)
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube)
    {b u : ℝ} (hb : b < 1) (hu : u = -1 ∨ u = 1)
    (alternatePair positive : Bool)
    (hold : ∀ t : I01, f (p0 t) = τ (resolutionMap 0 alternatePair positive (t, u))) :
    ∃ (B : Set E) (C : Set P2) (n : S ≃ₜ TR) (m : source ≃ₜ TL) (g : P2 → X),
      IsFinitePLBallPair ℝ B {a, z} ∧
      IsFinitePLBallPair ℝ C {(0, u), (1, u)} ∧
      W ∪ B = Q ∧ W ∩ B = {a, z} ∧
      arm u ∪ C = stripRim ∧ arm u ∩ C = {(0, u), (1, u)} ∧
      n.IsFinitePL ∧ m.IsFinitePL ∧
      (∀ (t : I01) (x : source), (x : P2) = ((t : ℝ), u) →
        (n ⟨p0 t, hS.1 (hWQ (p0 t).property)⟩ : P2) = m x) ∧
      PolyhedralPLInCharts e g (TR ∪ TL) ∧
      (∀ x : S, g (n x) = f x) ∧
      (∀ x : source, g (m x) = τ (resolutionMap b alternatePair positive x)) ∧
      g '' (TR ∪ TL) = f '' S ∪ τ '' (resolutionMap b alternatePair positive '' source) ∧
      IsFinitePLBallPair P2 (TR ∪ TL)
        ((fun x : S => (n x : P2)) '' (Subtype.val ⁻¹' B) ∪
         (fun x : source => (m x : P2)) '' (Subtype.val ⁻¹' C)) ∧
      ∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        (fun x : S => (n x : P2)) '' {x : S | f x ∈ Z} ∪
        (fun x : source => (m x : P2)) ''
          {x : source | τ (resolutionMap b alternatePair positive x) ∈ Z} := by
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hArm, p1, hp1, hp1val⟩ := exists_arm_parameter u
  have hArmRim : arm u ⊆ stripRim := by
    intro x hx
    refine Or.inr ⟨hx.1, ?_⟩
    change x.2 = -1 ∨ x.2 = 1
    have hx2 : x.2 = u := hx.2
    rw [hx2]
    exact hu
  have hends : ((0, u) : P2) ≠ (1, u) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have hres : FinitePiecewiseAffineOn (resolutionMap b alternatePair positive) source := by
    cases alternatePair with
    | false => exact (finitePiecewiseAffineOn_maps b positive).1
    | true => exact (finitePiecewiseAffineOn_maps b positive).2
  have hresTube : MapsTo (resolutionMap b alternatePair positive) source tube := by
    cases alternatePair with
    | false => exact (mapsTo_tube hb.le positive).1
    | true => exact (mapsTo_tube hb.le positive).2
  have hcopy := hres
  obtain ⟨K, hK, hKs, _⟩ := hcopy
  have hcomposite : PolyhedralPLInCharts e (τ ∘ resolutionMap b alternatePair positive)
      source := by
    have hr : FinitePiecewiseAffineOn (resolutionMap b alternatePair positive) K.space := by
      simpa only [hKs] using hres
    have hm : MapsTo (resolutionMap b alternatePair positive) K.space tube := by
      simpa only [hKs] using hresTube
    have h := hτ.comp_finitePiecewiseAffineOn K hK hr hm
    simpa only [hKs] using h
  have huabs : |u| = 1 := by rcases hu with rfl | rfl <;> norm_num
  have hretain (t : I01) : resolutionMap b alternatePair positive (t, u) =
      resolutionMap 0 alternatePair positive (t, u) := by
    have hbound : b ≤ |((t : ℝ), u).2| := by simpa only [huabs] using hb.le
    cases alternatePair with
    | false => exact (eq_zero_of_outer positive (t, u) hbound).1
    | true => exact (eq_zero_of_outer positive (t, u) hbound).2
  have hagree (t : I01) : f (p0 t) = (τ ∘ resolutionMap b alternatePair positive) (p1 t) := by
    change f (p0 t) = τ (resolutionMap b alternatePair positive (p1 t))
    rw [hp1val, hretain]
    exact hold t
  obtain ⟨B, C, n, m, p, g, hB, hC, hWB, hAC, hWBi, hACi,
      hn, hm, _, _, _, hnp, hmp, hg, hgn, hgm, himage, hrim, hpre⟩ :=
    exists_prescribed_interval_disk_map e hcompat hS hrect hW hArm hWQ hArmRim
      haz hends p0 p1 hp0 hp1 hp00 hp01 (hp1val 0) (hp1val 1) hf hcomposite hagree
  refine ⟨B, C, n, m, g, hB, hC, hWB, hWBi, hAC, hACi, hn, hm, ?_,
    hg, hgn, hgm, ?_, hrim, hpre⟩
  · intro t x hx
    have hsource : (⟨p1 t, hrect.1 (hArmRim (p1 t).property)⟩ : source) = x :=
      Subtype.ext ((hp1val t).trans hx.symm)
    have hxmap : (m x : P2) = p t := by
      simpa only [hsource] using hmp t
    exact (hnp t).trans hxmap.symm
  · simpa only [image_image, Function.comp_def] using himage

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripCenterCuts
section
set_option maxHeartbeats 1200000
/-!
# Cutting at the two original strip centers

The original finite PL strip embeddings and their exact old-rim preimages
give the proper center arcs. Their disjointness follows from that of the
whole strips. The two-arc cut then constructs the three original source
disks and their full rims. See Dehn039, sections 2--3, and Hatcher, pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- The center of an old strip is a proper finite PL arc, with its
original endpoints and its literal image as carrier. -/
theorem strip_center_is_proper_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (c : P2 → E)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcS : MapsTo c source S)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1) :
    IsFinitePLBallPair ℝ (c '' arm 0) {c (0, 0), c (1, 0)} ∧
      c (0, 0) ∈ Q ∧ c (1, 0) ∈ Q ∧ c (0, 0) ≠ c (1, 0) ∧
      (c '' arm 0) \ {c (0, 0), c (1, 0)} ⊆ S \ Q := by
  have hcenter : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by simp only [mem_singleton_iff] at hx0; rw [hx0]; norm_num⟩
  have h0 : ((0, 0) : P2) ∈ source := by norm_num [source]
  have h1 : ((1, 0) : P2) ∈ source := by norm_num [source]
  have hball := (exists_arm_parameter 0).1.image_of_subset hcPL hcenter hci
  rw [image_pair] at hball
  refine ⟨hball, (hcQ _ h0).mpr (Or.inl rfl), (hcQ _ h1).mpr (Or.inr rfl), ?_, ?_⟩
  · intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst (hci h0 h1 h)
    norm_num at h01
  · rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    refine ⟨hcS (hcenter hx), ?_⟩
    intro hxQ
    have hx0 : x.2 = 0 := hx.2
    rcases (hcQ x (hcenter hx)).mp hxQ with hleft | hright
    · have heq : x = (0, 0) := Prod.ext hleft hx0
      exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, true_or])
    · have heq : x = (1, 0) := Prod.ext hright hx0
      exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, or_true])

/-- Construct the three center-cut disks directly from two disjoint old
strip maps and their exact preimages of the old rim. No cut disks or
placement of the second center arc on a chosen side are supplied. -/
theorem exists_three_disks_of_disjoint_strips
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
    ∃ A M C : Set E,
      IsFinitePLBallPair P2 A ((A ∩ Q) ∪ W) ∧
      IsFinitePLBallPair P2 M (((M ∩ Q) ∪ W) ∪ Z) ∧
      IsFinitePLBallPair P2 C ((C ∩ Q) ∪ Z) ∧
      (A ∪ M) ∪ C = S ∧ A ∩ M = W ∧ M ∩ C = Z ∧ Disjoint A C := by
  obtain ⟨hW, ha, hb, hab, hproperW⟩ :=
    strip_center_is_proper_arc c0 hc0PL hc0i hc0S hc0Q
  obtain ⟨hZ, hc, hd, hcd, hproperZ⟩ :=
    strip_center_is_proper_arc c1 hc1PL hc1i hc1S hc1Q
  have hcenter : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by simp only [mem_singleton_iff] at hx0; rw [hx0]; norm_num⟩
  exact exists_two_proper_arc_cuts hS hW hZ ha hb hc hd hab hcd
    (hdisj.mono (image_mono hcenter) (image_mono hcenter)) hproperW hproperZ

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripHalfDiskComplement
section
set_option maxHeartbeats 1200000
/-!
# Trimming a center-cut disk to the far strip arm

Either half of the original embedded strip is a boundary-attached PL
disk in its center-cut side. Its far arm is proper and its other three
edges form a boundary interval. Removing precisely the half-strip off
that far arm produces the literal complementary disk, with full rim and
contact equations. See Dehn039, section 3, and Hatcher, pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)

/-- The chosen closed half of the original strip. -/
def halfSource (positive : Bool) : Set P2 :=
  Icc (0 : ℝ) 1 ×ˢ if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0

/-- Its far arm has the original transverse coordinate `-1` or `1`. -/
def farArmParameter (positive : Bool) : ℝ := if positive then 1 else -1

/-- Both chosen half-strips lie in the original whole strip. -/
theorem halfSource_subset_source (positive : Bool) : halfSource positive ⊆ source := by
  cases positive with
  | false => exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (by norm_num)⟩
  | true => exact fun x hx => ⟨hx.1, le_trans (by norm_num) hx.2.1, hx.2.2⟩

/-- Both halves retain every point of the original center arc. -/
theorem arm_zero_subset_halfSource (positive : Bool) : arm 0 ⊆ halfSource positive := by
  intro x hx
  have hx0 : x.2 = 0 := hx.2
  cases positive <;> exact ⟨hx.1, by rw [hx0]; norm_num⟩

/-- The far arm has nonzero transverse coordinate. -/
theorem farArmParameter_ne_zero (positive : Bool) : farArmParameter positive ≠ 0 := by
  cases positive <;> norm_num [farArmParameter]

/-- The two closed halves cover the entire original strip. -/
theorem halfSource_union (positive : Bool) :
    halfSource positive ∪ halfSource (!positive) = source := by
  have hinterval : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  cases positive with
  | false =>
      change (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ∪
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
      rw [← prod_union, hinterval]
      rfl
  | true =>
      change (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∪
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = _
      rw [union_comm, ← prod_union, hinterval]
      rfl

/-- The entire selected far arm lies in the original strip. -/
theorem arm_far_subset_source (positive : Bool) :
    arm (farArmParameter positive) ⊆ source := by
  intro x hx
  have hxfar : x.2 = farArmParameter positive := hx.2
  refine ⟨hx.1, ?_⟩
  rw [hxfar]
  cases positive <;> norm_num [farArmParameter]

/-- An old strip embedding keeps its whole center and far arm disjoint. -/
theorem disjoint_center_far_images
    {E : Type*} (c : P2 → E) (hci : InjOn c source) (positive : Bool) :
    Disjoint (c '' arm 0) (c '' arm (farArmParameter positive)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxS := halfSource_subset_source false (arm_zero_subset_halfSource false hx)
  have heq := hci (arm_far_subset_source positive hy) hxS hyx
  have hyfar : y.2 = farArmParameter positive := hy.2
  have hx0 : x.2 = 0 := hx.2
  exact farArmParameter_ne_zero positive
    (hyfar.symm.trans ((congrArg Prod.snd heq).trans hx0))

private theorem exists_half_strip_attaching_arc_of_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (lo hi far : ℝ) (hlohi : lo < hi) (hlo : -1 ≤ lo) (hhi : hi ≤ 1)
    (hpair : ({lo, hi} : Set ℝ) = {0, far}) (hfar0 : far ≠ 0)
    {A QA Q : Set E} (c : P2 → E)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hhalfA : c '' (Icc (0 : ℝ) 1 ×ˢ Icc lo hi) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc lo hi)
    let W := c '' arm far
    ∃ U : Set E,
      IsFinitePLBallPair P2 H (U ∪ W) ∧
      IsFinitePLBallPair ℝ U {c (0, far), c (1, far)} ∧ U ⊆ QA ∧
      IsFinitePLBallPair ℝ W {c (0, far), c (1, far)} ∧ c (0, far) ≠ c (1, far) ∧
      W \ {c (0, far), c (1, far)} ⊆ A \ QA := by
  let D := Icc (0 : ℝ) 1 ×ˢ Icc lo hi
  let R := ({0, 1} : Set ℝ) ×ˢ Icc lo hi ∪
    Icc (0 : ℝ) 1 ×ˢ {lo, hi}
  have hD : IsFinitePLBallPair P2 D R :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc hlohi)
  have hDS : D ⊆ source := fun x hx => ⟨hx.1, hlo.trans hx.2.1, hx.2.2.trans hhi⟩
  have hfar : IsFinitePLBallPair ℝ (arm far) {(0, far), (1, far)} :=
    (exists_arm_parameter far).1
  have hfarR : arm far ⊆ R := by
    intro x hx
    refine Or.inr ⟨hx.1, ?_⟩
    rw [hpair]
    exact Or.inr hx.2
  have hfarD := hfarR.trans hD.1
  have hends : ((0, far) : P2) ≠ (1, far) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  obtain ⟨U, hU, hfarU, hfarUi⟩ := hD.exists_boundary_arc_complement hfar hfarR hends
  have hUD : U ⊆ D := (subset_union_right.trans hfarU.subset).trans hD.1
  have hhalf : IsFinitePLBallPair P2 (c '' D) (c '' U ∪ c '' arm far) := by
    have h := hD.image_of_subset hcPL hDS hci
    rw [← hfarU, image_union, union_comm] at h
    exact h
  have hUimage : IsFinitePLBallPair ℝ (c '' U) {c (0, far), c (1, far)} := by
    simpa only [image_pair] using hU.image_of_subset hcPL (hUD.trans hDS) hci
  have hWimage : IsFinitePLBallPair ℝ (c '' arm far) {c (0, far), c (1, far)} := by
    simpa only [image_pair] using hfar.image_of_subset hcPL (hfarD.trans hDS) hci
  have hUQA : c '' U ⊆ QA := by
    rintro y ⟨x, hxU, rfl⟩
    rw [hQA]
    have hxD := hUD hxU
    have hxR : x ∈ R := hfarU.subset (Or.inr hxU)
    have hendsQ (ht : x.1 = 0 ∨ x.1 = 1) : c x ∈ (A ∩ Q) ∪ c '' arm 0 :=
      Or.inl ⟨hhalfA ⟨x, hxD, rfl⟩, (hcQ x (hDS hxD)).mpr ht⟩
    rcases hxR with ⟨ht, _⟩ | ⟨ht, hu⟩
    · exact hendsQ ht
    · rw [hpair] at hu
      rcases hu with hzero | hfarval
      · exact Or.inr ⟨x, ⟨ht, hzero⟩, rfl⟩
      · have hxends := hfarUi.subset ⟨⟨ht, hfarval⟩, hxU⟩
        rcases hxends with hx | hx
        · exact hendsQ (Or.inl (congrArg Prod.fst hx))
        · exact hendsQ (Or.inr (congrArg Prod.fst hx))
  have hendsImage : c (0, far) ≠ c (1, far) := by
    intro h
    exact hends (hci (hDS (hfarD (hfar.1 (by simp))))
      (hDS (hfarD (hfar.1 (by simp)))) h)
  have hproper : (c '' arm far) \ {c (0, far), c (1, far)} ⊆ A \ QA := by
    rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    have hxD := hfarD hx
    refine ⟨hhalfA ⟨x, hxD, rfl⟩, ?_⟩
    rw [hQA]
    rintro (⟨_, hxQ⟩ | ⟨z, hz, hzx⟩)
    · rcases (hcQ x (hDS hxD)).mp hxQ with ht | ht
      · have heq : x = (0, far) := Prod.ext ht hx.2
        exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, true_or])
      · have heq : x = (1, far) := Prod.ext ht hx.2
        exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, or_true])
    · have hz0 : z.2 = 0 := hz.2
      have hzS : z ∈ source := ⟨hz.1, by rw [hz0]; norm_num⟩
      have hzx' := hci hzS (hDS hxD) hzx
      have hxzero : x.2 = 0 := hzx' ▸ hz.2
      exact hfar0 (hx.2.symm.trans hxzero)
  exact ⟨c '' U, hhalf, hUimage, hUQA, hWimage, hendsImage, hproper⟩

/-- Construct the attaching three-edge boundary interval of either old
half-strip and prove properness of its far arm in the center-cut disk. -/
theorem exists_half_strip_attaching_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (c : P2 → E) (positive : Bool)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hhalfA : c '' halfSource positive ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' halfSource positive
    let W := c '' arm (farArmParameter positive)
    ∃ U : Set E,
      IsFinitePLBallPair P2 H (U ∪ W) ∧
      IsFinitePLBallPair ℝ U {c (0, farArmParameter positive), c (1, farArmParameter positive)} ∧
      U ⊆ QA ∧
      IsFinitePLBallPair ℝ W {c (0, farArmParameter positive), c (1, farArmParameter positive)} ∧
      c (0, farArmParameter positive) ≠ c (1, farArmParameter positive) ∧
      W \ {c (0, farArmParameter positive), c (1, farArmParameter positive)} ⊆ A \ QA := by
  cases positive with
  | false =>
      exact exists_half_strip_attaching_arc_of_bounds (-1) 0 (-1) (by norm_num)
        le_rfl (by norm_num) (by rw [pair_comm]) (by norm_num)
        c hcPL hci hcQ hhalfA hQA
  | true =>
      exact exists_half_strip_attaching_arc_of_bounds 0 1 1 (by norm_num)
        (by norm_num) le_rfl rfl one_ne_zero c hcPL hci hcQ hhalfA hQA

/-- Trim the lower half-strip from its center-cut disk, retaining the
entire far arm and the literal complementary disk and rim. -/
theorem exists_lower_half_strip_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : IsFinitePLBallPair P2 A QA) (c : P2 → E)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hhalfA : c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0)
    let W := c '' arm (-1)
    ∃ V : Set E,
      IsFinitePLBallPair ℝ V {c (0, -1), c (1, -1)} ∧
      IsFinitePLBallPair P2 (A \ (H \ W)) (W ∪ V) ∧
      H ∪ (A \ (H \ W)) = A ∧ H ∩ (A \ (H \ W)) = W ∧
      (A \ (H \ W)) ∩ QA = V := by
  obtain ⟨U, hH, hU, hUQA, hW, hends, hproper⟩ :=
    exists_half_strip_attaching_arc c false hcPL hci hcQ hhalfA hQA
  obtain ⟨V, hV, _, _, hcomp, hcover, hinter, _, hcontact⟩ :=
    hA.exists_boundary_attached_disk_complement hH hhalfA hU hUQA hW hends hproper
  exact ⟨V, hV, hcomp, hcover, hinter, hcontact⟩

/-- Trim the upper half-strip with the same whole-boundary guarantees. -/
theorem exists_upper_half_strip_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : IsFinitePLBallPair P2 A QA) (c : P2 → E)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hhalfA : c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    let W := c '' arm 1
    ∃ V : Set E,
      IsFinitePLBallPair ℝ V {c (0, 1), c (1, 1)} ∧
      IsFinitePLBallPair P2 (A \ (H \ W)) (W ∪ V) ∧
      H ∪ (A \ (H \ W)) = A ∧ H ∩ (A \ (H \ W)) = W ∧
      (A \ (H \ W)) ∩ QA = V := by
  obtain ⟨U, hH, hU, hUQA, hW, hends, hproper⟩ :=
    exists_half_strip_attaching_arc c true hcPL hci hcQ hhalfA hQA
  obtain ⟨V, hV, _, _, hcomp, hcover, hinter, _, hcontact⟩ :=
    hA.exists_boundary_attached_disk_complement hH hhalfA hU hUQA hW hends hproper
  exact ⟨V, hV, hcomp, hcover, hinter, hcontact⟩

/-- The chosen outer half-strip leaves a disk whose full rim is exactly
the old-rim portion and its far arm. The complete center arc is removed. -/
theorem half_strip_disk_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : IsFinitePLBallPair P2 A QA) (c : P2 → E) (positive : Bool)
    (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (hhalfA : c '' halfSource positive ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' halfSource positive
    let W := c '' arm (farArmParameter positive)
    let C := A \ (H \ W)
    IsFinitePLBallPair P2 C ((C ∩ Q) ∪ W) ∧ H ∪ C = A ∧ H ∩ C = W ∧
      Disjoint C (c '' arm 0) ∧
      IsFinitePLBallPair ℝ W {c (0, farArmParameter positive), c (1, farArmParameter positive)} := by
  let H := c '' halfSource positive
  let W := c '' arm (farArmParameter positive)
  let C := A \ (H \ W)
  obtain ⟨U, hH, hU, hUQA, hW, hends, hproper⟩ :=
    exists_half_strip_attaching_arc c positive hcPL hci hcQ hhalfA hQA
  obtain ⟨V, _, _, _, hcomp, hcover, hinter, _, hcontact⟩ :=
    hA.exists_boundary_attached_disk_complement hH hhalfA hU hUQA hW hends hproper
  have hnoCenter : Disjoint C (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    intro x hxC hxcenter
    apply hxC.2
    refine ⟨(image_mono (arm_zero_subset_halfSource positive)) hxcenter, ?_⟩
    exact fun hxW => Set.disjoint_left.mp (disjoint_center_far_images c hci positive) hxcenter hxW
  have hV : V = C ∩ Q := by
    rw [← hcontact, hQA]
    ext x
    constructor
    · rintro ⟨hxC, ⟨_, hxQ⟩ | hxcenter⟩
      · exact ⟨hxC, hxQ⟩
      · exact False.elim (Set.disjoint_left.mp hnoCenter hxC hxcenter)
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inl ⟨hxC.1, hxQ⟩⟩
  refine ⟨?_, hcover, hinter, hnoCenter, hW⟩
  simpa only [hV, union_comm] using hcomp

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.StripArmCharts
section
set_option maxHeartbeats 1200000
/-!
# The original interval parameters on embedded strip arms

Restrict the original strip embedding to a complete transverse arm.
Its interval chart keeps every longitudinal parameter, including both ends.
The old rim meets that arm exactly at those ends. See Dehn039, sections 3--5.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1

/-- The old strip supplies a finite PL chart of each whole arm with its
literal longitudinal parameter; the endpoints remain distinct. -/
theorem exists_embedded_strip_arm_parameter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : P2 → E) (hcPL : FinitePiecewiseAffineOn c source) (hci : InjOn c source)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    IsFinitePLBallPair ℝ (c '' arm u) {c (0, u), c (1, u)} ∧
      c (0, u) ≠ c (1, u) ∧
      ∃ p : I01 ≃ₜ (c '' arm u), p.IsFinitePL ∧
        ∀ t : I01, (p t : E) = c ((t : ℝ), u) := by
  have hsub : arm u ⊆ source := fun x hx => ⟨hx.1, hx.2.symm ▸ hu⟩
  obtain ⟨hW, q, hq, hqval⟩ := exists_arm_parameter u
  have hball : IsFinitePLBallPair ℝ (c '' arm u) {c (0, u), c (1, u)} := by
    simpa only [image_pair] using hW.image_of_subset hcPL hsub hci
  have hends : c (0, u) ≠ c (1, u) := by
    intro h
    have heq := hci (show (0, u) ∈ source from ⟨by norm_num, hu⟩)
      (show (1, u) ∈ source from ⟨by norm_num, hu⟩) h
    have h01 := congrArg Prod.fst heq
    norm_num at h01
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hcW : FinitePiecewiseAffineOn c (arm u) := by
    rw [← hKs]
    exact hcPL.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨j, hj, hjval⟩ := hcW.exists_homeomorph_image (hci.mono hsub)
  refine ⟨hball, hends, q.trans j, hq.trans hj, ?_⟩
  intro t
  exact (hjval (q t)).trans (congrArg c (hqval t))

/-- Every complete arm meets the original source rim only at its two
original ends, with equality of the literal subsets. -/
theorem embedded_strip_arm_inter_old_rim
    {E : Type*} {Q : Set E} (c : P2 → E)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (c '' arm u) ∩ Q = {c (0, u), c (1, u)} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxQ⟩
    have hxS : x ∈ source := ⟨hx.1, hx.2.symm ▸ hu⟩
    rcases (hcQ x hxS).mp hxQ with h0 | h1
    · exact Or.inl (congrArg c (Prod.ext h0 hx.2))
    · exact Or.inr (congrArg c (Prod.ext h1 hx.2))
  · rintro (rfl | rfl)
    · exact ⟨⟨(0, u), ⟨by norm_num, rfl⟩, rfl⟩,
        (hcQ (0, u) ⟨by norm_num, hu⟩).mpr (Or.inl rfl)⟩
    · exact ⟨⟨(1, u), ⟨by norm_num, rfl⟩, rfl⟩,
        (hcQ (1, u) ⟨by norm_num, hu⟩).mpr (Or.inr rfl)⟩

/-- After trimming an outer disk, its retained portion of the original
rim is the complementary PL interval to the whole attachment arm. -/
theorem outer_disk_old_rim_is_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A Q W : Set E} {a b : E}
    (hA : IsFinitePLBallPair P2 A ((A ∩ Q) ∪ W))
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hab : a ≠ b)
    (hWQ : W ∩ Q = {a, b}) :
    IsFinitePLBallPair ℝ (A ∩ Q) {a, b} := by
  obtain ⟨V, hV, hcover, hinter⟩ :=
    hA.exists_boundary_arc_complement hW subset_union_right hab
  have hVA : V ⊆ A := (subset_union_right.trans hcover.subset).trans hA.1
  have hVeq : V = A ∩ Q := by
    apply Subset.antisymm
    · intro x hxV
      rcases hcover.subset (Or.inr hxV) with hxQ | hxW
      · exact hxQ
      · exact ⟨hVA hxV, (hWQ.symm.subset (hinter.subset ⟨hxW, hxV⟩)).2⟩
    · intro x hxQ
      rcases hcover.symm.subset (Or.inl hxQ) with hxW | hxV
      · exact (hinter.symm.subset (hWQ.subset ⟨hxW, hxQ.2⟩)).2
      · exact hxV
  exact hVeq ▸ hV

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedAttachmentTraversal
section
set_option maxHeartbeats 1200000
/-!
# Marked path traversals through an actual interval attachment

Lift the original marked source paths through the actual disk identifications.
Their concatenation lies in the retained marked rim interval, so every ordered
chart of that interval gives a homotopic path inside the target mark.
See Dehn039, sections 6--7, and Hatcher, section 3.1, printed pp. 56--57.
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
local notation "T" => (TR ∪ TL : Set P2)

/-- Restrict a map continuous on its disk to the actual preimage of the mark. -/
def markedTargetMap {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {D : Set Y} {Z : Set X} {g : Y → X} (hg : ContinuousOn g D) :
    C((D ∩ g ⁻¹' Z : Set Y), Z) where
  toFun x := ⟨g x, x.property.2⟩
  continuous_toFun := (hg.comp_continuous continuous_subtype_val
    (fun x ↦ x.property.1)).subtype_mk _

/-- Lift one original marked source path through its actual source copy.
Only the source path is restricted to the mark; no target embedding is needed. -/
def markedSourcePath
    {E Y X : Type*} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace X]
    {S : Set E} {R D : Set Y} {Z : Set X} {f : E → X} {g : Y → X}
    (H : S ≃ₜ R) (hRD : R ⊆ D) (hkeep : ∀ x : S, g (H x) = f x)
    {a b : S} (p : Path a b) (hmark : ∀ t : I01, f (p t) ∈ Z)
    {x y : (D ∩ g ⁻¹' Z : Set Y)} (hx : (x : Y) = H a) (hy : (y : Y) = H b) :
    Path x y where
  toFun t := ⟨H (p t), hRD (H (p t)).property, by
    change g (H (p t)) ∈ Z
    rw [hkeep]
    exact hmark t⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp H.continuous).comp p.continuous).subtype_mk _
  source' := Subtype.ext (by simpa only [p.source] using hx.symm)
  target' := Subtype.ext (by simpa only [p.target] using hy.symm)

/-- The ordered path of a chart, taking its values in the interval itself. -/
def intervalChartSubtypePath {Y : Type*} [TopologicalSpace Y] (q : I01 ≃ₜ Y) :
    Path (q i0) (q i1) where
  toFun := q
  continuous_toFun := q.continuous
  source' := rfl
  target' := rfl

/-- Any marked-rim traversal has the same marked homotopy class as an ordered
interval chart with the same endpoints. The casts retain the original endpoints. -/
theorem marked_interval_chart_homotopic
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {D : Set Y} {Z : Set X} {g : Y → X} (hg : ContinuousOn g D)
    (q : I01 ≃ₜ (D ∩ g ⁻¹' Z : Set Y)) {x y : (D ∩ g ⁻¹' Z : Set Y)}
    (hx : q i0 = x) (hy : q i1 = y) (P : Path x y) :
    (((intervalChartSubtypePath q).cast hx.symm hy.symm).map
      (markedTargetMap hg).continuous).Homotopic
        (P.map (markedTargetMap hg).continuous) :=
  (homotopic_of_interval_chart q
    ((intervalChartSubtypePath q).cast hx.symm hy.symm) P).map (markedTargetMap hg)

/-- Construct the three-part retained-rim traversal of an actual attachment.
The marked rim is proved to be a finite PL interval from the outgoing arm;
the marked chart homotopy is then constructed in that interval. -/
theorem exists_marked_attachment_traversal
    {E0 E1 X : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    [TopologicalSpace X] {S0 : Set E0} {S1 : Set E1} {Z : Set X}
    {f0 : E0 → X} {f1 : E1 → X} {g : P2 → X}
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (hg : ContinuousOn g T)
    (hkeep0 : ∀ x : S0, g (n0 x) = f0 x)
    (hkeep1 : ∀ x : S1, g (n1 x) = f1 x)
    {a0 b0 : S0} {a1 b1 u v : S1}
    (hseam0 : (n1 a1 : P2) = n0 a0) (hseam1 : (n0 b0 : P2) = n1 b1)
    (α : Path u a1) (β : Path a0 b0) (γ : Path b1 v)
    (hα : ∀ t : I01, f1 (α t) ∈ Z)
    (hβ : ∀ t : I01, f0 (β t) ∈ Z)
    (hγ : ∀ t : I01, f1 (γ t) ∈ Z)
    {V : Set P2}
    (hball : IsFinitePLBallPair P2 T ((T ∩ g ⁻¹' Z) ∪ V))
    (hV : IsFinitePLBallPair ℝ V {(n1 u : P2), (n1 v : P2)})
    (hends : (n1 u : P2) ≠ n1 v)
    (hcontact : V ∩ g ⁻¹' Z = {(n1 u : P2), (n1 v : P2)}) :
    let B := T ∩ g ⁻¹' Z
    let G := markedTargetMap (Z := Z) hg
    IsFinitePLBallPair ℝ B {(n1 u : P2), (n1 v : P2)} ∧
    ∃ (uB aB bB vB : B) (αB : Path uB aB) (βB : Path aB bB) (γB : Path bB vB)
      (P : Path uB vB),
      (uB : P2) = n1 u ∧ (aB : P2) = n0 a0 ∧
      (bB : P2) = n0 b0 ∧ (vB : P2) = n1 v ∧
      (∀ t : I01, (αB t : P2) = n1 (α t)) ∧
      (∀ t : I01, (βB t : P2) = n0 (β t)) ∧
      (∀ t : I01, (γB t : P2) = n1 (γ t)) ∧
      P = (αB.trans βB).trans γB ∧
      (∀ t : I01, (αB.map G.continuous t : X) = f1 (α t)) ∧
      (∀ t : I01, (βB.map G.continuous t : X) = f0 (β t)) ∧
      (∀ t : I01, (γB.map G.continuous t : X) = f1 (γ t)) ∧
      P.map G.continuous =
        ((αB.map G.continuous).trans (βB.map G.continuous)).trans
          (γB.map G.continuous) ∧
      ∀ (q : I01 ≃ₜ B) (hq0 : q i0 = uB) (hq1 : q i1 = vB),
        (((intervalChartSubtypePath q).cast hq0.symm hq1.symm).map G.continuous).Homotopic
          (((αB.map G.continuous).trans (βB.map G.continuous)).trans
            (γB.map G.continuous)) := by
  let B := T ∩ g ⁻¹' Z
  have hB : IsFinitePLBallPair ℝ B {(n1 u : P2), (n1 v : P2)} :=
    PolygonalCrossingResolution.outer_disk_old_rim_is_interval hball hV hends hcontact
  have hu : g (n1 u) ∈ Z := by
    rw [hkeep1]
    simpa only [α.source] using hα i0
  have ha : g (n0 a0) ∈ Z := by
    rw [hkeep0]
    simpa only [β.source] using hβ i0
  have hb : g (n0 b0) ∈ Z := by
    rw [hkeep0]
    simpa only [β.target] using hβ i1
  have hv : g (n1 v) ∈ Z := by
    rw [hkeep1]
    simpa only [γ.target] using hγ i1
  let uB : B := ⟨n1 u, Or.inr (n1 u).property, hu⟩
  let aB : B := ⟨n0 a0, Or.inl (n0 a0).property, ha⟩
  let bB : B := ⟨n0 b0, Or.inl (n0 b0).property, hb⟩
  let vB : B := ⟨n1 v, Or.inr (n1 v).property, hv⟩
  let αB : Path uB aB :=
    markedSourcePath n1 subset_union_right hkeep1 α hα rfl hseam0.symm
  let βB : Path aB bB :=
    markedSourcePath n0 subset_union_left hkeep0 β hβ rfl rfl
  let γB : Path bB vB :=
    markedSourcePath n1 subset_union_right hkeep1 γ hγ hseam1 rfl
  let P := (αB.trans βB).trans γB
  let G := markedTargetMap (Z := Z) hg
  have hmap : P.map G.continuous =
      ((αB.map G.continuous).trans (βB.map G.continuous)).trans
        (γB.map G.continuous) := by simp only [P, Path.map_trans]
  refine ⟨hB, uB, aB, bB, vB, αB, βB, γB, P,
    rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
    ?_, ?_, ?_, hmap, ?_⟩
  · intro t
    exact hkeep1 (α t)
  · intro t
    exact hkeep0 (β t)
  · intro t
    exact hkeep1 (γ t)
  · intro q hq0 hq1
    rw [← hmap]
    exact marked_interval_chart_homotopic hg q hq0 hq1 P

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Mathlib.TubeArmOrientation
section
set_option maxHeartbeats 1200000
/-!
# Orienting the tube by its actual middle-facing source arms

The two signs obtained by cutting the original source disk determine a
transverse square symmetry. Precomposing the old tube with this symmetry
places the two outer arms at the upper corners and the two middle arms at
the lower corners, while preserving the longitudinal coordinate and the
entire tube. See Dehn039, section 3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The old tube coordinates expressed in the orientation selected by
the two middle-facing source arms. -/
noncomputable def tubeArmOrientation (s0 s1 : Bool) : C3 →ᴬ[ℝ] C3 :=
  let xy := ContinuousLinearMap.fst ℝ P2 ℝ
  let x := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp xy).toContinuousAffineMap
  let y := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp xy).toContinuousAffineMap
  let t := (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap
  if s0 then
    if s1 then ((-y).prod x).prod t else (x.prod (-y)).prod t
  else
    if s1 then ((-x).prod y).prod t else (y.prod (-x)).prod t

/-- The orientation never changes the old longitudinal parameter. -/
theorem tubeArmOrientation_longitudinal (s0 s1 : Bool) (z : C3) :
    (tubeArmOrientation s0 s1 z).2 = z.2 := by
  cases s0 <;> cases s1 <;> rfl

/-- The inverse is another one of the four explicitly selected symmetries. -/
theorem tubeArmOrientation_inverse (s0 s1 : Bool) (z : C3) :
    tubeArmOrientation s0 s1 (tubeArmOrientation (!s1) (!s0) z) = z := by
  cases s0 <;> cases s1 <;> simp [tubeArmOrientation]

theorem tubeArmOrientation_injective (s0 s1 : Bool) :
    Function.Injective (tubeArmOrientation s0 s1) := by
  intro x y h
  have h' := congrArg (tubeArmOrientation (!s1) (!s0)) h
  have hx := tubeArmOrientation_inverse (!s1) (!s0) x
  have hy := tubeArmOrientation_inverse (!s1) (!s0) y
  simp only [Bool.not_not] at hx hy
  exact hx.symm.trans (h'.trans hy)

/-- Both directions of membership in the entire closed tube are preserved. -/
theorem tubeArmOrientation_mem_tube (s0 s1 : Bool) (z : C3) :
    tubeArmOrientation s0 s1 z ∈ tube ↔ z ∈ tube := by
  rcases z with ⟨⟨x, y⟩, t⟩
  cases s0 <;> cases s1 <;>
    simp [tubeArmOrientation, tube, Prod.le_def, neg_le, and_comm, and_left_comm, and_assoc]

/-- Reorientation preserves the entire old tube image. -/
theorem tubeArmOrientation_image (s0 s1 : Bool) :
    tubeArmOrientation s0 s1 '' tube = tube := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (tubeArmOrientation_mem_tube s0 s1 z).mpr hz
  · intro z hz
    exact ⟨tubeArmOrientation (!s1) (!s0) z,
      (tubeArmOrientation_mem_tube (!s1) (!s0) z).mpr hz,
      tubeArmOrientation_inverse s0 s1 z⟩

/-- The selected symmetry is a homeomorphism of the same whole tube. -/
noncomputable def tubeArmHomeomorph (s0 s1 : Bool) : tube ≃ₜ tube where
  toFun z := ⟨tubeArmOrientation s0 s1 z,
    (tubeArmOrientation_mem_tube s0 s1 z).mpr z.property⟩
  invFun z := ⟨tubeArmOrientation (!s1) (!s0) z,
    (tubeArmOrientation_mem_tube (!s1) (!s0) z).mpr z.property⟩
  left_inv z := by
    apply Subtype.ext
    have h := tubeArmOrientation_inverse (!s1) (!s0) (z : C3)
    simpa only [Bool.not_not] using h
  right_inv z := Subtype.ext (tubeArmOrientation_inverse s0 s1 z)
  continuous_toFun := ((tubeArmOrientation s0 s1).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((tubeArmOrientation (!s1) (!s0)).continuous.comp continuous_subtype_val).subtype_mk _

/-- Reorientation retains an actual embedding of the whole closed tube. -/
theorem reoriented_tube_embedding {X : Type*} [TopologicalSpace X]
    (τ : C3 → X) (hτ : Topology.IsEmbedding (fun z : tube => τ z)) (s0 s1 : Bool) :
    Topology.IsEmbedding (fun z : tube => (τ ∘ tubeArmOrientation s0 s1) z) :=
  hτ.comp (tubeArmHomeomorph s0 s1).isEmbedding

/-- The original chartwise PL tube map remains chartwise PL after the
constructed affine change of transverse coordinates. -/
theorem reoriented_tube_polyhedralPL
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    {τ : C3 → X} (hτ : PolyhedralPLInCharts e τ tube) (s0 s1 : Bool) :
    PolyhedralPLInCharts e (τ ∘ tubeArmOrientation s0 s1) tube := by
  have hbox := ((isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num)).prod
    (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))).prod
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hbox
  have hPL : FinitePiecewiseAffineOn (tubeArmOrientation s0 s1) K.space :=
    ⟨K, hK, rfl, K.affineOnFaces_affine (tubeArmOrientation s0 s1)⟩
  have hmaps : MapsTo (tubeArmOrientation s0 s1) K.space tube := fun z hz =>
    (tubeArmOrientation_mem_tube s0 s1 z).mpr (hKs.subset hz)
  simpa only [hKs, tube] using hτ.comp_finitePiecewiseAffineOn K hK hPL hmaps

/-- The four whole arm coordinates, not only their end points, are fixed
by the signs selected in the original source decomposition. -/
theorem tubeArmOrientation_corners (s0 s1 : Bool) (t : ℝ) :
    tubeArmOrientation s0 s1 ((-1, 1), t) =
      ((farArmParameter (!s0), farArmParameter (!s0)), t) ∧
    tubeArmOrientation s0 s1 ((-1, -1), t) =
      ((farArmParameter s1, -farArmParameter s1), t) ∧
    tubeArmOrientation s0 s1 ((1, -1), t) =
      ((farArmParameter s0, farArmParameter s0), t) ∧
    tubeArmOrientation s0 s1 ((1, 1), t) =
      ((farArmParameter (!s1), -farArmParameter (!s1)), t) := by
  cases s0 <;> cases s1 <;> norm_num [tubeArmOrientation, farArmParameter]

/-- Precomposition keeps the exact old tube image in any target. -/
theorem reoriented_tube_image {X : Type*} (τ : C3 → X) (s0 s1 : Bool) :
    (τ ∘ tubeArmOrientation s0 s1) '' tube = τ '' tube := by
  rw [image_comp, tubeArmOrientation_image]

/-- The actual two old sheet formulas give all four arm equations needed
by the upper and alternate attachment chains after reorientation. -/
theorem reoriented_tube_old_arm_equations
    {E X : Type*} (f : E → X) (c0 c1 : P2 → E) (τ : C3 → X)
    (h0 : ∀ p ∈ source, f (c0 p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c1 p) = τ ((p.2, -p.2), p.1))
    (s0 s1 : Bool) (t : Icc (0 : ℝ) 1) :
    f (c0 (t, farArmParameter (!s0))) = (τ ∘ tubeArmOrientation s0 s1) ((-1, 1), t) ∧
    f (c1 (t, farArmParameter s1)) = (τ ∘ tubeArmOrientation s0 s1) ((-1, -1), t) ∧
    f (c0 (t, farArmParameter s0)) = (τ ∘ tubeArmOrientation s0 s1) ((1, -1), t) ∧
    f (c1 (t, farArmParameter (!s1))) = (τ ∘ tubeArmOrientation s0 s1) ((1, 1), t) := by
  have hmem (s : Bool) : ((t : ℝ), farArmParameter s) ∈ source :=
    arm_far_subset_source s ⟨t.property, rfl⟩
  obtain ⟨hA, hL, hR, hC⟩ := tubeArmOrientation_corners s0 s1 (t : ℝ)
  dsimp only [Function.comp_apply]
  rw [hA, hL, hR, hC]
  exact ⟨h0 _ (hmem (!s0)), h1 _ (hmem s1), h0 _ (hmem s0), h1 _ (hmem (!s1))⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ResolutionStripBoundary
section
set_option maxHeartbeats 1200000
/-!
# Exact frontier preimages of the polygonal replacement strips

The old tube's longitudinal frontier condition determines the entire
frontier preimage of every replacement strip: it consists precisely of
the two closed end edges. The incoming and outgoing arms meet this set
only at their original endpoints. See Dehn039, sections 2 and 5--6.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- Both complete longitudinal end edges of a replacement strip. -/
def stripEnds : Set P2 := ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1

theorem stripEnds_subset_source : stripEnds ⊆ source := by
  rintro x ⟨hx, hu⟩
  rcases hx with hx | hx
  · exact ⟨by rw [hx]; norm_num, hu⟩
  · exact ⟨by rw [hx]; norm_num, hu⟩

/-- The full source rim consists of its two end edges and both whole arms. -/
theorem stripRim_eq_ends_union_arms : stripRim = (stripEnds ∪ arm (-1)) ∪ arm 1 := by
  ext x
  simp only [stripRim, stripEnds, arm, mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff]
  tauto

theorem resolutionMap_mapsTo_tube {b : ℝ} (hb : b ≤ 1) (alternatePair positive : Bool) :
    MapsTo (resolutionMap b alternatePair positive) source tube := by
  cases alternatePair
  · exact (mapsTo_tube hb positive).1
  · exact (mapsTo_tube hb positive).2

theorem resolutionMap_longitudinal (b : ℝ) (alternatePair positive : Bool) (p : P2) :
    (resolutionMap b alternatePair positive p).2 = p.1 := by
  cases alternatePair <;> rfl

/-- The original longitudinal frontier condition is unchanged by the
source-determined affine tube orientation. -/
theorem reoriented_tube_frontier_iff
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ tube, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    (s0 s1 : Bool) (z : C3) (hz : z ∈ tube) :
    (τ ∘ tubeArmOrientation s0 s1) z ∈ F ↔ z.2 = 0 ∨ z.2 = 1 := by
  have h := hτF _ ((tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
  rwa [tubeArmOrientation_longitudinal] at h

/-- Every point on either whole endpoint square stays in the original mark. -/
theorem reoriented_tube_marked_ends
    {X : Type*} {Fmark : Set X} (τ : C3 → X)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    (s0 s1 : Bool) (z : C3) (hz : z ∈ tube) (ht : z.2 = 0 ∨ z.2 = 1) :
    (τ ∘ tubeArmOrientation s0 s1) z ∈ Fmark := by
  apply hτmark _ ((tubeArmOrientation_mem_tube s0 s1 z).mpr hz)
  simpa only [tubeArmOrientation_longitudinal] using ht

/-- The actual replacement map has exactly its two full end edges over
the target frontier, including all four corner points. -/
theorem resolution_strip_frontier_preimage
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ tube, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    {b : ℝ} (hb : b ≤ 1) (alternatePair positive : Bool) :
    source ∩ (τ ∘ resolutionMap b alternatePair positive) ⁻¹' F = stripEnds := by
  ext p
  constructor
  · rintro ⟨hp, hF⟩
    have ht := (hτF _ (resolutionMap_mapsTo_tube hb alternatePair positive hp)).mp hF
    rw [resolutionMap_longitudinal] at ht
    exact ⟨ht, hp.2⟩
  · intro hp
    have hpS := stripEnds_subset_source hp
    refine ⟨hpS, (hτF _ (resolutionMap_mapsTo_tube hb alternatePair positive hpS)).mpr ?_⟩
    simpa only [resolutionMap_longitudinal, mem_insert_iff, mem_singleton_iff] using hp.1

/-- Every point of those two end edges, not merely their endpoints,
maps to the original marked target set. -/
theorem resolution_strip_ends_in_mark
    {X : Type*} {Fmark : Set X} (τ : C3 → X)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    {b : ℝ} (hb : b ≤ 1) (alternatePair positive : Bool) :
    MapsTo (τ ∘ resolutionMap b alternatePair positive) stripEnds Fmark := by
  intro p hp
  apply hτmark _ (resolutionMap_mapsTo_tube hb alternatePair positive (stripEnds_subset_source hp))
  simpa only [resolutionMap_longitudinal, mem_insert_iff, mem_singleton_iff] using hp.1

/-- Each whole arm meets the target frontier at exactly its two original
endpoints, as required by the next marked interval attachment. -/
theorem resolution_strip_arm_frontier_inter
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ tube, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    {b u : ℝ} (hb : b ≤ 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (alternatePair positive : Bool) :
    arm u ∩ (τ ∘ resolutionMap b alternatePair positive) ⁻¹' F = {(0, u), (1, u)} := by
  have hQ (x : P2) (hx : x ∈ source) :
      id x ∈ (τ ∘ resolutionMap b alternatePair positive) ⁻¹' F ↔ x.1 = 0 ∨ x.1 = 1 := by
    have h := hτF _ (resolutionMap_mapsTo_tube hb alternatePair positive hx)
    simpa only [resolutionMap_longitudinal, mem_preimage, id_eq, Function.comp_apply] using h
  simpa only [id_eq, image_id'] using embedded_strip_arm_inter_old_rim id hQ u hu

/-- The original disk frontier condition restricts to every retained source piece. -/
theorem retained_piece_frontier_preimage
    {E X : Type*} {S Q A : Set E} {F : Set X} (f : E → X)
    (hf : ∀ x ∈ S, f x ∈ F ↔ x ∈ Q) (hAS : A ⊆ S) :
    A ∩ f ⁻¹' F = A ∩ Q := by
  ext x
  exact and_congr_right fun hx ↦ hf x (hAS hx)

/-- A whole original strip arm meets the target frontier only at its two endpoints. -/
theorem original_strip_arm_frontier_inter
    {E X : Type*} {S Q : Set E} {F : Set X} (f : E → X) (c : P2 → E)
    (hf : ∀ x ∈ S, f x ∈ F ↔ x ∈ Q) (hcS : MapsTo c source S)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (c '' arm u) ∩ f ⁻¹' F = {c (0, u), c (1, u)} := by
  apply embedded_strip_arm_inter_old_rim c _ u hu
  intro x hx
  exact (hf (c x) (hcS hx)).trans (hcQ x hx)

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end
