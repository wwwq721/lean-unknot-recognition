-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Path
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL036
import MyMathProject.TopologyPilot.HKPL054
import MyMathProject.TopologyPilot.HKPL056
import MyMathProject.TopologyPilot.HKPL059
import MyMathProject.TopologyPilot.HKPL061
import MyMathProject.TopologyPilot.HKPL062

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SinglePeriodReflectionAnnulus
section
set_option maxHeartbeats 1200000
/-!
# Resolving annuli from the original single-period reflection tube

The actual doubled formula is derived from the original mapping-torus
fiber law. Thus the annulus construction requires no doubled tube or
replacement-annulus hypothesis. Both whole boundary curves and the
entire frontier retain their original-tube interpretation.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

/-- The reflection resolution on the literal square annulus, produced
directly from one original fundamental tube and its end identification. -/
theorem exists_single_period_reflection_resolving_annulus
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : PolyhedralPLInCharts e τ (singleReflectionTube L d))
    (hfib : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    ∃ (a : AddCircle (4 * L) × Icc (-d) d → X)
      (E : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d)
      (g : (ℝ × ℝ) → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : squareAnnulus L d => g x) ∧
      PolyhedralPLInCharts e g (squareAnnulus L d) ∧
      (∀ p, (E p : ℝ × ℝ) = annulusMap L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : AddCircle (4 * L)), u) =
          if s ≤ 2 * L then τ ((u, max |(u : ℝ)| b), s)
          else τ ((u, -max |(u : ℝ)| b), s - 2 * L)) ∧
      g '' squareAnnulus L d =
        doubledReflectionTubeMap L τ '' (strip b true '' rectangle (4 * L) d) ∧
      g '' squareAnnulus L d ⊆ τ '' singleReflectionTube L d ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) =
          (if s ≤ 2 * L then τ ((-d, d), s) else τ ((-d, -d), s - 2 * L)) ∧
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), d)) =
          (if s ≤ 2 * L then τ ((d, d), s) else τ ((d, -d), s - 2 * L))) ∧
      squareAnnulus L d ∩ g ⁻¹' (τ '' singleReflectionTubeSide L d) =
        frontier (squareAnnulus L d) := by
  obtain ⟨hPL, _, _, hdoublefib, himage, hside⟩ :=
    doubledReflectionTubeMap_spec hcompat (by linarith) hd τ hτ hfib
  obtain ⟨a, E, g, haemb, hgemb, hgPL, hE, hgE, hperiod, hgimage, hcurves, _, _, hfront⟩ :=
    exists_reflection_resolving_annulus e hcompat hd hwidth hb hbd
      (doubledReflectionTubeMap L τ) hPL hdoublefib
  refine ⟨a, E, g, haemb, hgemb, hgPL, hE, hgE, ?_, hgimage, ?_, ?_, ?_⟩
  · intro s hs u
    simpa only [doubledReflectionTubeMap, reflectionSecondHalf] using hperiod s hs u
  · rw [hgimage, ← himage]
    apply image_mono
    rintro _ ⟨p, hp, rfl⟩
    change ((p.2 ∈ Icc (-d) d) ∧ max |p.2| b ∈ Icc (-d) d) ∧ p.1 ∈ Icc 0 (4 * L)
    exact ⟨⟨hp.2, ⟨by linarith [le_max_right |p.2| b],
      max_le (abs_le.mpr hp.2) hbd.le⟩⟩, hp.1⟩
  · intro s hs
    simpa only [doubledReflectionTubeMap, reflectionSecondHalf] using hcurves s hs
  · simpa only [hside] using hfront

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusShear
section
set_option maxHeartbeats 1200000
/-!
# A finite PL half-period shear of the source annulus

Translate the negative-depth boundary by half a period and fix the
positive-depth boundary, interpolating by an affine map on the unwrapped
strip. This aligns the whole boundary curves of a reflection resolution
with the original two-period source annulus. See Dehn022, section 10.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_square_annulus_half_period_shear {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ c : squareAnnulus L d ≃ₜ squareAnnulus L d,
      c.IsFinitePL ∧ c.symm.IsFinitePL ∧
      (∀ p, depth L (c p) = depth L p) ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          annulus_period_point_mem hd hwidth _ u⟩ : P2) =
          annulusMap L (by linarith)
            (((s + (L - (L / d) * u) : ℝ) : AddCircle (4 * L)), u) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  let shift : ℝ → ℝ := fun u ↦ L - (L / d) * u
  let A : P2 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap +
      (ContinuousAffineMap.const ℝ P2 L -
        (L / d) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hA (x : P2) : A x = (x.1 + shift x.2, x.2) := rfl
  have hshift {u : ℝ} (hu : u ∈ Icc (-d) d) : 0 ≤ shift u ∧ shift u ≤ 2 * L := by
    have hpos : 0 ≤ L / d := (div_pos hL hd).le
    have hlo := mul_le_mul_of_nonneg_left hu.1 hpos
    have hhi := mul_le_mul_of_nonneg_left hu.2 hpos
    rw [mul_neg, div_mul_cancel₀ _ hd.ne'] at hlo
    rw [div_mul_cancel₀ _ hd.ne'] at hhi
    dsimp [shift]
    constructor <;> linarith
  have hmaps : MapsTo A (rectangle (4 * L) d)
      (Icc (4 * L - 4 * L) (4 * L + 4 * L) ×ˢ Icc (-d) d) := by
    intro x hx
    rw [hA]
    exact ⟨⟨by dsimp; linarith [hx.1.1, (hshift hx.2).1],
      by dsimp; linarith [hx.1.2, (hshift hx.2).2]⟩, hx.2⟩
  have hAPL : FinitePiecewiseAffineOn A (rectangle (4 * L) d) := by
    obtain ⟨K, hK, hKs, _⟩ := finitePiecewiseAffineOn_wrappedStripMap hd hwidth
    exact ⟨K, hK, hKs, K.affineOnFaces_affine A⟩
  let phi : P2 → P2 := fun x ↦
    annulusMap L hL (((x.1 + shift x.2 : ℝ) : AddCircle (4 * L)), x.2)
  have hphi : FinitePiecewiseAffineOn phi (rectangle (4 * L) d) :=
    (finitePiecewiseAffineOn_annulusMap_twoPeriods hL hd hwidth
      (c := 4 * L) (AddCircle.coe_period _)).comp hAPL hmaps
  have hfib : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      phi x = phi y ↔ x.2 = y.2 ∧
        (x.1 : AddCircle (4 * L)) = (y.1 : AddCircle (4 * L)) := by
    intro x hx y hy
    constructor
    · intro h
      have heq := injective_annulusMap hL hwidth
        (a₁ := (((x.1 + shift x.2 : ℝ) : AddCircle (4 * L)), ⟨x.2, hx.2⟩))
        (a₂ := (((y.1 + shift y.2 : ℝ) : AddCircle (4 * L)), ⟨y.2, hy.2⟩)) h
      have hu : x.2 = y.2 := congrArg (fun z ↦ (z.2 : ℝ)) heq
      have hs := congrArg Prod.fst heq
      change ((x.1 + shift x.2 : ℝ) : AddCircle (4 * L)) =
        ((y.1 + shift y.2 : ℝ) : AddCircle (4 * L)) at hs
      simp only [hu, AddCircle.coe_add] at hs
      exact ⟨hu, add_right_cancel hs⟩
    · rintro ⟨hu, hs⟩
      dsimp [phi]
      simp only [hu, hs]
  have himage : phi '' rectangle (4 * L) d = squareAnnulus L d := by
    apply Subset.antisymm
    · rintro p ⟨x, hx, rfl⟩
      exact annulus_period_point_mem hd hwidth _ ⟨x.2, hx.2⟩
    · intro p hp
      obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth ⟨p, hp⟩
      let u := depth L p
      have hu : u ∈ Icc (-d) d := mem_squareAnnulus_iff_depth.mp hp
      let v : ℝ := AddCircle.equivIco (4 * L) 0
        ((s : AddCircle (4 * L)) - (shift u : AddCircle (4 * L)))
      have hv : v ∈ Icc 0 (4 * L) :=
        ⟨(AddCircle.equivIco (4 * L) 0 _).property.1,
          by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0
            ((s : AddCircle (4 * L)) - (shift u : AddCircle (4 * L)))).property.2.le⟩
      have hvcoe : (v : AddCircle (4 * L)) =
          (s : AddCircle (4 * L)) - (shift u : AddCircle (4 * L)) :=
        AddCircle.coe_equivIco
      refine ⟨(v, u), ⟨hv, hu⟩, ?_⟩
      change annulusMap L hL ((((v + shift u : ℝ) : AddCircle (4 * L))), u) = p
      rw [AddCircle.coe_add, hvcoe, sub_add_cancel]
      exact hsp.symm
  obtain ⟨b, hb, _hbi, hperiod, hpoint⟩ :=
    exists_finitePL_annulus_of_periodic_strip hd hwidth phi hphi hfib
  let c := b.trans (Homeomorph.setCongr himage)
  have hc : c.IsFinitePL := by
    obtain ⟨g, hg, hgval⟩ := hb
    exact ⟨g, hg, hgval⟩
  refine ⟨c, hc, hc.symm, ?_, hperiod⟩
  intro p
  obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
  change depth L (b p) = depth L p
  rw [hpoint p s hs hsp]
  exact depth_annulusMap hL
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (abs_le.mpr (mem_squareAnnulus_iff_depth.mp p.property)) (by norm_num)) hwidth) _

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.ReflectionBoundaryValues
section
set_option maxHeartbeats 1200000
/-!
# Whole boundary values after the reflection shear

The half-period shift on the negative boundary aligns the resolving
annulus with the original diagonal source sheets, including both period
seams. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

theorem reflection_annulus_shifted_negative_boundary
    {X : Type*} {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (τ : ((ℝ × ℝ) × ℝ) → X) (g : (ℝ × ℝ) → X)
    (hend : τ ((-d, d), 2 * L) = τ ((-d, -d), 0))
    (hcurve : ∀ s ∈ Icc 0 (4 * L),
      g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) =
        if s ≤ 2 * L then τ ((-d, d), s) else τ ((-d, -d), s - 2 * L)) :
    ∀ s ∈ Icc 0 (4 * L),
      g (annulusMap L (by linarith) (((s + 2 * L : ℝ) : AddCircle (4 * L)), -d)) =
        if s ≤ 2 * L then τ ((-d, -d), s) else τ ((-d, d), s - 2 * L) := by
  intro s hs
  have hL : 0 < L := by linarith
  by_cases hle : s ≤ 2 * L
  · rw [if_pos hle, hcurve (s + 2 * L) ⟨by linarith [hs.1], by linarith⟩]
    by_cases hz : s = 0
    · subst s
      simpa only [zero_add, if_pos le_rfl] using hend
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hz)
      rw [if_neg (by linarith), add_sub_cancel_right]
  · have ht : s - 2 * L ∈ Icc 0 (4 * L) := ⟨by linarith, by linarith [hs.2]⟩
    have hcoe : ((s + 2 * L : ℝ) : AddCircle (4 * L)) =
        ((s - 2 * L : ℝ) : AddCircle (4 * L)) := by
      have hreal : s + 2 * L = (s - 2 * L) + 4 * L := by ring
      rw [hreal, AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [hcoe, hcurve _ ht, if_neg hle, if_pos (by linarith [hs.2])]

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.BoundaryMatchedReflectionAnnulus
section
set_option maxHeartbeats 1200000
/-!
# Reflection resolution with the original whole boundary parametrization

Construct the resolving annulus and precompose by the finite PL shear.
Both boundary curves then agree pointwise with the original diagonal
sheets of the single-period tube. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

theorem exists_boundary_matched_reflection_annulus
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : PolyhedralPLInCharts e τ (singleReflectionTube L d))
    (hfib : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    ∃ g : (ℝ × ℝ) → X,
      PolyhedralPLInCharts e g (squareAnnulus L d) ∧
      Topology.IsEmbedding (fun p : squareAnnulus L d ↦ g p) ∧
      g '' squareAnnulus L d ⊆ τ '' singleReflectionTube L d ∧
      (∀ s ∈ Icc 0 (4 * L),
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) =
          (if s ≤ 2 * L then τ ((-d, -d), s) else τ ((-d, d), s - 2 * L)) ∧
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), d)) =
          (if s ≤ 2 * L then τ ((d, d), s) else τ ((d, -d), s - 2 * L))) ∧
      squareAnnulus L d ∩ g ⁻¹' (τ '' singleReflectionTubeSide L d) =
        frontier (squareAnnulus L d) := by
  have hL : 0 < L := by linarith
  obtain ⟨a, E, g, _, hgemb, hgPL, _, _, _, _, hgimage, hcurves, hfront⟩ :=
    exists_single_period_reflection_resolving_annulus e hcompat hd hwidth hb hbd τ hτ hfib
  obtain ⟨c, hc, _, hcdepth, hcperiod⟩ := exists_square_annulus_half_period_shear hd hwidth
  obtain ⟨q, hq, hqval⟩ := hc
  have hqmap : MapsTo q (squareAnnulus L d) (squareAnnulus L d) := by
    intro x hx
    rw [← hqval ⟨x, hx⟩]
    exact (c ⟨x, hx⟩).property
  have hqimage : q '' squareAnnulus L d = squareAnnulus L d := by
    apply Subset.antisymm hqmap.image_subset
    intro x hx
    refine ⟨c.symm ⟨x, hx⟩, (c.symm ⟨x, hx⟩).property, ?_⟩
    rw [← hqval, c.apply_symm_apply]
  have hqdepth {x : ℝ × ℝ} (hx : x ∈ squareAnnulus L d) :
      depth L (q x) = depth L x := by
    rw [← hqval ⟨x, hx⟩]
    exact hcdepth ⟨x, hx⟩
  obtain ⟨K, hK, hKs⟩ := exists_finite_square_annulus_complex hd hwidth
  have hPL : PolyhedralPLInCharts e (g ∘ q) (squareAnnulus L d) := by
    rw [← hKs]
    exact hgPL.comp_finitePiecewiseAffineOn K hK (hKs.symm ▸ hq) (hKs.symm ▸ hqmap)
  have hemb : Topology.IsEmbedding (fun p : squareAnnulus L d ↦ g (q p)) := by
    have heq : (fun p : squareAnnulus L d ↦ g (q p)) =
        (fun p : squareAnnulus L d ↦ g p) ∘ c := by
      funext p
      rw [Function.comp_apply, hqval]
    rw [heq]
    exact hgemb.comp c.isEmbedding
  have hend : τ ((-d, d), 2 * L) = τ ((-d, -d), 0) := by
    apply (hfib _ (by constructor <;> dsimp [singleReflectionTube] <;> constructor <;>
      first | constructor <;> linarith | linarith)
      _ (by constructor <;> dsimp [singleReflectionTube] <;> constructor <;>
      first | constructor <;> linarith | linarith)).mpr
    exact Or.inr ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
  have hnegative := reflection_annulus_shifted_negative_boundary hd hwidth τ g hend
    (fun s hs ↦ (hcurves s hs).1)
  have hqperiod (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      q (annulusMap L hL ((s : AddCircle (4 * L)), u)) =
        annulusMap L hL (((s + (L - (L / d) * u) : ℝ) : AddCircle (4 * L)), u) := by
    rw [← hqval ⟨_, annulus_period_point_mem hd hwidth _ u⟩]
    exact hcperiod s hs u
  refine ⟨g ∘ q, hPL, hemb, ?_, ?_, ?_⟩
  · rw [image_comp, hqimage]
    exact hgimage
  · intro s hs
    constructor
    · change g (q _) = _
      rw [hqperiod s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩]
      simpa only [mul_neg, div_mul_cancel₀ _ hd.ne', sub_neg_eq_add,
        ← two_mul] using hnegative s hs
    · change g (q _) = _
      rw [hqperiod s hs ⟨d, ⟨by linarith, le_rfl⟩⟩]
      simpa only [div_mul_cancel₀ _ hd.ne', sub_self, add_zero] using (hcurves s hs).2
  · ext x
    constructor
    · rintro ⟨hx, hxside⟩
      have hxfront : q x ∈ frontier (squareAnnulus L d) :=
        hfront.subset ⟨hqmap hx, hxside⟩
      apply (mem_frontier_squareAnnulus_iff hd (by linarith) hx).mpr
      rw [← hqdepth hx]
      exact (mem_frontier_squareAnnulus_iff hd (by linarith) (hqmap hx)).mp hxfront
    · intro hxfront
      have hx : x ∈ squareAnnulus L d :=
        (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
          |>.frontier_subset hxfront
      refine ⟨hx, hfront.symm.subset ?_ |>.2⟩
      apply (mem_frontier_squareAnnulus_iff hd (by linarith) (hqmap hx)).mpr
      rw [hqdepth hx]
      exact (mem_frontier_squareAnnulus_iff hd (by linarith) hx).mp hxfront

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Topology.Mathlib.ClosedComplementSubcomplex
section
set_option maxHeartbeats 1200000
/-!
# The entire closed complement as an original subcomplex

Retain exactly those original faces whose full hull lies in the
closure of the carrier complement. Intrinsic interiors of excluded
faces miss the retained subcomplex, so these full faces cover the
complement and its closure. No ambient interior of the graph model
is used. See Wall013, section 3, and Hudson 1969, pp. 9--10.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The full closed carrier complement of an actual subcomplex
is the carrier of a subcomplex of the same finite triangulation.
Every original marked subcomplex in that closed complement is
retained with all of its faces. See Wall013, section 3. -/
theorem exists_closedComplement_subcomplex
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K) :
    ∃ N : SimplicialComplex ℝ E, N ≤ K ∧ N.faces.Finite ∧
      N.space = closure (K.space \ P.space) ∧
      ∀ L : SimplicialComplex ℝ E, L ≤ K →
        L.space ⊆ closure (K.space \ P.space) → L ≤ N := by
  let T := closure (K.space \ P.space)
  let N : SimplicialComplex ℝ E :=
    { faces := {s | s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ T}
      indep := fun hs => K.indep hs.1
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
        intro t hts ht
        exact ⟨K.down_closed hs.1 hts ht, (convexHull_mono hts).trans hs.2⟩
      inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  have hNK : N ≤ K := fun _ hs => hs.1
  have hN : N.faces.Finite := hK.subset hNK
  have hNT : N.space ⊆ T := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact hs.2 hxs
  have hinside : K.space \ P.space ⊆ N.space := by
    rintro x ⟨hxK, hxP⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxK
    have hsP : s ∉ P.faces := fun hsP => hxP (P.convexHull_subset_space hsP hxs)
    have hrel : intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ K.space \ P.space := by
      intro y hy
      refine ⟨K.convexHull_subset_space hs (intrinsicInterior_subset hy), ?_⟩
      intro hyP
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hyP
      exact hsP (P.down_closed ht
        (K.subset_of_mem_intrinsicInterior_face hs (hPK ht) hy hyt)
        (K.nonempty_of_mem_faces hs))
    have hface : convexHull ℝ (s : Set E) ⊆ T :=
      (convex_convexHull ℝ (s : Set E)).subset_closure_intrinsicInterior.trans
        (closure_mono hrel)
    exact N.convexHull_subset_space ⟨hs, hface⟩ hxs
  refine ⟨N, hNK, hN, hNT.antisymm ?_, ?_⟩
  · exact closure_minimal hinside (N.isCompact_space_of_finite hN).isClosed
  · intro L hLK hLT s hs
    exact ⟨hLK hs, (L.convexHull_subset_space hs).trans hLT⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusComplement
section
set_option maxHeartbeats 1200000
/-!
# The actual finite source complement of an interior annulus

Refine the original disk to retain the finite annulus carrier, then
retain its closed complement. Its whole intersection with the annulus
is exactly the annulus frontier. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Geometry

namespace Dehn

theorem exists_finite_interior_carrier_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hAK : A.space ⊆ interior K.space) :
    ∃ N : SimplicialComplex ℝ E, N.faces.Finite ∧
      N.space = K.space \ interior A.space ∧
      N.space ∪ A.space = K.space ∧ N.space ∩ A.space = frontier A.space := by
  have hKclosed := (K.isCompact_space_of_finite hK).isClosed
  have hAclosed := (A.isCompact_space_of_finite hA).isClosed
  obtain ⟨R, J, hR, hRK, hJ⟩ := K.exists_subdivision_with_finite_polyhedra hK
    (fun _ : Unit ↦ A) (fun _ ↦ hA) (fun _ ↦ hAK.trans interior_subset)
  obtain ⟨N, _, hN, hNs, _⟩ := R.exists_closedComplement_subcomplex (J ()) hR (hJ ()).1
  rw [hRK.space_eq, (hJ ()).2] at hNs
  have hclosure : closure (K.space \ A.space) = K.space \ interior A.space := by
    apply Subset.antisymm
    · apply closure_minimal
      · exact sdiff_subset_sdiff_right interior_subset
      · exact hKclosed.sdiff isOpen_interior
    · intro x hx
      by_cases hxint : x ∈ interior K.space
      · have hxcompl : x ∈ closure (A.spaceᶜ) := by
          rw [closure_compl]
          exact hx.2
        have hh := isOpen_interior.closure_inter (s := A.spaceᶜ) ⟨hxcompl, hxint⟩
        have hsub : A.spaceᶜ ∩ interior K.space ⊆ K.space \ A.space :=
          fun _ hy ↦ ⟨interior_subset hy.2, hy.1⟩
        exact closure_mono hsub hh
      · exact subset_closure ⟨hx.1, fun hxA ↦ hxint (hAK hxA)⟩
  rw [hclosure] at hNs
  refine ⟨N, hN, hNs, ?_, ?_⟩
  · rw [hNs]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hx.1, interior_subset (hAK hx)]
    · intro hx
      by_cases hxA : x ∈ A.space
      · exact Or.inr hxA
      · exact Or.inl ⟨hx, fun hi ↦ hxA (interior_subset hi)⟩
  · rw [hNs, frontier, hAclosed.closure_eq]
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      exact ⟨hxA, hx.2⟩
    · rintro ⟨hxA, hxint⟩
      exact ⟨⟨interior_subset (hAK hxA), hxint⟩, hxA⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.ReflectionInsertion
section
set_option maxHeartbeats 1200000
/-!
# Actual insertion of the reflection resolution into the source disk

The tube and its full source annulus construct the replacement map and
the retained finite complement. Whole preimage control proves every
new/retained contact is the same seam point. See Dehn022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution
open Dehn

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_reflection_insertion
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : (P2 × ℝ) → X) (hτ : PolyhedralPLInCharts e τ (singleReflectionTube L d))
    (hfib : ∀ z ∈ singleReflectionTube L d, ∀ w ∈ singleReflectionTube L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (hτR : τ '' singleReflectionTube L d ⊆ interior R)
    {T : Set V2} (hT : T ⊆ interior D2)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL)
    (hsource : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
      f (c ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
        _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩) =
        if s ≤ 2 * L then τ ((u, u), s) else τ ((u, -u), s - 2 * L))
    (hpreimage : D2 ∩ f ⁻¹' (τ '' singleReflectionTube L d) = T)
    (i : old.Index) (htrace : T ∩ doubleLocusOn f D2 = old.pieces i)
    (haxis : ∀ p : squareAnnulus L d, (c p : V2) ∈ old.pieces i ↔ depth L p = 0) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  have hL : 0 < L := by linarith
  have hdim : Module.finrank ℝ P2 = Module.finrank ℝ V2 := by simp
  obtain ⟨g, hg, hgemb, hgimage, hgcurves, _⟩ :=
    _root_.Dehn.exists_boundary_matched_reflection_annulus e he.compatible
      hd hwidth hb hbd τ hτ hfib
  obtain ⟨q, hq, hqval⟩ := hc.symm
  have hqmap : MapsTo q T (squareAnnulus L d) := by
    intro x hx
    rw [← hqval ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  obtain ⟨A, hA, hAs, hAff⟩ := hq
  have ha : PolyhedralPLInCharts e (g ∘ q) A.space :=
    hg.comp_finitePiecewiseAffineOn A hA ⟨A, hA, rfl, hAff⟩ (hAs.symm ▸ hqmap)
  have haj : InjOn (g ∘ q) A.space := by
    intro x hx y hy hxy
    have heq : q x = q y := congrArg Subtype.val
      (hgemb.injective (a₁ := ⟨q x, hqmap (hAs.subset hx)⟩)
        (a₂ := ⟨q y, hqmap (hAs.subset hy)⟩) hxy)
    rw [← hqval ⟨x, hAs.subset hx⟩, ← hqval ⟨y, hAs.subset hy⟩] at heq
    exact congrArg Subtype.val (c.symm.injective (Subtype.ext heq))
  have haimage : (g ∘ q) '' A.space ⊆ τ '' singleReflectionTube L d := by
    rintro _ ⟨x, hx, rfl⟩
    exact hgimage ⟨q x, hqmap (hAs.subset hx), rfl⟩
  have haR : MapsTo (g ∘ q) A.space (interior R) :=
    fun x hx ↦ hτR (haimage ⟨x, hx, rfl⟩)
  obtain ⟨J, hJ, hJs⟩ := SimplicialComplex.exists_finite_coordinate_closedBall
    (0 : V2) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨K, hK, hKs, hcover, hseam⟩ :=
    _root_.Dehn.exists_finite_interior_carrier_complement J A hJ hA
      (by rw [hJs, hAs]; exact hT)
  rw [hJs] at hKs hcover
  have hAQ : Disjoint A.space Q2 := by
    apply disjoint_left.mpr
    intro x hx hxQ
    have hxint := hT (hAs.subset hx)
    rw [interior_closedBall _ one_ne_zero] at hxint
    exact ne_of_lt (mem_ball.mp hxint) (mem_sphere.mp hxQ)
  have hagree : ∀ x ∈ K.space, x ∈ A.space → f x = (g ∘ q) x := by
    intro x hxK hxA
    have hxfront : x ∈ frontier T := hAs ▸ hseam.subset ⟨hxK, hxA⟩
    let p := c.symm ⟨x, hAs.subset hxA⟩
    have hcp : (c p : V2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hpfront : (p : P2) ∈ frontier (squareAnnulus L d) :=
      (hc.mem_frontier_iff_of_finrank_eq hdim p).mp (hcp.symm ▸ hxfront)
    have hpabs := (mem_frontier_squareAnnulus_iff hd (by linarith) p.property).mp hpfront
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    have hsourcep : f x = if s ≤ 2 * L then τ ((depth L p, depth L p), s)
        else τ ((depth L p, -depth L p), s - 2 * L) := by
      have hh := hsource s hs ⟨depth L p, mem_squareAnnulus_iff_depth.mp p.property⟩
      have hpp : (⟨annulusMap L hL ((s : AddCircle (4 * L)), depth L p),
          _root_.Dehn.annulus_period_point_mem hd hwidth _
            ⟨depth L p, mem_squareAnnulus_iff_depth.mp p.property⟩⟩ : squareAnnulus L d) = p :=
        Subtype.ext hsp.symm
      simpa only [hpp, hcp] using hh
    change f x = g (q x)
    rw [← hqval ⟨x, hAs.subset hxA⟩]
    change f x = g p
    rw [hsp, hsourcep]
    rcases (abs_eq hd.le).mp hpabs with hp | hp
    · rw [hp]
      exact (hgcurves s hs).2.symm
    · rw [hp]
      simpa only [neg_neg] using (hgcurves s hs).1.symm
  have hcross : ∀ x ∈ A.space, ∀ y ∈ K.space, (g ∘ q) x = f y → x = y := by
    intro x hx y hy hxy
    have hyD : y ∈ D2 := hcover.subset (Or.inl hy)
    have hyTube : f y ∈ τ '' singleReflectionTube L d :=
      hxy ▸ haimage ⟨x, hx, rfl⟩
    have hyT : y ∈ T := hpreimage.subset ⟨hyD, hyTube⟩
    exact haj hx (hAs.symm.subset hyT) (hxy.trans (hagree y hy (hAs.symm.subset hyT)))
  have hremoved : Disjoint K.space (old.pieces i) := by
    apply disjoint_left.mpr
    intro x hxK hxi
    have hxT : x ∈ T := (htrace.symm.subset hxi).1
    let p := c.symm ⟨x, hxT⟩
    have hcp : (c p : V2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hpzero := (haxis p).mp (hcp.symm ▸ hxi)
    have hpint : (p : P2) ∈ interior (squareAnnulus L d) := by
      rw [interior_squareAnnulus (by linarith)]
      change -d < depth L p ∧ depth L p < d
      rw [hpzero]
      exact ⟨by linarith, hd⟩
    have hxint : x ∈ interior T := hcp ▸ (hc.mem_interior_iff_of_finrank_eq hdim p).mpr hpint
    exact (hKs.subset hxK).2 (hAs.symm ▸ hxint)
  obtain ⟨out, hout, _, _, houtR, hboundary, hproper, _, hbc, hic, model⟩ :=
    old.exists_in_place_circle_resolution hf he hin hfront K A hK hA hcover hAQ
      (g ∘ q) ha haR haj hagree hcross i (by rw [hAs]; exact htrace) hremoved
  exact ⟨out, hout, houtR, hboundary, hproper, hbc, hic, model⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.SelfPairedCircleStep
section
set_option maxHeartbeats 1200000
/-!
# Remove an actual self-paired interior double circle

The ordinary disk constructs the common model, local blocks, cyclic
physical tube and its complete source annulus. Reflection insertion
then removes the selected component and fixes the entire original rim.
See Dehn derivation 022, section 10.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Construct one self-paired circle surgery from the original ordinary
map. No tube, source annulus, replacement map or new model is supplied. -/
theorem OrdinaryDoubleCurveModel.exists_selfpaired_circle_resolution
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hself : old.mate i = i) (hiQ : Disjoint (old.pieces i) Q2) :
    ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
      Nonempty (OrdinaryDoubleCurveModel e g R) := by
  obtain ⟨D, hcore, _hcharts, _horder⟩ :=
    old.exists_selfpaired_circle_model hf he hin hfront i hself hiQ
  obtain ⟨A⟩ := D.nonempty_original_reflected_annulus hcore hf hin hfront hself
    (L := 1) (d := 1 / 8) (by norm_num) (by norm_num)
  exact old.exists_reflection_insertion hf he hin hfront A.depth_pos A.width_small
    (b := 1 / 16) (by norm_num) (by norm_num)
    A.tube A.tube_PL A.tube_fibers A.tube_interior A.source_interior
    A.chart A.chart_PL A.period_value A.full_preimage i A.double_trace A.middle

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.CircleTermination
section
set_option maxHeartbeats 1200000
/-!
# Finite removal of all interior double circles

Both paired and self-paired circle surgeries are constructed from the
current ordinary map. Their intrinsic strict component decrease gives
finite termination, with the whole original rim fixed at every step.
See Dehn derivation 022, sections 10 and 12.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

theorem OrdinaryDoubleCurveModel.exists_disk_without_interior_double_curves
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
    (old : OrdinaryDoubleCurveModel e f R)
    (hf : PolyhedralPLInCharts e f D2) (he : PLDomain e R)
    (hin : MapsTo f D2 R) (hfront : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (_model : OrdinaryDoubleCurveModel e g R),
      PolyhedralPLInCharts e g D2 ∧ MapsTo g D2 R ∧ EqOn g f Q2 ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
      doubleInteriorComponentCount g D2 Q2 = 0 := by
  classical
  generalize hn : doubleInteriorComponentCount f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hzero : doubleInteriorComponentCount f D2 Q2 = 0
    · exact ⟨f, old, hf, hin, fun _ _ ↦ rfl, hfront, le_rfl, hzero⟩
    obtain ⟨i, m, P, hPi, hP, hPs, hiQ⟩ :=
      old.exists_polygon_of_interior_count_pos (Nat.pos_of_ne_zero hzero)
    have hstep : ∃ g : V2 → X, PolyhedralPLInCharts e g D2 ∧
        MapsTo g D2 R ∧ EqOn g f Q2 ∧
        (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
        doubleBoundaryComponentCount g D2 Q2 ≤ doubleBoundaryComponentCount f D2 Q2 ∧
        doubleInteriorComponentCount g D2 Q2 < doubleInteriorComponentCount f D2 Q2 ∧
        Nonempty (OrdinaryDoubleCurveModel e g R) := by
      by_cases hself : old.mate i = i
      · exact old.exists_selfpaired_circle_resolution hf he hin hfront i hself hiQ
      · exact old.exists_paired_circle_resolution hf he hin hfront i hself P hP hPi hPs hiQ
    obtain ⟨g, hg, hgR, hgRim, hgFront, hgBoundary, hgLess, ⟨model⟩⟩ := hstep
    obtain ⟨g', model', hg', hg'R, hg'Rim, hg'Front, hg'Boundary, hg'Zero⟩ :=
      ih (doubleInteriorComponentCount g D2 Q2) (hn ▸ hgLess) model hg hgR hgFront rfl
    exact ⟨g', model', hg', hg'R, hg'Rim.trans hgRim, hg'Front,
      hg'Boundary.trans hgBoundary, hg'Zero⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Resolution.StageDescent
section
set_option maxHeartbeats 1200000
/-!
# Descend one actual marked disk through an original tower step

Ordinary projection, marked arc surgery and both kinds of circle surgery
are applied to the original upper disk. Their finite termination yields
an embedded lower disk with its actual rim and excluded original word.
See Dehn derivation 022, sections 9--12, and corrected derivation 037.
-/

set_option autoImplicit false
open Set Metric Geometry Topology
open PoincareMT.M76.Dehn

namespace Geometry.OriginalPLTower

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- The actual one-step geometric descent, with no supplied ordinary
position, surgery operation, embedded lower disk or descent theorem. -/
theorem Step.nonempty_descended_marked_disk
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)} [J.Normal]
    (old : StageMarkedDisk t R Fmark base J) :
    Nonempty (StageMarkedDisk s R Fmark base J) := by
  obtain ⟨_initial, g, rim, path, model, _hmodel, hg, hgR, hgRim, _hgF,
    hgFront, hgOut, hgZero, _hgCount, _hgEmb, _hgSelf⟩ :=
    step.exists_marked_projection_with_self_paired_components he hF hopen old
  have heS : PoincareMT.M76.PLDomain s.charts (s.projection ⁻¹' R) :=
    ⟨s.cover, s.compatible, he.closed.preimage s.projection.continuous,
      s.halfspace_boundary he.halfspace⟩
  obtain ⟨a, modelA, ha, haR, haRim, haFront, haBoundary, haZero⟩ :=
    model.exists_disk_without_interior_double_curves hg heS hgR hgFront
  have haBoundaryZero : doubleBoundaryComponentCount a D2 Q2 = 0 :=
    Nat.eq_zero_of_le_zero (haBoundary.trans_eq hgZero)
  exact ⟨{ map := a
           rim := rim
           piecewiseAffine := ha
           embedding := modelA.isEmbedding_of_PL_counts_zero ha haBoundaryZero haZero
           inside := haR
           boundary_values := fun x ↦
             (congrArg s.projection (haRim x.property)).trans (hgRim x)
           whole_boundary_iff := fun x ↦ haFront x x.property
           basepath := path
           outside := hgOut }⟩

/-- Backward folding over the constructed finite chain now consumes
the proved one-step geometry, with no descent supplier in the premises. -/
theorem nonempty_folded_stage_marked_disk
    {M ι : Type*} [TopologicalSpace M]
    {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s0 st : Stage e S f r C} {R Fmark : Set M}
    (he : PoincareMT.M76.PLDomain e R) (hF : Fmark ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' Fmark))
    {base : Fmark} {J : Subgroup (FundamentalGroup Fmark base)} [J.Normal]
    (hreach : Reaches s0 st) (terminal : StageMarkedDisk st R Fmark base J) :
    Nonempty (StageMarkedDisk s0 R Fmark base J) := by
  apply nonempty_stage_marked_disk_of_reaches hreach ⟨terminal⟩
  intro s t hstep upper
  obtain ⟨step⟩ := hstep
  exact step.nonempty_descended_marked_disk he hF hopen upper

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.MarkedLoopTheorem
section
set_option maxHeartbeats 1200000
/-!
# The marked-boundary PL loop theorem

The continuous filling constructs its marked approximation, finite tower
and terminal disk. Actual finite surgery folds that disk through the
tower; the initial open PL embedding returns it to the original domain.
See the fixed Dehn derivation 020 and complete derivation 022, section 12.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- The original continuous pair and excluded marked class construct an
embedded proper PL disk with its actual marked rim and basepoint path. -/
theorem nonempty_marked_boundary_PL_loop_disk
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (hR : PLDomain e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (hgamma : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma squareRimBase))) (hJ : J.Normal)
    (houtside : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ∉ J) :
    Nonempty (MarkedBoundaryPLLoopDisk e R F (gamma squareRimBase) J) := by
  let := hJ
  obtain ⟨g, S, r, C, s0, st, _hS, hs0, hreach, ⟨terminal⟩⟩ :=
    OriginalPLTower.exists_continuous_terminal_marked_disk hR hF hFopen f gamma hgamma J houtside
  obtain ⟨folded⟩ := OriginalPLTower.nonempty_folded_stage_marked_disk hR hF hFopen hreach terminal
  exact ⟨folded.project hs0⟩

/-- The exact existential output of the fixed marked-boundary loop
statement, retaining every original hypothesis and the whole frontier iff. -/
theorem exists_marked_boundary_PL_loop_disk
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (hR : PLDomain e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (hgamma : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (J : Subgroup (FundamentalGroup F (gamma squareRimBase))) (hJ : J.Normal)
    (houtside : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ∉ J) :
    ∃ (j : V2 → X) (gammaOut : C(Q2, F)),
      PolyhedralPLInCharts e j D2 ∧ IsEmbedding (fun x : D2 ↦ j x) ∧ MapsTo j D2 R ∧
      (∀ x : Q2, j x = (gammaOut x : X)) ∧
      (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
      ∃ p : Path (gamma squareRimBase) (gammaOut squareRimBase),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((p.trans (squareRimLoop.map gammaOut.continuous)).trans p.symm)) ∉ J := by
  obtain ⟨disk⟩ := nonempty_marked_boundary_PL_loop_disk e R hR F hF hFopen
    f gamma hgamma J hJ houtside
  exact ⟨disk.map, disk.rim, disk.piecewiseAffine, disk.embedding, disk.inside,
    disk.boundary_values, disk.whole_boundary_iff, disk.basepath, disk.outside⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Topology.ComponentLoopReflection
section
set_option maxHeartbeats 1200000
/-!
# Loop homotopies remain in their actual whole component

The connected image of the homotopy square contains the original
basepoint, hence lies in its actual connected component. Restricting
the map reflects homotopy through the original component inclusion.
See Wall005, component scope, and Wall019, lines 133--143.
-/

set_option autoImplicit false

open Set

namespace Path.Homotopic

/-- Pull the actual mapped homotopy back through the retained homeomorphism. -/
theorem of_map_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (H : X ≃ₜ Y) {a b : X} {p q : Path a b}
    (h : (p.map H.continuous).Homotopic (q.map H.continuous)) : p.Homotopic q := by
  obtain ⟨L⟩ := h
  refine ⟨{
    toFun := fun z => H.symm (L z)
    continuous_toFun := H.symm.continuous.comp L.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact (congrArg H.symm (L.map_zero_left t)).trans (H.symm_apply_apply _)
  · intro t
    exact (congrArg H.symm (L.map_one_left t)).trans (H.symm_apply_apply _)
  · intro t x hx
    exact (congrArg H.symm (L.prop t x hx)).trans (H.symm_apply_apply _)

/-- An endpoint cast retains an actual contraction. -/
theorem cast_refl {X : Type*} [TopologicalSpace X] {a b : X} {p : Path a a}
    (h : p.Homotopic (Path.refl a)) (hab : b = a) :
    (p.cast hab hab).Homotopic (Path.refl b) := by
  subst b
  exact h

/-- Reflect homotopy through inclusion of an actual whole component.
No retract, openness or new homotopy is assumed. -/
theorem of_map_whole_component
    {X : Type*} [TopologicalSpace X] {S F : Set X} (hSF : S ⊆ F)
    (hcomponent : ∀ x ∈ S, connectedComponentIn F x = S)
    {a b : S} {p q : Path a b}
    (h : (p.map (continuous_inclusion hSF)).Homotopic
      (q.map (continuous_inclusion hSF))) : p.Homotopic q := by
  obtain ⟨H⟩ := h
  let f : unitInterval × unitInterval → X := fun z => (H z : X)
  have hf : Continuous f := continuous_subtype_val.comp H.continuous
  have ha : (a : X) ∈ range f := by
    refine ⟨(0, 0), ?_⟩
    exact congrArg Subtype.val ((H.map_zero_left 0).trans (p.map (continuous_inclusion hSF)).source)
  have hF : range f ⊆ F := by
    rintro _ ⟨z, rfl⟩
    exact (H z).property
  have hS : range f ⊆ S := by
    rw [← hcomponent a a.property]
    exact (isPreconnected_range hf).subset_connectedComponentIn ha hF
  refine ⟨{
    toFun := fun z => ⟨H z, hS (mem_range_self z)⟩
    continuous_toFun := hf.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.map_zero_left t))
  · intro t
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.map_one_left t))
  · intro t x hx
    exact Subtype.ext (congrArg (fun y : F => (y : X)) (H.prop t x hx))

end Path.Homotopic
end

-- PoincareLib.Topology.Manifold.Smoothing.CompactCore.Topology.LoopClassTransport
section
set_option maxHeartbeats 1200000
/-!
# Essential loop classes under the actual cut-boundary identification

An actual basepoint path and a homeomorphism of the whole boundary copy
both preserve nontriviality. These facts discharge the group-theoretic
part of projecting the marked cut-side disk. See Wall005, step 5.
-/

set_option autoImplicit false

namespace Path

variable {X : Type*} [TopologicalSpace X] {b v : X}

theorem whiskeredLoopClass_eq_one_iff (p : Path b v) (q : Path v v) :
    p.whiskeredLoopClass q = 1 ↔
      FundamentalGroup.fromPath (Homotopic.Quotient.mk q) = 1 := by
  constructor
  · intro h
    have h := congrArg FundamentalGroup.toPath h
    change ((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.mk q)).trans
      (Homotopic.Quotient.mk p).symm = Homotopic.Quotient.refl b at h
    have hh := congrArg (fun r : Homotopic.Quotient b b =>
      ((Homotopic.Quotient.mk p).symm.trans r).trans (Homotopic.Quotient.mk p)) h
    simp only [Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.trans_refl] at hh
    rw [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.refl_trans] at hh
    exact congrArg FundamentalGroup.fromPath hh
  · intro h
    change FundamentalGroup.fromPath (((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.mk q)).trans
      (Homotopic.Quotient.mk p).symm) = 1
    have h := congrArg FundamentalGroup.toPath h
    change Homotopic.Quotient.mk q = Homotopic.Quotient.refl v at h
    rw [h, Homotopic.Quotient.trans_refl, Homotopic.Quotient.trans_symm]
    rfl

end Path

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem loopClass_map_eq_one_iff (H : X ≃ₜ Y) {x : X} (q : Path x x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map H.continuous)) = 1 ↔
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = 1 := by
  have hrefl : (Path.refl x).map H.continuous = Path.refl (H x) := by
    ext t
    rfl
  constructor
  · intro h
    have hhom : (q.map H.continuous).Homotopic (Path.refl (H x)) :=
      Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h)
    have hhom' : (q.map H.continuous).Homotopic ((Path.refl x).map H.continuous) := by
      simpa only [hrefl] using hhom
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (hhom'.of_map_homeomorph H))
  · intro h
    have hhom : q.Homotopic (Path.refl x) := Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath h)
    have hmapped := hhom.map ⟨H, H.continuous⟩
    apply congrArg FundamentalGroup.fromPath (a₂ := Path.Homotopic.Quotient.mk (Path.refl (H x)))
    simpa only [hrefl] using Path.Homotopic.Quotient.eq.mpr hmapped

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.MarkedLoopImage
section
set_option maxHeartbeats 1200000
/-!
# Preserve essentiality in the whole boundary annulus

The relatively open marked neighborhood may be smaller than its compact
annulus. Use the kernel of the map to the annulus as the original normal
subgroup in the proved loop theorem. The resulting disk boundary is then
essential in the entire annulus, as required for planar nesting.
See Hatcher 2014, Corollary 3.2, p.57; Dehn020 and Dehn022, section12.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1

/-- Construct a proper embedded disk whose boundary remains nontrivial
under an actual continuous map of the original marked neighborhood. -/
theorem exists_marked_boundary_disk_with_essential_image
    {X ι Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (e : ι → OpenPartialHomeomorph X V3) (R : Set X) (hR : PLDomain e R)
    (F : Set X) (hF : F ⊆ frontier R)
    (hFopen : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    (f : C(D2, R)) (gamma : C(Q2, F))
    (hgamma : ∀ x : Q2,
      (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X))
    (u : C(F, Y))
    (hessential : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((squareRimLoop.map gamma.continuous).map u.continuous)) ≠ 1) :
    ∃ (j : V2 → X) (rim : C(Q2, F)),
      PolyhedralPLInCharts e j D2 ∧ IsEmbedding (fun x : D2 ↦ j x) ∧ MapsTo j D2 R ∧
      (∀ x : Q2, j x = (rim x : X)) ∧
      (∀ x : D2, j x ∈ frontier R ↔ (x : V2) ∈ Q2) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((squareRimLoop.map rim.continuous).map u.continuous)) ≠ 1 := by
  let q := Path.refl (u (gamma squareRimBase))
  let phi := markedProjectionHom u q
  let J := phi.ker
  have hJ : J.Normal := inferInstance
  have hout : FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous)) ∉ J := by
    intro h
    change phi (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (squareRimLoop.map gamma.continuous))) = 1 at h
    rw [markedProjectionHom_loop] at h
    exact hessential ((q.whiskeredLoopClass_eq_one_iff _).mp h)
  obtain ⟨j, rim, hj, hi, hinside, hboundary, hproper, p, hp⟩ :=
    exists_marked_boundary_PL_loop_disk e R hR F hF hFopen f gamma hgamma J hJ hout
  refine ⟨j, rim, hj, hi, hinside, hboundary, hproper, ?_⟩
  intro hnull
  apply hp
  change phi (p.whiskeredLoopClass (squareRimLoop.map rim.continuous)) = 1
  rw [markedProjectionHom_whiskered]
  exact ((q.trans (p.map u.continuous)).whiskeredLoopClass_eq_one_iff _).mpr hnull

end PoincareMT.M76.Dehn
end
