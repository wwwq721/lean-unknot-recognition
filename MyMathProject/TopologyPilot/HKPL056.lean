-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Real
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL009
import MyMathProject.TopologyPilot.HKPL010
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL022
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL024
import MyMathProject.TopologyPilot.HKPL028
import MyMathProject.TopologyPilot.HKPL035
import MyMathProject.TopologyPilot.HKPL043
import MyMathProject.TopologyPilot.HKPL044
import MyMathProject.TopologyPilot.HKPL049
import MyMathProject.TopologyPilot.HKPL054

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.TargetMapPasting
section
set_option maxHeartbeats 1200000
/-!
# Pasting the transported target formulas for circle attachment

The two formulas agree on the entire common carrier. Their finite
triangulations and compatible original target charts give a PL map
on the literal union, including every seam point. See Dehn022,
section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

/-- Paste two original-atlas PL formulas on their exact finite carriers.
This asserts no injectivity or local embedding at their common boundary. -/
theorem exists_circle_attachment_map_union
    {E F X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    {f₀ f₁ : E → X} (h₀ : PolyhedralPLInCharts e f₀ K.space)
    (h₁ : PolyhedralPLInCharts e f₁ L.space)
    (hagree : ∀ x ∈ K.space, x ∈ L.space → f₀ x = f₁ x) :
    ∃ g : E → X, PolyhedralPLInCharts e g (K.space ∪ L.space) ∧
      EqOn g f₀ K.space ∧ EqOn g f₁ L.space := by
  classical
  let g : E → X := fun x => if x ∈ K.space then f₀ x else f₁ x
  have hg₀ : EqOn g f₀ K.space := fun x hx => if_pos hx
  have hg₁ : EqOn g f₁ L.space := by
    intro x hx
    by_cases hxK : x ∈ K.space
    · exact (hg₀ hxK).trans (hagree x hxK hx)
    · exact if_neg hxK
  refine ⟨g, ?_, hg₀, hg₁⟩
  exact PolyhedralPLInCharts.union_of_finite hcompat K L hK hL
    (h₀.congr (fun x hx => (hg₀ hx).symm))
    (h₁.congr (fun x hx => (hg₁ hx).symm))

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.AnnulusPeriodMap
section
set_option maxHeartbeats 1200000
/-!
# Realizing an entire period formula on the square annulus

The four finite PL strip charts transfer a period formula to the
literal planar square annulus, including its two boundary components
and the cyclic seam. See Dehn022, section 10, Hatcher 2014, section
3.1, printed pp. 56--57, and Hudson 1969, pp. 15--19.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

/-- A circle-band map with an actual PL formula on the entire closed
period has a PL realization on the literal square annulus. An embedding
of the circle band gives an embedding of this same planar realization. -/
theorem exists_square_annulus_map_of_period
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X F}
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (φ : (ℝ × ℝ) → X) (hφ : PolyhedralPLInCharts e φ (rectangle (4 * L) d))
    (a : AddCircle (4 * L) × Icc (-d) d → X)
    (ha : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d),
      a ((s : AddCircle (4 * L)), t) = φ (s, t)) :
    ∃ (E : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d)
      (g : (ℝ × ℝ) → X),
      (∀ p, (E p : ℝ × ℝ) = annulusMap L (by linarith) (p.1, p.2)) ∧
      PolyhedralPLInCharts e g (squareAnnulus L d) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d),
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), t)) = φ (s, t)) ∧
      (Topology.IsEmbedding a → Topology.IsEmbedding (fun x : squareAnnulus L d => g x)) := by
  classical
  have hL : 0 < L := by linarith
  obtain ⟨E, hE⟩ := exists_annulus_homeomorph hL hd.le hwidth
  let g : (ℝ × ℝ) → X := fun x =>
    if hx : x ∈ squareAnnulus L d then a (E.symm ⟨x, hx⟩) else φ (0, 0)
  have hg (x : squareAnnulus L d) : g x = a (E.symm x) := by simp only [g, dif_pos x.property]
  have hgE (p : AddCircle (4 * L) × Icc (-d) d) : g (E p) = a p := by
    rw [hg, E.symm_apply_apply]
  have hperiod (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d) :
      g (annulusMap L hL ((s : AddCircle (4 * L)), t)) = φ (s, t) := by
    rw [← hE (((s : AddCircle (4 * L)), t)), hgE, ha s hs t]
  have hpieces (i : Fin 4) : ∃ K : SimplicialComplex ℝ (ℝ × ℝ),
      K.faces.Finite ∧ K.space = stripRegion L d i ∧ PolyhedralPLInCharts e g K.space := by
    obtain ⟨c, hc, hcv⟩ := exists_rotated_strip_charts hd hwidth i
    obtain ⟨r, hr, hrv⟩ := hc.symm
    have hrcopy := hr
    obtain ⟨K, hK, hKs, _⟩ := hrcopy
    let A : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
      ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) ((i.val : ℝ) * L, 0)
    have hrK : FinitePiecewiseAffineOn r K.space := by simpa only [hKs] using hr
    have hAr : FinitePiecewiseAffineOn (A ∘ r) K.space := hrK.postcomp A.toContinuousAffineMap
    have hmap : MapsTo (A ∘ r) K.space (rectangle (4 * L) d) := by
      intro x hx
      have hp : r x ∈ rectangle L d := by
        rw [← hrv ⟨x, hKs.subset hx⟩]
        exact (c.symm ⟨x, hKs.subset hx⟩).property
      change ((i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L)) ∧
        0 + (r x).2 ∈ Icc (-d) d
      refine ⟨?_, by simpa only [zero_add] using hp.2⟩
      fin_cases i <;> norm_num <;> constructor <;> linarith [hp.1.1, hp.1.2]
    refine ⟨K, hK, hKs, (hφ.comp_finitePiecewiseAffineOn K hK hAr hmap).congr ?_⟩
    intro x hx
    let p : rectangle L d := c.symm ⟨x, hKs.subset hx⟩
    have hrp : r x = p := (hrv ⟨x, hKs.subset hx⟩).symm
    have hcp : (c p : ℝ × ℝ) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have ht : 4 * |(p : ℝ × ℝ).2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.property.2) (by norm_num)) hwidth
    have hs : (p : ℝ × ℝ).1 + (i.val : ℝ) * L ∈ Icc 0 (4 * L) := by
      have h := (hmap hx).1
      change (i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L) at h
      simpa only [hrp, add_comm] using h
    have hpoint : annulusMap L hL
        ((((p : ℝ × ℝ).1 + (i.val : ℝ) * L : ℝ) : AddCircle (4 * L)),
          (p : ℝ × ℝ).2) = x := by
      rw [annulusMap_coe hL ht hs, wrappedStripMap_block ht p.property.1 i, ← hcv p, hcp]
    have hval := hperiod _ hs ⟨(p : ℝ × ℝ).2, p.property.2⟩
    rw [hpoint] at hval
    change φ ((i.val : ℝ) * L + (r x).1, 0 + (r x).2) = g x
    simpa only [hrp, zero_add, add_comm] using hval.symm
  choose K hK hKs hgK using hpieces
  obtain ⟨K01, hK01, hK01s⟩ := (K 0).exists_finite_triangulation_union (K 1) (hK 0) (hK 1)
  have hg01 : PolyhedralPLInCharts e g K01.space := by
    rw [hK01s]
    exact PolyhedralPLInCharts.union_of_finite hcompat (K 0) (K 1) (hK 0) (hK 1) (hgK 0) (hgK 1)
  obtain ⟨K012, hK012, hK012s⟩ := K01.exists_finite_triangulation_union (K 2) hK01 (hK 2)
  have hg012 : PolyhedralPLInCharts e g K012.space := by
    rw [hK012s]
    exact PolyhedralPLInCharts.union_of_finite hcompat K01 (K 2) hK01 (hK 2) hg01 (hgK 2)
  have hall := PolyhedralPLInCharts.union_of_finite hcompat K012 (K 3) hK012 (hK 3) hg012 (hgK 3)
  have hwhole : K012.space ∪ (K 3).space = squareAnnulus L d := by
    rw [hK012s, hK01s, hKs 0, hKs 1, hKs 2, hKs 3]
    exact union_four_strips hd.le (by linarith)
  refine ⟨E, g, hE, by simpa only [hwhole] using hall, hgE, hperiod, ?_⟩
  intro ha
  have hfun : (fun x : squareAnnulus L d => g x) = a ∘ E.symm := funext hg
  rw [hfun]
  exact ha.comp E.symm.isEmbedding

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SquareAnnulusBoundary
section
set_option maxHeartbeats 1200000
/-!
# The full boundary of the square annulus

The two extreme signed-depth levels are exactly the entire planar
frontier. This identifies the literal boundary used for the resolving
annulus in Dehn022, section 10; see Hatcher 2014, section 3.1,
printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- The open annulus is the open signed-depth band. -/
theorem interior_squareAnnulus {L d : ℝ} (hwidth : 2 * d < L) :
    interior (squareAnnulus L d) = depth L ⁻¹' Ioo (-d) d := by
  rw [squareAnnulus, sdiff_eq, interior_inter, interior_prod_eq,
    interior_Icc, interior_compl, closure_prod_eq,
    closure_Ioo (by linarith : d ≠ L - d)]
  ext p
  simp only [mem_inter_iff, mem_prod, mem_Ioo, mem_compl_iff, mem_Icc,
    mem_preimage, depth, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hy⟩, hn⟩
    refine ⟨⟨⟨hx.1, hy.1⟩, ⟨by linarith [hx.2], by linarith [hy.2]⟩⟩, ?_⟩
    by_contra h
    have h' := le_min_iff.mp (le_of_not_gt h)
    have hxy := le_min_iff.mp h'.1
    have hxy' := le_min_iff.mp h'.2
    exact hn ⟨⟨hxy.1, by linarith [hxy'.1]⟩, ⟨hxy.2, by linarith [hxy'.2]⟩⟩
  · rintro ⟨⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩, h⟩
    refine ⟨⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩, ?_⟩
    rintro ⟨⟨ha, hb⟩, ⟨hc, he⟩⟩
    have hl : d ≤ min (min p.1 p.2) (min (L - p.1) (L - p.2)) :=
      le_min (le_min ha hc) (le_min (by linarith) (by linarith))
    exact (not_lt_of_ge hl) h

/-- Every point of the closed annulus is on its frontier precisely at
one of the two extreme depth levels. -/
theorem mem_frontier_squareAnnulus_iff {L d : ℝ} (hd : 0 < d)
    (hwidth : 2 * d < L) {p : ℝ × ℝ} (hp : p ∈ squareAnnulus L d) :
    p ∈ frontier (squareAnnulus L d) ↔ |depth L p| = d := by
  have hclosed : IsClosed (squareAnnulus L d) :=
    (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
  rw [frontier, hclosed.closure_eq, mem_sdiff, and_iff_right hp,
    interior_squareAnnulus hwidth]
  have hbounds := mem_squareAnnulus_iff_depth.mp hp
  simp only [mem_preimage, mem_Ioo]
  constructor
  · intro h
    rcases lt_or_eq_of_le hbounds.1 with hlo | he
    · rcases lt_or_eq_of_le hbounds.2 with hhi | he
      · exact (h ⟨hlo, hhi⟩).elim
      · rw [he, abs_of_pos hd]
    · rw [← he, abs_neg, abs_of_pos hd]
  · intro he h
    have hlt : |depth L p| < d := abs_lt.mpr h
    linarith

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.AnnulusBoundaryParameters
section
set_option maxHeartbeats 1200000
/-!
# Complete period parameters on the closed square annulus

Every point, including either boundary and the period seam, has an
actual full-period parameter with its literal signed depth. This keeps
whole boundary identifications in the circle attachment of Dehn022,
section 10; see Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace PLAnnularStrip

/-- An actual full-period parameter exists at every literal annulus
point, and its transverse coordinate is precisely the signed depth. -/
theorem exists_period_parameter_of_depth {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) (p : squareAnnulus L d) :
    ∃ s ∈ Icc 0 (4 * L),
      (p : ℝ × ℝ) = annulusMap L (by linarith) ((s : AddCircle (4 * L)), depth L p) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨E, hE⟩ := exists_annulus_homeomorph hL hd.le hwidth
  let q := E.symm p
  let s : ℝ := AddCircle.equivIco (4 * L) 0 q.1
  have hs : s ∈ Icc 0 (4 * L) :=
    ⟨(AddCircle.equivIco (4 * L) 0 q.1).property.1,
      by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 q.1).property.2.le⟩
  have hsq : (s : AddCircle (4 * L)) = q.1 := AddCircle.coe_equivIco
  have hpoint : (p : ℝ × ℝ) = annulusMap L hL (q.1, q.2) := by
    rw [← hE q]
    exact congrArg Subtype.val (E.apply_symm_apply p).symm
  have hdepth : depth L p = (q.2 : ℝ) := by
    rw [hpoint]
    exact depth_annulusMap hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (by norm_num)) hwidth) q.1
  exact ⟨s, hs, by rw [hsq, hdepth]; exact hpoint⟩

end PLAnnularStrip
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusPeriod
section
set_option maxHeartbeats 1200000
/-!
# The actual finite PL source annulus of a periodic strip

A finite PL strip with exactly the period fibers constructs its annulus
homeomorphism onto the complete image, including both boundary levels.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip

namespace Dehn

theorem exists_finite_square_annulus_complex {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = squareAnnulus L d := by
  have hpiece (i : Fin 4) : ∃ K : SimplicialComplex ℝ (ℝ × ℝ),
      K.faces.Finite ∧ K.space = stripRegion L d i := by
    obtain ⟨c, hc, _⟩ := exists_rotated_strip_charts hd hwidth i
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc.symm
    exact ⟨K, hK, hKs⟩
  choose K hK hKs using hpiece
  obtain ⟨A, hA, hAs, _⟩ := SimplicialComplex.exists_finite_triangulation_iUnion K hK
  refine ⟨A, hA, hAs.trans ?_⟩
  simp only [hKs]
  rw [← union_four_strips hd.le (show 2 * d < L by linarith)]
  ext x
  simp [Fin.exists_fin_succ, or_assoc, stripRegion]

theorem annulus_period_point_mem {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (s : AddCircle (4 * L)) (u : Icc (-d) d) :
    annulusMap L (by linarith) (s, u) ∈ squareAnnulus L d := by
  apply mem_squareAnnulus_iff_depth.mpr
  rw [depth_annulusMap (by linarith)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr u.property) (by norm_num)) hwidth)]
  exact u.property

theorem exists_finitePL_annulus_of_periodic_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (φ : (ℝ × ℝ) → E) (hφ : FinitePiecewiseAffineOn φ (rectangle (4 * L) d))
    (hfib : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : AddCircle (4 * L)) = (y.1 : AddCircle (4 * L))) :
    ∃ c : squareAnnulus L d ≃ₜ (φ '' rectangle (4 * L) d),
      c.IsFinitePL ∧ c.symm.IsFinitePL ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          annulus_period_point_mem hd hwidth _ u⟩ : E) = φ (s, u)) ∧
      ∀ p : squareAnnulus L d, ∀ s ∈ Icc 0 (4 * L),
        (p : ℝ × ℝ) = annulusMap L (by linarith)
          ((s : AddCircle (4 * L)), depth L p) →
        (c p : E) = φ (s, depth L p) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hend (u : Icc (-d) d) : φ (0, u) = φ (4 * L, u) :=
    (hfib _ ⟨⟨le_rfl, by positivity⟩, u.property⟩
      _ ⟨⟨by positivity, le_rfl⟩, u.property⟩).mpr
        ⟨rfl, by simp only [AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : AddCircle (4 * L) × Icc (-d) d → E := fun p ↦
    AddCircle.liftIco (4 * L) 0 (fun s ↦ φ (s, p.2)) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : AddCircle (4 * L)), u) = φ (s, u) :=
    AddCircle.liftIco_zero_coe_apply_Icc (hend u) hs
  have hac : Continuous a := by
    apply AddCircle.continuous_parametric_liftIco
      (fun p : ℝ × Icc (-d) d ↦ φ (p.1, p.2))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p ↦ ⟨p.1.property, p.2.property⟩), hend]
  have hrep (z : AddCircle (4 * L)) : ∃ s ∈ Icc 0 (4 * L), (s : AddCircle (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ h
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at h
    obtain ⟨huv, hst⟩ := (hfib _ ⟨hs, u.property⟩ _ ⟨ht, v.property⟩).mp h
    exact Prod.ext hst (Subtype.ext huv)
  let e : Unit → OpenPartialHomeomorph E E := fun _ ↦ OpenPartialHomeomorph.refl E
  have hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid E := by
    intro i j
    exact StructureGroupoid.trans _ (StructureGroupoid.symm _
      (StructureGroupoid.id_mem _)) (StructureGroupoid.id_mem _)
  obtain ⟨K, hK, hKs, hAff⟩ := hφ
  have hφPL : PolyhedralPLInCharts e φ (rectangle (4 * L) d) := by
    have hh := polyhedralPLInCharts_of_one_chart_inverse (e := e) K hK
      (show FinitePiecewiseAffineOn φ K.space from ⟨K, hK, rfl, hAff⟩) ()
      (fun _ _ ↦ mem_univ _)
    simpa only [e, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      Function.id_comp, hKs] using hh
  obtain ⟨A, g, hA, hgPL, hgA, hgperiod, hgemb⟩ :=
    exists_square_annulus_map_of_period hcompat hd hwidth φ hφPL a ha
  have hgembedding := hgemb ((hac.isClosedEmbedding hai).isEmbedding)
  obtain ⟨J, hJ, hJs⟩ := exists_finite_square_annulus_complex hd hwidth
  have hg : FinitePiecewiseAffineOn g (squareAnnulus L d) := by
    have hh := (hJs.symm ▸ hgPL).finitePiecewiseAffineOn_fixed_chart hcompat J hJ ()
      (fun _ _ ↦ mem_univ _)
    simpa only [e, OpenPartialHomeomorph.refl_apply, Function.id_comp, hJs] using hh
  have hgi : InjOn g (squareAnnulus L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hgembedding.injective (show
      (fun p : squareAnnulus L d ↦ g p) ⟨x, hx⟩ =
        (fun p : squareAnnulus L d ↦ g p) ⟨y, hy⟩ from hxy))
  have himage : g '' squareAnnulus L d = φ '' rectangle (4 * L) d := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxval⟩ := exists_period_parameter_of_depth hd hwidth ⟨x, hx⟩
      have hu := mem_squareAnnulus_iff_depth.mp hx
      exact ⟨(s, depth L x), ⟨hs, hu⟩,
        (hgperiod s hs ⟨depth L x, hu⟩).symm.trans (congrArg g hxval.symm)⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      exact ⟨A ((s : AddCircle (4 * L)), ⟨u, hu⟩),
        (A ((s : AddCircle (4 * L)), ⟨u, hu⟩)).property,
        (hgA _).trans (ha s hs ⟨u, hu⟩)⟩
  obtain ⟨c, hc, hcval⟩ := hg.exists_homeomorph_image hgi
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.IsFinitePL := by
    obtain ⟨f, hf, hfval⟩ := hc
    exact ⟨f, hf, hfval⟩
  refine ⟨c', hc', hc'.symm, ?_, ?_⟩
  · intro s hs u
    exact (hcval _).trans (hgperiod s hs u)
  · intro p s hs hp
    exact (hcval p).trans ((congrArg g hp).trans
      (hgperiod s hs ⟨depth L p, mem_squareAnnulus_iff_depth.mp p.property⟩))

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusReflection
section
set_option maxHeartbeats 1200000
/-!
# Reversing the depth of the actual finite PL square annulus

Reflect the transverse coordinate of the whole period strip and descend
the resulting map. The resulting finite PL homeomorphism exchanges the
two entire boundary components and retains the circle coordinate.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

theorem exists_square_annulus_depth_reflection {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) :
    ∃ r : squareAnnulus L d ≃ₜ squareAnnulus L d, r.IsFinitePL ∧
      (∀ p, depth L (r p) = -depth L p) ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (r ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          annulus_period_point_mem hd hwidth _ u⟩ : ℝ × ℝ) =
          annulusMap L (by linarith) ((s : AddCircle (4 * L)), -(u : ℝ)) := by
  let h : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hh (x : ℝ × ℝ) : h x = (x.1, -x.2) := rfl
  have hhs (x : ℝ × ℝ) : h.symm x = (x.1, -x.2) := rfl
  have him : h.symm '' rectangle (4 * L) d = rectangle (4 * L) d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ Icc (-d) d
      constructor <;> linarith [hy.2.1, hy.2.2]
    · intro hx
      refine ⟨h x, ⟨hx.1, ?_⟩, h.symm_apply_apply x⟩
      change -x.2 ∈ Icc (-d) d
      constructor <;> linarith [hx.2.1, hx.2.2]
  let φ : (ℝ × ℝ) → (ℝ × ℝ) := wrappedStripMap L ∘ h
  have hφ : FinitePiecewiseAffineOn φ (rectangle (4 * L) d) := by
    have hf := (finitePiecewiseAffineOn_wrappedStripMap hd hwidth).precomp_affineEquiv
      h.toContinuousAffineEquiv
    change FinitePiecewiseAffineOn φ (h.symm '' rectangle (4 * L) d) at hf
    simpa only [him] using hf
  have hval (x : ℝ × ℝ) (hx : x ∈ rectangle (4 * L) d) :
      φ x = annulusMap L (by linarith) ((x.1 : AddCircle (4 * L)), -x.2) := by
    have hn : 4 * |-x.2| < L := by
      rw [abs_neg]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (abs_le.mpr hx.2) (by norm_num)) hwidth
    exact (annulusMap_coe (by linarith) hn hx.1).symm
  have hneg {x : ℝ} (hx : x ∈ Icc (-d) d) : -x ∈ Icc (-d) d := by
    constructor <;> linarith [hx.1, hx.2]
  have hfib : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : AddCircle (4 * L)) = (y.1 : AddCircle (4 * L)) := by
    intro x hx y hy
    rw [hval x hx, hval y hy]
    constructor
    · intro he
      have he' := injective_annulusMap (by linarith : 0 < L) hwidth
        (a₁ := ((x.1 : AddCircle (4 * L)), ⟨-x.2, hneg hx.2⟩))
        (a₂ := ((y.1 : AddCircle (4 * L)), ⟨-y.2, hneg hy.2⟩)) he
      exact ⟨neg_injective (congrArg (fun p => (p.2 : ℝ)) he'), congrArg Prod.fst he'⟩
    · rintro ⟨hu, hs⟩
      rw [hu, hs]
  have hrange : φ '' rectangle (4 * L) d = squareAnnulus L d := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hval x hx]
      exact annulus_period_point_mem hd hwidth _ ⟨-x.2, hneg hx.2⟩
    · intro hp
      obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth ⟨p, hp⟩
      have hu := mem_squareAnnulus_iff_depth.mp hp
      refine ⟨(s, -depth L p), ⟨hs, hneg hu⟩, ?_⟩
      rw [hval _ ⟨hs, hneg hu⟩, neg_neg]
      exact hsp.symm
  obtain ⟨c, hc, _, hperiod, hpoint⟩ :=
    exists_finitePL_annulus_of_periodic_strip hd hwidth φ hφ hfib
  let r := c.trans (Homeomorph.setCongr hrange)
  have hr : r.IsFinitePL := by
    obtain ⟨f, hf, hcf⟩ := hc
    exact ⟨f, hf, hcf⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro p
    obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth p
    change depth L (c p) = -depth L p
    rw [hpoint p s hs hsp, hval _ ⟨hs, mem_squareAnnulus_iff_depth.mp p.property⟩]
    apply depth_annulusMap (by linarith)
    rw [abs_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr
      (mem_squareAnnulus_iff_depth.mp p.property)) (by norm_num)) hwidth
  · intro s hs u
    exact (hperiod s hs u).trans (hval _ ⟨hs, u.property⟩)

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.DisjointPolygonNesting
section
set_option maxHeartbeats 1200000
/-!
# Regions of disjoint planar polygon boundaries

A connected polygon boundary avoiding another boundary lies in
one complementary region. Strict boundary nesting gives containment
of the entire closed disk in the open region. See Alexander 1924,
p. 7, Erickson pp. 2--4, 8--10 and M76 derivation 122.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Two disjoint simple polygon boundaries are nested in one
of the other's two complementary regions. See Alexander p. 7
and M76 derivation 122. -/
theorem boundary_subset_inside_or_outside_of_disjoint {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdisj : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    Q.boundary ℝ ⊆ P.inside ∨ Q.boundary ℝ ⊆ P.outside := by
  apply (Q.isConnected_boundary hQ hinjQ).isPreconnected.subset_or_subset
    (P.isOpen_inside hP hinjP) (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
  rw [← P.compl_boundary_eq_inside_union_outside]
  intro x hx hxb
  exact Set.disjoint_left.mp hdisj hxb hx

/-- A polygon boundary strictly inside another simple polygon
has its entire closed region there. See Alexander p. 7 and
M76 derivation 122. -/
theorem closure_inside_subset_inside_of_boundary_subset_inside {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hboundary : Q.boundary ℝ ⊆ P.inside) : closure Q.inside ⊆ P.inside := by
  rw [closure_eq_self_union_frontier, Q.frontier_inside hQ hinjQ]
  exact union_subset
    (P.inside_subset_inside_of_boundary_subset Q hP hinjP hQ hinjQ
      (hboundary.trans subset_closure)) hboundary

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceRegions
section
set_option maxHeartbeats 1200000
/-!
# Canonical source disks for two interior polygonal circles

Disjoint simple polygon boundaries determine actual bounded closed PL
disks. Their source regions are nested with strict interior containment
or are disjoint, and boundary containment in the open source square
implies the same containment for the whole disks. This is the source
region prerequisite for Dehn022, section 10 (identity monodromy), in
Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Two disjoint simple polygon boundaries have strictly nested or
disjoint canonical closed regions. -/
theorem closed_inside_nested_or_disjoint {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdisj : Disjoint (P.boundary ℝ) (Q.boundary ℝ)) :
    closure P.inside ⊆ Q.inside ∨ closure Q.inside ⊆ P.inside ∨
      Disjoint (closure P.inside) (closure Q.inside) := by
  rcases P.boundary_subset_inside_or_outside_of_disjoint Q hP hinjP hQ hinjQ hdisj
      with hQP | hQP
  · exact Or.inr (Or.inl
      (P.closure_inside_subset_inside_of_boundary_subset_inside Q hP hinjP hQ hinjQ hQP))
  rcases Q.boundary_subset_inside_or_outside_of_disjoint P hQ hinjQ hP hinjP hdisj.symm
      with hPQ | hPQ
  · exact Or.inl
      (Q.closure_inside_subset_inside_of_boundary_subset_inside P hQ hinjQ hP hinjP hPQ)
  have hsplit : P.inside ⊆ Q.inside ∨ P.inside ⊆ Q.outside := by
    apply (P.isConnected_inside hP hinjP).isPreconnected.subset_or_subset
      (Q.isOpen_inside hQ hinjQ) (Q.isOpen_outside hQ hinjQ) Q.disjoint_inside_outside
    rw [← Q.compl_boundary_eq_inside_union_outside]
    intro x hx hxb
    exact Set.disjoint_left.mp P.disjoint_inside_outside hx (hQP hxb)
  have hinside : Disjoint P.inside Q.inside := by
    rcases hsplit with hsub | hsub
    · obtain ⟨x, hxb⟩ := (P.isConnected_boundary hP hinjP).nonempty
      have hxcl : x ∈ closure P.inside := by
        rw [← P.frontier_inside hP hinjP] at hxb
        exact frontier_subset_closure hxb
      have hx := closure_mono hsub hxcl
      rw [Q.closure_inside hQ hinjQ] at hx
      exact (hx (hPQ hxb)).elim
    · exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp Q.disjoint_inside_outside hy (hsub hx)
  apply Or.inr ∘ Or.inr
  rw [Set.disjoint_iff_inter_eq_empty,
    P.closure_inside_inter_eq_boundary_inter Q hP hinjP hQ hinjQ hinside]
  exact Set.disjoint_iff_inter_eq_empty.mp hdisj

end Polygon

namespace Dehn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In any linear coordinates on the plane, the canonical closed region
is a finite PL disk with its literal polygon boundary. Every convex
neighborhood of the boundary contains this entire disk. -/
theorem polygon_source_region {n : ℕ} (P : Polygon E (n + 3))
    (e : E ≃L[ℝ] (ℝ × ℝ))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {U : Set E} (hU : Convex ℝ U) (hPU : P.boundary ℝ ⊆ U) :
    IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) ∧
      interior (closure P.inside) = P.inside ∧
      frontier (closure P.inside) = P.boundary ℝ ∧
      closure P.inside ⊆ U := by
  let Q := P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.affineImage_of_leftInvOn hP hinj
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  have hcl : closure Q.inside = e '' closure P.inside := P.closure_inside_linearImage e
  have hb : Q.boundary ℝ = e '' P.boundary ℝ := P.affineImage_boundary _
  have hi : Q.inside = e '' P.inside := P.inside_linearImage e
  have hd := (Q.isFinitePLBallPair_closed_inside hQ.2.1 hQ.1).affine_image
    e.symm.toContinuousLinearMap.toContinuousAffineMap e.symm.injective.injOn
  have hball : IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
    simpa only [hcl, hb, image_image, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, image_id'] using hd
  refine ⟨hball, ?_, ?_, ?_⟩
  · apply e.injective.image_injective
    have hei : e '' interior (closure P.inside) = interior (e '' closure P.inside) :=
      e.toHomeomorph.image_interior _
    rw [hei, ← hcl, ← hi]
    exact Q.interior_closure_inside hQ.2.1 hQ.1
  · apply e.injective.image_injective
    have hef : e '' frontier (closure P.inside) = frontier (e '' closure P.inside) :=
      e.toHomeomorph.image_frontier _
    rw [hef, ← hcl, ← hb]
    exact Q.frontier_closure_inside hQ.2.1 hQ.1
  · have hcontained : closure Q.inside ⊆ e '' U :=
      Q.closure_inside_subset_convex hQ.2.1 hQ.1
        (hU.linear_image e.toLinearMap) (by
          rintro _ ⟨i, rfl⟩
          exact ⟨P i, hPU (P.vertex_mem_boundary i), rfl⟩)
    intro x hx
    exact e.injective.mem_set_image.mp (hcontained (hcl ▸ mem_image_of_mem e hx))

/-- Disjoint simple polygons in the original source square bound
canonical finite PL disks strictly inside that square. Their full
boundaries are the given polygons, and the disks satisfy the three
source-region alternatives needed before circle surgery. -/
theorem interior_polygon_source_regions {m n : ℕ}
    (P : Polygon (Fin 2 → ℝ) (m + 3)) (Q : Polygon (Fin 2 → ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdisj : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (hPsq : P.boundary ℝ ⊆ Metric.ball 0 1)
    (hQsq : Q.boundary ℝ ⊆ Metric.ball 0 1) :
    IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) ∧
      IsFinitePLBallPair (ℝ × ℝ) (closure Q.inside) (Q.boundary ℝ) ∧
      interior (closure P.inside) = P.inside ∧
      interior (closure Q.inside) = Q.inside ∧
      frontier (closure P.inside) = P.boundary ℝ ∧
      frontier (closure Q.inside) = Q.boundary ℝ ∧
      closure P.inside ⊆ Metric.ball 0 1 ∧
      closure Q.inside ⊆ Metric.ball 0 1 ∧
      (closure P.inside ⊆ interior (closure Q.inside) ∨
        closure Q.inside ⊆ interior (closure P.inside) ∨
        Disjoint (closure P.inside) (closure Q.inside)) := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  obtain ⟨hdP, hiP, hfP, hsP⟩ := polygon_source_region P e hP hinjP (convex_ball _ _) hPsq
  obtain ⟨hdQ, hiQ, hfQ, hsQ⟩ := polygon_source_region Q e hQ hinjQ (convex_ball _ _) hQsq
  refine ⟨hdP, hdQ, hiP, hiQ, hfP, hfQ, hsP, hsQ, ?_⟩
  let P' := P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap
  let Q' := Q.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.affineImage_of_leftInvOn hP hinjP
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  have hq := Q.affineImage_of_leftInvOn hQ hinjQ
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  have hd : Disjoint (P'.boundary ℝ) (Q'.boundary ℝ) := by
    change Disjoint ((P.affineImage _).boundary ℝ) ((Q.affineImage _).boundary ℝ)
    rw [P.affineImage_boundary, Q.affineImage_boundary]
    exact hdisj.image e.injective.injOn (subset_univ _) (subset_univ _)
  have halt := P'.closed_inside_nested_or_disjoint Q' hp.2.1 hp.1 hq.2.1 hq.1 hd
  change closure (P.affineImage _).inside ⊆ (Q.affineImage _).inside ∨
    closure (Q.affineImage _).inside ⊆ (P.affineImage _).inside ∨ _ at halt
  rw [P.closure_inside_linearImage e, Q.closure_inside_linearImage e,
    P.inside_linearImage e, Q.inside_linearImage e] at halt
  rw [hiP, hiQ]
  rcases halt with h | h | h
  · exact Or.inl (fun x hx => e.injective.mem_set_image.mp (h (mem_image_of_mem e hx)))
  · exact Or.inr (Or.inl
      (fun x hx => e.injective.mem_set_image.mp (h (mem_image_of_mem e hx))))
  · exact Or.inr (Or.inr (Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp h (mem_image_of_mem e hx) (mem_image_of_mem e hy)))

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Regions.FinitePLBallReplacement
section
set_option maxHeartbeats 1200000
/-!
# Replacing one ball piece inside a finite PL ball

A prescribed map of the retained complement extends across the
replaced ball. When the outer boundary lies in that complement,
its exact image remains the boundary of the new ball. See
Alexander 1924, pp. 7--8, Hudson 1969, pp. 15--19 and
M76 derivation 227.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {V W X Y : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Replacing a finite PL ball piece preserves the ambient ball
pair and the prescribed outer boundary image, without a ball
assumption on the retained complement. The union chart retains
both pieces. See Alexander pp. 7--8 and derivation 227. -/
theorem IsFinitePLBallPair.exists_piece_replacement
    {a b q c : Set X} {A B Q : Set Y}
    (hs : IsFinitePLBallPair V (a ∪ b) c)
    (ha : IsFinitePLBallPair W a q) (hA : IsFinitePLBallPair W A Q)
    (hinter : a ∩ b = q) (hInter : A ∩ B = Q) (hcb : c ⊆ b)
    (e : b ≃ₜ B) (he : e.IsFinitePL)
    (hmem : ∀ x : b, (x : X) ∈ q ↔ (e x : Y) ∈ Q)
    {f : X → Y} (hf : ∀ x : b, (e x : Y) = f x) :
    IsFinitePLBallPair V (A ∪ B) (f '' c) ∧
      ∃ H : (a ∪ b : Set X) ≃ₜ (A ∪ B : Set Y), H.IsFinitePL ∧
        (∀ x : b, (H ⟨x, Or.inr x.property⟩ : Y) = f x) ∧
        (∀ x : (a ∪ b : Set X), (x : X) ∈ a ↔ (H x : Y) ∈ A) ∧
        (∀ x : (a ∪ b : Set X), (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
        ∀ x : (a ∪ b : Set X), (x : X) ∈ c ↔ (H x : Y) ∈ f '' c := by
  obtain ⟨H, hH, hkeep, hHa, hHb⟩ :=
    ha.exists_union_homeomorph_of_boundary_piece hA hinter hInter e he hmem
  have hval (x : b) : (H ⟨x, Or.inr x.property⟩ : Y) = f x :=
    (congrArg (fun y : (A ∪ B : Set Y) => (y : Y)) (hkeep x)).trans (hf x)
  have hboundary (x : (a ∪ b : Set X)) : (x : X) ∈ c ↔ (H x : Y) ∈ f '' c := by
    constructor
    · intro hx
      exact ⟨x, hx, (hval ⟨x, hcb hx⟩).symm⟩
    · rintro ⟨y, hy, hyx⟩
      have hEq : H ⟨y, Or.inr (hcb hy)⟩ = H x :=
        Subtype.ext ((hval ⟨y, hcb hy⟩).trans hyx)
      have hyx' : y = (x : X) := congrArg Subtype.val (H.injective hEq)
      exact hyx' ▸ hy
  have houter : f '' c ⊆ A ∪ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr (hf ⟨x, hcb hx⟩ ▸ (e ⟨x, hcb hx⟩).property)
  have hball : IsFinitePLBallPair V (A ∪ B) (f '' c) := by
    apply hs.of_homeomorph houter H.symm hH.symm
    intro y
    simpa only [H.apply_symm_apply] using (hboundary (H.symm y)).symm
  exact ⟨hball, H, hH, hval, hHa, hHb, hboundary⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusCap
section
set_option maxHeartbeats 1200000
/-!
# Canonical polygon regions after filling an annulus cap

Cap the actual finite PL annulus on its empty Jordan side. The resulting
finite PL disk identifies the other canonical polygon region and the
literal annular difference. This is source geometry for Dehn022, section 10;
see Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace Dehn

local notation "P2" => (ℝ × ℝ)

/-- The literal full polygon boundary identifies any planar finite PL
disk with the canonical closed Jordan inside. -/
theorem polygon_closed_inside_eq_of_ball_pair {n : ℕ}
    (P : Polygon P2 (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {D : Set P2}
    (hD : IsFinitePLBallPair P2 D (P.boundary ℝ)) : closure P.inside = D := by
  have hi := P.inside_eq_of_open_bounded_frontier hP hinjP isOpen_interior
    (hD.isCompact.isBounded.subset interior_subset)
    (hD.isConnected_interior_of_finrank_eq rfl).nonempty
    (hD.frontier_interior_of_finrank_eq rfl)
  rw [hi]
  exact hD.closure_interior_of_finrank_eq rfl

/-- Replacing an actual disk cap along a finite PL annulus identifies
the two canonical polygon regions. The cap is constructed by the
finite PL piece-replacement theorem. -/
theorem polygon_annulus_region_of_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b q r : Set E} {T : Set P2} {m n : ℕ}
    (hs : IsFinitePLBallPair P2 (a ∪ b) r) (ha : IsFinitePLBallPair P2 a q)
    (hinter : a ∩ b = q) (hrb : r ⊆ b)
    (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (e : b ≃ₜ T) (he : e.IsFinitePL)
    (hmem : ∀ x : b, (x : E) ∈ q ↔ (e x : P2) ∈ P.boundary ℝ)
    (hcap : closure P.inside ∩ T = P.boundary ℝ)
    {f : E → P2} (hf : ∀ x : b, (e x : P2) = f x)
    (hrim : f '' r = Q.boundary ℝ) :
    closure P.inside ⊆ Q.inside ∧ T = closure Q.inside \ P.inside := by
  obtain ⟨hball, _⟩ := hs.exists_piece_replacement ha
    (P.isFinitePLBallPair_closed_inside hP hinjP) hinter hcap hrb e he hmem hf
  rw [hrim] at hball
  have hclosed : closure Q.inside = closure P.inside ∪ T :=
    polygon_closed_inside_eq_of_ball_pair Q hQ hinjQ hball
  have hboundary : P.boundary ℝ ⊆ Q.inside := by
    intro x hx
    have hcl : x ∈ closure Q.inside := hclosed.symm ▸ Or.inl
      ((P.isFinitePLBallPair_closed_inside hP hinjP).1 hx)
    rw [closure_eq_self_union_frontier, Q.frontier_inside hQ hinjQ] at hcl
    exact hcl.resolve_right (Set.disjoint_left.mp hdis hx)
  refine ⟨Q.closure_inside_subset_inside_of_boundary_subset_inside P
    hQ hinjQ hP hinjP hboundary, ?_⟩
  rw [hclosed]
  ext x
  constructor
  · intro hx
    refine ⟨Or.inr hx, ?_⟩
    intro hxi
    have hxb : x ∈ P.boundary ℝ := hcap ▸ And.intro (subset_closure hxi) hx
    exact hxi.1 hxb
  · rintro ⟨hx | hx, hxi⟩
    · have hxb : x ∈ P.boundary ℝ := by
        rw [closure_eq_self_union_frontier, P.frontier_inside hP hinjP] at hx
        exact hx.resolve_left hxi
      exact (hcap.symm ▸ hxb).2
    · exact hx

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusSquares
section
set_option maxHeartbeats 1200000
/-!
# Actual source squares and boundary polygons of a square annulus

The signed depth identifies the two literal square boundaries. Finite
PL boundary images produce simple polygons without a polygon supplier.
-/

set_option autoImplicit false

open Set Geometry Metric PLAnnularStrip
open PoincareMT.M76.Dehn

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)

def annulusSquare (L u : ℝ) : Set P2 := Icc u (L - u) ×ˢ Icc u (L - u)

theorem mem_annulusSquare_iff (L u : ℝ) (p : P2) :
    p ∈ annulusSquare L u ↔ u ≤ depth L p := by
  simp only [annulusSquare, mem_prod, mem_Icc, depth, le_min_iff]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    exact ⟨⟨hx, hy⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem mem_interior_annulusSquare_iff (L u : ℝ) (p : P2) :
    p ∈ interior (annulusSquare L u) ↔ u < depth L p := by
  simp only [annulusSquare, interior_prod_eq, interior_Icc, mem_prod,
    mem_Ioo, depth, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
    exact ⟨⟨hx, hy⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx, hy⟩, ⟨hx', hy'⟩⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem mem_frontier_annulusSquare_iff (L u : ℝ) (p : P2) :
    p ∈ frontier (annulusSquare L u) ↔ depth L p = u := by
  have hc : IsClosed (annulusSquare L u) := isClosed_Icc.prod isClosed_Icc
  rw [frontier, hc.closure_eq, mem_sdiff, mem_annulusSquare_iff,
    mem_interior_annulusSquare_iff]
  exact ⟨fun h => le_antisymm (le_of_not_gt h.2) h.1, fun h => by simp [h]⟩

theorem isFinitePLBallPair_annulusSquare {L u : ℝ} (hu : 2 * u < L) :
    IsFinitePLBallPair P2 (annulusSquare L u) (frontier (annulusSquare L u)) := by
  have h := (isFinitePLBallPair_Icc (by linarith : u < L - u)).prod
    (isFinitePLBallPair_Icc (by linarith : u < L - u))
  exact (h.frontier_eq_of_finrank_eq rfl).symm ▸ h

theorem annulusSquare_partition {L d : ℝ} (hd : 0 < d) :
    annulusSquare L d ∪ squareAnnulus L d = annulusSquare L (-d) ∧
      annulusSquare L d ∩ squareAnnulus L d = frontier (annulusSquare L d) ∧
      frontier (annulusSquare L (-d)) ⊆ squareAnnulus L d := by
  refine ⟨?_, ?_, ?_⟩
  · ext p
    rw [mem_union, mem_annulusSquare_iff, mem_squareAnnulus_iff_depth,
      mem_annulusSquare_iff]
    simp only [mem_Icc]
    constructor
    · rintro (h | h)
      · linarith
      · exact h.1
    · intro h
      by_cases hp : d ≤ depth L p
      · exact Or.inl hp
      · exact Or.inr ⟨h, (lt_of_not_ge hp).le⟩
  · ext p
    rw [mem_inter_iff, mem_annulusSquare_iff, mem_squareAnnulus_iff_depth,
      mem_frontier_annulusSquare_iff]
    simp only [mem_Icc]
    constructor
    · exact fun h => le_antisymm h.2.2 h.1
    · intro h
      rw [h]
      exact ⟨le_rfl, by linarith, le_rfl⟩
  · intro p hp
    rw [mem_frontier_annulusSquare_iff] at hp
    rw [mem_squareAnnulus_iff_depth, hp]
    exact ⟨le_rfl, by linarith⟩

theorem exists_polygon_annulusSquare_frontier {L u : ℝ} (hu : 2 * u < L) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.HasSimplicialEdges ∧
      Function.Injective P ∧ P.boundary ℝ = frontier (annulusSquare L u) := by
  obtain ⟨e, he, heb⟩ := (isFinitePLBallPair_annulusSquare hu).exists_cube_chart
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨f, hf, hef⟩ := he.symm
  have hi : InjOn f (closedBall (0 : V2) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext
      ((hef ⟨x, hx⟩).trans (hxy.trans (hef ⟨y, hy⟩).symm))))
  have hsub : squareRimPolygon.boundary ℝ ⊆ closedBall (0 : V2) 1 := by
    rw [boundary_squareRimPolygon]
    exact sphere_subset_closedBall
  obtain ⟨n, P, hPi, hPs, hPb⟩ := squareRimPolygon.exists_polygon_finitePL_image
    hasSimplicialEdges_squareRimPolygon injective_squareRimPolygon hf hsub (hi.mono hsub)
  refine ⟨n, P, hPs, hPi, hPb.trans ?_⟩
  rw [boundary_squareRimPolygon]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hef ⟨x, sphere_subset_closedBall hx⟩]
    apply (heb (e.symm ⟨x, sphere_subset_closedBall hx⟩)).mpr
    rw [e.apply_symm_apply, frontier_closedBall _ one_ne_zero]
    exact hx
  · intro hy
    let y' : annulusSquare L u := ⟨y, (isClosed_Icc.prod isClosed_Icc).frontier_subset hy⟩
    refine ⟨e y', ?_, ?_⟩
    · have h := (heb y').mp hy
      rwa [frontier_closedBall _ one_ne_zero] at h
    · rw [← hef, e.symm_apply_apply]

/-- Each entire depth boundary of the embedded annulus is an actual
simple finite polygon, with the exact pointwise boundary equation. -/
theorem exists_polygon_square_annulus_boundary {T : Set P2} {L d u : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) (hu : u = -d ∨ u = d)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL) :
    ∃ (n : ℕ) (P : Polygon P2 (n + 3)), P.HasSimplicialEdges ∧
      Function.Injective P ∧
      P.boundary ℝ ⊆ T ∧
      ∀ p : squareAnnulus L d, (c p : P2) ∈ P.boundary ℝ ↔ depth L p = u := by
  obtain ⟨n, Q, hQ, hQi, hQb⟩ := exists_polygon_annulusSquare_frontier
    (L := L) (u := u) (by rcases hu with rfl | rfl <;> linarith)
  obtain ⟨f, hf, hcf⟩ := hc
  have hsub : Q.boundary ℝ ⊆ squareAnnulus L d := by
    intro p hp
    have he := (mem_frontier_annulusSquare_iff L u p).mp (hQb ▸ hp)
    rw [mem_squareAnnulus_iff_depth, he]
    rcases hu with rfl | rfl <;> constructor <;> linarith
  have hi : InjOn f (squareAnnulus L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hcf ⟨x, hx⟩).trans (hxy.trans (hcf ⟨y, hy⟩).symm))))
  obtain ⟨m, P, hPi, hP, hPb⟩ := Q.exists_polygon_finitePL_image hQ hQi hf hsub (hi.mono hsub)
  refine ⟨m, P, hP, hPi, ?_, ?_⟩
  · rintro y hy
    obtain ⟨x, hx, rfl⟩ := hPb ▸ hy
    rw [← hcf ⟨x, hsub hx⟩]
    exact (c ⟨x, hsub hx⟩).property
  · intro p
    rw [hPb, hcf p]
    constructor
    · rintro ⟨x, hx, hxp⟩
      have he := hi (hsub hx) p.property hxp
      exact (mem_frontier_annulusSquare_iff L u p).mp (he ▸ (hQb ▸ hx))
    · intro hp
      exact ⟨p, hQb.symm ▸ (mem_frontier_annulusSquare_iff L u p).mpr hp, rfl⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusSides
section
set_option maxHeartbeats 1200000
/-!
# Choosing the empty Jordan side of an embedded annulus

Removing either whole depth boundary leaves the image of a connected
half-open period rectangle. Jordan separation then forces at least one
of the two canonical polygon interiors to miss the entire band.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

local notation "P2" => (ℝ × ℝ)

theorem isPreconnected_squareAnnulus_sdiff_depth {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) (side : Bool) :
    IsPreconnected (squareAnnulus L d \ {p | depth L p = if side then d else -d}) := by
  let J : Set ℝ := if side then Ico (-d) d else Ioc (-d) d
  have hJ (u : ℝ) : u ∈ J ↔ u ∈ Icc (-d) d ∧ u ≠ if side then d else -d := by
    cases side
    · change (-d < u ∧ u ≤ d) ↔ (-d ≤ u ∧ u ≤ d) ∧ u ≠ -d
      exact ⟨fun h => ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩,
        fun h => ⟨lt_of_le_of_ne h.1.1 h.2.symm, h.1.2⟩⟩
    · change (-d ≤ u ∧ u < d) ↔ (-d ≤ u ∧ u ≤ d) ∧ u ≠ d
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩,
        fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩⟩
  have hJcv : Convex ℝ J := by
    cases side
    · exact convex_Ioc _ _
    · exact convex_Ico _ _
  have hsub : Icc (0 : ℝ) (4 * L) ×ˢ J ⊆ rectangle (4 * L) d :=
    fun _ hx => ⟨hx.1, (hJ _).mp hx.2 |>.1⟩
  have hdepth (p : P2) (hp : p ∈ rectangle (4 * L) d) :
      depth L (wrappedStripMap L p) = p.2 := by
    have ht : 4 * |p.2| < L := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_le.mpr hp.2) (by norm_num)) hwidth
    rw [← annulusMap_coe (by linarith) ht hp.1]
    exact depth_annulusMap (by linarith) ht _
  have himage : wrappedStripMap L '' (Icc (0 : ℝ) (4 * L) ×ˢ J) =
      squareAnnulus L d \ {p | depth L p = if side then d else -d} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨mem_squareAnnulus_iff_depth.mpr ?_, ?_⟩
      · rw [hdepth q (hsub hq)]
        exact (hJ q.2).mp hq.2 |>.1
      · change depth L (wrappedStripMap L q) ≠ _
        rw [hdepth q (hsub hq)]
        exact (hJ q.2).mp hq.2 |>.2
    · rintro ⟨hp, hne⟩
      obtain ⟨s, hs, hsp⟩ := exists_period_parameter_of_depth hd hwidth ⟨p, hp⟩
      have hu := mem_squareAnnulus_iff_depth.mp hp
      refine ⟨(s, depth L p), ⟨hs, (hJ _).mpr ⟨hu, hne⟩⟩, ?_⟩
      rw [← annulusMap_coe (by linarith)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (by norm_num)) hwidth) hs]
      exact hsp.symm
  rw [← himage]
  exact ((convex_Icc _ _).prod hJcv).isPreconnected.image _
    ((finitePiecewiseAffineOn_wrappedStripMap hd hwidth).continuousOn.mono hsub)

theorem isPreconnected_annulus_image_sdiff_boundary {T q : Set P2} {L d : ℝ}
    (hd : 0 < d) (hwidth : 4 * d < L) (side : Bool)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL)
    (hq : ∀ p : squareAnnulus L d, (c p : P2) ∈ q ↔
      depth L p = if side then d else -d) : IsPreconnected (T \ q) := by
  obtain ⟨f, hf, hcf⟩ := hc
  have himage : f '' (squareAnnulus L d \ {p | depth L p = if side then d else -d}) = T \ q := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hcf ⟨x, hx.1⟩]
      exact ⟨(c ⟨x, hx.1⟩).property, fun h => hx.2 ((hq ⟨x, hx.1⟩).mp h)⟩
    · rintro ⟨hy, hyq⟩
      let x := c.symm ⟨y, hy⟩
      have hcx : (c x : P2) = y := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨x, ⟨x.property, ?_⟩, (hcf x).symm.trans hcx⟩
      intro hx
      exact hyq (hcx ▸ (hq x).mpr hx)
  rw [← himage]
  exact (isPreconnected_squareAnnulus_sdiff_depth hd hwidth side).image _
    (hf.continuousOn.mono sdiff_subset)

/-- Two disjoint Jordan boundaries of a band with connected punctured
carriers cannot both enclose that band. One complete bounded inside
therefore meets it in exactly the corresponding boundary. -/
theorem polygon_annulus_exists_empty_inside {T : Set P2} {m n : ℕ}
    (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hPT : P.boundary ℝ ⊆ T) (hQT : Q.boundary ℝ ⊆ T)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (hconnP : IsPreconnected (T \ P.boundary ℝ))
    (hconnQ : IsPreconnected (T \ Q.boundary ℝ)) :
    closure P.inside ∩ T = P.boundary ℝ ∨ closure Q.inside ∩ T = Q.boundary ℝ := by
  have hsideP : T \ P.boundary ℝ ⊆ P.inside ∨ T \ P.boundary ℝ ⊆ P.outside := by
    apply hconnP.subset_or_subset (P.isOpen_inside hP hinjP)
      (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
    rw [← P.compl_boundary_eq_inside_union_outside]
    exact sdiff_subset_compl _ _
  have hsideQ : T \ Q.boundary ℝ ⊆ Q.inside ∨ T \ Q.boundary ℝ ⊆ Q.outside := by
    apply hconnQ.subset_or_subset (Q.isOpen_inside hQ hinjQ)
      (Q.isOpen_outside hQ hinjQ) Q.disjoint_inside_outside
    rw [← Q.compl_boundary_eq_inside_union_outside]
    exact sdiff_subset_compl _ _
  have hcapP (h : T \ P.boundary ℝ ⊆ P.outside) :
      closure P.inside ∩ T = P.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxT⟩
      by_contra hxb
      rw [P.closure_inside hP hinjP] at hx
      exact hx (h ⟨hxT, hxb⟩)
    · intro x hx
      exact ⟨(P.isFinitePLBallPair_closed_inside hP hinjP).1 hx, hPT hx⟩
  have hcapQ (h : T \ Q.boundary ℝ ⊆ Q.outside) :
      closure Q.inside ∩ T = Q.boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hxT⟩
      by_contra hxb
      rw [Q.closure_inside hQ hinjQ] at hx
      exact hx (h ⟨hxT, hxb⟩)
    · intro x hx
      exact ⟨(Q.isFinitePLBallPair_closed_inside hQ hinjQ).1 hx, hQT hx⟩
  rcases hsideP with hpin | hpout
  · rcases hsideQ with hqin | hqout
    · have hQP : Q.boundary ℝ ⊆ P.inside := fun x hx =>
        hpin ⟨hQT hx, fun hp => Set.disjoint_left.mp hdis hp hx⟩
      have hnest := P.closure_inside_subset_inside_of_boundary_subset_inside Q
        hP hinjP hQ hinjQ hQP
      obtain ⟨x, hx⟩ := (P.isConnected_boundary hP hinjP).nonempty
      have hxQ := hqin ⟨hPT hx, Set.disjoint_left.mp hdis hx⟩
      exact ((hnest (subset_closure hxQ)).1 hx).elim
    · exact Or.inr (hcapQ hqout)
  · exact Or.inl (hcapP hpout)

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.SourceAnnulusRegion
section
set_option maxHeartbeats 1200000
/-!
# Canonical polygon collars from actual embedded source annuli

Extract both finite polygon boundaries, choose the empty Jordan side,
and construct the filled disk by finite PL replacement. This identifies
the entire original annulus with a strict polygon collar, including the
possible interchange of the two signed depth boundaries.

This is source geometry for Dehn022, section 10; see Hatcher 2014,
section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

local notation "P2" => (ℝ × ℝ)

private theorem polygon_annulus_region_of_inner_depth
    {T : Set P2} {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    {m n : ℕ} (P : Polygon P2 (m + 3)) (Q : Polygon P2 (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ))
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL)
    (hinner : ∀ p : squareAnnulus L d, (c p : P2) ∈ P.boundary ℝ ↔ depth L p = d)
    (houter : ∀ p : squareAnnulus L d, (c p : P2) ∈ Q.boundary ℝ ↔ depth L p = -d)
    (hQT : Q.boundary ℝ ⊆ T)
    (hcap : closure P.inside ∩ T = P.boundary ℝ) :
    closure P.inside ⊆ Q.inside ∧ T = closure Q.inside \ P.inside := by
  obtain ⟨hcover, hseam, hrim⟩ := annulusSquare_partition (L := L) hd
  have hball : IsFinitePLBallPair P2 (annulusSquare L d ∪ squareAnnulus L d)
      (frontier (annulusSquare L (-d))) :=
    hcover.symm ▸ isFinitePLBallPair_annulusSquare (by linarith : 2 * -d < L)
  obtain ⟨f, hf, hcf⟩ := hc
  have hmem (p : squareAnnulus L d) :
      (p : P2) ∈ frontier (annulusSquare L d) ↔ (c p : P2) ∈ P.boundary ℝ :=
    (mem_frontier_annulusSquare_iff L d p).trans (hinner p).symm
  have himage : f '' frontier (annulusSquare L (-d)) = Q.boundary ℝ := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [← hcf ⟨p, hrim hp⟩]
      exact (houter ⟨p, hrim hp⟩).mpr
        ((mem_frontier_annulusSquare_iff L (-d) p).mp hp)
    · intro hy
      let p := c.symm ⟨y, hQT hy⟩
      have hcp : (c p : P2) = y := congrArg Subtype.val (c.apply_symm_apply _)
      refine ⟨p, ?_, (hcf p).symm.trans hcp⟩
      exact (mem_frontier_annulusSquare_iff L (-d) p).mpr
        ((houter p).mp (hcp.symm ▸ hy))
  exact polygon_annulus_region_of_cap hball
    (isFinitePLBallPair_annulusSquare (by linarith : 2 * d < L)) hseam hrim
    P Q hP hinjP hQ hinjQ hdis c ⟨f, hf, hcf⟩ hmem hcap hcf himage

/-- An actual finite PL embedded square annulus in the plane is precisely
the closed collar between two strictly nested simple polygons. Both whole
depth boundaries and every value of the original map are retained. -/
theorem exists_polygon_collar_of_square_annulus
    {T : Set P2} {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL) :
    ∃ (m n : ℕ) (P : Polygon P2 (m + 3)) (I : Polygon P2 (n + 3)) (reverse : Bool),
      P.HasSimplicialEdges ∧ Function.Injective P ∧
      I.HasSimplicialEdges ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      (∀ p : squareAnnulus L d, (c p : P2) ∈ P.boundary ℝ ↔
        depth L p = if reverse then d else -d) ∧
      (∀ p : squareAnnulus L d, (c p : P2) ∈ I.boundary ℝ ↔
        depth L p = if reverse then -d else d) ∧
      ∃ e : squareAnnulus L d ≃ₜ ↥(closure P.inside \ I.inside),
        e.IsFinitePL ∧ e.symm.IsFinitePL ∧ ∀ p, (e p : P2) = c p := by
  obtain ⟨m, P, hP, hinjP, hPT, hinner⟩ :=
    exists_polygon_square_annulus_boundary hd hwidth (Or.inr rfl) c hc
  obtain ⟨n, Q, hQ, hinjQ, hQT, houter⟩ :=
    exists_polygon_square_annulus_boundary hd hwidth (Or.inl rfl) c hc
  have hdis : Disjoint (P.boundary ℝ) (Q.boundary ℝ) := by
    apply Set.disjoint_left.mpr
    intro x hxP hxQ
    let p := c.symm ⟨x, hPT hxP⟩
    have hcp : (c p : P2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have hi := (hinner p).mp (hcp.symm ▸ hxP)
    have ho := (houter p).mp (hcp.symm ▸ hxQ)
    linarith
  have hcap := polygon_annulus_exists_empty_inside P Q hP hinjP hQ hinjQ hPT hQT hdis
    (isPreconnected_annulus_image_sdiff_boundary hd hwidth true c hc hinner)
    (isPreconnected_annulus_image_sdiff_boundary hd hwidth false c hc houter)
  have htransport {U : Set P2} (heq : T = U) :
      ∃ e : squareAnnulus L d ≃ₜ U,
        e.IsFinitePL ∧ e.symm.IsFinitePL ∧ ∀ p, (e p : P2) = c p := by
    let e := c.trans (Homeomorph.setCongr heq)
    have he : e.IsFinitePL := by
      obtain ⟨f, hf, hcf⟩ := hc
      exact ⟨f, hf, hcf⟩
    exact ⟨e, he, he.symm, fun _ => rfl⟩
  rcases hcap with hcap | hcap
  · obtain ⟨hnest, hregion⟩ := polygon_annulus_region_of_inner_depth hd hwidth
      P Q hP hinjP hQ hinjQ hdis c hc hinner houter hQT hcap
    exact ⟨n, m, Q, P, false, hQ, hinjQ, hP, hinjP, hnest, hregion,
      houter, hinner, htransport hregion⟩
  · obtain ⟨r, hr, hrdepth, _⟩ := exists_square_annulus_depth_reflection hd hwidth
    let c' := r.trans c
    have hi (p : squareAnnulus L d) : (c' p : P2) ∈ Q.boundary ℝ ↔ depth L p = d := by
      change (c (r p) : P2) ∈ Q.boundary ℝ ↔ _
      rw [houter, hrdepth]
      exact neg_inj
    have ho (p : squareAnnulus L d) : (c' p : P2) ∈ P.boundary ℝ ↔ depth L p = -d := by
      change (c (r p) : P2) ∈ P.boundary ℝ ↔ _
      rw [hinner, hrdepth]
      exact neg_eq_iff_eq_neg
    obtain ⟨hnest, hregion⟩ := polygon_annulus_region_of_inner_depth hd hwidth
      Q P hQ hinjQ hP hinjP hdis.symm c' (hr.trans hc) hi ho hPT hcap
    exact ⟨m, n, P, Q, true, hP, hinjP, hQ, hinjQ, hnest, hregion,
      hinner, houter, htransport hregion⟩

/-- The same actual polygon-collar construction in any specified linear
coordinates on the plane, including the original two-coordinate source. -/
theorem exists_polygon_collar_of_square_annulus_in_plane
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a : E ≃L[ℝ] P2) {T : Set E} {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL) :
    ∃ (m n : ℕ) (P : Polygon E (m + 3)) (I : Polygon E (n + 3)) (reverse : Bool),
      P.HasSimplicialEdges ∧ Function.Injective P ∧
      I.HasSimplicialEdges ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      (∀ p : squareAnnulus L d, (c p : E) ∈ P.boundary ℝ ↔
        depth L p = if reverse then d else -d) ∧
      (∀ p : squareAnnulus L d, (c p : E) ∈ I.boundary ℝ ↔
        depth L p = if reverse then -d else d) ∧
      ∃ e : squareAnnulus L d ≃ₜ ↥(closure P.inside \ I.inside),
        e.IsFinitePL ∧ e.symm.IsFinitePL ∧ ∀ p, (e p : E) = c p := by
  obtain ⟨f, hf, hcf⟩ := hc
  have hfi : InjOn f (squareAnnulus L d) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (c.injective (Subtype.ext
      ((hcf ⟨x, hx⟩).trans (hxy.trans (hcf ⟨y, hy⟩).symm))))
  have hfc : f '' squareAnnulus L d = T := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hcf ⟨x, hx⟩]
      exact (c ⟨x, hx⟩).property
    · intro hy
      refine ⟨c.symm ⟨y, hy⟩, (c.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hcf, c.apply_symm_apply]
  have hg : FinitePiecewiseAffineOn (a ∘ f) (squareAnnulus L d) :=
    hf.postcomp a.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨b, hb, hbf⟩ := hg.exists_homeomorph_image (fun x hx y hy heq =>
    hfi hx hy (a.injective heq))
  have him : (a ∘ f) '' squareAnnulus L d = a '' T := by rw [image_comp, hfc]
  let b' := b.trans (Homeomorph.setCongr him)
  have hb' : b'.IsFinitePL := by
    obtain ⟨g, hg, hbg⟩ := hb
    exact ⟨g, hg, hbg⟩
  have hbc (p : squareAnnulus L d) : (b' p : P2) = a (c p) :=
    (hbf p).trans (congrArg a (hcf p).symm)
  obtain ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, hnest, hregion, hout, hin, _⟩ :=
    exists_polygon_collar_of_square_annulus hd hwidth b' hb'
  let P' := P.affineImage a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  let I' := I.affineImage a.symm.toLinearEquiv.toAffineEquiv.toAffineMap
  have hp := P.affineImage_of_leftInvOn hP hPi
    a.symm.toLinearEquiv.toAffineEquiv.toAffineMap a.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ => a.apply_symm_apply _)
  have hi := I.affineImage_of_leftInvOn hI hIi
    a.symm.toLinearEquiv.toAffineEquiv.toAffineMap a.toLinearEquiv.toAffineEquiv.toAffineMap
    (fun _ _ => a.apply_symm_apply _)
  have hPcl : closure P'.inside = a.symm '' closure P.inside := P.closure_inside_linearImage a.symm
  have hIcl : closure I'.inside = a.symm '' closure I.inside := I.closure_inside_linearImage a.symm
  have hPin : P'.inside = a.symm '' P.inside := P.inside_linearImage a.symm
  have hIin : I'.inside = a.symm '' I.inside := I.inside_linearImage a.symm
  have hn : closure I'.inside ⊆ P'.inside := by
    rw [hIcl, hPin]
    exact image_mono hnest
  have hreg : T = closure P'.inside \ I'.inside := by
    rw [hPcl, hIin, ← image_sdiff a.symm.injective, ← hregion]
    simp only [image_image, a.symm_apply_apply, image_id']
  have hPb (x : E) : x ∈ P'.boundary ℝ ↔ a x ∈ P.boundary ℝ := by
    rw [Polygon.affineImage_boundary]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a (a.symm y) ∈ P.boundary ℝ
      simpa only [a.apply_symm_apply] using hy
    · intro hx
      exact ⟨a x, hx, a.symm_apply_apply x⟩
  have hIb (x : E) : x ∈ I'.boundary ℝ ↔ a x ∈ I.boundary ℝ := by
    rw [Polygon.affineImage_boundary]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change a (a.symm y) ∈ I.boundary ℝ
      simpa only [a.apply_symm_apply] using hy
    · intro hx
      exact ⟨a x, hx, a.symm_apply_apply x⟩
  refine ⟨m, n, P', I', reverse, hp.2.1, hp.1, hi.2.1, hi.1, hn, hreg, ?_, ?_, ?_⟩
  · intro p
    rw [hPb, ← hbc]
    exact hout p
  · intro p
    rw [hIb, ← hbc]
    exact hin p
  · let e := c.trans (Homeomorph.setCongr hreg)
    have he : e.IsFinitePL := ⟨f, hf, hcf⟩
    exact ⟨e, he, he.symm, fun _ => rfl⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Resolution.OrientedCollar
section
set_option maxHeartbeats 1200000
/-!
# Oriented polygon collars from the actual source annulus

The signed-depth reflection preserves the entire circle parameter. It
normalizes both canonical polygon boundaries without changing the source
annulus or supplying additional boundary data. This is source geometry
for Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip

namespace Dehn

local notation "P2" => (ℝ × ℝ)

/-- Choose the actual polygon collar with the exterior at negative depth.
The original annulus chart is retained through a circle-preserving depth
reflection, whose complete period formula records the original arm sign. -/
theorem exists_oriented_polygon_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a : E ≃L[ℝ] P2) {T : Set E} {L d : ℝ} (hd : 0 < d) (hwidth : 4 * d < L)
    (c : squareAnnulus L d ≃ₜ T) (hc : c.IsFinitePL) :
    ∃ (m n : ℕ) (P : Polygon E (m + 3)) (I : Polygon E (n + 3)) (reverse : Bool),
      P.HasSimplicialEdges ∧ Function.Injective P ∧
      I.HasSimplicialEdges ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      ∃ (r : squareAnnulus L d ≃ₜ squareAnnulus L d)
        (b : squareAnnulus L d ≃ₜ ↥(closure P.inside \ I.inside)),
        r.IsFinitePL ∧ b.IsFinitePL ∧ b.symm.IsFinitePL ∧
        (∀ p, (b p : E) = c (r p)) ∧
        (∀ p, depth L (r p) = if reverse then -depth L p else depth L p) ∧
        (∀ p, (b p : E) ∈ P.boundary ℝ ↔ depth L p = -d) ∧
        (∀ p, (b p : E) ∈ I.boundary ℝ ↔ depth L p = d) ∧
        ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
          (r ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
            annulus_period_point_mem hd hwidth _ u⟩ : P2) =
            annulusMap L (by linarith)
              ((s : AddCircle (4 * L)), if reverse then -(u : ℝ) else u) := by
  obtain ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, hnest, hregion,
    hout, hin, b, hb, _, hbc⟩ :=
    exists_polygon_collar_of_square_annulus_in_plane a hd hwidth c hc
  refine ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, hnest, hregion, ?_⟩
  cases reverse
  · obtain ⟨K, hK, hKs⟩ := exists_finite_square_annulus_complex hd hwidth
    have hr : (Homeomorph.refl (squareAnnulus L d)).IsFinitePL :=
      ⟨id, ⟨K, hK, hKs, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ P2)⟩,
        fun _ ↦ rfl⟩
    exact ⟨Homeomorph.refl _, b, hr, hb, hb.symm, hbc, fun _ ↦ rfl,
      fun p ↦ by rw [hbc]; exact hout p,
      fun p ↦ by rw [hbc]; exact hin p, fun _ _ _ ↦ rfl⟩
  · obtain ⟨r, hr, hrdepth, hrperiod⟩ := exists_square_annulus_depth_reflection hd hwidth
    refine ⟨r, r.trans b, hr, hr.trans hb, (hr.trans hb).symm,
      fun p ↦ hbc (r p), hrdepth, ?_, ?_, hrperiod⟩
    · intro p
      change (b (r p) : E) ∈ P.boundary ℝ ↔ _
      rw [hbc, hout, hrdepth]
      exact neg_eq_iff_eq_neg
    · intro p
      change (b (r p) : E) ∈ I.boundary ℝ ↔ _
      rw [hbc, hin, hrdepth]
      exact neg_inj

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.IdentityAnnulus
section
set_option maxHeartbeats 1200000
/-!
# Resolving annuli in a trivial single-period tube

Each signed polygonal resolution arc descends over the original period
to an embedded annulus. The entire source is the literal square annulus;
its whole boundary curves have the original tube-corner values, and its
frontier is exactly the preimage of the lateral tube boundary.
See Dehn022, section 10, and Hatcher 2014, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry PLAnnularStrip
open PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace Dehn

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- One complete fundamental period of the trivial transverse tube. -/
def identityTube (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (4 * L)

/-- The lateral tube boundary, excluding the artificial period faces. -/
def identityTubeSide (L d : ℝ) : Set C3 :=
  {z | z ∈ identityTube L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}

/-- The complete old double-circle axis in the fundamental tube. -/
def identityTubeAxis (L d : ℝ) : Set C3 :=
  {z | z ∈ identityTube L d ∧ z.1 = (0, 0)}

private theorem abs_resolution_height (b : ℝ) (positive : Bool) (u : ℝ) :
    |signedHeight b positive u| = max |u| b := by
  cases positive <;> simp only [signedHeight, Bool.false_eq_true, if_false,
    if_true, height, abs_neg,
    abs_of_nonneg (le_max_of_le_left (abs_nonneg u))]

/-- Each whole signed strip lies in the original closed period tube. -/
theorem identity_strip_mapsTo {L d b : ℝ} (hbd : b ≤ d) (positive : Bool) :
    MapsTo (strip b positive) (rectangle (4 * L) d) (identityTube L d) := by
  intro p hp
  refine ⟨⟨hp.2, ?_⟩, hp.1⟩
  apply abs_le.mp
  change |signedHeight b positive p.2| ≤ d
  rw [abs_resolution_height]
  exact max_le (abs_le.mpr hp.2) hbd

private theorem finitePL_signed_period_strip {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (b : ℝ) (positive : Bool) :
    FinitePiecewiseAffineOn (strip b positive) (rectangle (4 * L) d) := by
  have hrect := (isFinitePLBallPair_Icc (show (0 : ℝ) < 4 * L by linarith)).prod
    (isFinitePLBallPair_Icc (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := hrect
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  have ht := (K.affineOnFaces_affine
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hu := (K.affineOnFaces_affine
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have hn := (K.affineOnFaces_affine
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).finitePiecewiseAffineOn hK
  have habs : FinitePiecewiseAffineOn (fun p : P2 => |p.2|) K.space :=
    (hu.max hn).congr (fun p _ => (abs_eq_max_neg (a := p.2)).symm)
  have hb := (K.affineOnFaces_affine
    (ContinuousAffineMap.const ℝ P2 b)).finitePiecewiseAffineOn hK
  have hh : FinitePiecewiseAffineOn (fun p : P2 => signedHeight b positive p.2) K.space := by
    cases positive
    · exact (habs.max hb).postcomp (-ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
    · exact habs.max hb
  have h := (hu.prod_mk hh).prod_mk ht
  change FinitePiecewiseAffineOn (strip b positive) K.space at h
  simpa only [hKs, rectangle] using h

/-- Each of the two signed resolutions gives an actual embedded PL
annulus from the original trivial-period tube. No source annulus or
boundary agreement after construction is supplied as an input. -/
theorem exists_identity_resolving_annulus
    {F X ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace X] [T2Space X]
    (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {L d b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (positive : Bool) (τ : C3 → X) (hτ : PolyhedralPLInCharts e τ (identityTube L d))
    (hfib : ∀ z ∈ identityTube L d, ∀ w ∈ identityTube L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    ∃ (a : AddCircle (4 * L) × Icc (-d) d → X)
      (E : (AddCircle (4 * L) × Icc (-d) d) ≃ₜ squareAnnulus L d)
      (g : P2 → X),
      Topology.IsEmbedding a ∧
      Topology.IsEmbedding (fun x : squareAnnulus L d => g x) ∧
      PolyhedralPLInCharts e g (squareAnnulus L d) ∧
      (∀ p, (E p : P2) = annulusMap L (by linarith) (p.1, p.2)) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a ((s : AddCircle (4 * L)), u) = τ ((u, signedHeight b positive u), s)) ∧
      g '' squareAnnulus L d = τ '' (strip b positive '' rectangle (4 * L) d) ∧
      g '' squareAnnulus L d ⊆ τ '' identityTube L d ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)),
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), -d)) =
          τ ((-d, if positive then d else -d), s) ∧
        g (annulusMap L (by linarith) ((s : AddCircle (4 * L)), d)) =
          τ ((d, if positive then d else -d), s)) ∧
      (∀ x ∈ squareAnnulus L d, g x ∈ τ '' identityTubeSide L d ↔ |depth L x| = d) ∧
      Disjoint (g '' squareAnnulus L d) (τ '' identityTubeAxis L d) ∧
      squareAnnulus L d ∩ g ⁻¹' (τ '' identityTubeSide L d) =
        frontier (squareAnnulus L d) := by
  classical
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hmap := identity_strip_mapsTo (L := L) hbd.le positive
  have hstrip := finitePL_signed_period_strip hL hd b positive
  have hstripcopy := hstrip
  obtain ⟨K, hK, hKs, _⟩ := hstripcopy
  have hstripK : FinitePiecewiseAffineOn (strip b positive) K.space := by
    simpa only [hKs] using hstrip
  have hφ : PolyhedralPLInCharts e (τ ∘ strip b positive) (rectangle (4 * L) d) := by
    have h := hτ.comp_finitePiecewiseAffineOn K hK hstripK (fun _ hx => hmap (hKs.subset hx))
    simpa only [hKs] using h
  have hend (u : Icc (-d) d) :
      τ (strip b positive (0, u)) = τ (strip b positive (4 * L, u)) := by
    apply (hfib _ (hmap ⟨⟨le_rfl, by positivity⟩, u.property⟩)
      _ (hmap ⟨⟨by positivity, le_rfl⟩, u.property⟩)).mpr
    exact ⟨rfl, by simp only [strip, AddCircle.coe_zero, AddCircle.coe_period]⟩
  let a : AddCircle (4 * L) × Icc (-d) d → X := fun p =>
    AddCircle.liftIco (4 * L) 0 (fun s => τ (strip b positive (s, p.2))) p.1
  have ha (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a ((s : AddCircle (4 * L)), u) = τ (strip b positive (s, u)) :=
    AddCircle.liftIco_zero_coe_apply_Icc (hend u) hs
  have hac : Continuous a := by
    apply AddCircle.continuous_parametric_liftIco
      (fun p : ℝ × Icc (-d) d => τ (strip b positive (p.1, p.2)))
    exacts [hφ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) (fun p => ⟨p.1.property, p.2.property⟩), hend]
  have hrep (z : AddCircle (4 * L)) :
      ∃ s ∈ Icc 0 (4 * L), (s : AddCircle (4 * L)) = z := by
    exact ⟨AddCircle.equivIco (4 * L) 0 z,
      ⟨(AddCircle.equivIco (4 * L) 0 z).property.1,
        by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 z).property.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hai : Function.Injective a := by
    rintro ⟨z, u⟩ ⟨w, v⟩ heq
    obtain ⟨s, hs, rfl⟩ := hrep z
    obtain ⟨t, ht, rfl⟩ := hrep w
    rw [ha s hs u, ha t ht v] at heq
    have h := (hfib _ (hmap ⟨hs, u.property⟩) _ (hmap ⟨ht, v.property⟩)).mp heq
    exact Prod.ext h.2 (Subtype.ext (congrArg Prod.fst h.1))
  have haem : Topology.IsEmbedding a := hac.isClosedEmbedding hai |>.isEmbedding
  obtain ⟨E, g, hE, hg, hgE, hgperiod, hgemb⟩ :=
    exists_square_annulus_map_of_period hcompat hd hwidth (τ ∘ strip b positive) hφ a ha
  have hside (p : AddCircle (4 * L) × Icc (-d) d) :
      a p ∈ τ '' identityTubeSide L d ↔ |(p.2 : ℝ)| = d := by
    obtain ⟨s, hs, hz⟩ := hrep p.1
    obtain ⟨z, u⟩ := p
    dsimp at hz ⊢
    subst z
    rw [ha s hs u]
    constructor
    · rintro ⟨w, ⟨hw, hwside⟩, heq⟩
      have hc := ((hfib _ (hmap ⟨hs, u.property⟩) w hw).mp heq.symm).1
      have hx := congrArg (fun v : P2 => |v.1|) hc
      have hy := congrArg (fun v : P2 => |v.2|) hc
      change |(u : ℝ)| = |w.1.1| at hx
      change |signedHeight b positive u| = |w.1.2| at hy
      rw [abs_resolution_height] at hy
      rcases hwside with hwx | hwy
      · exact hx.trans hwx
      · have hh := hy.trans hwy
        rcases max_cases |(u : ℝ)| b with h | h
        · exact h.1.symm.trans hh
        · exact (ne_of_lt hbd (h.1.symm.trans hh)).elim
    · intro hu
      exact ⟨strip b positive (s, u), ⟨hmap ⟨hs, u.property⟩, Or.inl hu⟩, rfl⟩
  have hgside (x : P2) (hx : x ∈ squareAnnulus L d) :
      g x ∈ τ '' identityTubeSide L d ↔ |depth L x| = d := by
    let p := E.symm ⟨x, hx⟩
    have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
    have hv := hgE p
    rw [hp] at hv
    have hdepth : depth L x = (p.2 : ℝ) := by
      have h := depth_annulusMap hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.2.property) (by norm_num)) hwidth) p.1
      rw [← hE p, hp] at h
      exact h
    rw [hv, hdepth]
    exact hside p
  have hgimage : g '' squareAnnulus L d = τ '' (strip b positive '' rectangle (4 * L) d) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let p := E.symm ⟨x, hx⟩
      obtain ⟨s, hs, hz⟩ := hrep p.1
      have hp : E p = ⟨x, hx⟩ := E.apply_symm_apply _
      refine ⟨strip b positive (s, p.2), ⟨(s, p.2), ⟨hs, p.2.property⟩, rfl⟩, ?_⟩
      have he := hgE p
      rw [hp] at he
      rw [he]
      exact (ha s hs p.2).symm.trans (congrArg a (Prod.ext hz rfl))
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let q : AddCircle (4 * L) × Icc (-d) d := ((p.1 : AddCircle (4 * L)), ⟨p.2, hp.2⟩)
      exact ⟨E q, (E q).property, (hgE q).trans (ha p.1 hp.1 q.2)⟩
  refine ⟨a, E, g, haem, hgemb haem, hg, hE, hgE, ha, hgimage, ?_, ?_, hgside, ?_, ?_⟩
  · rw [hgimage]
    exact image_mono (image_subset_iff.mpr hmap)
  · intro s hs
    have hm := hgperiod s hs ⟨-d, ⟨le_rfl, by linarith⟩⟩
    have hp := hgperiod s hs ⟨d, ⟨by linarith, le_rfl⟩⟩
    simpa only [Function.comp_apply, strip, signedHeight, height,
      abs_neg, abs_of_pos hd, max_eq_left hbd.le] using And.intro hm hp
  · apply Set.disjoint_left.mpr
    intro y hy haxis
    rw [hgimage] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, hpy⟩
    rcases haxis with ⟨z, ⟨hz, hzero⟩, hzy⟩
    have hc := ((hfib _ (hmap hp) z hz).mp (hpy.trans hzy.symm)).1
    have hh := congrArg (fun v : P2 => |v.2|) (hc.trans hzero)
    change |signedHeight b positive p.2| = |(0 : ℝ)| at hh
    rw [abs_resolution_height, abs_zero] at hh
    linarith [le_max_right |p.2| b]
  · have hclosed : IsClosed (squareAnnulus L d) :=
      (isClosed_Icc.prod isClosed_Icc).sdiff (isOpen_Ioo.prod isOpen_Ioo)
    ext x
    constructor
    · rintro ⟨hx, ht⟩
      exact (mem_frontier_squareAnnulus_iff hd (by linarith) hx).mpr ((hgside x hx).mp ht)
    · intro hx
      have ha := hclosed.closure_eq ▸ frontier_subset_closure hx
      exact ⟨ha, (hgside x ha).mpr ((mem_frontier_squareAnnulus_iff hd (by linarith) ha).mp hx)⟩

end Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Collars.PolygonLocalJordanSide
section
set_option maxHeartbeats 1200000
/-!
# Local Jordan side labels for a polygon

The straightened neighborhood of a simple polygon has one half on its
bounded side and the other on its unbounded side. This is the local
side input needed before Brown collar patches can be assembled.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Polygon

theorem local_jordan_side_labels {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ)
    {U L R : Set (ℝ × ℝ)} (hU : IsOpen U) (hqU : q ∈ U)
    (hL : IsPreconnected L) (hR : IsPreconnected R)
    (hcover : U \ P.boundary ℝ = L ∪ R) :
    (L ⊆ P.inside ∧ R ⊆ P.outside) ∨
      (R ⊆ P.inside ∧ L ⊆ P.outside) := by
  have hLcomp : L ⊆ (P.boundary ℝ)ᶜ := by
    intro x hx
    have hx' : x ∈ U \ P.boundary ℝ := hcover.symm ▸ Or.inl hx
    exact hx'.2
  have hRcomp : R ⊆ (P.boundary ℝ)ᶜ := by
    intro x hx
    have hx' : x ∈ U \ P.boundary ℝ := hcover.symm ▸ Or.inr hx
    exact hx'.2
  have hinside_open := P.isOpen_inside hP hinj
  have houtside_open := P.isOpen_outside hP hinj
  have hfrontI := P.frontier_inside hP hinj
  have hfrontO := P.frontier_outside hP hinj
  have hqI : q ∈ closure P.inside := frontier_subset_closure (hfrontI.symm ▸ hq)
  have hqO : q ∈ closure P.outside := frontier_subset_closure (hfrontO.symm ▸ hq)
  have hmeetI : ((U ∩ P.inside).Nonempty) := by
    obtain ⟨x, hxU, hxI⟩ := mem_closure_iff.mp hqI U hU hqU
    exact ⟨x, hxU, hxI⟩
  obtain ⟨x, hxU, hxI⟩ := hmeetI
  have hxcomp : x ∈ L ∪ R := hcover ▸ ⟨hxU, hxI.1⟩
  have hmeetO : (U ∩ P.outside).Nonempty := by
    obtain ⟨y, hyU, hyO⟩ := mem_closure_iff.mp hqO U hU hqU
    exact ⟨y, hyU, hyO⟩
  obtain ⟨y, hyU, hyO⟩ := hmeetO
  have hycomp : y ∈ L ∪ R := hcover ▸ ⟨hyU, hyO.1⟩
  have hLs := hL.subset_or_subset hinside_open houtside_open P.disjoint_inside_outside
    (hLcomp.trans P.compl_boundary_eq_inside_union_outside.subset)
  have hRs := hR.subset_or_subset hinside_open houtside_open P.disjoint_inside_outside
    (hRcomp.trans P.compl_boundary_eq_inside_union_outside.subset)
  rcases hLs with hLi | hLo <;> rcases hRs with hRi | hRo
  · exact False.elim (Set.disjoint_left.mp P.disjoint_inside_outside
      (hycomp.elim (fun h => hLi h) (fun h => hRi h)) hyO)
  · exact Or.inl ⟨hLi, hRo⟩
  · exact Or.inr ⟨hRi, hLo⟩
  · exact False.elim (Set.disjoint_left.mp P.disjoint_inside_outside hxI
      (hxcomp.elim (fun h => hLo h) (fun h => hRo h)))

theorem exists_local_jordan_side_labels {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ U L R : Set (ℝ × ℝ), IsOpen U ∧ q ∈ U ∧
      IsPreconnected L ∧ IsPreconnected R ∧
      U \ P.boundary ℝ = L ∪ R ∧
      (L ⊆ P.inside ∧ R ⊆ P.outside ∨
        R ⊆ P.inside ∧ L ⊆ P.outside) := by
  obtain ⟨e, he, hlocal⟩ := P.exists_local_line_model hP hinj hq
  obtain ⟨U, L, R, hU, hqU, hL, hR, hcover, _, _⟩ :=
    e.exists_local_complementary_sides he hlocal
  exact ⟨U, L, R, hU, hqU, hL, hR, hcover,
    P.local_jordan_side_labels hP hinj hq hU hqU hL hR hcover⟩

/-- Retain the literal half-rectangles of the actual straightening map.
Their side labels are derived from the two global Jordan frontiers. -/
theorem exists_local_jordan_half_rectangles {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ (e q).2 = 0 ∧
      let J := Ioo ((e q).1 - δ) ((e q).1 + δ)
      let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
      let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
      let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
      (∀ x ∈ U, x ∈ P.boundary ℝ ↔ (e x).2 = 0) ∧
        ((L ⊆ P.inside ∧ R ⊆ P.outside) ∨
          (R ⊆ P.inside ∧ L ⊆ P.outside)) := by
  obtain ⟨e, he, hlocal⟩ := P.exists_local_line_model hP hinj hq
  have ht : ∀ᶠ y in 𝓝 (e q), e.symm y ∈ P.boundary ℝ ↔ y.2 = 0 := by
    have he' : Tendsto e.symm (𝓝 (e q)) (𝓝 q) := by
      simpa only [Homeomorph.symm_apply_apply] using e.symm.continuous.tendsto (e q)
    simpa only [Homeomorph.apply_symm_apply] using he'.eventually hlocal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ht
  let J := Ioo ((e q).1 - δ) ((e q).1 + δ)
  let U := e ⁻¹' (J ×ˢ Ioo (-δ) δ)
  let L := e ⁻¹' (J ×ˢ Ioo (-δ) 0)
  let R := e ⁻¹' (J ×ˢ Ioo 0 δ)
  have hmodel (x : ℝ × ℝ) (hx : x ∈ U) :
      x ∈ P.boundary ℝ ↔ (e x).2 = 0 := by
    have hmem : e x ∈ Metric.ball (e q) δ := by
      rw [← Prod.eta (e q), ← ball_prod_same, Real.ball_eq_Ioo,
        Real.ball_eq_Ioo, he, zero_sub, zero_add]
      exact hx
    simpa only [mem_ofPred_eq, Homeomorph.symm_apply_apply] using hball hmem
  have hleft : L ⊆ U := fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hδ⟩
  have hright : R ⊆ U := fun _ hx => ⟨hx.1, (neg_lt_zero.mpr hδ).trans hx.2.1, hx.2.2⟩
  have hqU : q ∈ U := by
    change (e q).1 ∈ J ∧ (e q).2 ∈ Ioo (-δ) δ
    rw [he]
    exact ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, neg_lt_zero.mpr hδ, hδ⟩
  have hcover : U \ P.boundary ℝ = L ∪ R := by
    ext x
    constructor
    · rintro ⟨hxU, hxP⟩
      have hne : (e x).2 ≠ 0 := fun h => hxP ((hmodel x hxU).mpr h)
      rcases lt_or_gt_of_ne hne with hl | hr
      · exact Or.inl ⟨hxU.1, hxU.2.1, hl⟩
      · exact Or.inr ⟨hxU.1, hr, hxU.2.2⟩
    · rintro (hl | hr)
      · exact ⟨hleft hl, fun hx => hl.2.2.ne ((hmodel x (hleft hl)).mp hx)⟩
      · exact ⟨hright hr, fun hx => hr.2.1.ne' ((hmodel x (hright hr)).mp hx)⟩
  exact ⟨e, δ, hδ, he, hmodel,
    P.local_jordan_side_labels hP hinj hq
      ((isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous) hqU
      (e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo))
      (e.isPreconnected_preimage.mpr (isPreconnected_Ioo.prod isPreconnected_Ioo)) hcover⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PlanarMonodromy
section
set_option maxHeartbeats 1200000
/-!
# Planar obstruction to reflected circle monodromy

A finite PL strip whose middle axis lies on a simple polygon cannot
identify its positive and negative transverse halves. Local injectivity
in the open strip gives an actual ambient neighborhood. Jordan separation
then forces the two connected half-strips onto opposite sides of the
polygon. This is the planar source obstruction in Dehn022, section 10.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- The two transverse halves of a planar polygon strip have disjoint
images. Only injectivity in the open strip is needed; its period ends
may be identified. -/
theorem disjoint_transverse_strip_images {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : FinitePiecewiseAffineOn f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0) :
    Disjoint (f '' (Ioc 0 r ×ˢ Icc a b)) (f '' (Ico (-r) 0 ×ˢ Icc a b)) := by
  let S := Icc (-r) r ×ˢ Icc a b
  let A := Ioc 0 r ×ˢ Icc a b
  let B := Ico (-r) 0 ×ˢ Icc a b
  have hAS : A ⊆ S := fun x hx =>
    ⟨⟨(neg_nonpos.mpr hr.le).trans hx.1.1.le, hx.1.2⟩, hx.2⟩
  have hBS : B ⊆ S := fun x hx =>
    ⟨⟨hx.1.1, hx.1.2.le.trans hr.le⟩, hx.2⟩
  have hA : IsPreconnected (f '' A) :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image f (hf.continuousOn.mono hAS)
  have hB : IsPreconnected (f '' B) :=
    (isPreconnected_Ico.prod isPreconnected_Icc).image f (hf.continuousOn.mono hBS)
  have hcomp : f '' A ∪ f '' B ⊆ (P.boundary ℝ)ᶜ := by
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) hy
    · exact hx.1.1.ne' ((haxis x (hAS hx)).mp hy)
    · exact hx.1.2.ne ((haxis x (hBS hx)).mp hy)
  let q : ℝ × ℝ := (0, (a + b) / 2)
  have hq : q ∈ Ioo (-r) r ×ˢ Ioo a b := by
    dsimp [q]
    constructor <;> constructor <;> linarith
  obtain ⟨K, hK, hconv, hqK, hKsub⟩ :=
    (isOpen_Ioo.prod isOpen_Ioo).exists_finite_convex_neighborhood hq
  have hKS : K.space ⊆ S := fun x hx =>
    ⟨⟨(hKsub hx).1.1.le, (hKsub hx).1.2.le⟩,
      (hKsub hx).2.1.le, (hKsub hx).2.2.le⟩
  have hqU : f q ∈ interior (f '' K.space) :=
    (hf.restrict K hK hKS).mem_interior_image_of_convex hconv rfl
      (hinj.mono hKsub) hqK
  have hqP : f q ∈ P.boundary ℝ :=
    (haxis q (hKS (interior_subset hqK))).mpr rfl
  have hcover : interior (f '' K.space) \ P.boundary ℝ ⊆ f '' A ∪ f '' B := by
    rintro y ⟨hy, hyP⟩
    obtain ⟨x, hxK, rfl⟩ := interior_subset hy
    have hx := hKS hxK
    have hx0 : x.1 ≠ 0 := fun heq => hyP ((haxis x hx).mpr heq)
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · exact Or.inr ⟨x, ⟨⟨hx.1.1, hn⟩, hx.2⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨⟨hp, hx.1.2⟩, hx.2⟩, rfl⟩
  apply Set.disjoint_left.mpr
  intro y hyA hyB
  have hconnected : IsPreconnected (f '' A ∪ f '' B) := hA.union y hyA hyB hB
  have hsides := hconnected.subset_or_subset (P.isOpen_inside hP hinjP)
    (P.isOpen_outside hP hinjP) P.disjoint_inside_outside
    (hcomp.trans P.compl_boundary_eq_inside_union_outside.subset)
  rcases hsides with hinside | houtside
  · have hqcl : f q ∈ closure P.outside :=
      frontier_subset_closure ((P.frontier_outside hP hinjP).symm ▸ hqP)
    obtain ⟨z, hzU, hzO⟩ := mem_closure_iff.mp hqcl _ isOpen_interior hqU
    exact Set.disjoint_left.mp P.disjoint_inside_outside
      (hinside (hcover ⟨hzU, hzO.1⟩)) hzO
  · have hqcl : f q ∈ closure P.inside :=
      frontier_subset_closure ((P.frontier_inside hP hinjP).symm ▸ hqP)
    obtain ⟨z, hzU, hzI⟩ := mem_closure_iff.mp hqcl _ isOpen_interior hqU
    exact Set.disjoint_left.mp P.disjoint_inside_outside hzI
      (houtside (hcover ⟨hzU, hzI.1⟩))

/-- A signed closing identification of an actual planar polygon strip
has positive transverse sign. -/
theorem strip_closing_sign_eq_true {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → (ℝ × ℝ)}
    (hf : FinitePiecewiseAffineOn f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0)
    (sign : Bool) (hclose : f (r, a) = f ((if sign then r else -r), b)) :
    sign = true := by
  cases sign with
  | true => rfl
  | false =>
    have hd := P.disjoint_transverse_strip_images hP hinjP hr hab hf hinj haxis
    apply False.elim
    apply Set.disjoint_left.mp hd (mem_image_of_mem f (show (r, a) ∈
      Ioc 0 r ×ˢ Icc a b from ⟨⟨hr, le_rfl⟩, le_rfl, hab.le⟩))
    rw [hclose]
    exact mem_image_of_mem f (show (-r, b) ∈ Ico (-r) 0 ×ˢ Icc a b from
      ⟨⟨le_rfl, neg_lt_zero.mpr hr⟩, hab.le, le_rfl⟩)

/-- The same obstruction in the original planar source coordinates. -/
theorem strip_closing_sign_eq_true_in_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (ℝ × ℝ)) {n : ℕ}
    (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinjP : Function.Injective P) {r a b : ℝ} (hr : 0 < r) (hab : a < b)
    {f : (ℝ × ℝ) → E}
    (hf : FinitePiecewiseAffineOn f (Icc (-r) r ×ˢ Icc a b))
    (hinj : InjOn f (Ioo (-r) r ×ˢ Ioo a b))
    (haxis : ∀ x ∈ Icc (-r) r ×ˢ Icc a b, f x ∈ P.boundary ℝ ↔ x.1 = 0)
    (sign : Bool) (hclose : f (r, a) = f ((if sign then r else -r), b)) :
    sign = true := by
  let Q := P.affineImage e.toLinearEquiv.toAffineEquiv.toAffineMap
  have hQ := P.affineImage_of_leftInvOn hP hinjP
    e.toLinearEquiv.toAffineEquiv.toAffineMap
    e.symm.toLinearEquiv.toAffineEquiv.toAffineMap (fun _ _ => e.symm_apply_apply _)
  apply Q.strip_closing_sign_eq_true hQ.2.1 hQ.1 hr hab
    (hf.postcomp e.toContinuousLinearMap.toContinuousAffineMap)
    (fun _ hx _ hy hxy => hinj hx hy (e.injective hxy)) ?_ sign (congrArg e hclose)
  intro x hx
  change e (f x) ∈ (P.affineImage _).boundary ℝ ↔ x.1 = 0
  rw [P.affineImage_boundary]
  exact (e.injective.mem_set_image).trans (haxis x hx)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleCurve.Intervals.BranchInverses
section
set_option maxHeartbeats 1200000
/-!
# Actual branch inverses of the ordinary interval model

The retained finite clips and globally separating graph map construct
both complete finite PL branch inverses. Their values agree with the
original raw map, and the two clips exhaust its entire core preimage.
-/

set_option autoImplicit false
open Set Metric Geometry Topology

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- The two complete clips exhaust the entire old disk preimage of the model core. -/
theorem OrdinaryIntervalMarkedModel.complete_core_preimage
    (D : OrdinaryIntervalMarkedModel old i) :
    D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  rw [(D.clips_data 0).2.1, (D.clips_data 1).2.1]
  ext x
  constructor
  · rintro ⟨hx, hfx⟩
    rcases D.full_preimage x hx (D.core_subset hfx) with h0 | h1
    · exact Or.inl ⟨h0, hfx⟩
    · exact Or.inr ⟨h1, hfx⟩
  · rintro (h0 | h1)
    · exact ⟨D.source_subset 0 h0.1, h0.2⟩
    · exact ⟨D.source_subset 1 h1.1, h1.2⟩

/-- Construct both whole branch inverses from the actual marked model, retaining
finite PL regularity in both directions and uniqueness on the entire source branches. -/
theorem OrdinaryIntervalMarkedModel.exists_branch_inverses
    (D : OrdinaryIntervalMarkedModel old i) :
    ∃ u : ∀ j : Fin 2, (D.marks (.inr j.castSucc)).space ≃ₜ (D.clips j.castSucc).space,
      (∀ j : Fin 2, (u j).IsFinitePL ∧ (u j).symm.IsFinitePL) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space),
        f (u j z) = (D.inverse z : X)) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space), D.graph (f (u j z)) = z) ∧
      (∀ (j : Fin 2) (x : (D.clips j.castSucc).space),
        ((u j).symm x : D.sample → ℝ × V3) = D.graph (f x)) ∧
      (∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) (x : V2),
        x ∈ (D.source j.castSucc).space → f x = (D.inverse z : X) → x = (u j z : V2)) ∧
      D2 ∩ f ⁻¹' D.core = (D.clips 0).space ∪ (D.clips 1).space := by
  have hinj (j : Fin 2) : InjOn f (D.source j.castSucc).space := by
    have hem : IsEmbedding (fun x : (D.source j.castSucc).space ↦ f x) := by
      fin_cases j
      · exact D.left_embedding
      · exact D.right_embedding
    intro x hx y hy hxy
    exact congrArg Subtype.val (hem.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  obtain ⟨u, hPL, hvalue, hgraph, hinverse, hunique⟩ :=
    exists_original_signed_tube_branch_inverses D.core D.complex D.graph D.homeomorph
      D.inverse D.homeomorph_value D.inverse_value D.graph_separates
      (fun j : Fin 2 ↦ D.source j.castSucc) (fun j : Fin 2 ↦ D.clips j.castSucc)
      (fun j : Fin 2 ↦ D.marks (.inr j.castSucc)) (fun _ ↦ f) hinj
      (fun j ↦ (D.clips_data j.castSucc).2.1)
      (fun j ↦ (D.clips_data j.castSucc).2.2.1)
      (fun j ↦ (D.clips_data j.castSucc).2.2.2)
      (fun j ↦ (D.marks_full (.inr j.castSucc)).1)
  exact ⟨u, hPL, hvalue, hgraph, hinverse, hunique, D.complete_core_preimage⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Levels.HeightBoxGeometry
section
set_option maxHeartbeats 1200000
/-!
# Coordinate disks and their complete height tracks

An affine coordinate permutation identifies a rectangle times
the height interval with the entire side box. The fixed-height
rectangles are genuine finite PL disks with their full rims.
See Alexander 1924, pp. 6--8, Hudson 1969, pp. 15--19 and
M76 derivation 280.
-/

set_option autoImplicit false

open Set Geometry

namespace HeightBox

/-- The transverse rectangle for a height track.
See M76 derivation 280. -/
def rectangle (r a b : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc a b

/-- The entire boundary of the transverse rectangle.
See M76 derivation 280. -/
def rectangleBoundary (r a b : ℝ) : Set (ℝ × ℝ) :=
  ({-r, r} ×ˢ Icc a b) ∪ (Icc (-r) r ×ˢ {a, b})

/-- The transverse rectangle is an actual two-dimensional
finite PL ball when both intervals have positive length.
See Hudson pp. 15--19 and M76 derivation 280. -/
theorem rectangle_ballPair {r a b : ℝ} (hr : 0 < r) (hab : a < b) :
    IsFinitePLBallPair (ℝ × ℝ) (rectangle r a b) (rectangleBoundary r a b) :=
  (isFinitePLBallPair_Icc (show -r < r by linarith)).prod (isFinitePLBallPair_Icc hab)

/-- Put the last, height, coordinate first, retaining the
two transverse coordinates literally. See derivation 280. -/
noncomputable def trackCoordinates : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) ℝ).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm

/-- The full numerical coordinate formula of the track.
See M76 derivation 280. -/
theorem trackCoordinates_apply (p : (ℝ × ℝ) × ℝ) :
    trackCoordinates p = ((p.2, p.1.1), p.1.2) := rfl

/-- The permuted product is the whole coordinate side box.
See Alexander pp. 6--8 and M76 derivation 280. -/
theorem trackCoordinates_image (r a b : ℝ) :
    trackCoordinates '' (rectangle r a b ×ˢ Icc (-r) r) =
      CoordinateHalfBoxes.base r ×ˢ Icc a b := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨hq.2, hq.1.1⟩, hq.1.2⟩
  · rintro ⟨hp, hpz⟩
    exact ⟨((p.1.2, p.2), p.1.1), ⟨⟨hp.2, hpz⟩, hp.1⟩, rfl⟩

/-- The affine inclusion of a transverse rectangle at the
literal prescribed height. See M76 derivation 280. -/
noncomputable def sliceMap (t : ℝ) : (ℝ × ℝ) →ᴬ[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousAffineMap.const ℝ (ℝ × ℝ) t).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap

/-- A fixed-height slice retains both transverse coordinates.
See M76 derivation 280. -/
theorem sliceMap_injective (t : ℝ) : Function.Injective (sliceMap t) := by
  intro x y h
  exact Prod.ext (congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h)
    (congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) h)

/-- The complete coordinate disk at height t.
See M76 derivation 280. -/
def slice (r a b t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  ({t} ×ˢ Icc (-r) r) ×ˢ Icc a b

/-- The full rim of the coordinate disk at height t.
See M76 derivation 280. -/
def sliceBoundary (r a b t : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  sliceMap t '' rectangleBoundary r a b

/-- The affine slice inclusion covers exactly the full disk.
See M76 derivation 280. -/
theorem sliceMap_image (r a b t : ℝ) :
    sliceMap t '' rectangle r a b = slice r a b t := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨rfl, hq.1⟩, hq.2⟩
  · rintro ⟨⟨hp, hs⟩, hz⟩
    refine ⟨(p.1.2, p.2), ⟨hs, hz⟩, ?_⟩
    exact Prod.ext (Prod.ext hp.symm rfl) rfl

/-- Every complete slice, including endpoint slices, is an
actual finite PL disk with its stated rim. See derivation 280. -/
theorem slice_ballPair {r a b : ℝ} (hr : 0 < r) (hab : a < b) (t : ℝ) :
    IsFinitePLBallPair (ℝ × ℝ) (slice r a b t) (sliceBoundary r a b t) := by
  have h := (rectangle_ballPair hr hab).affine_image (sliceMap t)
    (sliceMap_injective t).injOn
  rwa [sliceMap_image] at h

/-- All level disks of a side box lie in the same full
coordinate box. See M76 derivation 280. -/
theorem slice_subset_box {r a b t : ℝ} (ha : -r ≤ a) (hb : b ≤ r)
    (ht : t ∈ Icc (-r) r) : slice r a b t ⊆ CoordinateHalfBoxes.box r := by
  rintro p ⟨⟨hp, hs⟩, hz⟩
  exact ⟨⟨hp.symm ▸ ht, hs⟩, ha.trans hz.1, hz.2.trans hb⟩

end HeightBox
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PairedTubeSigns
section
set_option maxHeartbeats 1200000
/-!
# Closing signs of paired planar source sheets

Restrict the actual diamond tube to either full sheet and compose with
its finite PL source inverse. The resulting planar strip has exactly
the original polygon as its middle-axis preimage, so Jordan separation
forces its computed closing sign to be positive.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

noncomputable def signedSheetStripMap (j : Fin 2) : P2 →L[ℝ] P2 × ℝ :=
  if j = 0 then
    ((0 : P2 →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  else
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : P2 →L[ℝ] ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem signedSheetStripMap_apply (j : Fin 2) (x : P2) :
    signedSheetStripMap j x = ((if j = 0 then (0, x.1) else (x.1, 0)), x.2) := by
  fin_cases j <;> rfl

theorem signedSheetStripMap_mem {a b : ℝ} (j : Fin 2)
    {x : P2} (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
    signedSheetStripMap j x ∈ signedTubeDiamond ×ˢ Icc a b := by
  rw [signedSheetStripMap_apply]
  refine ⟨?_, hx.2⟩
  rw [signedTubeDiamond_coordinate_iff]
  fin_cases j <;> simpa using (abs_le.mpr hx.1)

theorem signedSheetStripMap_sheet {a b : ℝ} (j : Fin 2)
    {x : P2} (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
    (signedSheetStripMap j x).1 ∈ signedTubeSheet j := by
  rw [signedTubeSheet_coordinate_iff _ (signedSheetStripMap_mem j hx).1]
  fin_cases j <;> simp [signedSheetStripMap_apply]

theorem signedSheetStripMap_finitePL {a b : ℝ} (hab : a < b) (j : Fin 2) :
    FinitePiecewiseAffineOn (signedSheetStripMap j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    HeightBox.rectangle_ballPair (show (0 : ℝ) < 1 by norm_num) hab
  exact ⟨K, hK, hKs, K.affineOnFaces_affine
    (signedSheetStripMap j).toContinuousAffineMap⟩

/-- The two actual planar branch inverses force both computed diamond
closing signs to be positive. -/
theorem signed_diamond_closing_eq_true
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (sigma : P2 × ℝ → E) (closing : Fin 2 → Bool)
    (hPL : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b))
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (S : Fin 2 → Set E) (C : Fin 2 → Set V2) (A : Set E)
    (u : ∀ j, S j ≃ₜ C j) (hu : ∀ j, (u j).IsFinitePL)
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).HasSimplicialEdges) (hinjP : ∀ j, Function.Injective (P j))
    (hsheet : ∀ j (x : ↥(signedTubeDiamond ×ˢ Icc a b)),
      sigma x ∈ S j ↔ (x : P2 × ℝ).1 ∈ signedTubeSheet j)
    (haxis : ∀ x : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x ∈ A ↔ (x : P2 × ℝ).1 = (0, 0))
    (huaxis : ∀ j (z : S j), (u j z : V2) ∈ (P j).boundary ℝ ↔ (z : E) ∈ A) :
    ∀ j, closing j = true := by
  have hsign (j : Fin 2) : closing j.rev = true := by
    obtain ⟨v, hv, hvalue⟩ := hu j
    let f : P2 → V2 := v ∘ sigma ∘ signedSheetStripMap j
    have hS (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        sigma (signedSheetStripMap j x) ∈ S j :=
      (hsheet j ⟨_, signedSheetStripMap_mem j hx⟩).mpr (signedSheetStripMap_sheet j hx)
    have hfv (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        f x = (u j ⟨sigma (signedSheetStripMap j x), hS x hx⟩ : V2) :=
      (hvalue ⟨sigma (signedSheetStripMap j x), hS x hx⟩).symm
    have hf : FinitePiecewiseAffineOn f (Icc (-1 : ℝ) 1 ×ˢ Icc a b) :=
      hv.comp (hPL.comp (signedSheetStripMap_finitePL hab j)
        (fun _ hx => signedSheetStripMap_mem j hx)) hS
    have hi : InjOn f (Ioo (-1 : ℝ) 1 ×ˢ Ioo a b) := by
      intro x hx y hy hxy
      have hx' : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨hx.1.1.le, hx.1.2.le⟩, hx.2.1.le, hx.2.2.le⟩
      have hy' : y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.1.le, hy.2.2.le⟩
      have hz : sigma (signedSheetStripMap j x) = sigma (signedSheetStripMap j y) := by
        rw [hfv x hx', hfv y hy'] at hxy
        exact congrArg Subtype.val ((u j).injective (Subtype.ext hxy))
      rcases (hfib ⟨_, signedSheetStripMap_mem j hx'⟩
        ⟨_, signedSheetStripMap_mem j hy'⟩).mp hz with heq | heq | heq
      · have heq' := congrArg Subtype.val heq
        apply Prod.ext
        · have hh := congrArg (fun z : P2 × ℝ => if j = 0 then z.1.2 else z.1.1) heq'
          fin_cases j <;> simpa [signedSheetStripMap_apply] using hh
        · simpa [signedSheetStripMap_apply] using congrArg Prod.snd heq'
      · exact (hx.2.1.ne' (by simpa [signedSheetStripMap_apply] using heq.1)).elim
      · exact (hy.2.1.ne' (by simpa [signedSheetStripMap_apply] using heq.1)).elim
    have hfa (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
        f x ∈ (P j).boundary ℝ ↔ x.1 = 0 := by
      rw [hfv x hx, huaxis j, haxis ⟨_, signedSheetStripMap_mem j hx⟩]
      fin_cases j <;> simp [signedSheetStripMap_apply]
    have hc : f (1, a) = f ((if closing j.rev then 1 else -1), b) := by
      have hx : (1, a) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b :=
        ⟨⟨by norm_num, le_rfl⟩, le_rfl, hab.le⟩
      have hy : ((if closing j.rev then 1 else -1), b) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := by
        constructor
        · split <;> norm_num
        · exact ⟨hab.le, le_rfl⟩
      apply congrArg v
      apply (hfib ⟨_, signedSheetStripMap_mem j hx⟩
        ⟨_, signedSheetStripMap_mem j hy⟩).mpr
      apply Or.inr ∘ Or.inl
      refine ⟨by simp [signedSheetStripMap_apply], by simp [signedSheetStripMap_apply], ?_⟩
      fin_cases j <;> simp [signedSheetStripMap_apply, signedTubeReflection_apply,
        Fin.rev]
    exact (P j).strip_closing_sign_eq_true_in_coordinates
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) (hP j) (hinjP j)
      (by norm_num) hab hf hi hfa (closing j.rev) hc
  intro j
  simpa using hsign j.rev

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {f : V2 → X} {R : Set X}
  {old : OrdinaryDoubleCurveModel e f R} {i : old.Index}

/-- Each actual branch inverse identifies the selected model circle
with its literal original source component. -/
theorem OrdinaryIntervalMarkedModel.branch_inverse_selected_iff
    (D : OrdinaryIntervalMarkedModel old i)
    (u : ∀ j : Fin 2, (D.marks (.inr j.castSucc)).space ≃ₜ (D.clips j.castSucc).space)
    (hu : ∀ (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space),
      f (u j z) = (D.inverse z : X))
    (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) :
    (u j z : V2) ∈ old.pieces (if j = 0 then i else old.mate i) ↔
      (z : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
  have htrace := D.mem_mark_image (D.marks_image 2) z
    (SimplicialComplex.space_subset_of_le (D.marks_full (.inr j.castSucc)).1 z.property)
  rw [D.selected_source, ← hu j z] at htrace
  have hsource : (u j z : V2) ∈ (D.source j.castSucc).space := by
    exact ((D.clips_data j.castSucc).2.1.subset (u j z).property).1
  have himage : f '' old.pieces (if j = 0 then i else old.mate i) =
      f '' old.pieces i := by
    fin_cases j
    · rfl
    · exact old.piece_image_mate i
  have hcontains : old.pieces (if j = 0 then i else old.mate i) ⊆
      (D.source j.castSucc).space := by
    fin_cases j
    · exact D.left_contains
    · exact D.right_contains
  have hinj : InjOn f (D.source j.castSucc).space := by
    have hh : Topology.IsEmbedding (fun x : (D.source j.castSucc).space => f x) := by
      fin_cases j
      · exact D.left_embedding
      · exact D.right_embedding
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  rw [htrace]
  constructor
  · exact fun hx => himage.subset (mem_image_of_mem f hx)
  · intro hx
    obtain ⟨w, hw, hval⟩ := himage.symm.subset hx
    exact hinj (hcontains hw) hsource hval ▸ hw

/-- Construct the literal planar source strips of both paired sheets.
Their whole fibers are the identity-period fibers, and both computed
closing signs are proved positive from the original source polygons. -/
theorem OrdinaryIntervalMarkedModel.exists_paired_source_strips
    (D : OrdinaryIntervalMarkedModel old i) {a b : ℝ} (hab : a < b)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3)) (closing : Fin 2 → Bool)
    (hPL : FinitePiecewiseAffineOn sigma (signedTubeDiamond ×ˢ Icc a b))
    (hfib : ∀ x y : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          signedTubeReflection closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).HasSimplicialEdges) (hinjP : ∀ j, Function.Injective (P j))
    (hboundary : ∀ j, (P j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i))
    (hsheet : ∀ (j : Fin 2) (x : ↥(signedTubeDiamond ×ˢ Icc a b)),
      sigma x ∈ (D.marks (.inr j.castSucc)).space ↔
        (x : P2 × ℝ).1 ∈ signedTubeSheet j)
    (haxis : ∀ x : ↥(signedTubeDiamond ×ˢ Icc a b),
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : P2 × ℝ).1 = (0, 0)) :
    ∃ phi : Fin 2 → P2 → V2,
      (∀ j, closing j = true) ∧
      (∀ j, FinitePiecewiseAffineOn (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, phi j x ∈ (D.clips j.castSucc).space) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        f (phi j x) = (D.inverse (sigma (signedSheetStripMap j x)) : X)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        D.graph (f (phi j x)) = sigma (signedSheetStripMap j x)) ∧
      (∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi j x ∈ (P j).boundary ℝ ↔ x.1 = 0) ∧
      ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi j x = phi j y ↔ x.1 = y.1 ∧
          (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b)) := by
  classical
  obtain ⟨u, hu, huvalue, hugraph, _, _, _⟩ := D.exists_branch_inverses
  have hucircle (j : Fin 2) (z : (D.marks (.inr j.castSucc)).space) :
      (u j z : V2) ∈ (P j).boundary ℝ ↔
        (z : D.sample → ℝ × V3) ∈ (D.marks (.inr 2)).space := by
    rw [hboundary j]
    exact D.branch_inverse_selected_iff u huvalue j z
  have hclosing := signed_diamond_closing_eq_true hab sigma closing hPL hfib
    (fun j : Fin 2 => (D.marks (.inr j.castSucc)).space)
    (fun j : Fin 2 => (D.clips j.castSucc).space) (D.marks (.inr 2)).space
    u (fun j => (hu j).1) n P hP hinjP hsheet haxis hucircle
  choose v hv hvalue using fun j => (hu j).1
  let phi : Fin 2 → P2 → V2 := fun j => v j ∘ sigma ∘ signedSheetStripMap j
  have hS (j : Fin 2) (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      sigma (signedSheetStripMap j x) ∈ (D.marks (.inr j.castSucc)).space :=
    (hsheet j ⟨_, signedSheetStripMap_mem j hx⟩).mpr (signedSheetStripMap_sheet j hx)
  have hphi (j : Fin 2) (x : P2) (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      phi j x = (u j ⟨sigma (signedSheetStripMap j x), hS j x hx⟩ : V2) :=
    (hvalue j ⟨sigma (signedSheetStripMap j x), hS j x hx⟩).symm
  refine ⟨phi, hclosing, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hv j).comp (hPL.comp (signedSheetStripMap_finitePL hab j)
      (fun _ hx => signedSheetStripMap_mem j hx)) (hS j)
  · intro j x hx
    rw [hphi j x hx]
    exact (u j ⟨_, hS j x hx⟩).property
  · intro j x hx
    rw [hphi j x hx]
    exact huvalue j _
  · intro j x hx
    rw [hphi j x hx]
    exact hugraph j _
  · intro j x hx
    rw [hphi j x hx, hucircle, haxis ⟨_, signedSheetStripMap_mem j hx⟩]
    fin_cases j <;> simp [signedSheetStripMap_apply]
  · intro j x hx y hy
    have heq : phi j x = phi j y ↔
        sigma (signedSheetStripMap j x) = sigma (signedSheetStripMap j y) := by
      rw [hphi j x hx, hphi j y hy]
      constructor
      · intro h
        exact congrArg Subtype.val ((u j).injective (Subtype.ext h))
      · intro h
        exact congrArg (fun z => (u j z : V2)) (Subtype.ext h)
    rw [heq, hfib ⟨_, signedSheetStripMap_mem j hx⟩ ⟨_, signedSheetStripMap_mem j hy⟩]
    simp only [Subtype.ext_iff, signedTubeReflection_apply, hclosing, ↓reduceIte,
      one_mul, signedSheetStripMap_apply]
    fin_cases j <;> simp [Prod.mk.injEq, and_or_left, and_comm, and_assoc, eq_comm]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Levels.Mathlib.ClosedPeriodCut
section
set_option maxHeartbeats 1200000
/-!
# The exact endpoint identifications in a closed period interval

The quotient of [0,p] identifies only its two endpoints. These
equalities retain the full paired faces in the solid-torus cut.
See Waldhausen 1968, pp. 59--60, and rigidity derivation 002.
-/

set_option autoImplicit false

open Set

namespace AddCircle

variable {p : ℝ} [Fact (0 < p)]

/-- On the whole closed period interval, precisely its two
endpoints represent the original circle origin. See derivation 002. -/
theorem coe_eq_zero_iff_endpoints {t : ℝ} (ht : t ∈ Icc 0 p) :
    (t : AddCircle p) = 0 ↔ t = 0 ∨ t = p := by
  by_cases htp : t = p
  · subst t
    simp only [coe_period, or_true]
  · rw [coe_eq_zero_iff_of_mem_Ico ⟨ht.1, lt_of_le_of_ne ht.2 htp⟩]
    simp only [htp, or_false]

/-- Two points of the complete closed period interval have the
same circle image exactly when they coincide or are the paired
endpoints. No other cut points are identified. See derivation 002. -/
theorem coe_eq_coe_iff_eq_or_endpoints {t u : ℝ}
    (ht : t ∈ Icc 0 p) (hu : u ∈ Icc 0 p) :
    (t : AddCircle p) = (u : AddCircle p) ↔
      t = u ∨ (t = 0 ∧ u = p) ∨ (t = p ∧ u = 0) := by
  constructor
  · intro h
    by_cases htp : t = p
    · subst t
      have hu0 : u = 0 ∨ u = p :=
        (coe_eq_zero_iff_endpoints hu).mp (h.symm.trans (coe_period p))
      rcases hu0 with hu0 | hup
      · exact Or.inr (Or.inr ⟨rfl, hu0⟩)
      · exact Or.inl hup.symm
    · by_cases hup : u = p
      · subst u
        have ht0 : t = 0 ∨ t = p :=
          (coe_eq_zero_iff_endpoints ht).mp (h.trans (coe_period p))
        exact Or.inr (Or.inl ⟨ht0.resolve_right htp, rfl⟩)
      · left
        apply (coe_eq_coe_iff_of_mem_Ico
          (a := 0) (p := p) ?_ ?_).mp h
        · simpa only [zero_add] using
            (show t ∈ Ico 0 p from ⟨ht.1, lt_of_le_of_ne ht.2 htp⟩)
        · simpa only [zero_add] using
            (show u ∈ Ico 0 p from ⟨hu.1, lt_of_le_of_ne hu.2 hup⟩)
  · rintro (htu | ⟨ht0, hup⟩ | ⟨htp, hu0⟩)
    · rw [htu]
    · rw [ht0, hup, coe_period, coe_zero]
    · rw [htp, hu0, coe_period, coe_zero]

end AddCircle
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.SourceStripPeriod
section
set_option maxHeartbeats 1200000
/-!
# Period normalization of the actual planar source strips

An explicit affine change of coordinates converts the complete endpoint
fiber relation into equality in the period circle, and constructs the
finite PL annulus onto the whole original strip image.
-/

set_option autoImplicit false
open Set Geometry PLAnnularStrip

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)

noncomputable def sourceStripPeriodCoordinates (L d a b : ℝ) : P2 →ᴬ[ℝ] P2 :=
  ((d⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).prod
    (ContinuousAffineMap.const ℝ P2 a +
      (((b - a) / (4 * L)) • ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap)

theorem sourceStripPeriodCoordinates_apply (L d a b : ℝ) (x : P2) :
    sourceStripPeriodCoordinates L d a b x =
      (x.2 / d, a + ((b - a) / (4 * L)) * x.1) := by
  simp [sourceStripPeriodCoordinates, div_eq_inv_mul]

theorem sourceStripPeriodCoordinates_mapsTo {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) :
    MapsTo (sourceStripPeriodCoordinates L d a b) (rectangle (4 * L) d)
      (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  intro x hx
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (b - a) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  rw [sourceStripPeriodCoordinates_apply]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mem_Icc, le_div_iff₀ hd, div_le_iff₀ hd, neg_one_mul, one_mul] using hx.2
  · nlinarith [mul_nonneg hc.le hx.1.1]
  · have hh := mul_le_mul_of_nonneg_left hx.1.2 hc.le
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    linarith

theorem sourceStripPeriodCoordinates_image {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) :
    sourceStripPeriodCoordinates L d a b '' rectangle (4 * L) d =
      Icc (-1 : ℝ) 1 ×ˢ Icc a b := by
  apply Subset.antisymm (sourceStripPeriodCoordinates_mapsTo hL hd hab).image_subset
  rintro ⟨u, t⟩ ⟨hu, ht⟩
  have hp : 0 < 4 * L := by positivity
  have hdiff : 0 < b - a := sub_pos.mpr hab
  refine ⟨((4 * L) * ((t - a) / (b - a)), d * u), ?_, ?_⟩
  · refine ⟨⟨mul_nonneg hp.le (div_nonneg (sub_nonneg.mpr ht.1) hdiff.le), ?_⟩, ?_⟩
    · have hh : (t - a) / (b - a) ≤ 1 := (div_le_one hdiff).mpr (by linarith [ht.2])
      nlinarith
    · constructor <;> nlinarith [hu.1, hu.2]
  · rw [sourceStripPeriodCoordinates_apply]
    apply Prod.ext
    · dsimp
      field_simp
    · dsimp
      field_simp
      ring

theorem sourceStripPeriodCoordinates_finitePL {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (a b : ℝ) : FinitePiecewiseAffineOn (sourceStripPeriodCoordinates L d a b)
      (rectangle (4 * L) d) := by
  have hbox := (isFinitePLBallPair_Icc (show (0 : ℝ) < 4 * L by positivity)).prod
    (isFinitePLBallPair_Icc (show -d < d by linarith))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hbox
  exact ⟨K, hK, hKs, K.affineOnFaces_affine (sourceStripPeriodCoordinates L d a b)⟩

theorem source_strip_period_fibers {E : Type*} {L d a b : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : a < b) (phi : P2 → E)
    (hfib : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi x = phi y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b))) :
    ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      (phi ∘ sourceStripPeriodCoordinates L d a b) x =
        (phi ∘ sourceStripPeriodCoordinates L d a b) y ↔
      x.2 = y.2 ∧ (x.1 : AddCircle (4 * L)) = (y.1 : AddCircle (4 * L)) := by
  intro x hx y hy
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (b - a) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  have hcp : ((b - a) / (4 * L)) * (4 * L) = b - a := div_mul_cancel₀ _ hp.ne'
  have htime (s t : ℝ) :
      a + ((b - a) / (4 * L)) * s = a + ((b - a) / (4 * L)) * t ↔ s = t :=
    add_left_cancel_iff.trans (mul_right_inj' hc.ne')
  have hstart (s : ℝ) : a + ((b - a) / (4 * L)) * s = a ↔ s = 0 := by
    simpa only [mul_zero, add_zero] using htime s 0
  have hend (s : ℝ) : a + ((b - a) / (4 * L)) * s = b ↔ s = 4 * L := by
    simpa only [hcp, add_sub_cancel] using htime s (4 * L)
  rw [Function.comp_apply, Function.comp_apply,
    hfib _ (sourceStripPeriodCoordinates_mapsTo hL hd hab hx)
      _ (sourceStripPeriodCoordinates_mapsTo hL hd hab hy),
    sourceStripPeriodCoordinates_apply, sourceStripPeriodCoordinates_apply,
    AddCircle.coe_eq_coe_iff_eq_or_endpoints hx.1 hy.1]
  simp only [div_left_inj' hd.ne', htime, hstart, hend]
  tauto

/-- The whole source strip gives an actual finite PL annulus. The
parameter formula retains every original source value, including both
boundary levels and both representatives of the period endpoint. -/
theorem exists_source_annulus_of_endpoint_strip
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L d a b : ℝ} (hd : 0 < d) (hwidth : 4 * d < L) (hab : a < b)
    (phi : P2 → E) (hphi : FinitePiecewiseAffineOn phi (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hfib : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, ∀ y ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi x = phi y ↔ x.1 = y.1 ∧
        (x.2 = y.2 ∨ (x.2 = a ∧ y.2 = b) ∨ (y.2 = a ∧ x.2 = b))) :
    ∃ c : squareAnnulus L d ≃ₜ (phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      c.IsFinitePL ∧ c.symm.IsFinitePL ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨annulusMap L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.Dehn.annulus_period_point_mem hd hwidth _ u⟩ : E) =
        phi (u / d, a + ((b - a) / (4 * L)) * s)) := by
  have hL : 0 < L := by linarith
  let psi := phi ∘ sourceStripPeriodCoordinates L d a b
  have hpsi : FinitePiecewiseAffineOn psi (rectangle (4 * L) d) :=
    hphi.comp (sourceStripPeriodCoordinates_finitePL hL hd a b)
      (sourceStripPeriodCoordinates_mapsTo hL hd hab)
  obtain ⟨c, hc, hci, hval, _⟩ := _root_.Dehn.exists_finitePL_annulus_of_periodic_strip
    hd hwidth psi hpsi (source_strip_period_fibers hL hd hab phi hfib)
  have himage : psi '' rectangle (4 * L) d = phi '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
    change (phi ∘ sourceStripPeriodCoordinates L d a b) '' rectangle (4 * L) d = _
    rw [image_comp, sourceStripPeriodCoordinates_image hL hd hab]
  let c' := c.trans (Homeomorph.setCongr himage)
  have hc' : c'.IsFinitePL := by
    obtain ⟨g, hg, hgval⟩ := hc
    exact ⟨g, hg, hgval⟩
  refine ⟨c', hc', hc'.symm, ?_⟩
  intro s hs u
  exact (hval s hs u).trans (congrArg phi (sourceStripPeriodCoordinates_apply L d a b (s, u)))

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Circles.Tubes.PeriodicCoordinates
section
set_option maxHeartbeats 1200000
/-!
# Square coordinates on a complete periodic diamond tube

The explicit affine change rescales the whole period and converts the two
diameter sheets to the two square diagonals, retaining all endpoint fibers.
-/

set_option autoImplicit false
open Set Geometry

namespace PoincareMT.M76.Dehn
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)

noncomputable def periodicTubeCoordinates (L d α β : ℝ) : C3 →ᴬ[ℝ] C3 :=
  ((signedSquareToDiamond.toContinuousLinearMap.comp
    (d⁻¹ • ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap).prod
    (ContinuousAffineMap.const ℝ C3 α +
      (((β - α) / (4 * L)) • ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap)

theorem periodicTubeCoordinates_apply (L d α β : ℝ) (z : C3) :
    periodicTubeCoordinates L d α β z =
      (signedSquareToDiamond (d⁻¹ • z.1), α + ((β - α) / (4 * L)) * z.2) := rfl

theorem periodicTubeCoordinates_mapsTo {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β) :
    MapsTo (periodicTubeCoordinates L d α β) (_root_.Dehn.identityTube L d)
      (signedTubeDiamond ×ˢ Icc α β) := by
  rintro ⟨⟨x, y⟩, s⟩ ⟨⟨hx, hy⟩, hs⟩
  have hp : 0 < 4 * L := by positivity
  have hc : 0 < (β - α) / (4 * L) := div_pos (sub_pos.mpr hab) hp
  refine ⟨(signedSquareToDiamond_mem _).mpr ?_, ?_, ?_⟩
  · change (-1 ≤ d⁻¹ * x ∧ d⁻¹ * x ≤ 1) ∧
      (-1 ≤ d⁻¹ * y ∧ d⁻¹ * y ≤ 1)
    simp only [← div_eq_inv_mul, le_div_iff₀ hd, div_le_iff₀ hd, neg_one_mul, one_mul]
    exact ⟨hx, hy⟩
  · change α ≤ α + ((β - α) / (4 * L)) * s
    nlinarith [mul_nonneg hc.le hs.1]
  · change α + ((β - α) / (4 * L)) * s ≤ β
    have h := mul_le_mul_of_nonneg_left hs.2 hc.le
    rw [div_mul_cancel₀ _ hp.ne'] at h
    linarith

theorem periodicTubeCoordinates_injective {L d α β : ℝ}
    (hL : L ≠ 0) (hd : d ≠ 0) (hab : α ≠ β) :
    Function.Injective (periodicTubeCoordinates L d α β) := by
  intro x y h
  have hc : (β - α) / (4 * L) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab.symm)
    (mul_ne_zero (by norm_num) hL)
  have hxy := signedSquareToDiamond.injective (congrArg Prod.fst h)
  have ht := congrArg Prod.snd h
  apply Prod.ext
  · exact (smul_right_injective _ (inv_ne_zero hd)) hxy
  · change α + ((β - α) / (4 * L)) * x.2 =
      α + ((β - α) / (4 * L)) * y.2 at ht
    exact mul_left_cancel₀ hc (add_left_cancel ht)

theorem periodicTubeCoordinates_image {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β) :
    periodicTubeCoordinates L d α β '' _root_.Dehn.identityTube L d =
      signedTubeDiamond ×ˢ Icc α β := by
  apply Subset.antisymm
  · exact (periodicTubeCoordinates_mapsTo hL hd hab).image_subset
  · rintro ⟨v, t⟩ ⟨hv, ht⟩
    let w := signedSquareToDiamond.symm v
    have hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      (signedSquareToDiamond_mem w).mp (by simpa only [w,
        ContinuousLinearEquiv.apply_symm_apply] using hv)
    have hp : 0 < 4 * L := by positivity
    have hdiff : 0 < β - α := sub_pos.mpr hab
    refine ⟨(d • w, (4 * L) * ((t - α) / (β - α))), ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · change (-d ≤ d * w.1 ∧ d * w.1 ≤ d) ∧
          (-d ≤ d * w.2 ∧ d * w.2 ≤ d)
        constructor <;> constructor <;> nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]
      · exact mul_nonneg hp.le (div_nonneg (sub_nonneg.mpr ht.1) hdiff.le)
      · have hr : (t - α) / (β - α) ≤ 1 :=
          (div_le_one hdiff).mpr (by linarith [ht.2])
        nlinarith
    · rw [periodicTubeCoordinates_apply, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      apply Prod.ext
      · exact signedSquareToDiamond.apply_symm_apply v
      · dsimp
        field_simp
        ring

theorem periodicTubeCoordinates_finitePL {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (α β : ℝ) : FinitePiecewiseAffineOn (periodicTubeCoordinates L d α β)
      (_root_.Dehn.identityTube L d) := by
  have hbox := ((isFinitePLBallPair_Icc (show -d < d by linarith)).prod
    (isFinitePLBallPair_Icc (show -d < d by linarith))).prod
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 4 * L by positivity))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hbox
  exact ⟨K, hK, hKs, K.affineOnFaces_affine (periodicTubeCoordinates L d α β)⟩

theorem periodicTubeCoordinates_sheet {L d α β : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hab : α < β)
    (j : Fin 2) (z : C3) (hz : z ∈ _root_.Dehn.identityTube L d) :
    (periodicTubeCoordinates L d α β z).1 ∈ signedTubeSheet j ↔
      z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  have hm := (periodicTubeCoordinates_mapsTo hL hd hab hz).1
  rw [signedTubeSheet_coordinate_iff _ hm]
  rw [periodicTubeCoordinates_apply, signedSquareToDiamond_apply]
  fin_cases j <;> norm_num <;> constructor <;> intro h
  · have h' : d⁻¹ * z.1.1 = d⁻¹ * z.1.2 := by linarith
    exact (mul_left_cancel₀ (inv_ne_zero hd.ne') h').symm
  · simp [h]
  · have h' : d⁻¹ * z.1.2 = d⁻¹ * (-z.1.1) := by linarith
    exact mul_left_cancel₀ (inv_ne_zero hd.ne') h'
  · simp [h]

end PoincareMT.M76.Dehn
end
