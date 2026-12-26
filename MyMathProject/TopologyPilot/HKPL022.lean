-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL004
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL008
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL012
import MyMathProject.TopologyPilot.HKPL015
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.LocalQuadrantRegion
section
/-!
# Which complementary region occupies a positive corner quadrant

Two open complementary regions near a nonnegative-axis corner are
identified by one exterior diagonal ray and a closure condition.
This is the local region step in the convex-corner diagonal proof;
see Erickson pp. 7--8 and M76 derivation 107.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

/-- Near a corner modelled on the nonnegative axes, an exterior
negative diagonal ray forces a positive square into the other
open complementary region. See M76 derivation 107. -/
theorem exists_positive_square_subset_region {A U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V) (hcover : Aᶜ = U ∪ V)
    (hzero : (0, 0) ∈ closure V)
    (hlocal : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      q ∈ A ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0))
    (hnegative : ∀ t : ℝ, 0 < t → (-t, -t) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo 0 δ ×ˢ Ioo 0 δ ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let B : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let L : Set (ℝ × ℝ) := Ioo (-δ) 0 ×ˢ Ioo (-δ) δ
  let D : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) 0
  let R : Set (ℝ × ℝ) := Ioo 0 δ ×ˢ Ioo 0 δ
  have hmodel (q : ℝ × ℝ) (hq : q ∈ B) :
      q ∈ A ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
    apply hball
    simpa only [B, ← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add] using hq
  have hLcomp : L ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B := ⟨⟨hq.1.1, hq.1.2.trans hδ⟩, hq.2⟩
    exact (not_le_of_gt hq.1.2) ((hmodel q hqb).mp hqa).1
  have hDcomp : D ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B := ⟨hq.1, hq.2.1, hq.2.2.trans hδ⟩
    exact (not_le_of_gt hq.2.2) ((hmodel q hqb).mp hqa).2.1
  have hRcomp : R ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B :=
      ⟨⟨(neg_lt_zero.mpr hδ).trans hq.1.1, hq.1.2⟩,
        (neg_lt_zero.mpr hδ).trans hq.2.1, hq.2.2⟩
    rcases ((hmodel q hqb).mp hqa).2.2 with hx | hy
    · exact hq.1.1.ne' hx
    · exact hq.2.1.ne' hy
  have hpoint : (-δ / 2, -δ / 2) ∈ U := by
    simpa only [neg_div] using hnegative (δ / 2) (half_pos hδ)
  have hL : L ⊆ U :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_left_of_subset_union hU hV hdis
      (hLcomp.trans (by rw [hcover]))
      ⟨(-δ / 2, -δ / 2), by dsimp [L]; constructor <;> constructor <;> linarith, hpoint⟩
  have hD : D ⊆ U :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_left_of_subset_union hU hV hdis
      (hDcomp.trans (by rw [hcover]))
      ⟨(-δ / 2, -δ / 2), by dsimp [D]; constructor <;> constructor <;> linarith, hpoint⟩
  obtain ⟨q, hqB, hqV⟩ := mem_closure_iff.mp hzero B (isOpen_Ioo.prod isOpen_Ioo)
    (by dsimp [B]; exact ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, neg_lt_zero.mpr hδ, hδ⟩)
  have hqx : 0 ≤ q.1 := by
    by_contra h
    exact Set.disjoint_left.mp hdis (hL ⟨⟨hqB.1.1, lt_of_not_ge h⟩, hqB.2⟩) hqV
  have hqy : 0 ≤ q.2 := by
    by_contra h
    exact Set.disjoint_left.mp hdis (hD ⟨hqB.1, hqB.2.1, lt_of_not_ge h⟩) hqV
  have hqoff : q ∉ A := by
    have : q ∈ Aᶜ := by rw [hcover]; exact Or.inr hqV
    exact this
  have hxne : q.1 ≠ 0 := fun hx => hqoff ((hmodel q hqB).mpr ⟨hqx, hqy, Or.inl hx⟩)
  have hyne : q.2 ≠ 0 := fun hy => hqoff ((hmodel q hqB).mpr ⟨hqx, hqy, Or.inr hy⟩)
  refine ⟨δ, hδ, ?_⟩
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_right_of_subset_union hU hV hdis
    (hRcomp.trans (by rw [hcover]))
    ⟨q, ⟨⟨lt_of_le_of_ne hqx hxne.symm, hqB.1.2⟩,
      lt_of_le_of_ne hqy hyne.symm, hqB.2.2⟩, hqV⟩
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCornerInterior
section
/-!
# Empty caps at a supported polygon corner lie inside

The normalized adjacent-edge model and a supporting linear height
identify the positive corner side as inside. A vertex-free cap then
inherits this classification by connectedness. See Erickson,
Simple Polygons, pp. 7--8 and M76 derivations 106--108.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

private theorem mem_axis_corner_iff {q : ℝ × ℝ} (hx : q.1 ≤ 1) (hy : q.2 ≤ 1) :
    q ∈ segment ℝ (1, 0) (0, 0) ∪ segment ℝ (0, 0) (0, 1) ↔
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
  constructor
  · rintro (hq | hq)
    · have hp := Prod.segment_subset (𝕜 := ℝ) (1, 0) (0, 0) hq
      norm_num [segment_eq_uIcc] at hp
      exact ⟨hp.1.1, by rw [hp.2], Or.inr hp.2⟩
    · have hp := Prod.segment_subset (𝕜 := ℝ) (0, 0) (0, 1) hq
      norm_num [segment_eq_uIcc] at hp
      exact ⟨by rw [hp.1], hp.2.1, Or.inl hp.1⟩
  · rintro ⟨hqx, hqy, hzero | hzero⟩
    · right
      refine ⟨1 - q.2, q.2, by linarith, hqy, by ring, ?_⟩
      ext <;> simp [hzero]
    · left
      refine ⟨q.1, 1 - q.1, hqx, by linarith, by ring, ?_⟩
      ext <;> simp [hzero]

namespace Polygon

/-- A normalized polygon corner with an exterior negative diagonal
has a positive square contained in its inside. See M76 derivations
107--108. -/
theorem exists_positive_square_inside_corner {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 3))
    (hprev : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (hnegative : ∀ t : ℝ, 0 < t → (-t, -t) ∈ P.outside) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo 0 δ ×ˢ Ioo 0 δ ⊆ P.inside := by
  apply exists_positive_square_subset_region (P.isOpen_outside hP hinj) (P.isOpen_inside hP hinj)
    P.disjoint_inside_outside.symm
    (by rw [P.compl_boundary_eq_inside_union_outside, union_comm]) _ _ hnegative
  · rw [← hcenter]
    apply frontier_subset_closure
    rw [P.frontier_inside hP hinj]
    exact mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩
  · have hlocal := P.eventually_boundary_iff_adjacent_edges hP hinj i
    rw [hcenter] at hlocal
    have hcoord : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), q.1 < 1 ∧ q.2 < 1 :=
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds (by norm_num)
    filter_upwards [hlocal, hcoord] with q hq hc
    rw [hq, edgeSet, edgeSet, Equiv.apply_symm_apply, hprev, hcenter, hnext,
      affineSegment_eq_segment, affineSegment_eq_segment]
    exact mem_axis_corner_iff hc.1.le hc.2.le

/-- A positive vertex-free cap at a normalized corner supported by
a linear height lies entirely in the polygon inside. See Erickson
pp. 7--8 and M76 derivations 106--108. -/
theorem corner_cap_subset_inside {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 3))
    (hprev : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    {h : ℝ} (hpos : 0 < h) (hle : h ≤ 1)
    (hvertices : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 < h)) :
    {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} ⊆ P.inside := by
  obtain ⟨δ, hδ, hsquare⟩ := P.exists_positive_square_inside_corner hP hinj i hprev hcenter hnext
    (P.negative_diagonal_mem_outside L hL hdir)
  have hdis := P.disjoint_boundary_corner_cap hP hinj i hprev hcenter hnext hle hvertices
  have hconv : Convex ℝ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} :=
    ((convex_Ioi (𝕜 := ℝ) 0).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
      (((convex_Ioi (𝕜 := ℝ) 0).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
        ((convex_Iio (𝕜 := ℝ) h).linear_preimage
          (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)))
  apply P.subset_inside_of_preconnected_inter hconv.isPreconnected
    (fun _ hq hb => Set.disjoint_left.mp hdis hq hb)
  let t := min δ h / 4
  have ht : 0 < t := div_pos (lt_min hδ hpos) (by norm_num)
  have htδ : t < δ := by dsimp [t]; linarith [min_le_left δ h]
  have hth : t + t < h := by dsimp [t]; linarith [min_le_right δ h]
  exact ⟨(t, t), ⟨ht, ht, hth⟩, hsquare ⟨⟨ht, htδ⟩, ht, htδ⟩⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonCornerDiagonal
section
/-!
# A corner diagonal to a lowest triangle vertex

If the closed adjacent triangle contains another vertex away from
its coordinate sides, minimizing its height gives a genuine interior
diagonal. This is one case of the corner proof of the diagonal lemma;
see Erickson pp. 7--8 and M76 derivation 109.
-/

set_option autoImplicit false

open Set

/-- The open segment from zero to a point with positive coordinates
lies in the open cap below that point's height. See M76 derivation 109. -/
theorem openSegment_zero_subset_cap {d : ℝ × ℝ} (hdx : 0 < d.1) (hdy : 0 < d.2) :
    openSegment ℝ (0, 0) d ⊆ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < d.1 + d.2} := by
  rintro q ⟨a, b, ha, hb, hab, rfl⟩
  change 0 < a * 0 + b * d.1 ∧ 0 < a * 0 + b * d.2 ∧
    (a * 0 + b * d.1) + (a * 0 + b * d.2) < d.1 + d.2
  simp only [mul_zero, zero_add]
  refine ⟨mul_pos hb hdx, mul_pos hb hdy, ?_⟩
  have hb1 : b < 1 := by linarith
  nlinarith [mul_lt_mul_of_pos_right hb1 (add_pos hdx hdy)]

namespace Polygon

/-- If the normalized adjacent triangle contains an eligible
vertex, a lowest such vertex gives an interior diagonal from the
corner, with both adjacent vertices excluded. The empty-triangle
case is separate. See Erickson pp. 7--8 and M76 derivation 109. -/
theorem exists_corner_diagonal_of_triangle_vertex {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (i : Fin (n + 3))
    (hprev : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (hex : ∃ j, 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1) :
    ∃ j, j ≠ i ∧ j ≠ (finRotate (n + 3)).symm i ∧ j ≠ finRotate (n + 3) i ∧
      openSegment ℝ (P i) (P j) ⊆ P.inside := by
  let S : Set (Fin (n + 3)) := {j | 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1}
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image S (fun k => (P k).1 + (P k).2)
    (Set.toFinite S) hex
  have hcap := P.corner_cap_subset_inside hP hinj i hprev hcenter hnext L hL hdir
    (add_pos hj.1 hj.2.1) hj.2.2 (by
      intro k hk
      have hks : k ∈ S := ⟨hk.1, hk.2.1, hk.2.2.le.trans hj.2.2⟩
      exact (not_le_of_gt hk.2.2) (hmin k hks))
  refine ⟨j, ?_, ?_, ?_, ?_⟩
  · intro hji
    have hx := hj.1
    rw [hji, hcenter] at hx
    exact lt_irrefl 0 hx
  · intro hji
    have hy := hj.2.1
    rw [hji, hprev] at hy
    exact lt_irrefl 0 hy
  · intro hji
    have hx := hj.1
    rw [hji, hnext] at hx
    exact lt_irrefl 0 hx
  · rw [hcenter]
    exact (openSegment_zero_subset_cap hj.1 hj.2.1).trans hcap

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PlanarCapTopEdge
section
/-!
# Segment rigidity at the top of an empty triangular cap

A segment whose interior touches the positive part of the cap's
top line, but which misses the cap, must lie in that top line.
See the corner proof of Erickson's diagonal lemma, pp. 7--8,
and M76 derivation 110.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace PlanarSegment

/-- Moving a short distance toward a lower-height endpoint enters
the open cap while keeping both coordinates positive. See M76
derivation 110. -/
theorem exists_cap_point_towards_lower {q a : ℝ × ℝ}
    (hqx : 0 < q.1) (hqy : 0 < q.2) (hqh : q.1 + q.2 = 1)
    (hah : a.1 + a.2 < 1) :
    ∃ r ∈ openSegment ℝ q a, 0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1 := by
  let f : ℝ → ℝ × ℝ := AffineMap.lineMap q a
  have hf : Continuous f := by
    change Continuous (fun t : ℝ => AffineMap.lineMap q a t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (f t).1 ∧ 0 < (f t).2 :=
    ((isOpen_lt continuous_const (continuous_fst.comp hf)).inter
      (isOpen_lt continuous_const (continuous_snd.comp hf))).mem_nhds
        (by
          change 0 < (f 0).1 ∧ 0 < (f 0).2
          simpa only [f, AffineMap.lineMap_apply_zero] using And.intro hqx hqy)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpos
  let t := min ε 1 / 2
  have ht : 0 < t := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε 1]
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right ε 1]
  have hp := hball (show t ∈ Metric.ball (0 : ℝ) ε by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htε)
  refine ⟨f t, lineMap_mem_openSegment ℝ q a ⟨ht, ht1⟩, hp.1, hp.2, ?_⟩
  dsimp [f]
  rw [AffineMap.lineMap_apply_module']
  change t * (a.1 - q.1) + q.1 + (t * (a.2 - q.2) + q.2) < 1
  nlinarith [mul_neg_of_pos_of_neg ht (sub_neg.mpr hah)]

/-- If the interior of a segment touches the positive top edge
and the entire segment misses the open unit cap, both endpoints
lie in the top affine line. See M76 derivation 110. -/
theorem endpoint_heights_eq_of_miss_cap {a b q : ℝ × ℝ}
    (hq : q ∈ openSegment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 = 1)
    (hmiss : ∀ r ∈ segment ℝ a b, ¬ (0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1)) :
    a.1 + a.2 = 1 ∧ b.1 + b.2 = 1 := by
  have hqseg := openSegment_subset_segment ℝ a b hq
  have hnotlow (r : ℝ × ℝ) (hr : r ∈ segment ℝ a b) : 1 ≤ r.1 + r.2 := by
    by_contra h
    obtain ⟨s, hs, hscap⟩ := exists_cap_point_towards_lower hqx hqy hqh (lt_of_not_ge h)
    exact hmiss s ((convex_segment (𝕜 := ℝ) a b).segment_subset hqseg hr
      (openSegment_subset_segment ℝ q r hs)) hscap
  have ha := hnotlow a (left_mem_segment ℝ a b)
  have hb := hnotlow b (right_mem_segment ℝ a b)
  obtain ⟨s, t, hs, ht, hst, hqeq⟩ := hq
  have hx := congrArg Prod.fst hqeq
  have hy := congrArg Prod.snd hqeq
  change s * a.1 + t * b.1 = q.1 at hx
  change s * a.2 + t * b.2 = q.2 at hy
  constructor
  · apply le_antisymm _ ha
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hb)]
  · apply le_antisymm _ hb
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr ha)]

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.PlanarUnitBase
section
/-!
# A segment crossing the open unit base contains both base endpoints

If both endpoints lie on the affine line x+y=1 but neither is
in its positive-coordinate part, any intersection with that part
forces coverage of the entire unit base. See the empty-triangle
case of Erickson's diagonal lemma, pp. 7--8, and M76 derivation 110.
-/

set_option autoImplicit false

open Set

namespace PlanarSegment

/-- A segment on the unit-base line with endpoints outside its
positive open interval must cover the whole base if it meets
that interval. See M76 derivation 110. -/
theorem unit_base_subset_of_inter {a b q : ℝ × ℝ}
    (ha : a.1 + a.2 = 1) (hb : b.1 + b.2 = 1)
    (hapos : ¬ (0 < a.1 ∧ 0 < a.2)) (hbpos : ¬ (0 < b.1 ∧ 0 < b.2))
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 = 1) : segment ℝ (1, 0) (0, 1) ⊆ segment ℝ a b := by
  have hqa := (Prod.segment_subset (𝕜 := ℝ) a b hq).1
  rw [segment_eq_uIcc] at hqa
  have haout : a.1 ≤ 0 ∨ 1 ≤ a.1 := by
    by_cases h : a.1 ≤ 0
    · exact Or.inl h
    · right
      have h2 : a.2 ≤ 0 := le_of_not_gt (fun h2 => hapos ⟨lt_of_not_ge h, h2⟩)
      linarith
  have hbout : b.1 ≤ 0 ∨ 1 ≤ b.1 := by
    by_cases h : b.1 ≤ 0
    · exact Or.inl h
    · right
      have h2 : b.2 ≤ 0 := le_of_not_gt (fun h2 => hbpos ⟨lt_of_not_ge h, h2⟩)
      linarith
  have hbounds : min a.1 b.1 ≤ 0 ∧ 1 ≤ max a.1 b.1 := by
    rcases haout with hal | har <;> rcases hbout with hbl | hbr
    · exact (not_le_of_gt hqx (hqa.2.trans (max_le hal hbl))).elim
    · exact ⟨(min_le_left _ _).trans hal, hbr.trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans hbl, har.trans (le_max_left _ _)⟩
    · have h1 : 1 ≤ q.1 := (le_min har hbr).trans hqa.1
      linarith
  let f : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap (0, 1) (1, 0)
  have hfa : f a.1 = a := by
    rw [show f a.1 = a.1 • ((1, 0) - (0, 1)) + (0, 1) from
      AffineMap.lineMap_apply_module' _ _ _]
    apply Prod.ext
    · change a.1 * (1 - 0) + 0 = a.1
      ring
    · change a.1 * (0 - 1) + 1 = a.2
      linarith
  have hfb : f b.1 = b := by
    rw [show f b.1 = b.1 • ((1, 0) - (0, 1)) + (0, 1) from
      AffineMap.lineMap_apply_module' _ _ _]
    apply Prod.ext
    · change b.1 * (1 - 0) + 0 = b.1
      ring
    · change b.1 * (0 - 1) + 1 = b.2
      linarith
  have himage : f '' segment ℝ a.1 b.1 = segment ℝ a b := by
    rw [image_segment, hfa, hfb]
  have hzero : ((0, 1) : ℝ × ℝ) ∈ segment ℝ a b := by
    rw [← himage]
    refine ⟨0, ?_, AffineMap.lineMap_apply_zero _ _⟩
    rw [segment_eq_uIcc]
    exact ⟨hbounds.1, zero_le_one.trans hbounds.2⟩
  have hone : ((1, 0) : ℝ × ℝ) ∈ segment ℝ a b := by
    rw [← himage]
    refine ⟨1, ?_, AffineMap.lineMap_apply_one _ _⟩
    rw [segment_eq_uIcc]
    exact ⟨hbounds.1.trans zero_le_one, hbounds.2⟩
  exact (convex_segment (𝕜 := ℝ) a b).segment_subset hone hzero

end PlanarSegment
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonEmptyTriangle
section
/-!
# The opposite edge is a diagonal for an empty corner triangle

With at least four cyclic vertices, the predecessor and successor
of a corner cannot be endpoints of one polygon edge. Empty-cap
rigidity therefore excludes the entire open opposite edge from
the boundary. See Erickson pp. 7--8 and M76 derivation 110.
-/

set_option autoImplicit false

open Set

namespace Polygon

open Fin.NatCast

private theorem prev_ne_add {n : ℕ} (i : Fin (n + 4)) (k : ℕ) (hk : k + 1 < n + 4) :
    i - 1 ≠ i + (↑k : Fin (n + 4)) := by
  intro heq
  have heq' := congrArg (fun x : Fin (n + 4) => x + 1) heq
  have hz : (↑k : Fin (n + 4)) + 1 = 0 := add_left_cancel
    (show i + ((↑k : Fin (n + 4)) + 1) = i + 0 by
      simpa only [sub_add_cancel, add_assoc, add_zero] using heq'.symm)
  have hval := congrArg Fin.val hz
  change (k % (n + 4) + 1 % (n + 4)) % (n + 4) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega : k < n + 4),
    Nat.mod_eq_of_lt (by omega : 1 < n + 4), Nat.mod_eq_of_lt hk] at hval
  omega

private theorem neighbors_not_edge {n : ℕ} (i j : Fin (n + 4)) :
    ¬ (((finRotate (n + 4)).symm i = j ∨ (finRotate (n + 4)).symm i = finRotate (n + 4) j) ∧
      (finRotate (n + 4) i = j ∨ finRotate (n + 4) i = finRotate (n + 4) j)) := by
  rintro ⟨hp | hp, hn | hn⟩
  · apply prev_ne_add i 1 (by omega)
    simpa only [finRotate_symm_apply, finRotate_apply, Nat.cast_one] using hp.trans hn.symm
  · have hji := (finRotate (n + 4)).injective hn
    apply prev_ne_add i 0 (by omega)
    simpa only [finRotate_symm_apply, Nat.cast_zero, add_zero] using hp.trans hji.symm
  · apply prev_ne_add i 2 (by omega)
    have heq := hp.trans (congrArg (finRotate (n + 4)) hn.symm)
    simpa only [finRotate_symm_apply, finRotate_apply, add_assoc, one_add_one_eq_two,
      Nat.cast_ofNat] using heq
  · apply prev_ne_add i 1 (by omega)
    simpa only [finRotate_symm_apply, finRotate_apply, Nat.cast_one] using hp.trans hn.symm

/-- In an empty normalized adjacent triangle, the positive part
of its opposite edge avoids the polygon boundary. At least four
vertices are essential. See M76 derivation 110. -/
theorem disjoint_boundary_empty_triangle_base {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 4))
    (hprev : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (hvertices : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    Disjoint {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 = 1} (P.boundary ℝ) := by
  have hcap := P.disjoint_boundary_corner_cap hP hinj i hprev hcenter hnext le_rfl
    (fun j hj => hvertices j ⟨hj.1, hj.2.1, hj.2.2.le⟩)
  apply Set.disjoint_left.mpr
  intro q hq hqb
  have hqv : q ∉ range P := by
    rintro ⟨k, rfl⟩
    exact hvertices k ⟨hq.1, hq.2.1, hq.2.2.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hqb
  have hseg : segment ℝ (P j) (P (finRotate (n + 4) j)) = P.edgeSet ℝ j := by
    rw [edgeSet, affineSegment_eq_segment]
  have hqseg := hseg.symm ▸ hj
  have hqopen : q ∈ openSegment ℝ (P j) (P (finRotate (n + 4) j)) :=
    mem_openSegment_of_ne_left_right
      (fun h => hqv ⟨j, h⟩) (fun h => hqv ⟨finRotate (n + 4) j, h⟩) hqseg
  have hmiss : ∀ r ∈ segment ℝ (P j) (P (finRotate (n + 4) j)),
      ¬ (0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1) := by
    intro r hr hrc
    exact Set.disjoint_left.mp hcap hrc (mem_iUnion.mpr ⟨j, hseg ▸ hr⟩)
  obtain ⟨hja, hjb⟩ := PlanarSegment.endpoint_heights_eq_of_miss_cap hqopen hq.1 hq.2.1 hq.2.2 hmiss
  have hbase := PlanarSegment.unit_base_subset_of_inter hja hjb
    (fun h => hvertices j ⟨h.1, h.2, hja.le⟩)
    (fun h => hvertices (finRotate (n + 4) j) ⟨h.1, h.2, hjb.le⟩)
    hqseg hq.1 hq.2.1 hq.2.2
  have hpa : P ((finRotate (n + 4)).symm i) ∈ P.edgeSet ℝ j := by
    rw [hprev, ← hseg]
    exact hbase (left_mem_segment ℝ _ _)
  have hpc : P (finRotate (n + 4) i) ∈ P.edgeSet ℝ j := by
    rw [hnext, ← hseg]
    exact hbase (right_mem_segment ℝ _ _)
  exact neighbors_not_edge i j
    ⟨(P.vertex_mem_edgeSet_iff hP hinj _ j).mp hpa,
      (P.vertex_mem_edgeSet_iff hP hinj _ j).mp hpc⟩

/-- The positive opposite edge of an empty supported corner triangle
lies inside: it is in the cap closure and misses the boundary.
See M76 derivation 110. -/
theorem empty_triangle_base_subset_inside {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 4))
    (hprev : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (hvertices : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 = 1} ⊆ P.inside := by
  have hcap := P.corner_cap_subset_inside hP hinj i hprev hcenter hnext L hL hdir zero_lt_one le_rfl
    (fun j hj => hvertices j ⟨hj.1, hj.2.1, hj.2.2.le⟩)
  have hbase := P.disjoint_boundary_empty_triangle_base hP hinj i hprev hcenter hnext hvertices
  intro q hq
  have hsegment : openSegment ℝ (0, 0) q ⊆ P.inside := by
    have hsub := openSegment_zero_subset_cap hq.1 hq.2.1
    rw [hq.2.2] at hsub
    exact hsub.trans hcap
  have hqcl : q ∈ closure P.inside := closure_mono hsegment
    (segment_subset_closure_openSegment (right_mem_segment ℝ (0, 0) q))
  rw [closure_eq_self_union_frontier, P.frontier_inside hP hinj] at hqcl
  exact hqcl.resolve_right (Set.disjoint_left.mp hbase hq)

/-- For an empty normalized supported corner triangle, its opposite
open edge is an interior diagonal. See M76 derivation 110. -/
theorem opposite_edge_subset_inside_of_empty_triangle {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 4)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (i : Fin (n + 4))
    (hprev : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (hvertices : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    openSegment ℝ (P ((finRotate (n + 4)).symm i)) (P (finRotate (n + 4) i)) ⊆ P.inside := by
  rw [hprev, hnext]
  intro q hq
  apply P.empty_triangle_base_subset_inside hP hinj i hprev hcenter hnext L hL hdir hvertices
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  change 0 < a * 1 + b * 0 ∧ 0 < a * 0 + b * 1 ∧
    (a * 1 + b * 0) + (a * 0 + b * 1) = 1
  simpa only [mul_one, mul_zero, add_zero, zero_add] using And.intro ha (And.intro hb hab)

/-- Every normalized supported simple corner in a polygon with
at least four vertices supplies an interior diagonal, choosing
either a lowest triangle vertex or the opposite edge. Both
endpoints are distinct and nonadjacent. See derivations 109--110. -/
theorem exists_diagonal_of_normalized_corner {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) (i : Fin (n + 4))
    (hprev : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1)) :
    ∃ a b : Fin (n + 4), a ≠ b ∧ b ≠ finRotate (n + 4) a ∧
      a ≠ finRotate (n + 4) b ∧ openSegment ℝ (P a) (P b) ⊆ P.inside := by
  by_cases hex : ∃ j, 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1
  · obtain ⟨j, hji, hjprev, hjnext, hd⟩ :=
      P.exists_corner_diagonal_of_triangle_vertex hP hinj i hprev hcenter hnext L hL hdir hex
    refine ⟨i, j, hji.symm, hjnext, ?_, hd⟩
    intro hij
    apply hjprev
    simpa only [Equiv.symm_apply_apply] using
      (congrArg (finRotate (n + 4)).symm hij).symm
  · have hvertices := not_exists.mp hex
    refine ⟨(finRotate (n + 4)).symm i, finRotate (n + 4) i, ?_, ?_, ?_,
      P.opposite_edge_subset_inside_of_empty_triangle hP hinj i hprev hcenter hnext L hL hdir
        hvertices⟩
    · intro heq
      exact neighbors_not_edge i ((finRotate (n + 4)).symm i) ⟨Or.inl rfl, Or.inl heq.symm⟩
    · intro heq
      exact neighbors_not_edge i ((finRotate (n + 4)).symm i) ⟨Or.inl rfl, Or.inr heq⟩
    · intro heq
      exact neighbors_not_edge i (finRotate (n + 4) i) ⟨Or.inr heq, Or.inl rfl⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonInteriorDiagonal
section
/-!
# Every simple planar polygon has an interior diagonal

A strict extreme corner provides normalized supporting coordinates.
The normalized diagonal construction and affine region transport
then give a diagonal without coordinate restrictions. See Erickson,
Simple Polygons, Section 1.4, pp. 7--8 and M76 derivation 111.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A simple planar polygon with at least four distinct cyclic
vertices admits a segment between distinct nonadjacent vertices
whose open segment lies inside. Collinear vertices are permitted.
See Erickson pp. 7--8 and M76 derivation 111. -/
theorem exists_interior_diagonal {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ a b : Fin (n + 4), a ≠ b ∧ b ≠ finRotate (n + 4) a ∧
      a ≠ finRotate (n + 4) b ∧ openSegment ℝ (P a) (P b) ⊆ P.inside := by
  obtain ⟨i, e, L, hp, hi, hn, hL, hd⟩ := P.exists_supported_axis_corner hP hinj
  let Q := P.affineImage e.toAffineEquiv.toAffineMap
  have hQ : Q.HasSimplicialEdges :=
    P.hasSimplicialEdges_affineImage hP _ e.injective
  have hQinj : Function.Injective Q := e.injective.comp hinj
  obtain ⟨a, b, hab, hba, hab', hseg⟩ :=
    Q.exists_diagonal_of_normalized_corner hQ hQinj i hp hi hn L hL hd
  refine ⟨a, b, hab, hba, hab', ?_⟩
  intro x hx
  apply (P.mem_inside_affineImage_iff e x).mp
  apply hseg
  change e x ∈ openSegment ℝ (e.toAffineEquiv.toAffineMap (P a))
    (e.toAffineEquiv.toAffineMap (P b))
  have himage := image_openSegment ℝ e.toAffineEquiv.toAffineMap (P a) (P b)
  rw [← himage]
  exact mem_image_of_mem _ hx

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonTriangulation
section
/-!
# Frugal triangulations of simple polygon regions

Induction on the number of vertices splits along an actual interior
diagonal. The smaller triangulations glue along their common edge.
No general-position assumption or extra vertex is needed. See
Erickson, Simple Polygons, pp. 8--9 and M76 derivation 114.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- Every simple planar polygon with at least three distinct
vertices has a finite pure triangulation of its closed inside,
retaining its original edges and introducing no new vertices.
See Erickson pp. 8--9 and M76 derivation 114. -/
theorem exists_triangulation {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), P.IsTriangulation K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact P.exists_triangle_triangulation hP hinj
    | succ N =>
      obtain ⟨a, b, hab, hba, hab', hd⟩ := P.exists_interior_diagonal hP hinj
      obtain ⟨m, n, e, hm, hn, he, ha, hb⟩ :=
        Fin.exists_cyclic_diagonal_split a b hab hba hab'
      let u : Fin (m + 2) → ℝ × ℝ := fun i => P (e (i.castAdd (n + 2)))
      let v : Fin (n + 2) → ℝ × ℝ := fun i => P (e (Fin.natAdd (m + 2) i))
      have hfun : Fin.append u v = P ∘ e := by
        funext i
        induction i using Fin.addCases <;>
          simp only [Fin.append_left, Fin.append_right] <;> rfl
      have hpoly : mk (Fin.append u v) = P.reindex e := congrArg mk hfun
      have hs : (mk (Fin.append u v)).HasSimplicialEdges := by
        rw [hpoly]
        exact P.hasSimplicialEdges_reindex hP e he
      have hi : Function.Injective (Fin.append u v) := by
        rw [hfun]
        exact hinj.comp e.injective
      have hua : u 0 = P a := congrArg P ha
      have hvb : v 0 = P b := congrArg P hb
      have hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside := by
        rw [hua, hvb, hpoly, P.inside_reindex e he]
        exact hd
      have hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆
          {u 0, v 0} := by
        rintro x ⟨hx, hxb⟩
        rw [← insert_endpoints_openSegment] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact ((hdiagonal hx).1 hxb).elim
      obtain ⟨hsQ, hsR⟩ := hasSimplicialEdges_split u v hs hi hchord
      obtain ⟨hiQ, hiR⟩ := injective_split u v hi
      obtain ⟨C, hC⟩ := ih m (by omega) (mk (Fin.snoc u (v 0))) hsQ hiQ
      obtain ⟨D, hD⟩ := ih n (by omega) (mk (Fin.snoc v (u 0))) hsR hiR
      obtain ⟨K, hK⟩ := exists_triangulation_of_split u v hs hi hdiagonal C D hC hD
      rw [hpoly] at hK
      exact ⟨K, hK.of_reindex e he⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PolygonConvexContainment
section
/-!
# Convex containment of closed polygon fillings

A frugal triangulation uses only the original polygon vertices.
Consequently every convex set containing those vertices contains
the whole closed inside. See Erickson, Simple Polygons, pp. 8--9
and M76 derivation 139.
-/

set_option autoImplicit false

open Set Geometry

namespace Polygon

/-- A convex set containing every vertex of a simple planar
polygon contains its entire closed inside. The convex set may
be open. See Erickson pp. 8--9 and M76 derivation 139. -/
theorem closure_inside_subset_convex {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) (hPC : range P ⊆ C) :
    closure P.inside ⊆ C := by
  obtain ⟨K, hK⟩ := P.exists_triangulation hP hinj
  rw [← hK.space_eq]
  intro x hx
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
  apply convexHull_min (fun y hy => hPC (hK.vertices_subset ?_)) hC hxt
  rw [SimplicialComplex.vertices_eq]
  exact subset_biUnion_of_mem ht hy

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonFinitePLTriangleFilling
section
/-!
# Controlled finite PL fillings into a triangle

A finite PL disk-pair model extends the prescribed finite PL
triangle boundary map. Exact boundary membership and the closing
edge parameter are retained. See Erickson pp. 8--10, Hudson 1969,
pp. 15--19 and M76 derivation 121.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- A polygon with a finite PL disk model can be mapped to
any independent triangle by a finite PL homeomorphism which
retains the exact closing-edge parameter and boundary.
See M76 derivation 121. -/
theorem exists_finitePL_triangle_filling {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hmodel : IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ))
    (T : Polygon (ℝ × ℝ) 3) (hT : AffineIndependent ℝ T) :
    ∃ e : closure P.inside ≃ₜ convexHull ℝ (range T), e.IsFinitePL ∧
      (∀ x : closure P.inside, (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
        (e x : ℝ × ℝ) ∈ frontier (convexHull ℝ (range T))) ∧
      (∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ closure P.inside),
        (e ⟨AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t, hx⟩ : ℝ × ℝ) =
          AffineMap.lineMap (T 2) (T 0) t) := by
  obtain ⟨eb, heb, hb⟩ := P.exists_finitePL_triangle_boundary_model hP hinj T hT
  obtain ⟨e, hePL, he, hi⟩ :=
    hmodel.exists_extension (T.isFinitePLBallPair_convexHull_triangle hT) eb heb
  refine ⟨e, hePL, hi, ?_⟩
  intro t ht hx
  have hxb : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ P.boundary ℝ := by
    apply mem_iUnion.mpr
    refine ⟨Fin.last (n + 2), t, ht, ?_⟩
    simp only [finRotate_last]
  exact (congrArg (fun z : convexHull ℝ (range T) => (z : ℝ × ℝ)) (he ⟨_, hxb⟩)).trans
    (hb t ht hxb)

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonSplitBoundaryMembership
section
/-!
# Retaining the outer boundary in a polygon split

On either closed subpolygon, the original boundary is exactly
the subpolygon boundary with the open diagonal removed. Its two
endpoints remain. See Erickson pp. 8--10 and M76 derivation 118.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- An interior diagonal removes precisely its open segment
from the boundary of either closed subpolygon when recovering
the original polygon boundary. See M76 derivation 118. -/
theorem boundary_membership_split {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hd : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    (∀ x ∈ closure (mk (Fin.snoc u (v 0))).inside,
      x ∈ (mk (Fin.append u v)).boundary ℝ ↔
        x ∈ (mk (Fin.snoc u (v 0))).boundary ℝ ∧ x ∉ openSegment ℝ (u 0) (v 0)) ∧
    (∀ x ∈ closure (mk (Fin.snoc v (u 0))).inside,
      x ∈ (mk (Fin.append u v)).boundary ℝ ↔
        x ∈ (mk (Fin.snoc v (u 0))).boundary ℝ ∧ x ∉ openSegment ℝ (u 0) (v 0)) := by
  have hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hd hx).1 hxb).elim
  obtain ⟨hsQ, hsR⟩ := hasSimplicialEdges_split u v hP hinj hchord
  obtain ⟨hiQ, hiR⟩ := injective_split u v hinj
  obtain ⟨_, hcover, _⟩ := region_partition_split u v hP hinj hd
  have hfP : frontier (closure (mk (Fin.append u v)).inside) =
      (mk (Fin.append u v)).boundary ℝ := by
    cases n <;> exact frontier_closure_inside _ hP hinj
  have hiP : interior (closure (mk (Fin.append u v)).inside) =
      (mk (Fin.append u v)).inside := by
    cases n <;> exact interior_closure_inside _ hP hinj
  have hfQ := frontier_closure_inside (mk (Fin.snoc u (v 0))) hsQ hiQ
  have hfR := frontier_closure_inside (mk (Fin.snoc v (u 0))) hsR hiR
  have hvertex (i) : (Fin.append u v) i ∈ (mk (Fin.append u v)).boundary ℝ := by
    exact mem_iUnion.mpr ⟨i, 0, by simp, by simp [AffineMap.lineMap_apply_zero]⟩
  have hu : u 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_left] using hvertex ((0 : Fin (m + 2)).castAdd (n + 2))
  have hv : v 0 ∈ (mk (Fin.append u v)).boundary ℝ := by
    simpa only [Fin.append_right] using hvertex (Fin.natAdd (m + 2) (0 : Fin (n + 2)))
  have hboth : (mk (Fin.snoc u (v 0))).boundary ℝ ∪ (mk (Fin.snoc v (u 0))).boundary ℝ ⊆
      (mk (Fin.append u v)).boundary ℝ ∪ openSegment ℝ (u 0) (v 0) := by
    rw [boundary_split_union]
    rintro x (hx | hx)
    · exact Or.inl hx
    · rw [← insert_endpoints_openSegment] at hx
      rcases hx with rfl | rfl | hx
      · exact Or.inl hu
      · exact Or.inl hv
      · exact Or.inr hx
  have hdi : openSegment ℝ (u 0) (v 0) ⊆ interior (closure (mk (Fin.append u v)).inside) := by
    rwa [hiP]
  constructor
  · intro x hx
    have hsub : closure (mk (Fin.snoc u (v 0))).inside ⊆ closure (mk (Fin.append u v)).inside := by
      rw [hcover]
      exact subset_union_left
    have hfront : frontier (closure (mk (Fin.snoc u (v 0))).inside) ⊆
        frontier (closure (mk (Fin.append u v)).inside) ∪ openSegment ℝ (u 0) (v 0) := by
      rw [hfQ, hfP]
      exact subset_union_left.trans hboth
    simpa only [hfQ, hfP] using frontier_mem_iff_of_subset hsub hfront hdi hx
  · intro x hx
    have hsub : closure (mk (Fin.snoc v (u 0))).inside ⊆ closure (mk (Fin.append u v)).inside := by
      rw [hcover]
      exact subset_union_right
    have hfront : frontier (closure (mk (Fin.snoc v (u 0))).inside) ⊆
        frontier (closure (mk (Fin.append u v)).inside) ∪ openSegment ℝ (u 0) (v 0) := by
      rw [hfR, hfP]
      exact subset_union_right.trans hboth
    simpa only [hfR, hfP] using frontier_mem_iff_of_subset hsub hfront hdi hx

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SegmentParameterMembership
section
/-!
# Exact segment membership under affine parameter matching

An injective map matching affine parameters on a whole segment
identifies both the closed and the open segment. This controls
the diagonal and its endpoints in Erickson's polygon disk gluing,
pp. 8--10. See M76 derivation 118.
-/

set_option autoImplicit false

open Set

namespace Function.Injective

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {s : Set E} {f : s → F} {a b : E} {c d : F}

/-- Matching all affine parameters under an injective map
gives exact membership in the two closed segments.
See M76 derivation 118. -/
theorem segment_mem_iff_of_lineMap (hf : Function.Injective f) (hs : segment ℝ a b ⊆ s)
    (hparam : ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap a b t ∈ s), f ⟨AffineMap.lineMap a b t, hx⟩ = AffineMap.lineMap c d t)
    (x : s) : (x : E) ∈ segment ℝ a b ↔ f x ∈ segment ℝ c d := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, htx⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht)
    have he := hparam t ht hx
    have hsub : (⟨AffineMap.lineMap a b t, hx⟩ : s) = x := Subtype.ext htx
    rw [hsub] at he
    exact ⟨t, ht, he.symm⟩
  · rintro ⟨t, ht, htx⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht)
    have he := hf ((hparam t ht hx).trans htx)
    exact ⟨t, ht, congrArg (fun z : s => (z : E)) he⟩

/-- The same affine parameter matching identifies the open
segments exactly, retaining the distinction at their endpoints.
This also handles degenerate segments. See derivation 118. -/
theorem openSegment_mem_iff_of_lineMap (hf : Function.Injective f) (hs : segment ℝ a b ⊆ s)
    (hparam : ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap a b t ∈ s), f ⟨AffineMap.lineMap a b t, hx⟩ = AffineMap.lineMap c d t)
    (x : s) : (x : E) ∈ openSegment ℝ a b ↔ f x ∈ openSegment ℝ c d := by
  rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, htx⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht')
    have he := hparam t ht' hx
    have hsub : (⟨AffineMap.lineMap a b t, hx⟩ : s) = x := Subtype.ext htx
    rw [hsub] at he
    exact ⟨t, ht, he.symm⟩
  · rintro ⟨t, ht, htx⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht')
    have he := hf ((hparam t ht' hx).trans htx)
    exact ⟨t, ht, congrArg (fun z : s => (z : E)) he⟩

end Function.Injective
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolygonFinitePLDiskGluing
section
/-!
# Gluing finite PL polygon disk fillings along a diagonal

Normalize the two smaller PL disks to opposite triangles, with
identical diagonal parameters. The exact overlap and boundary
invariants permit gluing, and subdivision retains the affine
formulas. See Erickson pp. 8--10 and M76 derivation 121.
-/

set_option autoImplicit false

open Set TriangleDiskModel

namespace Polygon

/-- Finite PL disk-pair models of the two diagonal subpolygons
give a finite PL disk-pair model of the original polygon.
See Erickson pp. 8--10 and M76 derivation 121. -/
theorem isFinitePLBallPair_of_split {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).HasSimplicialEdges)
    (hinj : Function.Injective (Fin.append u v))
    (hd : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside)
    (hQ : IsFinitePLBallPair (ℝ × ℝ) (closure (mk (Fin.snoc u (v 0))).inside)
      ((mk (Fin.snoc u (v 0))).boundary ℝ))
    (hR : IsFinitePLBallPair (ℝ × ℝ) (closure (mk (Fin.snoc v (u 0))).inside)
      ((mk (Fin.snoc v (u 0))).boundary ℝ)) :
    IsFinitePLBallPair (ℝ × ℝ) (closure (mk (Fin.append u v)).inside)
      ((mk (Fin.append u v)).boundary ℝ) := by
  let P := mk (Fin.append u v)
  let Q := mk (Fin.snoc u (v 0))
  let R := mk (Fin.snoc v (u 0))
  have hchord : segment ℝ (u 0) (v 0) ∩ P.boundary ℝ ⊆ {u 0, v 0} := by
    rintro x ⟨hx, hxb⟩
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | hx
    · simp
    · simp
    · exact ((hd hx).1 hxb).elim
  obtain ⟨hsQ, hsR⟩ := hasSimplicialEdges_split u v hP hinj hchord
  obtain ⟨hiQ, hiR⟩ := injective_split u v hinj
  obtain ⟨_, hcover, hinter⟩ := region_partition_split u v hP hinj hd
  obtain ⟨e, hePL, heb, hep⟩ := Q.exists_finitePL_triangle_filling hsQ hiQ hQ
    rightTriangle independent_rightTriangle
  obtain ⟨f, hfPL, hfb, hfp⟩ := R.exists_finitePL_triangle_filling hsR hiR hR
    leftTriangle independent_leftTriangle
  have hep' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap (v 0) (u 0) t ∈ closure Q.inside) :
      (e ⟨AffineMap.lineMap (v 0) (u 0) t, hx⟩ : ℝ × ℝ) =
        AffineMap.lineMap (0, 1) (0, 0) t := by
    simpa [Q, rightTriangle] using
      hep t ht (by simpa only [Q, Fin.snoc_last, Fin.snoc_apply_zero] using hx)
  have hfp' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap (v 0) (u 0) t ∈ closure R.inside) :
      (f ⟨AffineMap.lineMap (v 0) (u 0) t, hx⟩ : ℝ × ℝ) =
        AffineMap.lineMap (0, 1) (0, 0) t := by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [R, leftTriangle, AffineMap.lineMap_apply_one_sub] using
      hfp (1 - t) ht' (by
        simpa only [R, Fin.snoc_last, Fin.snoc_apply_zero,
          AffineMap.lineMap_apply_one_sub] using hx)
  have hdiagQ : segment ℝ (v 0) (u 0) ⊆ closure Q.inside := by
    rw [segment_symm, ← hinter]
    exact inter_subset_left
  have hdiagR : segment ℝ (v 0) (u 0) ⊆ closure R.inside := by
    rw [segment_symm, ← hinter]
    exact inter_subset_right
  have hei : Function.Injective (fun x => (e x : ℝ × ℝ)) := Subtype.val_injective.comp e.injective
  have hfi : Function.Injective (fun x => (f x : ℝ × ℝ)) := Subtype.val_injective.comp f.injective
  have hoverlap (x : closure Q.inside) :
      (x : ℝ × ℝ) ∈ closure R.inside ↔ (e x : ℝ × ℝ) ∈ convexHull ℝ (range leftTriangle) := by
    have hs : (x : ℝ × ℝ) ∈ closure R.inside ↔ (x : ℝ × ℝ) ∈ segment ℝ (v 0) (u 0) := by
      rw [segment_symm, ← hinter]
      exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
    have ht : (e x : ℝ × ℝ) ∈ convexHull ℝ (range leftTriangle) ↔
        (e x : ℝ × ℝ) ∈ segment ℝ (0, 1) (0, 0) := by
      rw [← region_inter]
      simp only [mem_inter_iff, (e x).property, true_and]
    exact hs.trans ((hei.segment_mem_iff_of_lineMap hdiagQ hep' x).trans ht.symm)
  have hagree (x : ℝ × ℝ) (hxQ : x ∈ closure Q.inside) (hxR : x ∈ closure R.inside) :
      (e ⟨x, hxQ⟩ : ℝ × ℝ) = f ⟨x, hxR⟩ := by
    have hx : x ∈ segment ℝ (v 0) (u 0) := by
      rw [segment_symm, ← hinter]
      exact ⟨hxQ, hxR⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    exact (hep' t ht hxQ).trans (hfp' t ht hxR).symm
  have htri : ∃ K, P.IsTriangulation K := by
    cases n <;> exact P.exists_triangulation hP hinj
  obtain ⟨K, hK⟩ := htri
  obtain ⟨H, hHPL, hHe, hHf⟩ := Homeomorph.exists_union_of_isFinitePL e f hePL hfPL
    K hK.finite_faces (hK.space_eq.trans hcover) hoverlap hagree
  let G := (Homeomorph.setCongr hcover).trans (H.trans (Homeomorph.setCongr region_union))
  have hGPL : G.IsFinitePL := hHPL.setCongr hcover.symm region_union
  have hGe (x : closure P.inside) (hx : (x : ℝ × ℝ) ∈ closure Q.inside) :
      (G x : ℝ × ℝ) = e ⟨x, hx⟩ := hHe ⟨x, hx⟩
  have hGf (x : closure P.inside) (hx : (x : ℝ × ℝ) ∈ closure R.inside) :
      (G x : ℝ × ℝ) = f ⟨x, hx⟩ := hHf ⟨x, hx⟩
  have hboundary (x : closure P.inside) : (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
      (G x : ℝ × ℝ) ∈ frontier (convexHull ℝ (range wholeTriangle)) := by
    have hx : (x : ℝ × ℝ) ∈ closure Q.inside ∪ closure R.inside := hcover ▸ x.property
    rcases hx with hxQ | hxR
    · have ho : (x : ℝ × ℝ) ∈ openSegment ℝ (u 0) (v 0) ↔
          (e ⟨x, hxQ⟩ : ℝ × ℝ) ∈ openSegment ℝ (0, 1) (0, 0) := by
        simpa only [openSegment_symm ℝ (v 0) (u 0)] using
          hei.openSegment_mem_iff_of_lineMap hdiagQ hep' ⟨x, hxQ⟩
      rw [hGe x hxQ]
      exact ((boundary_membership_split u v hP hinj hd).1 x hxQ).trans
        ((and_congr (heb ⟨x, hxQ⟩) (not_congr ho)).trans
          ((frontier_membership.1 (e ⟨x, hxQ⟩) (e ⟨x, hxQ⟩).property).symm))
    · have ho : (x : ℝ × ℝ) ∈ openSegment ℝ (u 0) (v 0) ↔
          (f ⟨x, hxR⟩ : ℝ × ℝ) ∈ openSegment ℝ (0, 1) (0, 0) := by
        simpa only [openSegment_symm ℝ (v 0) (u 0)] using
          hfi.openSegment_mem_iff_of_lineMap hdiagR hfp' ⟨x, hxR⟩
      rw [hGf x hxR]
      exact ((boundary_membership_split u v hP hinj hd).2 x hxR).trans
        ((and_congr (hfb ⟨x, hxR⟩) (not_congr ho)).trans
          ((frontier_membership.2 (f ⟨x, hxR⟩) (f ⟨x, hxR⟩).property).symm))
  have hbP : P.boundary ℝ ⊆ closure P.inside := by
    have hfP : frontier P.inside = P.boundary ℝ := by
      cases n <;> exact frontier_inside _ hP hinj
    rw [← hfP]
    exact frontier_subset_closure
  have htarget := wholeTriangle.isFinitePLBallPair_convexHull_triangle independent_wholeTriangle
  exact htarget.of_homeomorph hbP G hGPL hboundary

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Disks.PolygonFinitePLDisk
section
/-!
# Simple polygon regions are finite PL disks

Strong induction on the vertex count glues controlled finite PL
fillings of the actual diagonal subpolygons. Every prescribed
finite PL boundary homeomorphism extends across the canonical
closed regions. See Erickson pp. 8--10, Hudson 1969, pp. 15--19
and M76 derivation 121.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- Every simple planar polygon's canonical closed inside is
a finite PL disk with exactly the polygon as its boundary.
Collinear vertices are allowed. See M76 derivation 121. -/
theorem isFinitePLBallPair_closed_inside {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    IsFinitePLBallPair (ℝ × ℝ) (closure P.inside) (P.boundary ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact P.isFinitePLBallPair_triangle hP hinj
    | succ N =>
      obtain ⟨a, b, hab, hba, hab', hd⟩ := P.exists_interior_diagonal hP hinj
      obtain ⟨m, n, u, v, hm, hn, hi, hs, hboundary, hins, _, hua, hvb⟩ :=
        P.exists_strings_at_diagonal hP hinj a b hab hba hab'
      have hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside := by
        rw [hua, hvb, hins]
        exact hd
      have hchord : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0} := by
        rintro x ⟨hx, hxb⟩
        rw [← insert_endpoints_openSegment] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact ((hdiagonal hx).1 hxb).elim
      obtain ⟨hsQ, hsR⟩ := hasSimplicialEdges_split u v hs hi hchord
      obtain ⟨hiQ, hiR⟩ := injective_split u v hi
      have hQ := ih m (by omega) (mk (Fin.snoc u (v 0))) hsQ hiQ
      have hR := ih n (by omega) (mk (Fin.snoc v (u 0))) hsR hiR
      simpa only [hins, hboundary] using isFinitePLBallPair_of_split u v hs hi hdiagonal hQ hR

/-- A prescribed finite PL homeomorphism between two simple
polygon boundaries extends as a finite PL homeomorphism of
their canonical closed regions, preserving exact boundary
membership. Vertex counts may differ. See M76 derivation 121. -/
theorem exists_finitePL_closed_inside_extension {m n : ℕ}
    (P : Polygon (ℝ × ℝ) (m + 3)) (Q : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.HasSimplicialEdges) (hinjP : Function.Injective P)
    (hQ : Q.HasSimplicialEdges) (hinjQ : Function.Injective Q)
    (eb : P.boundary ℝ ≃ₜ Q.boundary ℝ) (heb : eb.IsFinitePL) :
    ∃ e : closure P.inside ≃ₜ closure Q.inside, e.IsFinitePL ∧
      (∀ (x : P.boundary ℝ) (hx : (x : ℝ × ℝ) ∈ closure P.inside),
        (e ⟨x, hx⟩ : ℝ × ℝ) = eb x) ∧
      (∀ x : closure P.inside, (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
        (e x : ℝ × ℝ) ∈ Q.boundary ℝ) := by
  obtain ⟨e, hePL, he, hi⟩ := (P.isFinitePLBallPair_closed_inside hP hinjP).exists_extension
    (Q.isFinitePLBallPair_closed_inside hQ hinjQ) eb heb
  exact ⟨e, hePL, fun x _ => congrArg (fun z : closure Q.inside => (z : ℝ × ℝ)) (he x), hi⟩

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.RelativeSetInteriors
section
/-!
# Interiors in nested chart carriers

An open neighborhood inside a smaller carrier allows relative
openness and exact interiors to pass to a larger carrier.
These are the topology calculations for Alexander 1924, p. 7,
in M76 derivation 140.
-/

set_option autoImplicit false

open Set

namespace Set

variable {X : Type*} [TopologicalSpace X]

/-- Relative openness passes to a larger carrier when the set
lies in an open part of the smaller carrier. See derivation 140. -/
theorem isOpen_preimage_val_of_open_neighborhood {s d u a : Set X}
    (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u)) (hau : a ⊆ u) (hud : u ⊆ d)
    (ha : IsOpen ((Subtype.val : d → X) ⁻¹' a)) :
    IsOpen ((Subtype.val : s → X) ⁻¹' a) := by
  obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp ha
  have hmem (x : d) : (x : X) ∈ v ↔ (x : X) ∈ a := by
    exact Set.ext_iff.mp he x
  have heq : (Subtype.val : s → X) ⁻¹' a =
      ((Subtype.val : s → X) ⁻¹' u) ∩ ((Subtype.val : s → X) ⁻¹' v) := by
    ext x
    constructor
    · intro hx
      exact ⟨hau hx, (hmem ⟨x, hud (hau hx)⟩).mpr hx⟩
    · intro hx
      exact (hmem ⟨x, hud hx.1⟩).mp hx.2
  rw [heq]
  exact hu.inter (hv.preimage continuous_subtype_val)

/-- On a set contained in a carrier's ambient interior, taking
relative interior agrees with taking ambient interior.
See M76 derivation 140. -/
theorem interior_preimage_val_of_subset_interior {d a : Set X}
    (ha : a ⊆ interior d) :
    interior ((Subtype.val : d → X) ⁻¹' a) = (Subtype.val : d → X) ⁻¹' interior a := by
  apply Subset.antisymm
  · intro x hx
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : d → X) ⁻¹' a)
    obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : d → X) ⁻¹' a)))
    have hmem (y : d) : (y : X) ∈ v ↔ y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      Set.ext_iff.mp he y
    apply mem_interior.mpr
    refine ⟨v ∩ interior d, ?_, hv.inter isOpen_interior,
      ⟨(hmem x).mpr hx, ha hxa⟩⟩
    intro y hy
    have hyi := (hmem ⟨y, interior_subset hy.2⟩).mp hy.1
    exact (interior_subset hyi : (⟨y, interior_subset hy.2⟩ : d) ∈
      (Subtype.val : d → X) ⁻¹' a)
  · exact preimage_interior_subset_interior_preimage continuous_subtype_val

/-- An exact relative-interior formula passes to a larger carrier
when the proposed interior lies in an open part of the smaller
carrier. See M76 derivation 140. -/
theorem interior_preimage_val_of_open_neighborhood {s d u a b : Set X}
    (hds : d ⊆ s) (had : a ⊆ d) (hba : b ⊆ a)
    (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u)) (hbu : b ⊆ u) (hud : u ⊆ d)
    (hint : interior ((Subtype.val : d → X) ⁻¹' a) =
      (Subtype.val : d → X) ⁻¹' b) :
    interior ((Subtype.val : s → X) ⁻¹' a) = (Subtype.val : s → X) ⁻¹' b := by
  have hb : IsOpen ((Subtype.val : d → X) ⁻¹' b) := hint ▸ isOpen_interior
  have hbs := isOpen_preimage_val_of_open_neighborhood hu hbu hud hb
  apply Subset.antisymm
  · intro x hx
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : s → X) ⁻¹' a)
    let y : d := ⟨x, had hxa⟩
    have hc : Continuous (Set.inclusion hds) := continuous_subtype_val.subtype_mk _
    have hy : y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      preimage_interior_subset_interior_preimage hc
        (t := (Subtype.val : s → X) ⁻¹' a) (a := y) hx
    rwa [hint] at hy
  · exact interior_maximal (preimage_mono hba) hbs

/-- If the whole set lies in an open part of a smaller carrier,
its interiors in the two carriers correspond under inclusion.
See M76 derivation 141. -/
theorem interior_preimage_val_inclusion_of_open_neighborhood {s d u a : Set X}
    (hds : d ⊆ s) (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u))
    (hau : a ⊆ u) (hud : u ⊆ d) :
    interior ((Subtype.val : d → X) ⁻¹' a) =
      Set.inclusion hds ⁻¹' interior ((Subtype.val : s → X) ⁻¹' a) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : d → X) ⁻¹' a)))
    have hmem (y : d) : (y : X) ∈ v ↔ y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      Set.ext_iff.mp he y
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : d → X) ⁻¹' a)
    apply mem_interior.mpr
    refine ⟨((Subtype.val : s → X) ⁻¹' u) ∩ ((Subtype.val : s → X) ⁻¹' v), ?_,
      hu.inter (hv.preimage continuous_subtype_val), ⟨hau hxa, (hmem x).mpr hx⟩⟩
    intro y hy
    have hyi := (hmem ⟨y, hud hy.1⟩).mp hy.2
    exact (interior_subset hyi : (⟨y, hud hy.1⟩ : d) ∈ (Subtype.val : d → X) ⁻¹' a)
  · have hc : Continuous (Set.inclusion hds) := continuous_subtype_val.subtype_mk _
    exact preimage_interior_subset_interior_preimage hc

end Set

/-- A closed ambient carrier converts an exact relative closure
formula into the corresponding ambient closure formula.
See M76 derivation 141. -/
theorem IsClosed.closure_eq_of_preimage_val {X : Type*} [TopologicalSpace X]
    {s a b : Set X} (hs : IsClosed s) (ha : a ⊆ s) (hb : b ⊆ s)
    (hcl : closure ((Subtype.val : s → X) ⁻¹' a) = (Subtype.val : s → X) ⁻¹' b) :
    closure a = b := by
  have hca : closure a ⊆ s := closure_minimal ha hs
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using ha)] at hcl
  apply Subset.antisymm
  · intro x hx
    exact Set.ext_iff.mp hcl ⟨x, hca hx⟩ |>.mp hx
  · intro x hx
    exact Set.ext_iff.mp hcl ⟨x, hb hx⟩ |>.mpr hx
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonPLSubdisk
section
/-!
# Polygon fillings inside finite PL disk charts

The chart gives a simple planar polygon after subdivision.
Frugal triangulation keeps its entire filling inside the convex
chart interior, and the inverse PL chart gives the desired disk.
See Alexander 1924, p. 7, Hudson 1969, pp. 15--19 and
M76 derivation 139.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The polygon subdisk has exactly its rim complement as
relative interior in the containing disk. See derivations 139--140. -/
theorem IsFinitePLBallPair.exists_polygon_subdisk_with_interior {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hsub : P.boundary ℝ ⊆ d \ q) :
    ∃ D : Set E, IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ) ∧ D ⊆ d \ q ∧
      interior ((Subtype.val : d → E) ⁻¹' D) =
        (Subtype.val : d → E) ⁻¹' (D \ P.boundary ℝ) := by
  obtain ⟨_, C, _, hCcv, _, e, he, heb⟩ := hd
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hgf : LeftInvOn g f d := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have hfmap (x : E) (hx : x ∈ d) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hgmap (y : ℝ × ℝ) (hy : y ∈ C) : g y ∈ d := by
    rw [← hgval ⟨y, hy⟩]
    exact (e.symm ⟨y, hy⟩).property
  have hPsub : P.boundary ℝ ⊆ d := hsub.trans sdiff_subset
  obtain ⟨N, R, hRi, hRs, hRb⟩ := P.exists_polygon_finitePL_image hP hinj hf hPsub
    (hgf.injOn.mono hPsub)
  have hRint : R.boundary ℝ ⊆ interior C := by
    rw [hRb]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have hfront : f x ∈ frontier C := ⟨subset_closure (hfmap x (hPsub hx)), hnot⟩
    have hq := (heb ⟨x, hPsub hx⟩).mpr (by rwa [heval])
    exact (hsub hx).2 hq
  have hDint : closure R.inside ⊆ interior C := R.closure_inside_subset_convex hRs hRi
    hCcv.interior (by
      rintro _ ⟨i, rfl⟩
      exact hRint (mem_iUnion.mpr ⟨i, left_mem_affineSegment ℝ _ _⟩))
  have hDC : closure R.inside ⊆ C := hDint.trans interior_subset
  obtain ⟨J, hJ⟩ := R.exists_triangulation hRs hRi
  have hgD : FinitePiecewiseAffineOn g (closure R.inside) := by
    rw [← hJ.space_eq]
    exact hg.restrict J hJ.finite_faces (hJ.space_eq.subset.trans hDC)
  have hboundary : g '' R.boundary ℝ = P.boundary ℝ := by
    rw [hRb]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (hPsub hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hPsub hx)⟩
  have hpair := (R.isFinitePLBallPair_closed_inside hRs hRi).image hgD (hfg.injOn.mono hDC)
  rw [hboundary] at hpair
  refine ⟨g '' closure R.inside, hpair, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨hgmap y (hDC hy), ?_⟩
    intro hq
    have hfront := (heb ⟨g y, hgmap y (hDC hy)⟩).mp hq
    rw [heval, hfg (hDC hy)] at hfront
    exact hfront.2 (hDint hy)
  · have himage {b : Set (ℝ × ℝ)} (hb : b ⊆ C) :
        (Subtype.val : d → E) ⁻¹' (g '' b) = e ⁻¹' ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' b) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        have hexy : (e x : ℝ × ℝ) = y := by
          rw [heval, ← hyx, hfg (hb hy)]
        change (e x : ℝ × ℝ) ∈ b
        rwa [hexy]
      · intro hx
        refine ⟨e x, hx, ?_⟩
        rw [← hgval (e x), e.symm_apply_apply]
    have hBC : R.boundary ℝ ⊆ C :=
      (R.isFinitePLBallPair_closed_inside hRs hRi).1.trans hDC
    have hregion : closure R.inside \ R.boundary ℝ = R.inside := by
      rw [← R.frontier_closure_inside hRs hRi, self_sdiff_frontier,
        R.interior_closure_inside hRs hRi]
    calc
      interior ((Subtype.val : d → E) ⁻¹' (g '' closure R.inside)) =
          e ⁻¹' ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' R.inside) := by
        rw [himage hDC, ← e.preimage_interior,
          interior_preimage_val_of_subset_interior hDint, R.interior_closure_inside hRs hRi]
      _ = (Subtype.val : d → E) ⁻¹' (g '' closure R.inside \ P.boundary ℝ) := by
        rw [preimage_sdiff, ← hboundary, himage hDC, himage hBC,
          ← preimage_sdiff, ← preimage_sdiff, hregion]

/-- A simple polygon lying away from the rim of a finite PL
two-disk bounds a finite PL disk entirely away from that rim.
Its boundary is the exact original polygon. See derivation 139. -/
theorem IsFinitePLBallPair.exists_polygon_subdisk {d q : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hsub : P.boundary ℝ ⊆ d \ q) :
    ∃ D : Set E, IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ) ∧ D ⊆ d \ q := by
  obtain ⟨D, hD, hDd, _⟩ := hd.exists_polygon_subdisk_with_interior P hP hinj hsub
  exact ⟨D, hD, hDd⟩

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexSpherePolygonDisk
section
/-!
# Polygon disks on finite PL convex two-spheres

A large disk chart avoiding a chosen pole contains the whole
polygon. Fill it in the planar chart and return by the inverse
PL map. See Alexander 1924, p. 7, Hudson 1969, pp. 15--19 and
M76 derivation 139.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The polygon surface disk has its full rim complement as
its exact interior in the sphere. See Alexander p. 7 and
M76 derivations 139--140. -/
theorem exists_convex_sphere_polygon_disk_with_interior (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPsub : P.boundary ℝ ⊆ frontier s) (p : frontier s)
    (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ D : Set E, IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ) ∧
      D ⊆ frontier s ∧ (p : E) ∉ D ∧
      interior ((Subtype.val : frontier s → E) ⁻¹' D) =
        (Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ) := by
  obtain ⟨d, q, hd, hds, hPd, hpd, hopen⟩ :=
    K.exists_convex_frontier_disk_of_compact_with_open_interior hK hs hcv
      hne hspace (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim)
      p P.isCompact_boundary hPsub hp
  obtain ⟨D, hD, hDd, hint⟩ := hd.exists_polygon_subdisk_with_interior P hP hinj hPd
  refine ⟨D, hD, hDd.trans (sdiff_subset.trans hds), fun hx => hpd (hDd hx).1, ?_⟩
  exact interior_preimage_val_of_open_neighborhood hds (hDd.trans sdiff_subset)
    sdiff_subset hopen (sdiff_subset.trans hDd) sdiff_subset hint

/-- A simple polygon on a finite triangulated convex two-sphere
bounds a finite PL surface disk avoiding any chosen pole outside
the polygon. The disk boundary is exactly the polygon.
See Alexander p. 7 and M76 derivation 139. -/
theorem exists_convex_sphere_polygon_disk (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPsub : P.boundary ℝ ⊆ frontier s) (p : frontier s)
    (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ D : Set E, IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ) ∧
      D ⊆ frontier s ∧ (p : E) ∉ D := by
  obtain ⟨D, hD, hDs, hpD, _⟩ := K.exists_convex_sphere_polygon_disk_with_interior
    hK hs hcv hne hspace hdim P hP hinj hPsub p hp
  exact ⟨D, hD, hDs, hpD⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polygons.PolygonRegionInPLChart
section
/-!
# Recognizing a polygon region inside a finite PL chart

A compact region with a dense nonempty interior and exact polygon
frontier is the finite PL polygon filling in its planar chart.
See Alexander 1924, p. 7, Erickson, Simple Polygons, pp. 1--9,
Hudson 1969, pp. 15--19 and M76 derivation 141.
-/

set_option autoImplicit false

open Set Geometry

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A compact regular region inside a PL disk chart, with a
simple polygon as its exact rim, is a finite PL disk pair.
All interior and density hypotheses are explicit. See derivation 141. -/
theorem IsFinitePLBallPair.of_polygon_region {d q A U : Set E}
    (hd : IsFinitePLBallPair (ℝ × ℝ) d q) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hAc : IsCompact A) (hA : A ⊆ d \ q) (hcl : closure U = A)
    (hint : interior ((Subtype.val : d → E) ⁻¹' A) = (Subtype.val : d → E) ⁻¹' U)
    (hbound : A \ U = P.boundary ℝ) (hne : U.Nonempty) :
    IsFinitePLBallPair (ℝ × ℝ) A (P.boundary ℝ) := by
  have hUA : U ⊆ A := hcl ▸ subset_closure
  have hAd : A ⊆ d := hA.trans sdiff_subset
  have hUd : U ⊆ d := hUA.trans hAd
  have hBA : P.boundary ℝ ⊆ A := by rw [← hbound]; exact sdiff_subset
  have hBd : P.boundary ℝ ⊆ d := hBA.trans hAd
  obtain ⟨_, C, _, _, _, e, he, heb⟩ := hd
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hgf : LeftInvOn g f d := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g C := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have hfmap (x : E) (hx : x ∈ d) : f x ∈ C := by
    rw [← heval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hpre {b : Set E} (hb : b ⊆ d) :
      (Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' b) =
        e.symm ⁻¹' ((Subtype.val : d → E) ⁻¹' b) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      change (e.symm y : E) ∈ b
      rw [hgval, ← hxy, hgf (hb hx)]
      exact hx
    · intro hy
      refine ⟨e.symm y, hy, ?_⟩
      rw [← heval (e.symm y), e.apply_symm_apply]
  have hYint : f '' A ⊆ interior C := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have hfront : f x ∈ frontier C := ⟨subset_closure (hfmap x (hAd hx)), hnot⟩
    have hq := (heb ⟨x, hAd hx⟩).mpr (by rwa [heval])
    exact (hA hx).2 hq
  have hYC : f '' A ⊆ C := hYint.trans interior_subset
  have hVC : f '' U ⊆ C := (image_mono hUA).trans hYC
  have hYinterior : interior (f '' A) = f '' U := by
    have hrel : interior ((Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' A)) =
        (Subtype.val : C → (ℝ × ℝ)) ⁻¹' (f '' U) := by
      rw [hpre hAd, ← e.symm.preimage_interior, hint, ← hpre hUd]
    rw [interior_preimage_val_of_subset_interior hYint] at hrel
    have heq := congrArg (fun b : Set C => (Subtype.val : C → (ℝ × ℝ)) '' b) hrel
    rwa [image_preimage_eq_of_subset (by
      simpa using (interior_subset.trans hYC : interior (f '' A) ⊆ C)),
      image_preimage_eq_of_subset (by simpa using hVC)] at heq
  have hYc : IsCompact (f '' A) := hAc.image_of_continuousOn (hf.continuousOn.mono hAd)
  have hVcl : closure (f '' U) = f '' A := by
    apply Subset.antisymm (closure_minimal (image_mono hUA) hYc.isClosed)
    have hc : ContinuousOn f (closure U) := by
      rw [hcl]
      exact hf.continuousOn.mono hAd
    simpa only [hcl] using hc.image_closure
  obtain ⟨N, R, hRi, hRs, hRb⟩ :=
    P.exists_polygon_finitePL_image hP hinj hf hBd (hgf.injOn.mono hBd)
  have hVo : IsOpen (f '' U) := hYinterior ▸ isOpen_interior
  have hfront : frontier (f '' U) = R.boundary ℝ := by
    rw [frontier, hVcl, hVo.interior_eq,
      ← (hgf.injOn.mono hAd).image_sdiff_subset hUA, hbound, ← hRb]
  have hinside : R.inside = f '' U := R.inside_eq_of_open_bounded_frontier hRs hRi
    hVo (hYc.isBounded.subset (image_mono hUA)) (hne.image f) hfront
  have hfill : closure R.inside = f '' A := by rw [hinside, hVcl]
  obtain ⟨J, hJ⟩ := R.exists_triangulation hRs hRi
  have hgD : FinitePiecewiseAffineOn g (closure R.inside) := by
    rw [← hJ.space_eq]
    apply hg.restrict J hJ.finite_faces
    rw [hJ.space_eq, hfill]
    exact hYC
  have hDC : closure R.inside ⊆ C := by rwa [hfill]
  have hback {b : Set E} (hb : b ⊆ d) : g '' (f '' b) = b := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (hb hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hb hx)⟩
  have hpair := (R.isFinitePLBallPair_closed_inside hRs hRi).image hgD (hfg.injOn.mono hDC)
  rwa [hfill, hRb, hback hAd, hback hBd] at hpair

end Set
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Affine.ConvexSpherePolygonCut
section
/-!
# Cutting a convex polyhedral two-sphere along a polygon

The closed complement of the first disk's relative interior lies
in a second disk chart. Polygon-region recognition makes it a
second finite PL disk with exactly the same rim.
See Alexander 1924, p. 7 and M76 derivation 141.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The closed complementary region of a polygon surface disk
is another finite PL disk when the first disk has its exact
relative interior and a point lies outside it. See derivation 141. -/
theorem isFinitePLBallPair_convex_sphere_complement (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    {D : Set E} (hD : IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ))
    (hDs : D ⊆ frontier s)
    (hint : interior ((Subtype.val : frontier s → E) ⁻¹' D) =
      (Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ))
    (hout : (frontier s \ D).Nonempty) :
    IsFinitePLBallPair (ℝ × ℝ) (frontier s \ (D \ P.boundary ℝ)) (P.boundary ℝ) := by
  let A := frontier s \ (D \ P.boundary ℝ)
  let U := frontier s \ D
  have hAS : A ⊆ frontier s := sdiff_subset
  have hUS : U ⊆ frontier s := sdiff_subset
  have hAD : (Subtype.val : frontier s → E) ⁻¹' A =
      ((Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ))ᶜ := by
    ext x
    simp only [A, mem_preimage, mem_sdiff, mem_compl_iff, x.property, true_and]
  have hUD : (Subtype.val : frontier s → E) ⁻¹' U =
      ((Subtype.val : frontier s → E) ⁻¹' D)ᶜ := by
    ext x
    simp only [U, mem_preimage, mem_sdiff, mem_compl_iff, x.property, true_and]
  have hO : IsOpen ((Subtype.val : frontier s → E) ⁻¹' (D \ P.boundary ℝ)) :=
    hint ▸ isOpen_interior
  have hAc : IsCompact A := by
    let : CompactSpace (frontier s) := isCompact_iff_compactSpace.mp
      (hs.of_isClosed_subset isClosed_frontier hs.isClosed.frontier_subset)
    have hclosed : IsClosed ((Subtype.val : frontier s → E) ⁻¹' A) := by
      rw [hAD]
      exact hO.isClosed_compl
    have hc := hclosed.isCompact.image continuous_subtype_val
    rwa [image_preimage_eq_of_subset (by simpa using hAS)] at hc
  have hUclS : closure ((Subtype.val : frontier s → E) ⁻¹' U) =
      (Subtype.val : frontier s → E) ⁻¹' A := by
    rw [hUD, closure_compl, hint, ← hAD]
  have hUcl : closure U = A :=
    isClosed_frontier.closure_eq_of_preimage_val hUS hAS hUclS
  have hAintS : interior ((Subtype.val : frontier s → E) ⁻¹' A) =
      (Subtype.val : frontier s → E) ⁻¹' U := by
    rw [hAD, interior_compl, hD.closure_preimage_sdiff hDs, ← hUD]
  have hbound : A \ U = P.boundary ℝ := by
    ext x
    simp only [A, U, mem_sdiff]
    have hBD := @hD.1 x
    have hDS := @hDs x
    tauto
  obtain ⟨r, hr⟩ := hD.sdiff_nonempty
  let pole : frontier s := ⟨r, hDs hr.1⟩
  have hAr : (pole : E) ∉ A := fun hx => hx.2 hr
  obtain ⟨d, q, hd, hds, hAd, _, hopen⟩ :=
    K.exists_convex_frontier_disk_of_compact_with_open_interior hK hs hcv hne hspace
      (F := ℝ × ℝ) (by simpa [Module.finrank_prod] using hdim) pole hAc hAS hAr
  have hAintd : interior ((Subtype.val : d → E) ⁻¹' A) =
      (Subtype.val : d → E) ⁻¹' U := by
    rw [interior_preimage_val_inclusion_of_open_neighborhood hds hopen hAd sdiff_subset,
      hAintS]
    rfl
  exact hd.of_polygon_region P hP hinj hAc hAd hUcl hAintd hbound hout

/-- A simple polygon on a finite triangulated convex two-sphere
cuts it into two finite PL disks with exact union and intersection.
A prescribed point outside the polygon lies off the rim in the
second disk. See Alexander p. 7 and M76 derivation 141. -/
theorem exists_convex_sphere_polygon_cut (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {s : Set E} (hs : IsCompact s) (hcv : Convex ℝ s)
    (hne : (interior s).Nonempty) (hspace : K.space = frontier s)
    (hdim : Module.finrank ℝ E = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPsub : P.boundary ℝ ⊆ frontier s) (p : frontier s)
    (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ D A : Set E, IsFinitePLBallPair (ℝ × ℝ) D (P.boundary ℝ) ∧
      IsFinitePLBallPair (ℝ × ℝ) A (P.boundary ℝ) ∧ D ∪ A = frontier s ∧
      D ∩ A = P.boundary ℝ ∧ (p : E) ∈ A \ P.boundary ℝ := by
  obtain ⟨D, hD, hDs, hpD, hint⟩ := K.exists_convex_sphere_polygon_disk_with_interior
    hK hs hcv hne hspace hdim P hP hinj hPsub p hp
  have hA := K.isFinitePLBallPair_convex_sphere_complement hK hs hcv hne hspace hdim
    P hP hinj hD hDs hint ⟨p, p.property, hpD⟩
  refine ⟨D, frontier s \ (D \ P.boundary ℝ), hD, hA, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_sdiff]
    have hDS := @hDs x
    tauto
  · ext x
    simp only [mem_inter_iff, mem_sdiff]
    have hBD := @hD.1 x
    have hDS := @hDs x
    tauto
  · exact ⟨⟨p.property, fun hx => hpD hx.1⟩, hp⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Spheres.PLSpherePolygonCut
section
/-!
# Polygon cuts in finite PL sphere models

Transport the exact two-disk cut through a finite PL sphere
homeomorphism, subdividing the polygon before mapping it.
See Alexander 1924, p. 7, Hudson 1969, pp. 15--19 and
M76 derivation 142.
-/

set_option autoImplicit false

open Set Geometry

namespace Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An embedded sphere with a finite PL convex-frontier model
is cut by a simple polygon into two finite PL disks with exact
union, intersection and specified rims. See derivation 142. -/
theorem IsFinitePL.exists_polygon_cut {s : Set E} {C : Set F}
    {e : s ≃ₜ frontier C} (he : e.IsFinitePL)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P)
    (hPs : P.boundary ℝ ⊆ s) (p : s) (hp : (p : E) ∉ P.boundary ℝ) :
    ∃ b c : Set E, IsFinitePLBallPair (ℝ × ℝ) b (P.boundary ℝ) ∧
      IsFinitePLBallPair (ℝ × ℝ) c (P.boundary ℝ) ∧ b ∪ c = s ∧
      b ∩ c = P.boundary ℝ ∧ (p : E) ∈ c \ P.boundary ℝ := by
  have hecopy := he
  obtain ⟨f, hf, heval⟩ := hecopy
  obtain ⟨g, hg, hgval⟩ := he.symm
  have hgf : LeftInvOn g f s := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← hgval, e.symm_apply_apply]
  have hfg : LeftInvOn f g (frontier C) := by
    intro y hy
    rw [← hgval ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  obtain ⟨N, R, hRi, hRs, hRb⟩ :=
    P.exists_polygon_finitePL_image hP hinj hf hPs (hgf.injOn.mono hPs)
  have hRsub : R.boundary ℝ ⊆ frontier C := by
    rw [hRb]
    rintro _ ⟨x, hx, rfl⟩
    rw [← heval ⟨x, hPs hx⟩]
    exact (e ⟨x, hPs hx⟩).property
  have hpR : (e p : F) ∉ R.boundary ℝ := by
    rw [hRb]
    rintro ⟨x, hx, hxp⟩
    rw [heval] at hxp
    have heq := hgf.injOn (hPs hx) p.property hxp
    exact hp (heq ▸ hx)
  have hgcopy := hg
  obtain ⟨K, hK, hKC, _⟩ := hgcopy
  obtain ⟨b, c, hb, hc, hunion, hinter, hpc⟩ :=
    K.exists_convex_sphere_polygon_cut hK hC hcv hne hKC hdim R hRs hRi hRsub (e p) hpR
  have hbC : b ⊆ frontier C := fun x hx => hunion ▸ Or.inl hx
  have hcC : c ⊆ frontier C := fun x hx => hunion ▸ Or.inr hx
  have hback : g '' R.boundary ℝ = P.boundary ℝ := by
    rw [hRb]
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
      rw [hgf (hPs hy)] at hxy
      exact hxy ▸ hy
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hPs hx)⟩
  have hb' := hb.image_of_subset hg hbC hfg.injOn
  have hc' := hc.image_of_subset hg hcC hfg.injOn
  rw [hback] at hb' hc'
  refine ⟨g '' b, g '' c, hb', hc', ?_, ?_, ?_⟩
  · rw [← image_union, hunion]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hgval ⟨y, hy⟩]
      exact (e.symm ⟨y, hy⟩).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, (e ⟨x, hx⟩).property, ?_⟩
      rw [← hgval, e.symm_apply_apply]
  · rw [← hfg.injOn.image_inter hbC hcC, hinter, hback]
  · refine ⟨⟨e p, hpc.1, ?_⟩, hp⟩
    rw [← hgval, e.symm_apply_apply]

end Homeomorph
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.SurfacePolygonDisk
section
/-!
# The actual polygon bounds a disk on the whole terminal surface

An original triangular face has a point outside the finite polygon.
The intrinsic affine-span argument works in the actual model space,
without an ambient dimension assumption. The existing PL sphere cut
then constructs two disks with the complete prescribed common rim.
See Stallings p. 11 and Dehn derivation 025, sections 1--2.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E)

/-- A polygon cannot cover an actual triangular surface. The
outside point comes from an original face and its complete hull,
using affine independence in the intrinsic span. See Dehn025. -/
theorem exists_point_outside_polygon_of_pure
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    {n : ℕ} (P : Polygon E (n + 3)) (hPK : P.boundary ℝ ⊆ K.space) :
    ∃ p : K.space, (p : E) ∉ P.boundary ℝ := by
  classical
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp (hPK (P.vertex_mem_boundary 0))
  obtain ⟨t, ht, _, hcard⟩ := hpure s hs
  by_contra h
  have hsub : K.space ⊆ P.boundary ℝ := by
    intro x hx
    by_contra hn
    exact h ⟨⟨x, hx⟩, hn⟩
  have hcover : convexHull ℝ (t : Set E) ⊆
      ⋃ i : Fin (n + 3), (affineSpan ℝ (P.edgeVertices i : Set E) : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub (K.convexHull_subset_space ht hx))
    refine mem_iUnion.mpr ⟨i, convexHull_subset_affineSpan _ ?_⟩
    rwa [P.edgeSet_eq_convexHull] at hi
  have hne : (convexHull ℝ (t : Set E)).Nonempty :=
    (K.nonempty_of_mem_faces ht).to_set.mono (subset_convexHull ℝ _)
  obtain ⟨i, hi⟩ :=
    (convex_convexHull ℝ (t : Set E)).exists_subset_affineSubspace_of_subset_iUnion hne
      (fun i : Fin (n + 3) => affineSpan ℝ (P.edgeVertices i : Set E)) hcover
  have hle := (K.indep ht).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans hi)
  have htwo : (P.edgeVertices i).card ≤ 2 := by
    calc
      (P.edgeVertices i).card ≤ ({P (finRotate (n + 3) i)} : Finset E).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  omega

/-- On the actual finite PL roof-sphere model, the original polygon
cuts the complete carrier into two disk pairs with literal union
and common boundary. The outside point is constructed internally.
See Stallings p. 11 and Dehn025, section 2. -/
theorem exists_roof_sphere_polygon_disks
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (e : K.space ≃ₜ frontier (TriangularRoofModel.halfBall 1)) (he : e.IsFinitePL)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) (hPK : P.boundary ℝ ⊆ K.space) :
    ∃ b c : Set E, IsFinitePLBallPair (ℝ × ℝ) b (P.boundary ℝ) ∧
      IsFinitePLBallPair (ℝ × ℝ) c (P.boundary ℝ) ∧ b ∪ c = K.space ∧
      b ∩ c = P.boundary ℝ := by
  obtain ⟨p, hp⟩ := K.exists_point_outside_polygon_of_pure hpure P hPK
  have hcv : Convex ℝ (TriangularRoofModel.halfBall 1) := by
    rw [TriangularRoofModel.halfBall_eq_halfspaces]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage
      (TriangularRoofModel.halfBallForms 1 i)
  obtain ⟨b, c, hb, hc, hu, hi, _⟩ := he.exists_polygon_cut
    (TriangularRoofModel.isCompact_halfBall (Or.inl rfl)) hcv
    (TriangularRoofModel.interior_halfBall_nonempty (Or.inl rfl))
    (by simp [Module.finrank_prod]) P hP hinj hPK p hp
  exact ⟨b, c, hb, hc, hu, hi⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.OriginalStagePolygonDisk
section
/-!
# The actual polygon disk on the original terminal boundary

The unchanged terminal stage and whole marked boundary construct
surface purity and the sphere model. The polygon cut therefore
produces two actual disk pairs on the same complete component.
No surface, outside-point or disk supplier is an additional premise.
See Stallings p. 11 and Dehn derivation 025, sections 1--2.
-/

set_option autoImplicit false

universe u v w z

open Set Geometry

namespace Geometry.OriginalPLTower

local notation "V3" => (Fin 3 → ℝ)

variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [DecidableEq G] [TopologicalSpace M]
  {e : ι → OpenPartialHomeomorph M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}

/-- A simple polygon in a whole original terminal boundary
component bounds an actual finite PL disk pair there. The same
original stage constructs the surface and sphere hypotheses and
the actual outside point. See Stallings p. 11 and Dehn025. -/
theorem Stage.relative_region_polygon_disks (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.sourceMap '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.sourceMap '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.sourceMap '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K)
    (hfull : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (hstars : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.closedStar p).space B.source ∧
      (K.closedStar p).AffineOnFaces (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hterminal : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    (c : A.vertexAbstractComplex.edgeGraph.ConnectedComponent)
    {n : ℕ} (P : Polygon G (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P)
    (hPA : P.boundary ℝ ⊆ (A.edgeComponentComplex c).space) :
    ∃ b d : Set G, IsFinitePLBallPair (ℝ × ℝ) b (P.boundary ℝ) ∧
      IsFinitePLBallPair (ℝ × ℝ) d (P.boundary ℝ) ∧
      b ∪ d = (A.edgeComponentComplex c).space ∧ b ∩ d = P.boundary ℝ := by
  classical
  have hboundary (x : G) (hx : x ∈ K.space) :
      (g x : st.Carrier) ∈ frontier N ↔ x ∈ A.space := by
    rw [hAs]
    exact PoincareMT.M76.original_model_mem_image_iff J F g hJF hg
      hN.frontier_subset ⟨x, hx⟩
  obtain ⟨hpure, _, _⟩ := PoincareMT.M76.original_boundary_surface_incidence
    K A hK hAK hN.frontier_subset J g hg hboundary hstars
  obtain ⟨L, hL⟩ := st.relative_region_boundary_spheres hN hDN hNR hu hfu a H ha
    K hK A hAK hfull J F g hJF hg hAs hstars hterminal c
  exact (A.edgeComponentComplex c).exists_roof_sphere_polygon_disks
    (A.edgeComponentComplex_pure c hpure) L hL P hP hinj hPA

end Geometry.OriginalPLTower
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.SquareRimPolygon
section
/-!
# The literal square rim as a simple four-vertex polygon

The original corners and their cyclic order give precisely the
whole max-norm unit sphere. Coordinate calculations retain every
closed edge and common endpoint. This is the source polygon for
the common subdivision in Dehn derivation 025, section 3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The source polygon retains the four fixed corners in the
same order as the literal squareRimLoop. See Dehn025, section 3. -/
def squareRimPolygon : Polygon V2 4 :=
  ⟨fun i => (squareRimVertex i : V2)⟩

private theorem mem_squareRim_iff (x : V2) :
    x ∈ Q ↔ (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = -1 ∨ x i = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hx
    have hb (i : Fin 2) : ‖x i‖ ≤ 1 := hx ▸ norm_le_pi_norm x i
    refine ⟨fun i => abs_le.mp (hb i), ?_⟩
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm x).1
    rw [hx] at hi
    refine ⟨i, ?_⟩
    change |x i| = 1 at hi
    rcases le_total 0 (x i) with h | h
    · rw [abs_of_nonneg h] at hi
      exact Or.inr hi
    · rw [abs_of_nonpos h] at hi
      exact Or.inl (by linarith)
  · rintro ⟨hb, i, hi⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (fun i => abs_le.mpr (hb i))
    · have hn := norm_le_pi_norm x i
      rcases hi with hi | hi <;> simpa only [hi, norm_neg, norm_one] using hn

/-- All four original polygon labels are distinct.
See the explicit source coordinates in Dehn025, section 3. -/
theorem injective_squareRimPolygon : Function.Injective squareRimPolygon := by
  intro i j hij
  have hzero := congrFun hij 0
  have hone := congrFun hij 1
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exfalso
      first
      | exact (show (-1 : ℝ) ≠ 1 by norm_num) hzero
      | exact (show (1 : ℝ) ≠ -1 by norm_num) hzero
      | exact (show (-1 : ℝ) ≠ 1 by norm_num) hone
      | exact (show (1 : ℝ) ≠ -1 by norm_num) hone

/-- Distinct square edges meet only in their exact common
endpoint, and every closed edge is retained. See Dehn025, section 3. -/
theorem hasSimplicialEdges_squareRimPolygon : squareRimPolygon.HasSimplicialEdges := by
  intro i j x hx
  by_cases hij : i = j
  · subst j
    rw [inter_self, ← squareRimPolygon.edgeSet_eq_convexHull]
    exact hx.1
  obtain ⟨a, ha, hax⟩ := hx.1
  obtain ⟨b, hb, hbx⟩ := hx.2
  have heq := hax.trans hbx.symm
  have hzero := congrFun heq 0
  have hone := congrFun heq 1
  rw [← hax]
  apply subset_convexHull ℝ _
  simp only [mem_inter_iff, Polygon.edgeVertices, Finset.coe_pair,
    mem_insert_iff, mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals
    norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
      AffineMap.lineMap_apply_module] at hzero hone
  all_goals try (exfalso; linarith [ha.1, ha.2, hb.1, hb.2])
  all_goals
    constructor <;>
      first
      | left
        ext k
        fin_cases k <;>
          norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
            AffineMap.lineMap_apply_module] <;> linarith
      | right
        ext k
        fin_cases k <;>
          norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
            AffineMap.lineMap_apply_module] <;> linarith

/-- The complete four-edge boundary is exactly the original
unit-square rim, including all corners. See Dehn025, section 3. -/
theorem boundary_squareRimPolygon : squareRimPolygon.boundary ℝ = Q := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    apply (mem_squareRim_iff _).mpr
    constructor
    · intro k
      fin_cases i <;> fin_cases k <;> constructor <;>
        norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module] <;> linarith [ht.1, ht.2]
    · fin_cases i
      · refine ⟨1, Or.inl ?_⟩
        norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
        ring
      · refine ⟨0, Or.inr ?_⟩
        norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
      · refine ⟨1, Or.inr ?_⟩
        norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
      · refine ⟨0, Or.inl ?_⟩
        norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
        ring
  · intro hx
    obtain ⟨hb, i, hi⟩ := (mem_squareRim_iff x).mp hx
    apply mem_iUnion.mpr
    fin_cases i
    · rcases hi with hi | hi
      · refine ⟨(3 : Fin 4), (1 - x 1) / 2,
          ⟨by linarith [(hb 1).2], by linarith [(hb 1).1]⟩, ?_⟩
        change x 0 = -1 at hi
        change AffineMap.lineMap (![-1, 1] : V2) ![-1, -1] ((1 - x 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
      · refine ⟨(1 : Fin 4), (x 1 + 1) / 2,
          ⟨by linarith [(hb 1).1], by linarith [(hb 1).2]⟩, ?_⟩
        change x 0 = 1 at hi
        change AffineMap.lineMap (![1, -1] : V2) ![1, 1] ((x 1 + 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
    · rcases hi with hi | hi
      · refine ⟨(0 : Fin 4), (x 0 + 1) / 2,
          ⟨by linarith [(hb 0).1], by linarith [(hb 0).2]⟩, ?_⟩
        change x 1 = -1 at hi
        change AffineMap.lineMap (![-1, -1] : V2) ![1, -1] ((x 0 + 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
      · refine ⟨(2 : Fin 4), (1 - x 0) / 2,
          ⟨by linarith [(hb 0).2], by linarith [(hb 0).1]⟩, ?_⟩
        change x 1 = 1 at hi
        change AffineMap.lineMap (![1, 1] : V2) ![-1, 1] ((1 - x 0) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.UniformPolygonCorrespondence
section
/-!
# Exact cyclic correspondence on the common polygon subdivision

Use the checked common-parameter subdivision, retaining its actual
integer labels. Equality of the two vertex counts transports those
same labels and their full affine edge parameters. See Dehn
derivation 025, section 3, and Hudson pp. 15--19.
-/

set_option autoImplicit false

open Set

namespace Polygon

/-- The common increasing division points for `m + 1` equal
subintervals, including both endpoints. See Dehn025, section 3. -/
noncomputable def uniformEdgeParameters (m : ℕ) (i : Fin (m + 2)) : ℝ :=
  (i : ℝ) / (m + 1 : ℝ)

/-- The actual uniform subdivision parameters are strictly
increasing. See Dehn025, section 3. -/
theorem strictMono_uniformEdgeParameters (m : ℕ) :
    StrictMono (uniformEdgeParameters m) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m + 1)).mpr
    (by exact_mod_cast hij)

/-- The first common subdivision point is exactly zero.
See Dehn025, section 3. -/
theorem uniformEdgeParameters_zero (m : ℕ) : uniformEdgeParameters m 0 = 0 := by
  simp [uniformEdgeParameters]

/-- The last common subdivision point is exactly one.
See Dehn025, section 3. -/
theorem uniformEdgeParameters_last (m : ℕ) :
    uniformEdgeParameters m (Fin.last (m + 1)) = 1 := by
  simp [uniformEdgeParameters, Nat.cast_add, Nat.cast_one, show (m + 1 : ℝ) ≠ 0 by positivity]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform subdivision keeps the literal first polygon vertex.
See Dehn025, section 3. -/
theorem subdivide_uniform_zero {n : ℕ} (P : Polygon E (n + 3)) (m : ℕ) :
    P.subdivide (uniformEdgeParameters m) 0 = P 0 := by
  rw [show (0 : Fin ((n + 3) * (m + 1))) =
    finProdFinEquiv ((0 : Fin (n + 3)), (0 : Fin (m + 1))) by
      apply Fin.ext
      simp only [Fin.val_zero, finProdFinEquiv_apply_val, mul_zero, zero_add]]
  rw [P.subdivide_apply]
  simp [uniformEdgeParameters]

/-- Equal actual vertex counts give the cyclic finite PL boundary
correspondence with every complete edge parameter retained.
The cast is solely the displayed integer equality. See Dehn025. -/
theorem exists_finitePL_boundary_edge_coordinates_of_size_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n m : ℕ}
    (P : Polygon E n) (Q : Polygon F m) (hsize : n = m) (hn : 3 ≤ n)
    (hP : P.HasSimplicialEdges) (hQ : Q.HasSimplicialEdges)
    (hinjP : Function.Injective P) (hinjQ : Function.Injective Q) :
    ∃ e : P.boundary ℝ ≃ₜ Q.boundary ℝ, e.IsFinitePL ∧
      ∀ (i : Fin n) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P i) (P (finRotate n i)) t ∈ P.boundary ℝ),
        (e ⟨AffineMap.lineMap (P i) (P (finRotate n i)) t, hx⟩ : F) =
          AffineMap.lineMap (Q (Fin.cast hsize i))
            (Q (finRotate m (Fin.cast hsize i))) t := by
  subst m
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
  subst n
  exact P.exists_finitePL_boundary_edge_coordinates Q hP hQ hinjP hinjQ

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.SquarePolygonBoundaryCoordinates
section
/-!
# The prescribed whole square-rim polygon correspondence

Subdivide each square edge into `n + 3` pieces and each original
polygon edge into four pieces. Their common `4 * (n + 3)` labels
give one finite PL boundary homeomorphism with every closed affine
edge parameter and the literal first point fixed. See Dehn
derivation 025, section 3.
-/

set_option autoImplicit false

open Set Metric Geometry Polygon

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The common cyclic subdivision constructs the prescribed
whole square-rim homeomorphism, with all affine edge parameters
and the original basepoint retained exactly. See Dehn025, section 3. -/
theorem exists_square_polygon_boundary_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    let U := squareRimPolygon.subdivide (uniformEdgeParameters (n + 2))
    let V := P.subdivide (uniformEdgeParameters 3)
    let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
    ∃ e : Q ≃ₜ P.boundary ℝ, e.IsFinitePL ∧ (e squareRimBase : E) = P 0 ∧
      ∀ (i : Fin (4 * (n + 3))) (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (U i) (U (finRotate (4 * (n + 3)) i)) t ∈ Q),
        (e ⟨AffineMap.lineMap (U i) (U (finRotate (4 * (n + 3)) i)) t, hx⟩ : E) =
          AffineMap.lineMap (V (Fin.cast hsize i))
            (V (finRotate ((n + 3) * 4) (Fin.cast hsize i))) t := by
  let U := squareRimPolygon.subdivide (uniformEdgeParameters (n + 2))
  let V := P.subdivide (uniformEdgeParameters 3)
  let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
  have hU := squareRimPolygon.hasSimplicialEdges_subdivide
    hasSimplicialEdges_squareRimPolygon injective_squareRimPolygon
    (uniformEdgeParameters (n + 2))
    (strictMono_uniformEdgeParameters _) (uniformEdgeParameters_zero _)
    (uniformEdgeParameters_last _)
  have hiU := squareRimPolygon.injective_subdivide
    hasSimplicialEdges_squareRimPolygon injective_squareRimPolygon
    (uniformEdgeParameters (n + 2))
    (strictMono_uniformEdgeParameters _) (uniformEdgeParameters_zero _)
    (uniformEdgeParameters_last _)
  have hUb : U.boundary ℝ = Q :=
    (squareRimPolygon.subdivide_boundary (uniformEdgeParameters (n + 2))
      (strictMono_uniformEdgeParameters _)
      (uniformEdgeParameters_zero _) (uniformEdgeParameters_last _)).trans
        boundary_squareRimPolygon
  have hV := P.hasSimplicialEdges_subdivide hP hinj (uniformEdgeParameters 3)
    (strictMono_uniformEdgeParameters _) (uniformEdgeParameters_zero _)
    (uniformEdgeParameters_last _)
  have hiV := P.injective_subdivide hP hinj (uniformEdgeParameters 3)
    (strictMono_uniformEdgeParameters _) (uniformEdgeParameters_zero _)
    (uniformEdgeParameters_last _)
  have hVb : V.boundary ℝ = P.boundary ℝ :=
    P.subdivide_boundary (uniformEdgeParameters 3) (strictMono_uniformEdgeParameters _)
      (uniformEdgeParameters_zero _) (uniformEdgeParameters_last _)
  obtain ⟨H, hH, hcoord⟩ := U.exists_finitePL_boundary_edge_coordinates_of_size_eq
    V hsize (by omega) hU hV hiU hiV
  let e := (Homeomorph.setCongr hUb.symm).trans (H.trans (Homeomorph.setCongr hVb))
  refine ⟨e, hH.setCongr hUb hVb, ?_, ?_⟩
  · have hu0 : U 0 = (squareRimBase : V2) := by
      change squareRimPolygon.subdivide (uniformEdgeParameters (n + 2)) 0 = _
      rw [subdivide_uniform_zero]
      rfl
    have hv0 : V 0 = P 0 := P.subdivide_uniform_zero 3
    have hzero := hcoord 0 0 (left_mem_Icc.mpr zero_le_one)
      (by rw [AffineMap.lineMap_apply_zero, hu0]; exact hUb.symm.subset squareRimBase.property)
    change (H ⟨(squareRimBase : V2), hUb.symm.subset squareRimBase.property⟩ : E) = P 0
    simpa only [AffineMap.lineMap_apply_zero, Fin.cast_zero, hu0, hv0] using hzero
  · intro i t ht hx
    exact hcoord i t ht (hUb.symm.subset hx)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Barycentric.Mathlib.SquareRimSubdivisionPath
section
/-!
# The fixed square loop on every closed uniform subedge

The checked four-quarter formula is affine on each closed quarter.
Its common uniform subdivision therefore has exactly the prescribed
time and affine-edge coordinates, including every join and the final
endpoint. See Dehn derivation 025, sections 3--4.
-/

set_option autoImplicit false

open Set Metric Geometry Polygon
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)

/-- On an original closed quarter the literal square loop has
exactly its original straight-edge parameter. See Dehn025, section 3. -/
theorem squareRimLoop_quarter (i : Fin 4) (s : unitInterval) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hs : 4 * (s : ℝ) = (i : ℝ) + u) :
    (squareRimLoop s : V2) =
      AffineMap.lineMap (squareRimPolygon i) (squareRimPolygon (finRotate 4 i)) u := by
  rw [Wall.squareRimLoop_coordinates]
  fin_cases i <;> norm_num at hs
  all_goals
    split_ifs <;> ext k <;> fin_cases k <;>
      norm_num [squareRimPolygon, squareRimVertex, finRotate_apply, Fin.add_def,
        AffineMap.lineMap_apply_module] <;> linarith [hu.1, hu.2]

/-- Every closed common subdivision interval of the fixed loop
is its exact affine subedge, with literal uniform time and all
block/closing endpoints. See Dehn025, sections 3--4. -/
theorem squareRimLoop_uniform_subedge (m : ℕ) (k : Fin (4 * (m + 1)))
    (a s : unitInterval)
    (ht : 4 * (m + 1 : ℝ) * (s : ℝ) = (k : ℝ) + (a : ℝ)) :
    let U := squareRimPolygon.subdivide (uniformEdgeParameters m)
    (squareRimLoop s : V2) =
      AffineMap.lineMap (U k) (U (finRotate (4 * (m + 1)) k)) (a : ℝ) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hden : (0 : ℝ) < m + 1 := by positivity
  have hj : (j : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj0 : (0 : ℝ) ≤ j := by positivity
  let u : ℝ := ((j : ℝ) + (a : ℝ)) / (m + 1 : ℝ)
  have hu : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [a.property.1]) hden.le, ?_⟩
    exact (div_le_one hden).mpr (by linarith [a.property.2])
  have ht' : 4 * (m + 1 : ℝ) * (s : ℝ) =
      (j : ℝ) + (m + 1 : ℝ) * (i : ℝ) + (a : ℝ) := by
    simpa only [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using ht
  have hs : 4 * (s : ℝ) = (i : ℝ) + u := by
    dsimp [u]
    field_simp
    nlinarith [ht']
  change (squareRimLoop s : V2) =
    AffineMap.lineMap
      (squareRimPolygon.subdivide (uniformEdgeParameters m) (finProdFinEquiv (i, j)))
      (squareRimPolygon.subdivide (uniformEdgeParameters m)
        (finRotate (4 * (m + 1)) (finProdFinEquiv (i, j)))) (a : ℝ)
  rw [squareRimPolygon.subdivide_apply,
    squareRimPolygon.subdivide_rotate_apply _ (uniformEdgeParameters_zero m)
      (uniformEdgeParameters_last m), ← AffineMap.apply_lineMap]
  have hparam : AffineMap.lineMap (uniformEdgeParameters m j.castSucc)
      (uniformEdgeParameters m j.succ) (a : ℝ) = u := by
    simp only [uniformEdgeParameters, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, AffineMap.lineMap_apply_module, smul_eq_mul]
    dsimp [u]
    ring
  rw [hparam]
  exact squareRimLoop_quarter i s hu hs

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.SquarePolygonUniformBoundary
section
/-!
# The prescribed square rim traverses the polygon uniformly

The actual common subdivision gives the exact original polygon-edge
formula on each whole uniform time interval. The formula includes
the first point, every original vertex and the closing endpoint.
See Dehn derivation 025, sections 3--4.
-/

set_option autoImplicit false

open Set Metric Geometry Polygon
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1

/-- The actual whole-rim PL correspondence takes the one fixed
square loop to the uniformly timed traversal of the original
polygon, in its original cyclic order. See Dehn025, sections 3--4. -/
theorem exists_square_polygon_uniform_boundary
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.HasSimplicialEdges) (hinj : Function.Injective P) :
    ∃ e : Q ≃ₜ P.boundary ℝ, e.IsFinitePL ∧ (e squareRimBase : E) = P 0 ∧
      ∀ (i : Fin (n + 3)) (u s : unitInterval),
        (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
        (e (squareRimLoop s) : E) =
          AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ) := by
  obtain ⟨e, he, hbase, hcoord⟩ := exists_square_polygon_boundary_coordinates P hP hinj
  refine ⟨e, he, hbase, ?_⟩
  intro i u s hs
  have hu : (u : ℝ) ∈ Icc (uniformEdgeParameters 3 0)
      (uniformEdgeParameters 3 (Fin.last 4)) := by
    simpa only [uniformEdgeParameters_zero, uniformEdgeParameters_last] using u.property
  obtain ⟨j, hj⟩ := (strictMono_uniformEdgeParameters 3).monotone.exists_mem_consecutive_Icc hu
  have hj' : (j : ℝ) / 4 ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((j : ℝ) + 1) / 4 := by
    simpa only [Set.mem_Icc, uniformEdgeParameters, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (3 : ℝ) + 1 = 4 from by norm_num] using hj
  let a : unitInterval := ⟨4 * (u : ℝ) - (j : ℝ),
    ⟨by linarith [hj'.1], by linarith [hj'.2]⟩⟩
  let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
  let k : Fin (4 * (n + 3)) := Fin.cast hsize.symm (finProdFinEquiv (i, j))
  have hkv : (k : ℝ) = (j : ℝ) + 4 * (i : ℝ) := by
    change ((finProdFinEquiv (i, j)).val : ℝ) = (j : ℝ) + 4 * (i : ℝ)
    norm_num [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul]
  have htime : 4 * (((n + 2 : ℕ) : ℝ) + 1) * (s : ℝ) = (k : ℝ) + (a : ℝ) := by
    rw [hkv]
    change 4 * (((n + 2 : ℕ) : ℝ) + 1) * (s : ℝ) =
      (j : ℝ) + 4 * (i : ℝ) + (4 * (u : ℝ) - (j : ℝ))
    push_cast
    nlinarith [hs]
  have hrho := squareRimLoop_uniform_subedge (n + 2) k a s htime
  let U := squareRimPolygon.subdivide (uniformEdgeParameters (n + 2))
  have hpoint : AffineMap.lineMap (U k) (U (finRotate (4 * (n + 3)) k)) (a : ℝ) ∈ Q :=
    hrho ▸ (squareRimLoop s).property
  have hsame : (⟨AffineMap.lineMap (U k) (U (finRotate (4 * (n + 3)) k)) (a : ℝ),
      hpoint⟩ : Q) = squareRimLoop s := Subtype.ext hrho.symm
  have hv := hcoord k (a : ℝ) a.property hpoint
  rw [hsame] at hv
  have hcast : Fin.cast hsize k = finProdFinEquiv (i, j) := by
    apply Fin.ext
    rfl
  rw [hcast, P.subdivide_apply,
    P.subdivide_rotate_apply _ (uniformEdgeParameters_zero 3)
      (uniformEdgeParameters_last 3), ← AffineMap.apply_lineMap] at hv
  have hparameter : AffineMap.lineMap (uniformEdgeParameters 3 j.castSucc)
      (uniformEdgeParameters 3 j.succ) (a : ℝ) = (u : ℝ) := by
    simp only [uniformEdgeParameters, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, AffineMap.lineMap_apply_module, smul_eq_mul]
    dsimp [a]
    ring
  rw [hparameter] at hv
  exact hv

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.PolygonDiskSquareNormalization
section
/-!
# Extend the prescribed whole square rim over the actual polygon disk

The actual disk pair and its prescribed boundary correspondence
give a total finite PL embedded square map. Its entire image is
the original disk, and its complete rim is exactly the polygon.
The fixed square loop retains the original uniform edge formulas.
See Dehn derivation 025, sections 3--5.
-/

set_option autoImplicit false

open Set Metric Geometry
open scoped unitInterval

namespace PoincareMT.M76.Dehn

local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

/-- Extend the actual prescribed full rim over a produced polygon
disk. The output retains the entire image, embedding, exact rim
values and both directions of rim membership. This is a boundary
disk normalization, before the inward push. See Dehn025, section 5. -/
theorem exists_normalized_polygon_disk
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.HasSimplicialEdges)
    (hinj : Function.Injective P) {b : Set E}
    (hb : IsFinitePLBallPair (ℝ × ℝ) b (P.boundary ℝ)) :
    ∃ (e : Q ≃ₜ P.boundary ℝ) (d : V2 → E), e.IsFinitePL ∧
      FinitePiecewiseAffineOn d D ∧ Topology.IsEmbedding (fun x : D => d x) ∧
      d '' D = b ∧ (∀ x : Q, d x = (e x : E)) ∧
      (∀ x : D, d x ∈ P.boundary ℝ ↔ (x : V2) ∈ Q) ∧
      (e squareRimBase : E) = P 0 ∧
      ∀ (i : Fin (n + 3)) (u s : unitInterval),
        (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
        (e (squareRimLoop s) : E) =
          AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ) := by
  obtain ⟨e, he, hbase, hformula⟩ := exists_square_polygon_uniform_boundary P hP hinj
  obtain ⟨H, hH, hboundary, hiff⟩ :=
    (isFinitePLBallPair_unit_cube (ι := Fin 2)).exists_extension hb e he
  obtain ⟨d, hd, hHd⟩ := hH
  have hemb : Topology.IsEmbedding (fun x : D => d x) := by
    have hfun : (fun x : D => d x) = fun x : D => (H x : E) :=
      funext fun x => (hHd x).symm
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have himage : d '' D = b := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hHd ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro hy
      refine ⟨H.symm ⟨y, hy⟩, (H.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hHd, H.apply_symm_apply]
  refine ⟨e, d, he, hd, hemb, himage, ?_, ?_, hbase, hformula⟩
  · intro x
    have h := congrArg Subtype.val (hboundary x)
    rw [hHd] at h
    exact h
  · intro x
    have h := hiff x
    rw [hHd] at h
    exact h.symm

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.PolygonBoundaryLoop
section
/-!
# The original ordered-edge loop in the whole polygon boundary

Repeat only the first vertex at the end of the finite list and
concatenate the original straight edges inside the polygon-boundary
subtype. The complete closing edge is retained. See Dehn derivation
025, section 4.
-/

set_option autoImplicit false

open Set

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (P : Polygon E (n + 3))

/-- The actual cyclic vertex list, with only the first vertex
repeated at the final index. See Dehn025, section 4. -/
def closedBoundaryVertices : Fin (n + 4) → P.boundary ℝ :=
  Fin.snoc (fun i => ⟨P i, P.vertex_mem_boundary i⟩) ⟨P 0, P.vertex_mem_boundary 0⟩

/-- Every nonfinal list entry is its original labelled vertex.
See Dehn025, section 4. -/
theorem closedBoundaryVertices_castSucc (i : Fin (n + 3)) :
    (P.closedBoundaryVertices i.castSucc : E) = P i := by
  simp [closedBoundaryVertices]

/-- The first list entry is exactly the original base vertex.
See Dehn025, section 4. -/
theorem closedBoundaryVertices_zero :
    P.closedBoundaryVertices 0 = ⟨P 0, P.vertex_mem_boundary 0⟩ := by
  simp [closedBoundaryVertices]

/-- The final list entry is the repeated original base vertex.
See Dehn025, section 4. -/
theorem closedBoundaryVertices_last :
    P.closedBoundaryVertices (Fin.last (n + 3)) = ⟨P 0, P.vertex_mem_boundary 0⟩ := by
  simp [closedBoundaryVertices]

/-- The successor list entry is the actual cyclic next vertex,
including the final-to-first edge. See Dehn025, section 4. -/
theorem closedBoundaryVertices_succ (i : Fin (n + 3)) :
    (P.closedBoundaryVertices i.succ : E) = P (finRotate (n + 3) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [closedBoundaryVertices]
  · have hrot : finRotate (n + 3) j.castSucc = j.succ := finRotate_of_lt (by omega)
    rw [hrot]
    exact P.closedBoundaryVertices_castSucc j.succ

/-- Each original closed polygon edge as a path in the whole
polygon-boundary subtype. See Dehn025, section 4. -/
noncomputable def closedBoundaryEdgePath (i : Fin (n + 3)) :
    Path (P.closedBoundaryVertices i.castSucc) (P.closedBoundaryVertices i.succ) :=
  Path.segmentIn (P.boundary ℝ) _ _ (by
    rw [P.closedBoundaryVertices_castSucc, P.closedBoundaryVertices_succ]
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨i, by simpa only [edgeSet, affineSegment_eq_segment] using hx⟩)

/-- The literal finite ordered-edge traversal is a based loop
inside the complete polygon boundary. See Dehn025, section 4. -/
noncomputable def boundaryLoop :
    Path (⟨P 0, P.vertex_mem_boundary 0⟩ : P.boundary ℝ)
      ⟨P 0, P.vertex_mem_boundary 0⟩ :=
  (Path.concat P.closedBoundaryVertices P.closedBoundaryEdgePath).cast
    P.closedBoundaryVertices_zero.symm P.closedBoundaryVertices_last.symm

end Polygon
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.UniformPolygonLoopHomotopy
section
/-!
# The uniform traversal has its actual ordered-edge boundary homotopy

Every full uniform subpath is exactly an original straight polygon
edge. Concatenating those literal subpaths gives a based homotopy
inside the polygon-boundary subtype, retaining the repeated first
point and final closing edge. See Dehn derivation 025, section 4.
-/

set_option autoImplicit false

open Set
open scoped unitInterval

namespace Path

private theorem concat_cast_vertices {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a b : Fin (n + 1) → X) (h : ∀ i, a i = b i)
    (p : (i : Fin n) → Path (b i.castSucc) (b i.succ)) :
    concat a (fun i => (p i).cast (h i.castSucc) (h i.succ)) =
      (concat b p).cast (h 0) (h (Fin.last n)) := by
  have hab : a = b := funext h
  subst b
  rfl

end Path

namespace Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
  (P : Polygon E (n + 3))

/-- A traversal with the exact original uniform edge formulas
is based-homotopic to the original ordered-edge loop, entirely
inside the polygon-boundary subtype. See Dehn025, section 4. -/
theorem homotopic_boundaryLoop_of_uniform
    (gamma : Path (⟨P 0, P.vertex_mem_boundary 0⟩ : P.boundary ℝ)
      ⟨P 0, P.vertex_mem_boundary 0⟩)
    (hformula : ∀ (i : Fin (n + 3)) (u s : unitInterval),
      (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
      (gamma s : E) = AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ)) :
    gamma.Homotopic P.boundaryLoop := by
  have hden : (0 : ℝ) < n + 3 := by positivity
  let t : Fin (n + 4) → unitInterval := fun i =>
    ⟨(i : ℝ) / (n + 3 : ℝ), div_nonneg (by positivity) hden.le,
      (div_le_one hden).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  have ht0 : t 0 = 0 := Subtype.ext (by simp [t])
  have ht1 : t (Fin.last (n + 3)) = 1 := Subtype.ext (by
    simp [t, Nat.cast_add, Nat.cast_ofNat, hden.ne'])
  have hvertex (i : Fin (n + 4)) : gamma (t i) = P.closedBoundaryVertices i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [ht1, gamma.target, P.closedBoundaryVertices_last]
    · apply Subtype.ext
      rw [P.closedBoundaryVertices_castSucc]
      have h := hformula j 0 (t j.castSucc) (by
        change (n + 3 : ℝ) * ((j : ℝ) / (n + 3 : ℝ)) = (j : ℝ) + 0
        field_simp
        simp)
      simpa only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero] using h
  have hpiece (i : Fin (n + 3)) :
      gamma.subpath (t i.castSucc) (t i.succ) =
        (P.closedBoundaryEdgePath i).cast (hvertex i.castSucc) (hvertex i.succ) := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change (gamma (Icc.convexComb (t i.castSucc) (t i.succ) u) : E) =
      AffineMap.lineMap (P.closedBoundaryVertices i.castSucc : E)
        (P.closedBoundaryVertices i.succ : E) (u : ℝ)
    rw [P.closedBoundaryVertices_castSucc, P.closedBoundaryVertices_succ]
    apply hformula
    simp only [Icc.coe_convexComb, t, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hpaths :
      (fun i : Fin (n + 3) =>
        (P.closedBoundaryEdgePath i).cast (hvertex i.castSucc) (hvertex i.succ)) =
      (fun i : Fin (n + 3) => gamma.subpath (t i.castSucc) (t i.succ)) :=
    funext fun i => (hpiece i).symm
  have hjoined :
      (Path.concat (gamma ∘ t) (fun i =>
        (P.closedBoundaryEdgePath i).cast (hvertex i.castSucc) (hvertex i.succ))).Homotopic
          (gamma.subpath (t 0) (t (Fin.last (n + 3)))) := by
    rw [hpaths]
    exact Path.Homotopic.concat_subpath gamma t
  rw [Path.concat_cast_vertices] at hjoined
  have hstart : gamma (t 0) = (⟨P 0, P.vertex_mem_boundary 0⟩ : P.boundary ℝ) := by
    rw [ht0]
    exact gamma.source
  have hend : gamma (t (Fin.last (n + 3))) =
      (⟨P 0, P.vertex_mem_boundary 0⟩ : P.boundary ℝ) := by
    rw [ht1]
    exact gamma.target
  have hfinal := hjoined.pathCast hstart.symm hend.symm
  change P.boundaryLoop.Homotopic
    ((gamma.subpath (t 0) (t (Fin.last (n + 3)))).cast hstart.symm hend.symm) at hfinal
  have heq : (gamma.subpath (t 0) (t (Fin.last (n + 3)))).cast
      hstart.symm hend.symm = gamma := by
    apply Path.ext
    funext u
    change gamma (Icc.convexComb (t 0) (t (Fin.last (n + 3))) u) = gamma u
    rw [ht0, ht1]
    simp
  erw [heq] at hfinal
  exact hfinal.symm

end Polygon
end
