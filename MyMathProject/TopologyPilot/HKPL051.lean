-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL018
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL050

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcTubeJointMaps
section
set_option maxHeartbeats 1200000
/-!
# One prescribed map of an actual signed-tube joint

The four source triangles form one fixed diamond. The actual joint
quarters supply the target disk pairs, while their four actual radii are
mapped in endpoint order and retained in every subsequent extension. The
four quarter extensions are pasted once, so adjacent blocks use the same
joint map. No radius, quarter, disk or boundary map is an input.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

/-- The signed coordinate of a model corner. Sheet `0` is the vertical
axis and sheet `1` is the horizontal axis. -/
def signedTubeCorner (i : Fin 2) (sign : Bool) : P2 :=
  if i = 0 then (0, if sign then 1 else -1)
  else (if sign then 1 else -1, 0)

/-- A model radius from the common center to one signed corner. -/
def signedTubeRadius (i : Fin 2) (sign : Bool) : Set P2 :=
  segment ℝ (0, 0) (signedTubeCorner i sign)

/-- The outer arc of one model quarter. -/
def signedTubeOuterArc (eps delta : Bool) : Set P2 :=
  segment ℝ (signedTubeCorner 1 eps) (signedTubeCorner 0 delta)

/-- The fixed source triangle belonging to one sign quarter. -/
def signedTubeQuarter (eps delta : Bool) : Set P2 :=
  convexHull ℝ (range ![(0, 0), signedTubeCorner 1 eps,
    signedTubeCorner 0 delta])

/-- The fixed diamond, as the union of its four closed quarters. -/
def signedTubeDiamond : Set P2 :=
  ⋃ eps : Bool, ⋃ delta : Bool, signedTubeQuarter eps delta

/-- The two source radii which form one quarter's radial boundary. -/
def signedTubeRadialRim (eps delta : Bool) : Set P2 :=
  signedTubeRadius 0 delta ∪ signedTubeRadius 1 eps

/-- The source sheet axes, including the common center. -/
def signedTubeSheet (i : Fin 2) : Set P2 :=
  signedTubeRadius i false ∪ signedTubeRadius i true

theorem signedTube_corner_ne_center (i : Fin 2) (sign : Bool) :
    signedTubeCorner i sign ≠ (0, 0) := by
  fin_cases i <;> cases sign <;>
    norm_num [signedTubeCorner, Fin.cases_zero, Fin.cases_succ]

theorem signedTube_corner_ne_corner (i : Fin 2) (sign : Bool)
    (j : Fin 2) (other : Bool) (h : (i, sign) ≠ (j, other)) :
    signedTubeCorner i sign ≠ signedTubeCorner j other := by
  fin_cases i <;> fin_cases j <;> cases sign <;> cases other <;>
    simp_all [signedTubeCorner] <;> norm_num

theorem signedTube_radius_ball (i : Fin 2) (sign : Bool) :
    IsFinitePLBallPair ℝ (signedTubeRadius i sign)
      {(0, 0), signedTubeCorner i sign} := by
  have h := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap (0 : P2) (signedTubeCorner i sign))
    (AffineMap.lineMap_injective ℝ (signedTube_corner_ne_center i sign).symm).injOn
  change IsFinitePLBallPair ℝ
      ((AffineMap.lineMap (0 : P2) (signedTubeCorner i sign)) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap (0 : P2) (signedTubeCorner i sign)) '' ({0, 1} : Set ℝ)) at h
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at h
  exact h

theorem signedTube_segment_ball (a b : P2) (hab : a ≠ b) :
    IsFinitePLBallPair ℝ (segment ℝ a b) {a, b} := by
  have h := (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap a b)
    (AffineMap.lineMap_injective ℝ hab).injOn
  change IsFinitePLBallPair ℝ
      ((AffineMap.lineMap a b) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap a b) '' ({0, 1} : Set ℝ)) at h
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at h
  exact h

private theorem signedTube_radius_inter_false (i : Fin 2) :
    signedTubeRadius i false ∩ signedTubeRadius i true = {(0, 0)} := by
  fin_cases i
  · apply Subset.antisymm
    · intro z hz
      rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
      rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
      norm_num [signedTubeCorner, signedTubeRadius, Fin.cases_zero,
        Fin.cases_succ] at hzu hzv ⊢
      have h : -v = v' := by
        exact congrArg Prod.snd (hzu.trans hzv.symm)
      have hv0 : v = 0 := by linarith
      have hv'0 : v' = 0 := by linarith
      rw [← hzu]
      simp [hv0, hv'0]
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · apply Subset.antisymm
    · intro z hz
      rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
      rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
      norm_num [signedTubeCorner, signedTubeRadius, Fin.cases_zero,
        Fin.cases_succ] at hzu hzv ⊢
      have h : -v = v' := by
        exact congrArg Prod.fst (hzu.trans hzv.symm)
      have hv0 : v = 0 := by linarith
      have hv'0 : v' = 0 := by linarith
      rw [← hzu]
      simp [hv0, hv'0]
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem signedTube_radius_inter (i : Fin 2) (sign : Bool) :
    signedTubeRadius i sign ∩ signedTubeRadius i (!sign) = {(0, 0)} := by
  cases sign
  · exact signedTube_radius_inter_false i
  · simpa [inter_comm] using signedTube_radius_inter_false i

theorem signedTube_cross_radius_inter (eps delta : Bool) :
    signedTubeRadius 0 delta ∩ signedTubeRadius 1 eps = {(0, 0)} := by
  apply Subset.antisymm
  · intro z hz
    rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
    rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
    fin_cases eps <;> fin_cases delta <;>
      norm_num [signedTubeCorner, Fin.cases_zero, Fin.cases_succ] at hzu hzv ⊢
    all_goals
      have hxy := hzu.trans hzv.symm
      have hf := congrArg Prod.fst hxy
      have hs := congrArg Prod.snd hxy
      rw [← hzu]
      apply Prod.ext <;> norm_num at hf hs ⊢ <;> linarith [hu, hv, hu', hv']
  · rintro z rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

theorem signedTube_quarter_ball (eps delta : Bool) :
    IsFinitePLBallPair P2 (signedTubeQuarter eps delta)
      (signedTubeOuterArc eps delta ∪ signedTubeRadialRim eps delta) := by
  let P : Polygon P2 3 :=
    ⟨![(0, 0), signedTubeCorner 1 eps, signedTubeCorner 0 delta]⟩
  have hP : AffineIndependent ℝ P := by
    let S : AffineSubspace ℝ P2 :=
      (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have h : AffineIndependent ℝ
        ![(signedTubeCorner 1 eps), (signedTubeCorner 0 delta), (0, 0)] := by
      apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
      · fin_cases eps <;> fin_cases delta <;>
          norm_num [signedTubeCorner, Fin.cases_zero, Fin.cases_succ]
      · simp [S, signedTubeCorner, Fin.cases_zero, Fin.cases_succ]
      · cases delta <;> norm_num [S, signedTubeCorner]
      · simp [S, signedTubeCorner, Fin.cases_zero, Fin.cases_succ]
    simpa [P] using h.comm_right.comm_left
  have hball := P.isFinitePLBallPair_convexHull_triangle hP
  have hboundary : P.boundary ℝ =
      signedTubeOuterArc eps delta ∪ signedTubeRadialRim eps delta := by
    ext z
    simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
      mem_iUnion, mem_union]
    fin_cases eps <;> fin_cases delta <;>
      simp [P, signedTubeOuterArc, signedTubeRadialRim, signedTubeRadius,
        signedTubeCorner, Fin.cases_zero, Fin.cases_succ, Fin.exists_fin_succ,
        segment_symm, or_assoc, or_left_comm, or_comm]
  rw [P.frontier_convexHull_triangle hP, hboundary] at hball
  simpa only [signedTubeQuarter, P] using hball

theorem signedTube_center_mem :
    (0, 0) ∈ signedTubeQuarter false false := by
  apply subset_convexHull ℝ
  simp [signedTubeQuarter, signedTubeCorner]


private def jointSign (b : Bool) : ℝ := if b then 1 else -1

private theorem signedTube_quarter_mem_iff (eps delta : Bool) (x : P2) :
    x ∈ signedTubeQuarter eps delta ↔
      0 ≤ jointSign eps * x.1 ∧ 0 ≤ jointSign delta * x.2 ∧
        jointSign eps * x.1 + jointSign delta * x.2 ≤ 1 := by
  let P : Fin 3 → P2 := ![(0, 0), signedTubeCorner 1 eps, signedTubeCorner 0 delta]
  let L : P2 →ₗ[ℝ] ℝ := jointSign eps • LinearMap.fst ℝ ℝ ℝ
  let M : P2 →ₗ[ℝ] ℝ := jointSign delta • LinearMap.snd ℝ ℝ ℝ
  have hL : convexHull ℝ (range P) ⊆ {x | 0 ≤ L x} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, L, jointSign, signedTubeCorner]
    · exact (convex_Ici (0 : ℝ)).linear_preimage L
  have hM : convexHull ℝ (range P) ⊆ {x | 0 ≤ M x} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, M, jointSign, signedTubeCorner]
    · exact (convex_Ici (0 : ℝ)).linear_preimage M
  have hLM : convexHull ℝ (range P) ⊆ {x | (L + M) x ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, L, M, jointSign, signedTubeCorner]
    · exact (convex_Iic (1 : ℝ)).linear_preimage (L + M)
  constructor
  · intro hx
    exact ⟨hL hx, hM hx, hLM hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype
      ![1 - jointSign eps * x.1 - jointSign delta * x.2,
        jointSign eps * x.1, jointSign delta * x.2] P
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · exact mem_range_self
    · cases eps <;> cases delta <;>
        apply Prod.ext <;> simp [P, Fin.sum_univ_succ, jointSign, signedTubeCorner]

private theorem signedTube_radius_zero_mem_iff (sign : Bool) (x : P2) :
    x ∈ signedTubeRadius 0 sign ↔
      x.1 = 0 ∧ 0 ≤ jointSign sign * x.2 ∧ jointSign sign * x.2 ≤ 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases sign <;> simp [signedTubeCorner, jointSign] at hx hy ⊢ <;>
      exact ⟨hx.symm, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hy1⟩
    refine ⟨1 - jointSign sign * x.2, jointSign sign * x.2,
      by linarith, hy, by ring, ?_⟩
    cases sign <;> apply Prod.ext <;> simp [signedTubeCorner, jointSign, hx]

private theorem signedTube_radius_one_mem_iff (sign : Bool) (x : P2) :
    x ∈ signedTubeRadius 1 sign ↔
      x.2 = 0 ∧ 0 ≤ jointSign sign * x.1 ∧ jointSign sign * x.1 ≤ 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases sign <;> simp [signedTubeCorner, jointSign] at hx hy ⊢ <;>
      exact ⟨hy.symm, by linarith, by linarith⟩
  · rintro ⟨hy, hx, hx1⟩
    refine ⟨1 - jointSign sign * x.1, jointSign sign * x.1,
      by linarith, hx, by ring, ?_⟩
    cases sign <;> apply Prod.ext <;> simp [signedTubeCorner, jointSign, hy]

private theorem signedTube_outer_mem_iff (eps delta : Bool) (x : P2) :
    x ∈ signedTubeOuterArc eps delta ↔
      0 ≤ jointSign eps * x.1 ∧ 0 ≤ jointSign delta * x.2 ∧
        jointSign eps * x.1 + jointSign delta * x.2 = 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases eps <;> cases delta <;>
      simp [signedTubeCorner, jointSign] at hx hy ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨jointSign eps * x.1, jointSign delta * x.2, hx, hy, hsum, ?_⟩
    cases eps <;> cases delta <;>
      apply Prod.ext <;> simp [signedTubeCorner, jointSign]

theorem signedTube_outer_inter_rim (eps delta : Bool) :
    signedTubeOuterArc eps delta ∩ signedTubeRadialRim eps delta =
      {signedTubeCorner 0 delta, signedTubeCorner 1 eps} := by
  ext x
  simp only [mem_inter_iff, signedTubeRadialRim, mem_union,
    signedTube_outer_mem_iff, signedTube_radius_zero_mem_iff,
    signedTube_radius_one_mem_iff, mem_insert_iff, mem_singleton_iff]
  cases eps <;> cases delta <;>
    simp [jointSign, signedTubeCorner, Prod.ext_iff] <;>
    constructor
  all_goals
    first
    | rintro ⟨h, h' | h'⟩ <;> rcases h with ⟨h1, h2, h3⟩ <;>
        rcases h' with ⟨h4, h5, h6⟩ <;> simp_all <;> linarith
    | rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all

theorem signedTube_quarter_inter_delta (eps delta : Bool) :
    signedTubeQuarter eps delta ∩ signedTubeQuarter eps (!delta) =
      signedTubeRadius 1 eps := by
  ext x
  simp only [mem_inter_iff, signedTube_quarter_mem_iff,
    signedTube_radius_one_mem_iff]
  cases eps <;> cases delta <;> simp [jointSign] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨h1, h2, h3⟩; simp_all <;> linarith

theorem signedTube_quarter_inter_eps (eps delta : Bool) :
    signedTubeQuarter eps delta ∩ signedTubeQuarter (!eps) delta =
      signedTubeRadius 0 delta := by
  ext x
  simp only [mem_inter_iff, signedTube_quarter_mem_iff,
    signedTube_radius_zero_mem_iff]
  cases eps <;> cases delta <;> simp [jointSign] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨h1, h2, h3⟩; simp_all <;> linarith

theorem signedTube_quarter_inter_opposite (eps delta : Bool) :
    signedTubeQuarter eps delta ∩ signedTubeQuarter (!eps) (!delta) = {(0, 0)} := by
  ext x
  simp only [mem_inter_iff, signedTube_quarter_mem_iff, mem_singleton_iff,
    Prod.ext_iff]
  cases eps <;> cases delta <;> simp [jointSign] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith⟩
    | rintro ⟨h1, h2⟩; simp_all

private theorem signedTube_quarter_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (Q : Bool → Bool → Set E) (q : Set E)
    (eps delta : Bool)
    (hQB : IsFinitePLBallPair P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (segment ℝ m (a 0 delta) ∪ segment ℝ m (a 1 eps))))
    (hOB : IsFinitePLBallPair ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps})
    (hUO : (segment ℝ m (a 0 delta) ∪ segment ℝ m (a 1 eps)) ∩
      (Q eps delta ∩ q) = {a 0 delta, a 1 eps})
    (hCross : segment ℝ m (a 0 delta) ∩ segment ℝ m (a 1 eps) = {m})
    (e : ∀ i sign, signedTubeRadius i sign ≃ₜ segment ℝ m (a i sign))
    (he : ∀ i sign, (e i sign).IsFinitePL)
    (heCenter : ∀ i sign (x : signedTubeRadius i sign),
      (e i sign x : E) = m ↔ (x : P2) = (0, 0))
    (heEnd : ∀ i sign (x : signedTubeRadius i sign),
      (e i sign x : E) = a i sign ↔ (x : P2) = signedTubeCorner i sign) :
    ∃ f : signedTubeQuarter eps delta ≃ₜ Q eps delta, f.IsFinitePL ∧
      (∀ x : signedTubeRadius 0 delta,
        (f ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl x.property))⟩ : E) =
          e 0 delta x) ∧
      (∀ x : signedTubeRadius 1 eps,
        (f ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr x.property))⟩ : E) =
          e 1 eps x) := by
  have hSource := signedTube_cross_radius_inter eps delta
  have hoverlap (x : signedTubeRadius 0 delta) :
      (x : P2) ∈ signedTubeRadius 1 eps ↔ (e 0 delta x : E) ∈ segment ℝ m (a 1 eps) := by
    have hs : (x : P2) ∈ signedTubeRadius 1 eps ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact hSource.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 delta x : E) ∈ segment ℝ m (a 1 eps) ↔ (e 0 delta x : E) = m := by
      constructor
      · intro hx
        exact hCross.subset ⟨(e 0 delta x).property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    exact hs.trans ((heCenter 0 delta x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ signedTubeRadius 0 delta)
      (hy : x ∈ signedTubeRadius 1 eps) :
      (e 0 delta ⟨x, hx⟩ : E) = e 1 eps ⟨x, hy⟩ := by
    have hzero : x = (0, 0) := hSource.subset ⟨hx, hy⟩
    exact ((heCenter 0 delta ⟨x, hx⟩).mpr hzero).trans
      ((heCenter 1 eps ⟨x, hy⟩).mpr hzero).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.exists_union_finitePL
    (e 0 delta) (e 1 eps) (he 0 delta) (he 1 eps) hoverlap hagree
  have hEnd0 : signedTubeCorner 0 delta ∈ signedTubeRadialRim eps delta :=
    Or.inl (right_mem_segment ℝ _ _)
  have hEnd1 : signedTubeCorner 1 eps ∈ signedTubeRadialRim eps delta :=
    Or.inr (right_mem_segment ℝ _ _)
  have hrEnd0 : (r ⟨signedTubeCorner 0 delta, hEnd0⟩ : E) = a 0 delta :=
    (hr0 ⟨signedTubeCorner 0 delta, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 0 delta ⟨signedTubeCorner 0 delta, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrEnd1 : (r ⟨signedTubeCorner 1 eps, hEnd1⟩ : E) = a 1 eps :=
    (hr1 ⟨signedTubeCorner 1 eps, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 1 eps ⟨signedTubeCorner 1 eps, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrBoundary (x : signedTubeRadialRim eps delta) :
      (x : P2) ∈ ({signedTubeCorner 0 delta, signedTubeCorner 1 eps} : Set P2) ↔
        (r x : E) ∈ ({a 0 delta, a 1 eps} : Set E) := by
    have h0 : (r x : E) = a 0 delta ↔ (x : P2) = signedTubeCorner 0 delta := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd0.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim eps delta => (r y : E))
          (show x = ⟨signedTubeCorner 0 delta, hEnd0⟩ from Subtype.ext h)).trans hrEnd0
    have h1 : (r x : E) = a 1 eps ↔ (x : P2) = signedTubeCorner 1 eps := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd1.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim eps delta => (r y : E))
          (show x = ⟨signedTubeCorner 1 eps, hEnd1⟩ from Subtype.ext h)).trans hrEnd1
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : IsFinitePLBallPair ℝ (signedTubeOuterArc eps delta)
      {signedTubeCorner 0 delta, signedTubeCorner 1 eps} := by
    simpa only [signedTubeOuterArc, pair_comm] using signedTube_segment_ball
      (signedTubeCorner 1 eps) (signedTubeCorner 0 delta)
      (signedTube_corner_ne_corner 1 eps 0 delta (by simp))
  obtain ⟨f, hf, hfR, _, _⟩ := (signedTube_quarter_ball eps delta).exists_extension_of_boundary_piece
    hQB hOuter hOB (signedTube_outer_inter_rim eps delta)
    (by simpa only [inter_comm] using hUO) r hr hrBoundary
  refine ⟨f, hf, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)

/-- Each complete signed radius lies in the fixed transverse diamond. -/
theorem signedTubeRadius_subset_diamond (i : Fin 2) (sign : Bool) :
    signedTubeRadius i sign ⊆ signedTubeDiamond := by
  intro x hx
  fin_cases i
  · exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨sign,
      (signedTube_quarter_ball false sign).1 (Or.inr (Or.inl hx))⟩⟩
  · exact mem_iUnion.mpr ⟨sign, mem_iUnion.mpr ⟨false,
      (signedTube_quarter_ball sign false).1 (Or.inr (Or.inr hx))⟩⟩

open Classical in
/-- Choose the four radius maps once and extend them across the four actual
quarters. The resulting single map is retained on every quarter and every
sheet radius, with the exact source/target quarter and sheet preimages.
The later endpoint-foot producer imports the fixed source definitions from
this theorem; no map or disk certificate is supplied here. -/
theorem exists_original_signed_tube_joint_boundary_maps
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
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      ∃ (H : signedTubeDiamond ≃ₜ J.space), H.IsFinitePL ∧
        (∀ eps delta (x : signedTubeQuarter eps delta),
          (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            Q eps delta) ∧
        (∀ eps delta (x : signedTubeQuarter eps delta),
          (x : P2) ∈ signedTubeQuarter eps delta ↔
            (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
              Q eps delta) ∧
        (∀ (i : Fin 2) (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeSheet i ↔
            (H x : E) ∈ I i) ∧
        (H ⟨(0, 0), by
          exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false,
            signedTube_center_mem⟩⟩⟩ : E) = m ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 0)).space =
          rad 0 delta) ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 1)).space =
          rad 1 eps) ∧
        (p : E) ∈ s ∧
        ∃ (quarter : ∀ eps delta, signedTubeQuarter eps delta ≃ₜ Q eps delta)
          (radius : ∀ i sign, signedTubeRadius i sign ≃ₜ rad i sign),
          (∀ eps delta, (quarter eps delta).IsFinitePL) ∧
          (∀ i sign, (radius i sign).IsFinitePL) ∧
          (∀ eps delta (x : signedTubeQuarter eps delta),
            (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
              quarter eps delta x) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (H ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = radius i sign x) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (radius i sign x : E) = m ↔ (x : P2) = (0, 0)) ∧
          (∀ i sign (x : signedTubeRadius i sign),
            (radius i sign x : E) = a i sign ↔ (x : P2) = signedTubeCorner i sign) ∧
          J.space = ((M reg).barycentricDualBlock s).space ∧
          Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
          (∀ v ∈ s, J.space ⊆ ((K.barycentricDualBlock {v}).link v).space) ∧
          (∀ i sign, a i sign ≠ m) ∧
          (∀ eps delta : Bool,
            let U := rad 0 delta ∪ rad 1 eps
            let O := Q eps delta ∩ q
            IsFinitePLBallPair P2 (Q eps delta) (O ∪ U) ∧
            IsFinitePLBallPair ℝ U {a 0 delta, a 1 eps} ∧
            IsFinitePLBallPair ℝ O {a 0 delta, a 1 eps} ∧
            U ∩ O = {a 0 delta, a 1 eps} ∧
            Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
            Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
            rad 0 delta ∩ rad 1 eps = {m}) ∧
          ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
            (∀ i : Fin 2,
              if eta i then
                B v (g (a i.rev false)) i.castSucc < 0 ∧
                  0 < B v (g (a i.rev true)) i.castSucc
              else
                0 < B v (g (a i.rev false)) i.castSucc ∧
                  B v (g (a i.rev true)) i.castSucc < 0) ∧
            ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
              ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
                if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
                  else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
  obtain ⟨p, T, hQ⟩ := exists_original_signed_tube_joint_quarters
    hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB s hs hcard
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let lam : Fin 2 → E → ℝ := fun i z => B p (g z) i.castSucc
  let side : Bool → ℝ → Prop := fun sign x => if sign then 0 ≤ x else x ≤ 0
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧ side eps (lam 0 z) ∧ side delta (lam 1 z)}
  rcases hQ with ⟨hps, hpR, hJ, hJR, hJreg, hmiss, hJarc, hlinks,
    hcrossI, hI, hQuarter, hInter, hcover, hchange⟩
  have hInter' (eps delta : Bool) :
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {m} := hInter eps delta
  have hIrad (i : Fin 2) : I i = rad i false ∪ rad i true := (hI i).2.2.1
  have hANe (i : Fin 2) (sign : Bool) : a i sign ≠ m := by
    obtain ⟨_, _, _, ha, _⟩ := (hI i).2.2.2.2 sign
    exact ha
  have hRadBall (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (rad i sign) {m, a i sign} := by
    obtain ⟨_, _, _, _, hr, _⟩ := (hI i).2.2.2.2 sign
    exact hr
  choose er her herCenter herEnd using fun (i : Fin 2) (sign : Bool) =>
    (signedTube_radius_ball i sign).exists_marked_interval_homeomorph
      (hRadBall i sign) (signedTube_corner_ne_center i sign).symm (hANe i sign).symm
  have hExtensions (eps delta : Bool) :=
    signedTube_quarter_extension m a Q q eps delta
      (hQuarter eps delta).1 (hQuarter eps delta).2.2.1
      (hQuarter eps delta).2.2.2.1 (hQuarter eps delta).2.2.2.2.2.2
      er her herCenter herEnd
  choose f hf hkeep0 hkeep1 using hExtensions
  have hSrc0 (eps delta : Bool) : signedTubeRadius 0 delta ⊆ signedTubeQuarter eps delta :=
    fun _ hx => (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl hx))
  have hSrc1 (eps delta : Bool) : signedTubeRadius 1 eps ⊆ signedTubeQuarter eps delta :=
    fun _ hx => (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr hx))
  have hTgt0 (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hx => (hQuarter eps delta).1.1 (Or.inr (Or.inl hx))
  have hTgt1 (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hx => (hQuarter eps delta).1.1 (Or.inr (Or.inr hx))
  have hRad0 (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) ∈ signedTubeRadius 0 delta ↔ (f eps delta x : E) ∈ rad 0 delta :=
    (f eps delta).mem_subset_iff_of_extension (er 0 delta)
      (hSrc0 eps delta) (hTgt0 eps delta)
      (fun z => Subtype.ext (hkeep0 eps delta z)) x
  have hRad1 (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) ∈ signedTubeRadius 1 eps ↔ (f eps delta x : E) ∈ rad 1 eps :=
    (f eps delta).mem_subset_iff_of_extension (er 1 eps)
      (hSrc1 eps delta) (hTgt1 eps delta)
      (fun z => Subtype.ext (hkeep1 eps delta z)) x
  have hZero (eps delta : Bool) : (0, 0) ∈ signedTubeQuarter eps delta :=
    hSrc0 eps delta (left_mem_segment ℝ _ _)
  have hCenter (eps delta : Bool) :
      (f eps delta ⟨(0, 0), hZero eps delta⟩ : E) = m :=
    (hkeep0 eps delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((herCenter 0 delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have hCenterIff (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) = (0, 0) ↔ (f eps delta x : E) = m := by
    constructor
    · intro hx
      exact (congrArg (fun z : signedTubeQuarter eps delta => (f eps delta z : E))
        (show x = ⟨(0, 0), hZero eps delta⟩ from Subtype.ext hx)).trans (hCenter eps delta)
    · intro hx
      exact congrArg Subtype.val ((f eps delta).injective
        (Subtype.ext (hx.trans (hCenter eps delta).symm)))
  have hoverlap (u v : Bool × Bool) (x : signedTubeQuarter u.1 u.2) :
      (x : P2) ∈ signedTubeQuarter v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ Q v.1 v.2 := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨eps', delta'⟩
    dsimp only at x ⊢
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        exact iff_of_true x.property (f eps delta x).property
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter eps (!delta) ↔
            (x : P2) ∈ signedTubeRadius 1 eps := by
          rw [← signedTube_quarter_inter_delta eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q eps (!delta) ↔
            (f eps delta x : E) ∈ rad 1 eps := by
          rw [← (hInter' eps delta).1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hRad1 eps delta x).trans ht.symm)
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter (!eps) delta ↔
            (x : P2) ∈ signedTubeRadius 0 delta := by
          rw [← signedTube_quarter_inter_eps eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) delta ↔
            (f eps delta x : E) ∈ rad 0 delta := by
          rw [← (hInter' eps delta).2.1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hRad0 eps delta x).trans ht.symm)
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter (!eps) (!delta) ↔
            (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← signedTube_quarter_inter_opposite eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) (!delta) ↔
            (f eps delta x : E) = m := by
          rw [← mem_singleton_iff, ← (hInter' eps delta).2.2]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hCenterIff eps delta x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ signedTubeQuarter u.1 u.2) (hy : x ∈ signedTubeQuarter v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨eps', delta'⟩
    dsimp only at hx hy ⊢
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        rfl
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hr : x ∈ signedTubeRadius 1 eps :=
          (signedTube_quarter_inter_delta eps delta).subset ⟨hx, hy⟩
        exact (hkeep1 eps delta ⟨x, hr⟩).trans (hkeep1 eps (!delta) ⟨x, hr⟩).symm
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hr : x ∈ signedTubeRadius 0 delta :=
          (signedTube_quarter_inter_eps eps delta).subset ⟨hx, hy⟩
        exact (hkeep0 eps delta ⟨x, hr⟩).trans (hkeep0 (!eps) delta ⟨x, hr⟩).symm
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hz : x = (0, 0) :=
          (signedTube_quarter_inter_opposite eps delta).subset ⟨hx, hy⟩
        exact ((hCenterIff eps delta ⟨x, hx⟩).mp hz).trans
          ((hCenterIff (!eps) (!delta) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, hGkeep⟩ := Homeomorph.exists_iUnion_finitePL
    (fun u : Bool × Bool => signedTubeQuarter u.1 u.2)
    (fun u : Bool × Bool => Q u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) hoverlap hagree
  have hSource : (⋃ u : Bool × Bool, signedTubeQuarter u.1 u.2) = signedTubeDiamond := by
    ext x
    simp only [signedTubeDiamond, mem_iUnion, Prod.exists]
  have hTarget : (⋃ u : Bool × Bool, Q u.1 u.2) = J.space := by
    calc
      (⋃ u : Bool × Bool, Q u.1 u.2) = ⋃ eps, ⋃ delta, Q eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = J.space := hcover
  let G' : signedTubeDiamond ≃ₜ J.space :=
    (Homeomorph.setCongr hSource.symm).trans (G.trans (Homeomorph.setCongr hTarget))
  have hG' : G'.IsFinitePL := hG.setCongr hSource hTarget
  have hKeep (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (G' ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
        f eps delta x := hGkeep (eps, delta) x
  have hGlobalSrc0 (sign : Bool) : signedTubeRadius 0 sign ⊆ signedTubeDiamond :=
    fun x hx => mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨sign, hSrc0 false sign hx⟩⟩
  have hGlobalSrc1 (sign : Bool) : signedTubeRadius 1 sign ⊆ signedTubeDiamond :=
    fun x hx => mem_iUnion.mpr ⟨sign, mem_iUnion.mpr ⟨false, hSrc1 sign false hx⟩⟩
  have hGlobalTgt0 (sign : Bool) : rad 0 sign ⊆ J.space :=
    fun _ hx => (hTgt0 false sign hx).1
  have hGlobalTgt1 (sign : Bool) : rad 1 sign ⊆ J.space :=
    fun _ hx => (hTgt1 sign false hx).1
  have hGlobalRad0 (sign : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius 0 sign ↔ (G' x : E) ∈ rad 0 sign :=
    G'.mem_subset_iff_of_extension (er 0 sign) (hGlobalSrc0 sign) (hGlobalTgt0 sign)
      (fun z => Subtype.ext ((hKeep false sign ⟨z, hSrc0 false sign z.property⟩).trans
        (hkeep0 false sign z))) x
  have hGlobalRad1 (sign : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius 1 sign ↔ (G' x : E) ∈ rad 1 sign :=
    G'.mem_subset_iff_of_extension (er 1 sign) (hGlobalSrc1 sign) (hGlobalTgt1 sign)
      (fun z => Subtype.ext ((hKeep sign false ⟨z, hSrc1 sign false z.property⟩).trans
        (hkeep1 sign false z))) x
  refine ⟨p, T, G', hG', ?_, ?_, ?_, ?_, ?_, ?_, hps,
    f, er, hf, her, hKeep, ?_, herCenter, herEnd,
    hJreg, hmiss, hJarc, hlinks, hANe, hQuarter, hchange⟩
  · intro eps delta x
    rw [hKeep]
    exact (f eps delta x).property
  · intro eps delta x
    exact iff_of_true x.property (by rw [hKeep]; exact (f eps delta x).property)
  · intro i x
    fin_cases i
    · change (x : P2) ∈ signedTubeRadius 0 false ∪ signedTubeRadius 0 true ↔ (G' x : E) ∈ I 0
      rw [hIrad]
      exact or_congr (hGlobalRad0 false x) (hGlobalRad0 true x)
    · change (x : P2) ∈ signedTubeRadius 1 false ∪ signedTubeRadius 1 true ↔ (G' x : E) ∈ I 1
      rw [hIrad]
      exact or_congr (hGlobalRad1 false x) (hGlobalRad1 true x)
  · exact (hKeep false false ⟨(0, 0), signedTube_center_mem⟩).trans (hCenter false false)
  · intro eps delta
    exact (hQuarter eps delta).2.2.2.2.1
  · intro eps delta
    exact (hQuarter eps delta).2.2.2.2.2.1

  · intro i sign x
    fin_cases i
    · exact (hKeep false sign ⟨x, hSrc0 false sign x.property⟩).trans (hkeep0 false sign x)
    · exact (hKeep sign false ⟨x, hSrc1 sign false x.property⟩).trans (hkeep1 sign false x)

open Classical in
/-- Choose the four radius maps once and extend them across the four actual
quarters. The resulting single map is retained on every quarter and every
sheet radius, with the exact source/target quarter and sheet preimages.
The later endpoint-foot producer imports the fixed source definitions from
this theorem; no map or disk certificate is supplied here. -/
theorem exists_original_signed_tube_joint_maps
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
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      ∃ (H : signedTubeDiamond ≃ₜ J.space), H.IsFinitePL ∧
        (∀ eps delta (x : signedTubeQuarter eps delta),
          (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            Q eps delta) ∧
        (∀ eps delta (x : signedTubeQuarter eps delta),
          (x : P2) ∈ signedTubeQuarter eps delta ↔
            (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
              Q eps delta) ∧
        (∀ (i : Fin 2) (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeSheet i ↔
            (H x : E) ∈ I i) ∧
        (H ⟨(0, 0), by
          exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false,
            signedTube_center_mem⟩⟩⟩ : E) = m ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 0)).space =
          rad 0 delta) ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 1)).space =
          rad 1 eps) := by
  obtain ⟨p, T, G, hG, hquarter, hquarterOn, hsheet, hcenter, hrad0, hrad1, _⟩ :=
    exists_original_signed_tube_joint_boundary_maps
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB s hs hcard
  exact ⟨p, T, G, hG, hquarter, hquarterOn, hsheet, hcenter, hrad0, hrad1⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedQuarterMaps
section
set_option maxHeartbeats 1200000
/-!
# Quarter maps retaining prescribed radial maps

Extend the two chosen radius maps across an actual quarter disk. The
target radii are arbitrary finite PL intervals, as needed for endpoint
feet, and their maps are retained pointwise together with both boundary
piece preimages.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

/-- Extend the two actual radial maps, retaining both whole boundary
pieces. No straightness of the target radii is required. -/
theorem exists_signed_quarter_map_on_radii
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (rad : Fin 2 → Bool → Set E)
    (Q : Bool → Bool → Set E) (q : Set E) (eps delta : Bool)
    (hQB : IsFinitePLBallPair P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)))
    (hOB : IsFinitePLBallPair ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps})
    (hUO : (rad 0 delta ∪ rad 1 eps) ∩ (Q eps delta ∩ q) = {a 0 delta, a 1 eps})
    (hCross : rad 0 delta ∩ rad 1 eps = {m})
    (e : ∀ i sign, signedTubeRadius i sign ≃ₜ rad i sign)
    (he : ∀ i sign, (e i sign).IsFinitePL)
    (heCenter : ∀ i sign (x : signedTubeRadius i sign),
      (e i sign x : E) = m ↔ (x : P2) = (0, 0))
    (heEnd : ∀ i sign (x : signedTubeRadius i sign),
      (e i sign x : E) = a i sign ↔ (x : P2) = signedTubeCorner i sign) :
    ∃ f : signedTubeQuarter eps delta ≃ₜ Q eps delta, f.IsFinitePL ∧
      (∀ x : signedTubeRadius 0 delta,
        (f ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl x.property))⟩ : E) =
          e 0 delta x) ∧
      (∀ x : signedTubeRadius 1 eps,
        (f ⟨x, (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr x.property))⟩ : E) =
          e 1 eps x) ∧
      (∀ x : signedTubeQuarter eps delta,
        (x : P2) ∈ signedTubeOuterArc eps delta ↔ (f x : E) ∈ Q eps delta ∩ q) ∧
      ∀ x : signedTubeQuarter eps delta,
        (x : P2) ∈ signedTubeRadialRim eps delta ↔ (f x : E) ∈ rad 0 delta ∪ rad 1 eps := by
  have hSource := signedTube_cross_radius_inter eps delta
  have hm1 : m ∈ rad 1 eps := by
    have h := (e 1 eps ⟨(0, 0), left_mem_segment ℝ _ _⟩).property
    rwa [(heCenter 1 eps ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl] at h
  have hoverlap (x : signedTubeRadius 0 delta) :
      (x : P2) ∈ signedTubeRadius 1 eps ↔ (e 0 delta x : E) ∈ rad 1 eps := by
    have hs : (x : P2) ∈ signedTubeRadius 1 eps ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact hSource.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 delta x : E) ∈ rad 1 eps ↔ (e 0 delta x : E) = m := by
      constructor
      · intro hx
        exact hCross.subset ⟨(e 0 delta x).property, hx⟩
      · intro hx
        rw [hx]
        exact hm1
    exact hs.trans ((heCenter 0 delta x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ signedTubeRadius 0 delta)
      (hy : x ∈ signedTubeRadius 1 eps) :
      (e 0 delta ⟨x, hx⟩ : E) = e 1 eps ⟨x, hy⟩ := by
    have hzero : x = (0, 0) := hSource.subset ⟨hx, hy⟩
    exact ((heCenter 0 delta ⟨x, hx⟩).mpr hzero).trans
      ((heCenter 1 eps ⟨x, hy⟩).mpr hzero).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.exists_union_finitePL
    (e 0 delta) (e 1 eps) (he 0 delta) (he 1 eps) hoverlap hagree
  have hEnd0 : signedTubeCorner 0 delta ∈ signedTubeRadialRim eps delta :=
    Or.inl (right_mem_segment ℝ _ _)
  have hEnd1 : signedTubeCorner 1 eps ∈ signedTubeRadialRim eps delta :=
    Or.inr (right_mem_segment ℝ _ _)
  have hrEnd0 : (r ⟨signedTubeCorner 0 delta, hEnd0⟩ : E) = a 0 delta :=
    (hr0 ⟨signedTubeCorner 0 delta, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 0 delta ⟨signedTubeCorner 0 delta, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrEnd1 : (r ⟨signedTubeCorner 1 eps, hEnd1⟩ : E) = a 1 eps :=
    (hr1 ⟨signedTubeCorner 1 eps, right_mem_segment ℝ _ _⟩).trans
      ((heEnd 1 eps ⟨signedTubeCorner 1 eps, right_mem_segment ℝ _ _⟩).mpr rfl)
  have hrBoundary (x : signedTubeRadialRim eps delta) :
      (x : P2) ∈ ({signedTubeCorner 0 delta, signedTubeCorner 1 eps} : Set P2) ↔
        (r x : E) ∈ ({a 0 delta, a 1 eps} : Set E) := by
    have h0 : (r x : E) = a 0 delta ↔ (x : P2) = signedTubeCorner 0 delta := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd0.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim eps delta => (r y : E))
          (show x = ⟨signedTubeCorner 0 delta, hEnd0⟩ from Subtype.ext h)).trans hrEnd0
    have h1 : (r x : E) = a 1 eps ↔ (x : P2) = signedTubeCorner 1 eps := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans hrEnd1.symm)))
      · intro h
        exact (congrArg (fun y : signedTubeRadialRim eps delta => (r y : E))
          (show x = ⟨signedTubeCorner 1 eps, hEnd1⟩ from Subtype.ext h)).trans hrEnd1
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : IsFinitePLBallPair ℝ (signedTubeOuterArc eps delta)
      {signedTubeCorner 0 delta, signedTubeCorner 1 eps} := by
    simpa only [signedTubeOuterArc, pair_comm] using signedTube_segment_ball
      (signedTubeCorner 1 eps) (signedTubeCorner 0 delta)
      (signedTube_corner_ne_corner 1 eps 0 delta (by simp))
  obtain ⟨f, hf, hfR, hfOuter, hfRadial⟩ :=
    (signedTube_quarter_ball eps delta).exists_extension_of_boundary_piece
      hQB hOuter hOB (signedTube_outer_inter_rim eps delta)
      (by simpa only [inter_comm] using hUO) r hr hrBoundary
  refine ⟨f, hf, ?_, ?_, hfOuter, hfRadial⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondMaps
section
set_option maxHeartbeats 1200000
/-!
# One diamond map from four prescribed quarter maps

Choose the four radius maps once, extend them over the four actual
quarters, and paste the extensions with exact overlap and agreement
equations. All restrictions are retained for subsequent boundary pasting.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_diamond_map_on_radii
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (rad : Fin 2 → Bool → Set E)
    (Q : Bool → Bool → Set E) (q target : Set E)
    (hRad : ∀ i sign, IsFinitePLBallPair ℝ (rad i sign) {m, a i sign})
    (hANe : ∀ i sign, a i sign ≠ m)
    (hQuarter : ∀ eps delta,
      IsFinitePLBallPair P2 (Q eps delta) ((Q eps delta ∩ q) ∪ (rad 0 delta ∪ rad 1 eps)) ∧
      IsFinitePLBallPair ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps} ∧
      (rad 0 delta ∪ rad 1 eps) ∩ (Q eps delta ∩ q) = {a 0 delta, a 1 eps} ∧
      rad 0 delta ∩ rad 1 eps = {m})
    (hInter : ∀ eps delta,
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {m})
    (hcover : (⋃ eps, ⋃ delta, Q eps delta) = target) :
    ∃ G : signedTubeDiamond ≃ₜ target, G.IsFinitePL ∧
      ∃ (quarter : ∀ eps delta, signedTubeQuarter eps delta ≃ₜ Q eps delta)
        (radius : ∀ i sign, signedTubeRadius i sign ≃ₜ rad i sign),
        (∀ eps delta, (quarter eps delta).IsFinitePL) ∧
        (∀ i sign, (radius i sign).IsFinitePL) ∧
        (∀ eps delta (x : signedTubeQuarter eps delta),
          (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
            quarter eps delta x) ∧
        (∀ i sign (x : signedTubeRadius i sign),
          (G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = radius i sign x) ∧
        (∀ eps delta (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q eps delta) ∧
        (∀ i sign (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign) ∧
        (∀ i sign (x : signedTubeRadius i sign),
          (radius i sign x : E) = m ↔ (x : P2) = (0, 0)) ∧
        (∀ i sign (x : signedTubeRadius i sign),
          (radius i sign x : E) = a i sign ↔ (x : P2) = signedTubeCorner i sign) ∧
        ∀ eps delta (x : signedTubeQuarter eps delta),
          (x : P2) ∈ signedTubeOuterArc eps delta ↔
            (quarter eps delta x : E) ∈ Q eps delta ∩ q := by
  classical
  choose er her herCenter herEnd using fun (i : Fin 2) (sign : Bool) =>
    (signedTube_radius_ball i sign).exists_marked_interval_homeomorph
      (hRad i sign) (signedTube_corner_ne_center i sign).symm (hANe i sign).symm
  have hExtensions (eps delta : Bool) := exists_signed_quarter_map_on_radii
    m a rad Q q eps delta (hQuarter eps delta).1 (hQuarter eps delta).2.1
      (hQuarter eps delta).2.2.1 (hQuarter eps delta).2.2.2 er her herCenter herEnd
  choose f hf hkeep0 hkeep1 houter hradial using hExtensions
  have hSrc0 (eps delta : Bool) : signedTubeRadius 0 delta ⊆ signedTubeQuarter eps delta :=
    fun _ hx => (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inl hx))
  have hSrc1 (eps delta : Bool) : signedTubeRadius 1 eps ⊆ signedTubeQuarter eps delta :=
    fun _ hx => (signedTube_quarter_ball eps delta).1 (Or.inr (Or.inr hx))
  have hTgt0 (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hx => (hQuarter eps delta).1.1 (Or.inr (Or.inl hx))
  have hTgt1 (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hx => (hQuarter eps delta).1.1 (Or.inr (Or.inr hx))
  have hRad0 (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) ∈ signedTubeRadius 0 delta ↔ (f eps delta x : E) ∈ rad 0 delta :=
    (f eps delta).mem_subset_iff_of_extension (er 0 delta)
      (hSrc0 eps delta) (hTgt0 eps delta)
      (fun z => Subtype.ext (hkeep0 eps delta z)) x
  have hRad1 (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) ∈ signedTubeRadius 1 eps ↔ (f eps delta x : E) ∈ rad 1 eps :=
    (f eps delta).mem_subset_iff_of_extension (er 1 eps)
      (hSrc1 eps delta) (hTgt1 eps delta)
      (fun z => Subtype.ext (hkeep1 eps delta z)) x
  have hZero (eps delta : Bool) : (0, 0) ∈ signedTubeQuarter eps delta :=
    hSrc0 eps delta (left_mem_segment ℝ _ _)
  have hCenter (eps delta : Bool) :
      (f eps delta ⟨(0, 0), hZero eps delta⟩ : E) = m :=
    (hkeep0 eps delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((herCenter 0 delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have hCenterIff (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (x : P2) = (0, 0) ↔ (f eps delta x : E) = m := by
    constructor
    · intro hx
      exact (congrArg (fun z : signedTubeQuarter eps delta => (f eps delta z : E))
        (show x = ⟨(0, 0), hZero eps delta⟩ from Subtype.ext hx)).trans (hCenter eps delta)
    · intro hx
      exact congrArg Subtype.val ((f eps delta).injective
        (Subtype.ext (hx.trans (hCenter eps delta).symm)))
  have hoverlap (u v : Bool × Bool) (x : signedTubeQuarter u.1 u.2) :
      (x : P2) ∈ signedTubeQuarter v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ Q v.1 v.2 := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨eps', delta'⟩
    dsimp only at x ⊢
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        exact iff_of_true x.property (f eps delta x).property
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter eps (!delta) ↔
            (x : P2) ∈ signedTubeRadius 1 eps := by
          rw [← signedTube_quarter_inter_delta eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q eps (!delta) ↔
            (f eps delta x : E) ∈ rad 1 eps := by
          rw [← (hInter eps delta).1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hRad1 eps delta x).trans ht.symm)
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter (!eps) delta ↔
            (x : P2) ∈ signedTubeRadius 0 delta := by
          rw [← signedTube_quarter_inter_eps eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) delta ↔
            (f eps delta x : E) ∈ rad 0 delta := by
          rw [← (hInter eps delta).2.1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hRad0 eps delta x).trans ht.symm)
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hs : (x : P2) ∈ signedTubeQuarter (!eps) (!delta) ↔
            (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← signedTube_quarter_inter_opposite eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) (!delta) ↔
            (f eps delta x : E) = m := by
          rw [← mem_singleton_iff, ← (hInter eps delta).2.2]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((hCenterIff eps delta x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ signedTubeQuarter u.1 u.2) (hy : x ∈ signedTubeQuarter v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨eps', delta'⟩
    dsimp only at hx hy ⊢
    by_cases heps : eps = eps'
    · subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        rfl
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hr : x ∈ signedTubeRadius 1 eps :=
          (signedTube_quarter_inter_delta eps delta).subset ⟨hx, hy⟩
        exact (hkeep1 eps delta ⟨x, hr⟩).trans (hkeep1 eps (!delta) ⟨x, hr⟩).symm
    · have hn : eps' = !eps := Bool.eq_not_of_ne (Ne.symm heps)
      subst eps'
      by_cases hdelta : delta = delta'
      · subst delta'
        have hr : x ∈ signedTubeRadius 0 delta :=
          (signedTube_quarter_inter_eps eps delta).subset ⟨hx, hy⟩
        exact (hkeep0 eps delta ⟨x, hr⟩).trans (hkeep0 (!eps) delta ⟨x, hr⟩).symm
      · have hn : delta' = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst delta'
        have hz : x = (0, 0) :=
          (signedTube_quarter_inter_opposite eps delta).subset ⟨hx, hy⟩
        exact ((hCenterIff eps delta ⟨x, hx⟩).mp hz).trans
          ((hCenterIff (!eps) (!delta) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, hGkeep⟩ := Homeomorph.exists_iUnion_finitePL
    (fun u : Bool × Bool => signedTubeQuarter u.1 u.2)
    (fun u : Bool × Bool => Q u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) hoverlap hagree
  have hSource : (⋃ u : Bool × Bool, signedTubeQuarter u.1 u.2) = signedTubeDiamond := by
    ext x
    simp only [signedTubeDiamond, mem_iUnion, Prod.exists]
  have hTarget : (⋃ u : Bool × Bool, Q u.1 u.2) = target := by
    calc
      (⋃ u : Bool × Bool, Q u.1 u.2) = ⋃ eps, ⋃ delta, Q eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = target := hcover
  let G' : signedTubeDiamond ≃ₜ target :=
    (Homeomorph.setCongr hSource.symm).trans (G.trans (Homeomorph.setCongr hTarget))
  have hG' : G'.IsFinitePL := hG.setCongr hSource hTarget
  have hKeep (eps delta : Bool) (x : signedTubeQuarter eps delta) :
      (G' ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
        f eps delta x := hGkeep (eps, delta) x
  have hQtarget (eps delta : Bool) : Q eps delta ⊆ target := by
    intro z hz
    exact hcover.subset (mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hz⟩⟩)
  have hRtarget (i : Fin 2) (sign : Bool) : rad i sign ⊆ target := by
    fin_cases i
    · exact fun z hz => hQtarget false sign (hTgt0 false sign hz)
    · exact fun z hz => hQtarget sign false (hTgt1 sign false hz)
  have hKeepRadius (i : Fin 2) (sign : Bool) (x : signedTubeRadius i sign) :
      (G' ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = er i sign x := by
    fin_cases i
    · exact (hKeep false sign ⟨x, hSrc0 false sign x.property⟩).trans (hkeep0 false sign x)
    · exact (hKeep sign false ⟨x, hSrc1 sign false x.property⟩).trans (hkeep1 sign false x)
  refine ⟨G', hG', f, er, hf, her, hKeep, hKeepRadius, ?_, ?_, herCenter, herEnd, houter⟩
  · intro eps delta x
    exact G'.mem_subset_iff_of_extension (f eps delta)
      (fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
      (hQtarget eps delta) (fun z => Subtype.ext (hKeep eps delta z)) x
  · intro i sign x
    exact G'.mem_subset_iff_of_extension (er i sign) (signedTubeRadius_subset_diamond i sign)
      (hRtarget i sign) (fun z => Subtype.ext (hKeepRadius i sign z)) x

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondReflection
section
set_option maxHeartbeats 1200000
/-!
# Sign reflection of a prescribed diamond map

The explicit coordinate reflection changes the quarter labels while
retaining the already constructed foot map as the same composed function.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

def signedTubeReindex (keep sign : Bool) : Bool := if keep then sign else !sign

@[simp] theorem signedTubeReindex_involutive (keep sign : Bool) :
    signedTubeReindex keep (signedTubeReindex keep sign) = sign := by
  cases keep <;> cases sign <;> rfl

noncomputable def signedTubeReflection (eta : Fin 2 → Bool) : P2 ≃L[ℝ] P2 :=
  ((LinearEquiv.smulOfNeZero ℝ ℝ (if eta 0 then 1 else -1)
      (by split <;> norm_num)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (if eta 1 then 1 else -1)
      (by split <;> norm_num))).toContinuousLinearEquiv

theorem signedTubeReflection_apply (eta : Fin 2 → Bool) (x : P2) :
    signedTubeReflection eta x =
      ((if eta 0 then 1 else -1) * x.1, (if eta 1 then 1 else -1) * x.2) := rfl

@[simp] theorem signedTubeReflection_zero (eta : Fin 2 → Bool) :
    signedTubeReflection eta (0, 0) = (0, 0) := by
  simp [signedTubeReflection_apply]

@[simp] theorem signedTubeReflection_corner (eta : Fin 2 → Bool) (i : Fin 2)
    (sign : Bool) :
    signedTubeReflection eta (signedTubeCorner i sign) =
      signedTubeCorner i (signedTubeReindex (eta i.rev) sign) := by
  fin_cases i <;> cases h0 : eta 0 <;> cases h1 : eta 1 <;> cases sign <;>
    norm_num [signedTubeReflection_apply, signedTubeCorner, signedTubeReindex,
      Fin.rev, Fin.last, h0, h1]

theorem signedTubeReflection_involutive (eta : Fin 2 → Bool) (x : P2) :
    signedTubeReflection eta (signedTubeReflection eta x) = x := by
  cases h0 : eta 0 <;> cases h1 : eta 1 <;>
    simp [signedTubeReflection_apply, h0, h1]

theorem signedTubeReflection_radius (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) :
    signedTubeReflection eta '' signedTubeRadius i sign =
      signedTubeRadius i (signedTubeReindex (eta i.rev) sign) := by
  have h := image_segment ℝ ((signedTubeReflection eta).toLinearMap.toAffineMap) (0, 0)
    (signedTubeCorner i sign)
  change signedTubeReflection eta '' segment ℝ (0, 0) (signedTubeCorner i sign) =
    segment ℝ (signedTubeReflection eta (0, 0))
      (signedTubeReflection eta (signedTubeCorner i sign)) at h
  simpa only [signedTubeRadius, signedTubeReflection_zero, signedTubeReflection_corner] using h

theorem signedTubeReflection_quarter (eta : Fin 2 → Bool) (eps delta : Bool) :
    signedTubeReflection eta '' signedTubeQuarter eps delta =
      signedTubeQuarter (signedTubeReindex (eta 0) eps) (signedTubeReindex (eta 1) delta) := by
  rw [signedTubeQuarter, show (signedTubeReflection eta : P2 → P2) =
    (signedTubeReflection eta).toLinearMap from rfl,
    LinearMap.image_convexHull, ← range_comp]
  unfold signedTubeQuarter
  congr 1
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_def, signedTubeReflection_corner, Fin.rev, Fin.last]

theorem signedTubeReflection_mem_quarter (eta : Fin 2 → Bool) (eps delta : Bool) (x : P2) :
    signedTubeReflection eta x ∈
      signedTubeQuarter (signedTubeReindex (eta 0) eps) (signedTubeReindex (eta 1) delta) ↔
        x ∈ signedTubeQuarter eps delta := by
  rw [← signedTubeReflection_quarter]
  exact (signedTubeReflection eta).injective.mem_set_image

theorem signedTubeReflection_mem_radius (eta : Fin 2 → Bool) (i : Fin 2)
    (sign : Bool) (x : P2) :
    signedTubeReflection eta x ∈ signedTubeRadius i (signedTubeReindex (eta i.rev) sign) ↔
      x ∈ signedTubeRadius i sign := by
  rw [← signedTubeReflection_radius]
  exact (signedTubeReflection eta).injective.mem_set_image

theorem signedTubeReflection_mem_diamond (eta : Fin 2 → Bool) (x : P2) :
    x ∈ signedTubeDiamond ↔ signedTubeReflection eta x ∈ signedTubeDiamond := by
  have hf (x : P2) (hx : x ∈ signedTubeDiamond) :
      signedTubeReflection eta x ∈ signedTubeDiamond := by
    obtain ⟨eps, delta, hx⟩ := by simpa only [signedTubeDiamond, mem_iUnion] using hx
    exact mem_iUnion.mpr ⟨signedTubeReindex (eta 0) eps, mem_iUnion.mpr
      ⟨signedTubeReindex (eta 1) delta, (signedTubeReflection_mem_quarter eta eps delta x).mpr hx⟩⟩
  exact ⟨hf x, fun hx => by simpa only [signedTubeReflection_involutive] using hf _ hx⟩

noncomputable def signedTubeDiamondReflection (eta : Fin 2 → Bool) :
    signedTubeDiamond ≃ₜ signedTubeDiamond :=
  (signedTubeReflection eta).toHomeomorph.subtype (signedTubeReflection_mem_diamond eta)

theorem signedTubeDiamondReflection_isFinitePL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {G : signedTubeDiamond ≃ₜ s} (hG : G.IsFinitePL) (eta : Fin 2 → Bool) :
    (signedTubeDiamondReflection eta).IsFinitePL := by
  obtain ⟨f, ⟨K, hK, hspace, _⟩, _⟩ := hG
  exact ⟨signedTubeReflection eta, ⟨K, hK, hspace,
    K.affineOnFaces_affine (signedTubeReflection eta).toContinuousLinearMap.toContinuousAffineMap⟩,
      fun _ => rfl⟩

theorem signedTubeDiamondReflection_trans_isFinitePL
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {G : signedTubeDiamond ≃ₜ s} (hG : G.IsFinitePL) (eta : Fin 2 → Bool) :
    ((signedTubeDiamondReflection eta).trans G).IsFinitePL :=
  (signedTubeDiamondReflection_isFinitePL hG eta).trans hG

theorem signedTubeDiamondReflection_trans_quarter
    {E : Type*} [TopologicalSpace E] {s : Set E}
    (G : signedTubeDiamond ≃ₜ s) (Q : Bool → Bool → Set E)
    (hQ : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q eps delta)
    (eta : Fin 2 → Bool) (eps delta : Bool) (x : signedTubeDiamond) :
    (x : P2) ∈ signedTubeQuarter eps delta ↔
      ((signedTubeDiamondReflection eta).trans G x : E) ∈
        Q (signedTubeReindex (eta 0) eps) (signedTubeReindex (eta 1) delta) :=
  (signedTubeReflection_mem_quarter eta eps delta x).symm.trans
    (hQ _ _ (signedTubeDiamondReflection eta x))

theorem signedTubeDiamondReflection_trans_radius
    {E : Type*} [TopologicalSpace E] {s : Set E}
    (G : signedTubeDiamond ≃ₜ s) (rad : Fin 2 → Bool → Set E)
    (hRad : ∀ i sign (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign)
    (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) (x : signedTubeDiamond) :
    (x : P2) ∈ signedTubeRadius i sign ↔
      ((signedTubeDiamondReflection eta).trans G x : E) ∈
        rad i (signedTubeReindex (eta i.rev) sign) :=
  (signedTubeReflection_mem_radius eta i sign x).symm.trans
    (hRad _ _ (signedTubeDiamondReflection eta x))

theorem signedTubeDiamondReflection_trans_apply
    {E : Type*} [TopologicalSpace E] {s : Set E}
    (G : signedTubeDiamond ≃ₜ s) (eta : Fin 2 → Bool) (x : signedTubeDiamond) :
    (signedTubeDiamondReflection eta).trans G x =
      G ⟨signedTubeReflection eta x, (signedTubeReflection_mem_diamond eta x).mp x.property⟩ := rfl

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedCoordinateSectors
section
set_option maxHeartbeats 1200000
/-!
# Exact incidences of two signed coordinate cuts

Coordinate reflections only relabel the four closed sectors. Adjacent
sectors meet on one signed coordinate face; opposite sectors meet on
the common axis. Their union is the original carrier.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn

def signedCoordinateCut (sign : Bool) (x : ℝ) : Prop := if sign then 0 ≤ x else x ≤ 0

def signedCoordinateSector {E : Type*} (D : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (eps delta : Bool) : Set E :=
  {z | z ∈ D ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z) ∧
    signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)}

def signedCoordinateFace {E : Type*} (D : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) : Set E :=
  {z | z ∈ D ∧ c i z = 0 ∧ signedCoordinateCut (signedTubeReindex (eta i.rev) sign) (c i.rev z)}

theorem signedCoordinateCut_opposite (keep sign : Bool) (x : ℝ) :
    signedCoordinateCut (signedTubeReindex keep sign) x ∧
      signedCoordinateCut (signedTubeReindex keep (!sign)) x ↔ x = 0 := by
  cases keep <;> cases sign <;>
    simp only [signedTubeReindex, signedCoordinateCut, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] <;>
    constructor
  all_goals intro h
  all_goals first
    | exact le_antisymm h.1 h.2
    | exact le_antisymm h.2 h.1
    | exact h ▸ ⟨le_rfl, le_rfl⟩

theorem signedCoordinateSector_incidence {E : Type*} (D : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool) (eps delta : Bool) :
    signedCoordinateSector D c eta eps delta ∩ signedCoordinateSector D c eta eps (!delta) =
      signedCoordinateFace D c eta 1 eps ∧
    signedCoordinateSector D c eta eps delta ∩ signedCoordinateSector D c eta (!eps) delta =
      signedCoordinateFace D c eta 0 delta ∧
    signedCoordinateSector D c eta eps delta ∩ signedCoordinateSector D c eta (!eps) (!delta) =
      {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} ∧
    signedCoordinateFace D c eta 0 delta ∩ signedCoordinateFace D c eta 1 eps =
      {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} := by
  have hz (sign : Bool) : signedCoordinateCut sign 0 := by cases sign <;> exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    have ho := signedCoordinateCut_opposite (eta 1) delta (c 1 z)
    change (z ∈ D ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z) ∧
        signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z) ∧
        signedCoordinateCut (signedTubeReindex (eta 1) (!delta)) (c 1 z)) ↔
      z ∈ D ∧ c 1 z = 0 ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z)
    tauto
  · ext z
    have ho := signedCoordinateCut_opposite (eta 0) eps (c 0 z)
    change (z ∈ D ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z) ∧
        signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ signedCoordinateCut (signedTubeReindex (eta 0) (!eps)) (c 0 z) ∧
        signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)) ↔
      z ∈ D ∧ c 0 z = 0 ∧ signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)
    tauto
  · ext z
    have h0 := signedCoordinateCut_opposite (eta 0) eps (c 0 z)
    have h1 := signedCoordinateCut_opposite (eta 1) delta (c 1 z)
    simp only [signedCoordinateSector, mem_inter_iff, mem_setOf_eq]
    tauto
  · ext z
    change ((z ∈ D ∧ c 0 z = 0 ∧ signedCoordinateCut (signedTubeReindex (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ c 1 z = 0 ∧ signedCoordinateCut (signedTubeReindex (eta 0) eps) (c 0 z))) ↔
      z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, h.2.2.1⟩
    · rintro ⟨hd, h0, h1⟩
      exact ⟨⟨hd, h0, h1 ▸ hz _⟩, hd, h1, h0 ▸ hz _⟩

theorem signedCoordinateSector_cover {E : Type*} (D : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool) :
    (⋃ eps, ⋃ delta, signedCoordinateSector D c eta eps delta) = D := by
  classical
  ext z
  constructor
  · rintro ⟨_, ⟨eps, rfl⟩, _, ⟨delta, rfl⟩, hz⟩
    exact hz.1
  · intro hz
    have hsign (i : Fin 2) : ∃ sign : Bool, signedCoordinateCut sign (c i z) := by
      by_cases h : 0 ≤ c i z
      · exact ⟨true, h⟩
      · exact ⟨false, (lt_of_not_ge h).le⟩
    obtain ⟨eps, heps⟩ := hsign 0
    obtain ⟨delta, hdelta⟩ := hsign 1
    refine mem_iUnion.mpr ⟨signedTubeReindex (eta 0) eps,
      mem_iUnion.mpr ⟨signedTubeReindex (eta 1) delta, hz, ?_, ?_⟩⟩
    · simpa only [signedTubeReindex_involutive] using heps
    · simpa only [signedTubeReindex_involutive] using hdelta

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcJointRestrictions
section
set_option maxHeartbeats 1200000
/-!
# Whole marked restrictions of the original joint map

The actual once-chosen quarter and radius maps are surjective onto their
literal targets. Their retained pointwise restrictions give complete
preimage equations for the joint map, including every shared boundary.
These are the maps needed for the shared half-faces in Dehn039d,
signed-tube B.5, Hudson pp. 15--19, 58--63.
-/

set_option autoImplicit false

open Set Metric Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- Construct the same joint map with whole-quarter and whole-radius
preimages and the original marked corner values. Every restriction is
the actual finite PL map constructed from the original geometric inputs. -/
theorem exists_original_signed_tube_joint_restrictions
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
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.barycentricDualBlock s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).barycentricDualBlock s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      ∃ G : signedTubeDiamond ≃ₜ J.space, G.IsFinitePL ∧
        (p : E) ∈ s ∧
        (∀ eps delta (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q eps delta) ∧
        (∀ i sign (x : signedTubeDiamond),
          (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign) ∧
        (∀ i (x : signedTubeDiamond), (x : P2) ∈ signedTubeSheet i ↔ (G x : E) ∈ I i) ∧
        (G ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = m ∧
        (∀ i sign,
          (G ⟨signedTubeCorner i sign,
            signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E) = a i sign) ∧
        (∀ eps delta, ∃ quarter : signedTubeQuarter eps delta ≃ₜ Q eps delta,
          quarter.IsFinitePL ∧ ∀ x : signedTubeQuarter eps delta,
            (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) = quarter x) ∧
        (∀ i sign, ∃ radius : signedTubeRadius i sign ≃ₜ rad i sign,
          radius.IsFinitePL ∧ ∀ x : signedTubeRadius i sign,
            (G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ : E) = radius x) ∧
        J.space = ((M reg).barycentricDualBlock s).space ∧
        Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
        (∀ v ∈ s, J.space ⊆ ((K.barycentricDualBlock {v}).link v).space) ∧
        (∀ i sign, a i sign ≠ m) ∧
        (∀ eps delta : Bool,
          let U := rad 0 delta ∪ rad 1 eps
          let O := Q eps delta ∩ q
          IsFinitePLBallPair P2 (Q eps delta) (O ∪ U) ∧
          IsFinitePLBallPair ℝ U {a 0 delta, a 1 eps} ∧
          IsFinitePLBallPair ℝ O {a 0 delta, a 1 eps} ∧
          U ∩ O = {a 0 delta, a 1 eps} ∧
          Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
          Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
          rad 0 delta ∩ rad 1 eps = {m}) ∧
        ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
          (∀ i : Fin 2,
            if eta i then
              B v (g (a i.rev false)) i.castSucc < 0 ∧
                0 < B v (g (a i.rev true)) i.castSucc
            else
              0 < B v (g (a i.rev false)) i.castSucc ∧
                B v (g (a i.rev true)) i.castSucc < 0) ∧
          ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
            ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
              if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.barycentricDualBlock s
  let m := s.centroid ℝ id
  obtain ⟨p, T, G, hG, _, _, hSheets, hCenter, hRad0, hRad1, hps,
    quarter, radius, hQuarter, hRadius, hKeepQuarter, hKeepRadius, hRadiusCenter, hRadiusEnd,
    hJreg, hmiss, hJarc, hlinks, hANe, hQuarterGeometry, hchange⟩ :=
    exists_original_signed_tube_joint_boundary_maps
      hAC hAR hAF S K F hF H hH g hg hgPL M hMK hfull reg fr arc sheet
      hreg hfr harc hsheet B hB s hs hcard
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧
      (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
      if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  have hRadSubset (i : Fin 2) (sign : Bool) : rad i sign ⊆ J.space := by
    fin_cases i
    · intro z hz
      exact ((hRad0 false sign).symm.subset hz).1.1
    · intro z hz
      exact ((hRad1 sign false).symm.subset hz).1.1
  have hWholeQuarter (eps delta : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeQuarter eps delta ↔ (G x : E) ∈ Q eps delta :=
    G.mem_subset_iff_of_extension (quarter eps delta)
      (fun _ hx => mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, hx⟩⟩)
      (fun _ hz => hz.1)
      (fun z => Subtype.ext (hKeepQuarter eps delta z)) x
  have hWholeRadius (i : Fin 2) (sign : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ rad i sign :=
    G.mem_subset_iff_of_extension (radius i sign) (signedTubeRadius_subset_diamond i sign)
      (hRadSubset i sign) (fun z => Subtype.ext (hKeepRadius i sign z)) x
  refine ⟨p, T, G, hG, hps, hWholeQuarter, hWholeRadius, hSheets, hCenter, ?_, ?_, ?_,
    hJreg, hmiss, hJarc, hlinks, hANe, hQuarterGeometry, hchange⟩
  · intro i sign
    exact (hKeepRadius i sign ⟨signedTubeCorner i sign, right_mem_segment ℝ _ _⟩).trans
      ((hRadiusEnd i sign ⟨signedTubeCorner i sign, right_mem_segment ℝ _ _⟩).mpr rfl)
  · intro eps delta
    exact ⟨quarter eps delta, hQuarter eps delta, hKeepQuarter eps delta⟩
  · intro i sign
    exact ⟨radius i sign, hRadius i sign, hKeepRadius i sign⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondRadiusMaps
section
set_option maxHeartbeats 1200000
/-!
# Exact restrictions of one prescribed diamond map to its radii

Restriction uses the existing map itself and retains its whole parameter;
no new marked interval chart is chosen.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem exists_signed_diamond_radius_restriction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s r : Set E} (G : signedTubeDiamond ≃ₜ s) (hG : G.IsFinitePL)
    (i : Fin 2) (sign : Bool) (hr : r ⊆ s)
    (hmem : ∀ x : signedTubeDiamond,
      (x : ℝ × ℝ) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ r) :
    ∃ e : signedTubeRadius i sign ≃ₜ r, e.IsFinitePL ∧
      ∀ x, (e x : E) = G ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩ := by
  let e := G.restrictSubsets (signedTubeRadius_subset_diamond i sign) hr hmem
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := signedTube_radius_ball i sign
  exact ⟨e, hG.restrictSubsets (signedTubeRadius_subset_diamond i sign) hr hmem K hK hKs,
    fun _ => rfl⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedDiamondCoordinateRadii
section
set_option maxHeartbeats 1200000
/-!
# Coordinate radii of a retained diamond map

Exact quarter preimages determine exact radius preimages. Reflecting
the same map aligns it with an incident coordinate chart and preserves
its center and its explicitly reindexed corner values.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem signedDiamond_reflection_coordinate_quarters
    {E : Type*} [TopologicalSpace E] (J : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (G : signedTubeDiamond ≃ₜ J)
    (hQ : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector J c eta eps delta)
    (eps delta : Bool) (x : signedTubeDiamond) :
    (x : P2) ∈ signedTubeQuarter eps delta ↔
      ((signedTubeDiamondReflection eta).trans G x : E) ∈
        signedCoordinateSector J c (fun _ => true) eps delta := by
  have h := signedTubeDiamondReflection_trans_quarter G
    (signedCoordinateSector J c eta) hQ eta eps delta x
  simp only [signedCoordinateSector] at h ⊢
  simp only [signedTubeReindex_involutive] at h
  simpa only [signedTubeReindex, ↓reduceIte] using h

theorem signedDiamond_coordinate_radius_iff
    {E : Type*} [TopologicalSpace E] (J : Set E) (c : Fin 2 → E → ℝ)
    (G : signedTubeDiamond ≃ₜ J)
    (hQ : ∀ eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G x : E) ∈ signedCoordinateSector J c (fun _ => true) eps delta)
    (i : Fin 2) (sign : Bool) (x : signedTubeDiamond) :
    (x : P2) ∈ signedTubeRadius i sign ↔
      (G x : E) ∈ signedCoordinateFace J c (fun _ => true) i sign := by
  fin_cases i
  · change (x : P2) ∈ signedTubeRadius 0 sign ↔
      (G x : E) ∈ signedCoordinateFace J c (fun _ => true) 0 sign
    rw [← signedTube_quarter_inter_eps false sign]
    change ((x : P2) ∈ signedTubeQuarter false sign ∧
      (x : P2) ∈ signedTubeQuarter (!false) sign) ↔ _
    rw [hQ, hQ]
    exact Set.ext_iff.mp (signedCoordinateSector_incidence J c (fun _ => true) false sign).2.1 (G x)
  · change (x : P2) ∈ signedTubeRadius 1 sign ↔
      (G x : E) ∈ signedCoordinateFace J c (fun _ => true) 1 sign
    rw [← signedTube_quarter_inter_delta sign false]
    change ((x : P2) ∈ signedTubeQuarter sign false ∧
      (x : P2) ∈ signedTubeQuarter sign (!false)) ↔ _
    rw [hQ, hQ]
    exact Set.ext_iff.mp (signedCoordinateSector_incidence J c (fun _ => true) sign false).1 (G x)

theorem isFinitePLBallPair_signed_diamond_radius_image
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J r : Set E} (G : signedTubeDiamond ≃ₜ J) (hG : G.IsFinitePL)
    (i : Fin 2) (sign : Bool) (hr : r ⊆ J)
    (hmem : ∀ x : signedTubeDiamond,
      (x : P2) ∈ signedTubeRadius i sign ↔ (G x : E) ∈ r) :
    IsFinitePLBallPair ℝ r
      {(G ⟨(0, 0), signedTubeRadius_subset_diamond i sign (left_mem_segment ℝ _ _)⟩ : E),
        (G ⟨signedTubeCorner i sign,
          signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E)} := by
  obtain ⟨f, hf, hval⟩ := hG
  have hfi : InjOn f signedTubeDiamond := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (G.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' signedTubeRadius i sign = r := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hval ⟨x, signedTubeRadius_subset_diamond i sign hx⟩]
      exact (hmem _).mp hx
    · intro hy
      let x := G.symm ⟨y, hr hy⟩
      have hGx : (G x : E) = y := congrArg Subtype.val (G.apply_symm_apply _)
      exact ⟨x, (hmem x).mpr (hGx.symm ▸ hy), (hval x).symm.trans hGx⟩
  have hball := (signedTube_radius_ball i sign).image_of_subset hf
    (signedTubeRadius_subset_diamond i sign) hfi
  rw [himage, image_pair] at hball
  rw [← hval ⟨(0, 0), signedTubeRadius_subset_diamond i sign (left_mem_segment ℝ _ _)⟩,
    ← hval ⟨signedTubeCorner i sign,
      signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩] at hball
  exact hball

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedHalfFaceMaps
section
set_option maxHeartbeats 1200000
/-!
# A half-face map preserving its axis and both end radii

Extend the two prescribed radius maps across the outer boundary interval,
paste with the prescribed axis, and extend the resulting complete boundary
map across the disk. No complete boundary homeomorphism is supplied.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem exists_signed_half_face_map
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s axis outer : Set X} {t Axis Outer : Set Y}
    (d : Bool → Set X) (D : Bool → Set Y) (a c : Bool → X) (A C : Bool → Y)
    (hs : IsFinitePLBallPair (ℝ × ℝ) s (axis ∪ outer))
    (ht : IsFinitePLBallPair (ℝ × ℝ) t (Axis ∪ Outer))
    (haxis : IsFinitePLBallPair ℝ axis {a false, a true})
    (hAxis : IsFinitePLBallPair ℝ Axis {A false, A true})
    (houter : IsFinitePLBallPair ℝ outer {a false, a true})
    (hOuter : IsFinitePLBallPair ℝ Outer {A false, A true})
    (hinter : axis ∩ outer = {a false, a true})
    (hInter : Axis ∩ Outer = {A false, A true})
    (hd : ∀ i, IsFinitePLBallPair ℝ (d i) {a i, c i})
    (hD : ∀ i, IsFinitePLBallPair ℝ (D i) {A i, C i})
    (hdo : ∀ i, d i ⊆ outer) (hDO : ∀ i, D i ⊆ Outer)
    (ha : a false ≠ a true) (hA : A false ≠ A true)
    (hac : ∀ i, a i ≠ c i) (hAC : ∀ i, A i ≠ C i)
    (hdis : Disjoint (d false) (d true)) (hDis : Disjoint (D false) (D true))
    (z : axis ≃ₜ Axis) (hz : z.IsFinitePL)
    (hza : ∀ i, (z ⟨a i, haxis.1 (by cases i <;> simp)⟩ : Y) = A i)
    (e : ∀ i, d i ≃ₜ D i) (he : ∀ i, (e i).IsFinitePL)
    (hea : ∀ i, (e i ⟨a i, (hd i).1 (Or.inl rfl)⟩ : Y) = A i)
    (hec : ∀ i, (e i ⟨c i, (hd i).1 (Or.inr rfl)⟩ : Y) = C i) :
    ∃ H : s ≃ₜ t, H.IsFinitePL ∧
      (∀ x : axis, (H ⟨x, hs.1 (Or.inl x.property)⟩ : Y) = z x) ∧
      (∀ i (x : d i),
        (H ⟨x, hs.1 (Or.inr (hdo i x.property))⟩ : Y) = e i x) ∧
      (∀ x : s, (x : X) ∈ axis ↔ (H x : Y) ∈ Axis) ∧
      (∀ x : s, (x : X) ∈ outer ↔ (H x : Y) ∈ Outer) ∧
      ∀ i (x : s), (x : X) ∈ d i ↔ (H x : Y) ∈ D i := by
  obtain ⟨o, ho, hkeep, hpieces, hoa⟩ :=
    houter.exists_extension_of_disjoint_end_intervals d D a c A C hOuter hd hD
      hdo hDO ha hA hac hAC hdis hDis e he hea hec
  have hziff (i : Bool) (x : axis) : (z x : Y) = A i ↔ (x : X) = a i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (z.injective (Subtype.ext (hx.trans (hza i).symm)))
    · intro hx
      have hxeq : x = ⟨a i, haxis.1 (by cases i <;> simp)⟩ := Subtype.ext hx
      simpa only [hxeq] using hza i
  have hoiff (i : Bool) (x : outer) : (o x : Y) = A i ↔ (x : X) = a i := by
    constructor
    · intro hx
      exact congrArg Subtype.val (o.injective (Subtype.ext (hx.trans (hoa i).symm)))
    · intro hx
      have hxeq : x = ⟨a i, hdo i ((hd i).1 (Or.inl rfl))⟩ := Subtype.ext hx
      simpa only [hxeq] using hoa i
  have hoverlap (x : axis) : (x : X) ∈ outer ↔ (z x : Y) ∈ Outer := by
    have hx : (x : X) ∈ outer ↔ (x : X) ∈ ({a false, a true} : Set X) := by
      rw [← hinter]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (z x : Y) ∈ Outer ↔ (z x : Y) ∈ ({A false, A true} : Set Y) := by
      rw [← hInter]
      simp only [mem_inter_iff, (z x).property, true_and]
    rw [hx, hy]
    simp only [mem_insert_iff, mem_singleton_iff, hziff]
  have hagree (x : X) (hx : x ∈ axis) (hy : x ∈ outer) :
      (z ⟨x, hx⟩ : Y) = o ⟨x, hy⟩ := by
    rcases hinter.subset ⟨hx, hy⟩ with hxa | hxa
    · exact ((hziff false ⟨x, hx⟩).mpr hxa).trans ((hoiff false ⟨x, hy⟩).mpr hxa).symm
    · exact ((hziff true ⟨x, hx⟩).mpr hxa).trans ((hoiff true ⟨x, hy⟩).mpr hxa).symm
  obtain ⟨b, hb, hbaxis, hbouter⟩ := Homeomorph.exists_union_finitePL z o hz ho hoverlap hagree
  obtain ⟨H, hH, hHb, _⟩ := hs.exists_extension ht b hb
  have hHaxis (x : axis) : (H ⟨x, hs.1 (Or.inl x.property)⟩ : Y) = z x :=
    (congrArg (fun y : t => (y : Y)) (hHb ⟨x, Or.inl x.property⟩)).trans (hbaxis x)
  have hHouter (x : outer) : (H ⟨x, hs.1 (Or.inr x.property)⟩ : Y) = o x :=
    (congrArg (fun y : t => (y : Y)) (hHb ⟨x, Or.inr x.property⟩)).trans (hbouter x)
  have hHradius (i : Bool) (x : d i) :
      (H ⟨x, hs.1 (Or.inr (hdo i x.property))⟩ : Y) = e i x :=
    (hHouter ⟨x, hdo i x.property⟩).trans (congrArg (fun y : Outer => (y : Y)) (hkeep i x))
  exact ⟨H, hH, hHaxis, hHradius,
    H.mem_subset_iff_of_extension z (fun _ hx => hs.1 (Or.inl hx))
      (fun _ hx => ht.1 (Or.inl hx)) (fun x => Subtype.ext (hHaxis x)),
    H.mem_subset_iff_of_extension o (fun _ hx => hs.1 (Or.inr hx))
      (fun _ hx => ht.1 (Or.inr hx)) (fun x => Subtype.ext (hHouter x)),
    fun i => H.mem_subset_iff_of_extension (e i)
      (fun _ hx => hs.1 (Or.inr (hdo i hx)))
      (fun _ hx => ht.1 (Or.inr (hDO i hx))) (fun x => Subtype.ext (hHradius i x))⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedRadiusPrism
section
set_option maxHeartbeats 1200000
/-!
# The literal radius-times-time source half-face

The source radius keeps its original diamond coordinate. Its product
with the actual time interval is a disk whose axis and end-face
projections are finite PL and retain every coordinate exactly.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

def signedTubePrismAxis (α β : ℝ) : Set (P2 × ℝ) := {(0, 0)} ×ˢ Icc α β

def signedTubePrismOuter (i : Fin 2) (sign : Bool) (α β : ℝ) : Set (P2 × ℝ) :=
  ({signedTubeCorner i sign} ×ˢ Icc α β) ∪ (signedTubeRadius i sign ×ˢ {α, β})

theorem signedTubePrism_axis_ball (α β : ℝ) (hαβ : α < β) :
    IsFinitePLBallPair ℝ (signedTubePrismAxis α β) {((0, 0), α), ((0, 0), β)} := by
  let f : ℝ →ᴬ[ℝ] P2 × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (0, 0)).prod (ContinuousAffineMap.id ℝ ℝ)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have h := (isFinitePLBallPair_Icc hαβ).affine_image f hf.injOn
  change IsFinitePLBallPair ℝ ((fun t : ℝ => ((0, 0), t)) '' Icc α β)
    ((fun t : ℝ => ((0, 0), t)) '' {α, β}) at h
  simpa only [signedTubePrismAxis, singleton_prod, image_pair] using h

theorem signedTubePrism_end_ball (i : Fin 2) (sign : Bool) (t : ℝ) :
    IsFinitePLBallPair ℝ (signedTubeRadius i sign ×ˢ {t})
      {((0, 0), t), (signedTubeCorner i sign, t)} := by
  have h := (signedTube_radius_ball i sign).prod_singleton t
  have heq : ({(0, 0), signedTubeCorner i sign} : Set P2) ×ˢ {t} =
      {((0, 0), t), (signedTubeCorner i sign, t)} := by
    ext x
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, Prod.ext_iff]
    tauto
  rwa [heq] at h

theorem signedTubePrism_boundary (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β) :
    IsFinitePLBallPair P2 (signedTubeRadius i sign ×ˢ Icc α β)
      (signedTubePrismAxis α β ∪ signedTubePrismOuter i sign α β) ∧
    IsFinitePLBallPair ℝ (signedTubePrismOuter i sign α β)
      {((0, 0), α), ((0, 0), β)} ∧
    signedTubePrismAxis α β ∩ signedTubePrismOuter i sign α β =
      {((0, 0), α), ((0, 0), β)} := by
  let r := signedTubeRadius i sign
  let c := signedTubeCorner i sign
  let axis := signedTubePrismAxis α β
  let outer := signedTubePrismOuter i sign α β
  have hz : (0, 0) ∈ r := left_mem_segment ℝ _ _
  have hc : c ≠ (0, 0) := signedTube_corner_ne_center i sign
  have hcover : axis ∪ outer =
      (({(0, 0), c} : Set P2) ×ˢ Icc α β) ∪ (r ×ˢ {α, β}) := by
    ext x
    simp only [axis, outer, signedTubePrismAxis, signedTubePrismOuter,
      mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  have hball : IsFinitePLBallPair P2 (r ×ˢ Icc α β) (axis ∪ outer) := by
    rw [hcover]
    exact (signedTube_radius_ball i sign).prod (isFinitePLBallPair_Icc hαβ)
  have hinter : axis ∩ outer = {((0, 0), α), ((0, 0), β)} := by
    ext x
    constructor
    · rintro ⟨hxA, hxO | hxO⟩
      · exact False.elim (hc (hxO.1.symm.trans hxA.1))
      · rcases hxO.2 with hα | hβ
        · exact Or.inl (Prod.ext hxA.1 hα)
        · exact Or.inr (Prod.ext hxA.1 hβ)
    · rintro (rfl | rfl)
      · exact ⟨⟨rfl, le_rfl, hαβ.le⟩, Or.inr ⟨hz, Or.inl rfl⟩⟩
      · exact ⟨⟨rfl, hαβ.le, le_rfl⟩, Or.inr ⟨hz, Or.inr rfl⟩⟩
  have hne : (((0, 0) : P2), α) ≠ ((0, 0), β) := fun h => hαβ.ne (congrArg Prod.snd h)
  obtain ⟨W, hW, hAW, hIW⟩ := hball.exists_boundary_arc_complement
    (signedTubePrism_axis_ball α β hαβ) subset_union_left hne
  have hWO : W = outer := by
    ext x
    have hu := Set.ext_iff.mp hAW x
    have hi := Set.ext_iff.mp hIW x
    have hj := Set.ext_iff.mp hinter x
    change (x ∈ axis ∨ x ∈ W) ↔ (x ∈ axis ∨ x ∈ outer) at hu
    change (x ∈ axis ∧ x ∈ W) ↔ x ∈ ({((0, 0), α), ((0, 0), β)} : Set (P2 × ℝ)) at hi
    change (x ∈ axis ∧ x ∈ outer) ↔ x ∈ ({((0, 0), α), ((0, 0), β)} : Set (P2 × ℝ)) at hj
    by_cases hx : x ∈ axis
    · exact ⟨fun h => (hj.mpr (hi.mp ⟨hx, h⟩)).2,
        fun h => (hi.mpr (hj.mp ⟨hx, h⟩)).2⟩
    · exact ⟨fun h => (hu.mp (Or.inr h)).resolve_left hx,
        fun h => (hu.mpr (Or.inr h)).resolve_left hx⟩
  refine ⟨hball, ?_, hinter⟩
  simpa only [hWO] using hW

noncomputable def signedTubePrismEndProjection (i : Fin 2) (sign : Bool) (t : ℝ) :
    ↥(signedTubeRadius i sign ×ˢ {t}) ≃ₜ signedTubeRadius i sign :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.prodUnique _ _)

noncomputable def signedTubePrismAxisProjection (α β : ℝ) :
    signedTubePrismAxis α β ≃ₜ Icc α β :=
  (Homeomorph.Set.prod _ _).trans (Homeomorph.uniqueProd _ _)

theorem signedTubePrismEndProjection_isFinitePL (i : Fin 2) (sign : Bool) (t : ℝ) :
    (signedTubePrismEndProjection i sign t).IsFinitePL := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := signedTubePrism_end_ball i sign t
  exact ⟨Prod.fst, ⟨K, hK, hKs,
    K.affineOnFaces_affine (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap⟩, fun _ => rfl⟩

theorem signedTubePrismAxisProjection_isFinitePL (α β : ℝ) (hαβ : α < β) :
    (signedTubePrismAxisProjection α β).IsFinitePL := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := signedTubePrism_axis_ball α β hαβ
  exact ⟨Prod.snd, ⟨K, hK, hKs,
    K.affineOnFaces_affine (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap⟩, fun _ => rfl⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedRadiusPrismMaps
section
set_option maxHeartbeats 1200000
/-!
# Extending the literal radius prism with prescribed end maps

The source is the original diamond radius times the original time
interval. All axis values and both end-radius maps survive unchanged.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

local notation "P2" => (ℝ × ℝ)

theorem exists_signed_radius_prism_map
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β)
    {F Axis Outer : Set E} (D : Bool → Set E) (A C : Bool → E)
    (hF : IsFinitePLBallPair P2 F (Axis ∪ Outer))
    (hAxis : IsFinitePLBallPair ℝ Axis {A false, A true})
    (hOuter : IsFinitePLBallPair ℝ Outer {A false, A true})
    (hInter : Axis ∩ Outer = {A false, A true})
    (hD : ∀ j, IsFinitePLBallPair ℝ (D j) {A j, C j})
    (hDO : ∀ j, D j ⊆ Outer)
    (hA : A false ≠ A true) (hAC : ∀ j, A j ≠ C j)
    (hDis : Disjoint (D false) (D true))
    (z : Icc α β ≃ₜ Axis) (hz : z.IsFinitePL)
    (hz0 : (z ⟨α, le_rfl, hαβ.le⟩ : E) = A false)
    (hz1 : (z ⟨β, hαβ.le, le_rfl⟩ : E) = A true)
    (e : ∀ j, signedTubeRadius i sign ≃ₜ D j)
    (he : ∀ j, (e j).IsFinitePL)
    (hea : ∀ j, (e j ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = A j)
    (hec : ∀ j, (e j ⟨signedTubeCorner i sign, right_mem_segment ℝ _ _⟩ : E) = C j) :
    ∃ H : ↥(signedTubeRadius i sign ×ˢ Icc α β) ≃ₜ F, H.IsFinitePL ∧
      (∀ t : Icc α β,
        (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) ∧
      (∀ j (x : signedTubeRadius i sign),
        (H ⟨(x, if j then β else α), x.property,
          by cases j <;> simp [hαβ.le]⟩ : E) = e j x) ∧
      (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc α β),
        (x : P2 × ℝ) ∈ signedTubePrismAxis α β ↔ (H x : E) ∈ Axis) ∧
      (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc α β),
        (x : P2 × ℝ) ∈ signedTubePrismOuter i sign α β ↔ (H x : E) ∈ Outer) ∧
      ∀ j (x : ↥(signedTubeRadius i sign ×ˢ Icc α β)),
        (x : P2 × ℝ) ∈ signedTubeRadius i sign ×ˢ {if j then β else α} ↔
        (H x : E) ∈ D j := by
  let r := signedTubeRadius i sign
  let corner := signedTubeCorner i sign
  let time := fun j : Bool => if j then β else α
  let d := fun j : Bool => r ×ˢ {time j}
  let a := fun j : Bool => (((0, 0) : P2), time j)
  let c := fun j : Bool => (corner, time j)
  have htime (j : Bool) : time j ∈ Icc α β := by
    cases j <;> simp [time, hαβ.le]
  have hd (j : Bool) : IsFinitePLBallPair ℝ (d j) {a j, c j} :=
    signedTubePrism_end_ball i sign (time j)
  have hdo (j : Bool) : d j ⊆ signedTubePrismOuter i sign α β := by
    rintro x ⟨hx, ht⟩
    refine Or.inr ⟨hx, ?_⟩
    cases j
    · exact Or.inl ht
    · exact Or.inr ht
  have ha : a false ≠ a true := fun h => hαβ.ne (congrArg Prod.snd h)
  have hac (j : Bool) : a j ≠ c j := fun h =>
    signedTube_corner_ne_center i sign (congrArg Prod.fst h).symm
  have hdis : Disjoint (d false) (d true) := disjoint_left.mpr
    (fun x hx hy => hαβ.ne (hx.2.symm.trans hy.2))
  let z' := (signedTubePrismAxisProjection α β).trans z
  let e' := fun j : Bool => (signedTubePrismEndProjection i sign (time j)).trans (e j)
  have hz' : z'.IsFinitePL := (signedTubePrismAxisProjection_isFinitePL α β hαβ).trans hz
  have he' (j : Bool) : (e' j).IsFinitePL :=
    (signedTubePrismEndProjection_isFinitePL i sign (time j)).trans (he j)
  have haxis : IsFinitePLBallPair ℝ (signedTubePrismAxis α β) {a false, a true} :=
    signedTubePrism_axis_ball α β hαβ
  have hza (j : Bool) : (z' ⟨a j, haxis.1 (by cases j <;> simp)⟩ : E) = A j := by
    cases j
    · exact hz0
    · exact hz1
  have hea' (j : Bool) : (e' j ⟨a j, (hd j).1 (Or.inl rfl)⟩ : E) = A j := hea j
  have hec' (j : Bool) : (e' j ⟨c j, (hd j).1 (Or.inr rfl)⟩ : E) = C j := hec j
  obtain ⟨hprism, houter, hinter⟩ := signedTubePrism_boundary i sign α β hαβ
  obtain ⟨H, hH, hkeepAxis, hkeepEnds, hAxisMem, hOuterMem, hEndMem⟩ :=
    exists_signed_half_face_map d D a c A C hprism hF haxis hAxis houter hOuter
      hinter hInter hd hD hdo hDO ha hA hac hAC hdis hDis z' hz' hza e' he' hea' hec'
  refine ⟨H, hH, ?_, ?_, hAxisMem, hOuterMem, hEndMem⟩
  · intro t
    exact hkeepAxis ⟨((0, 0), t), rfl, t.property⟩
  · intro j x
    exact hkeepEnds j ⟨(x, time j), x.property, rfl⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedRadiusPrismEndpointOrder
section
set_option maxHeartbeats 1200000
/-!
# Prescribed half-face maps in either original endpoint order

The original axis parameter determines which end comes first. Reindex
the two already prescribed radius maps; do not reverse the axis map.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem exists_signed_radius_prism_map_in_axis_order
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin 2) (sign : Bool) (α β : ℝ) (hαβ : α < β)
    {F Axis Outer : Set E} (D : Bool → Set E) (A C : Bool → E)
    (hF : IsFinitePLBallPair (ℝ × ℝ) F (Axis ∪ Outer))
    (hAxis : IsFinitePLBallPair ℝ Axis {A false, A true})
    (hOuter : IsFinitePLBallPair ℝ Outer {A false, A true})
    (hInter : Axis ∩ Outer = {A false, A true})
    (hD : ∀ j, IsFinitePLBallPair ℝ (D j) {A j, C j})
    (hDO : ∀ j, D j ⊆ Outer)
    (hA : A false ≠ A true) (hAC : ∀ j, A j ≠ C j)
    (hDis : Disjoint (D false) (D true))
    (z : Icc α β ≃ₜ Axis) (hz : z.IsFinitePL)
    (hzEnds : ({(z ⟨α, le_rfl, hαβ.le⟩ : E), (z ⟨β, hαβ.le, le_rfl⟩ : E)} : Set E) =
      {A false, A true})
    (e : ∀ j, signedTubeRadius i sign ≃ₜ D j)
    (he : ∀ j, (e j).IsFinitePL)
    (hea : ∀ j, (e j ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = A j)
    (hec : ∀ j, (e j ⟨signedTubeCorner i sign, right_mem_segment ℝ _ _⟩ : E) = C j) :
    ∃ (reverseEnds : Bool) (H : ↥(signedTubeRadius i sign ×ˢ Icc α β) ≃ₜ F),
      let index := fun j : Bool => if reverseEnds then !j else j
      H.IsFinitePL ∧
      (∀ j, (z ⟨if j then β else α, by cases j <;> simp [hαβ.le]⟩ : E) = A (index j)) ∧
      (∀ t : Icc α β,
        (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) = z t) ∧
      (∀ j (x : signedTubeRadius i sign),
        (H ⟨(x, if j then β else α), x.property,
          by cases j <;> simp [hαβ.le]⟩ : E) = e (index j) x) ∧
      (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc α β),
        (x : (ℝ × ℝ) × ℝ) ∈ signedTubePrismAxis α β ↔ (H x : E) ∈ Axis) ∧
      (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc α β),
        (x : (ℝ × ℝ) × ℝ) ∈ signedTubePrismOuter i sign α β ↔ (H x : E) ∈ Outer) ∧
      ∀ j (x : ↥(signedTubeRadius i sign ×ˢ Icc α β)),
        (x : (ℝ × ℝ) × ℝ) ∈ signedTubeRadius i sign ×ˢ {if j then β else α} ↔
          (H x : E) ∈ D (index j) := by
  rcases pair_eq_pair_iff.mp hzEnds with hEnds | hEnds
  · obtain ⟨H, hH, hAxisKeep, hEndKeep, hAxisMem, hOuterMem, hEndMem⟩ :=
      exists_signed_radius_prism_map i sign α β hαβ D A C hF hAxis hOuter hInter
        hD hDO hA hAC hDis z hz hEnds.1 hEnds.2 e he hea hec
    refine ⟨false, H, hH, ?_, hAxisKeep, hEndKeep, hAxisMem, hOuterMem, hEndMem⟩
    intro j
    cases j
    · exact hEnds.1
    · exact hEnds.2
  · have hAxis' : IsFinitePLBallPair ℝ Axis {A true, A false} := by
      simpa only [pair_comm] using hAxis
    have hOuter' : IsFinitePLBallPair ℝ Outer {A true, A false} := by
      simpa only [pair_comm] using hOuter
    have hInter' : Axis ∩ Outer = {A true, A false} := by
      simpa only [pair_comm] using hInter
    obtain ⟨H, hH, hAxisKeep, hEndKeep, hAxisMem, hOuterMem, hEndMem⟩ :=
      exists_signed_radius_prism_map i sign α β hαβ (fun j => D (!j))
        (fun j => A (!j)) (fun j => C (!j)) hF hAxis' hOuter' hInter'
        (fun j => hD (!j)) (fun j => hDO (!j)) hA.symm (fun j => hAC (!j)) hDis.symm
        z hz hEnds.1 hEnds.2 (fun j => e (!j)) (fun j => he (!j))
        (fun j => hea (!j)) (fun j => hec (!j))
    refine ⟨true, H, hH, ?_, hAxisKeep, hEndKeep, hAxisMem, hOuterMem, hEndMem⟩
    intro j
    cases j
    · exact hEnds.1
    · exact hEnds.2

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.PrescribedAxisRestriction
section
set_option maxHeartbeats 1200000
/-!
# Restricting the original arc parameter to a marked axis

The two original endpoint preimages determine the parameter interval.
Every value of the resulting axis map is the original arc parameter.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem exists_prescribed_axis_restriction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A Z : Set E} {v m : E}
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hb : b.IsFinitePL)
    (hZ : IsFinitePLBallPair ℝ Z {v, m}) (hZA : Z ⊆ A) (hvm : v ≠ m) :
    ∃ (α β : Icc (0 : ℝ) 1) (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z),
      α < β ∧ ({(b α : E), (b β : E)} : Set E) = {v, m} ∧
      axis.IsFinitePL ∧ ∀ t, (axis t : E) = (b ⟨t, hsub t.property⟩ : E) := by
  classical
  let tv := b.symm ⟨v, hZA (hZ.1 (Or.inl rfl))⟩
  let tm := b.symm ⟨m, hZA (hZ.1 (Or.inr rfl))⟩
  have htv : (b tv : E) = v := congrArg Subtype.val (b.apply_symm_apply _)
  have htm : (b tm : E) = m := congrArg Subtype.val (b.apply_symm_apply _)
  have htne : tv ≠ tm := fun heq => hvm (htv.symm.trans ((congrArg (fun t => (b t : E)) heq).trans htm))
  let α := min tv tm
  let β := max tv tm
  have hlt : α < β := min_lt_max.mpr htne
  have hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨α.property.1.trans ht.1, ht.2.trans β.property.2⟩
  have hends : ({(b α : E), (b β : E)} : Set E) = {v, m} := by
    rcases le_total tv tm with h | h
    · simp only [α, β, min_eq_left h, max_eq_right h, htv, htm]
    · simp only [α, β, min_eq_right h, max_eq_left h, htv, htm, pair_comm]
  obtain ⟨f, hf, hval⟩ := hb
  have hinj : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (b.injective
      (Subtype.ext ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' Icc (0 : ℝ) 1 = A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hval ⟨x, hx⟩]
      exact (b ⟨x, hx⟩).property
    · intro hy
      refine ⟨b.symm ⟨y, hy⟩, (b.symm ⟨y, hy⟩).property, ?_⟩
      rw [← hval, b.apply_symm_apply]
  have hZ' : IsFinitePLBallPair ℝ Z {f α, f β} := by
    rw [← hval α, ← hval β, hends]
    exact hZ
  have hZimage : Z = f '' Icc (α : ℝ) (β : ℝ) :=
    hZ'.eq_image_Icc_of_subset hf hinj hlt hsub (hZA.trans himage.symm.subset)
  have hinterval := isFinitePLBallPair_Icc (show (α : ℝ) < (β : ℝ) from hlt)
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hinterval
  have hfsub : FinitePiecewiseAffineOn f (Icc (α : ℝ) (β : ℝ)) := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hsub)
  obtain ⟨axis, haxis, haxisval⟩ := hfsub.exists_homeomorph_image (hinj.mono hsub)
  let axis' := axis.trans (Homeomorph.setCongr hZimage.symm)
  have haxis' : axis'.IsFinitePL := ⟨f, hfsub, haxisval⟩
  exact ⟨α, β, hsub, axis', hlt, hends, haxis',
    fun t => (haxisval t).trans (hval ⟨t, hsub t.property⟩).symm⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.SignedEndpointHalfFaceMaps
section
set_option maxHeartbeats 1200000
/-!
# Half-face maps consuming the original axis and prescribed diamond maps

Restrict the two already constructed diamond maps, keep the original
arc parameter, and construct each literal source half-face extension.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

theorem exists_signed_endpoint_half_face_maps
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A Z : Set E} (center : Bool → E) (corner : Bool → Fin 2 → Bool → E)
    (target : Bool → Set E) (rad : Bool → Fin 2 → Bool → Set E)
    (face outer : Fin 2 → Bool → Set E)
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hb : b.IsFinitePL)
    (hZ : IsFinitePLBallPair ℝ Z {center false, center true})
    (hZA : Z ⊆ A) (hne : center false ≠ center true)
    (hface : ∀ i sign, IsFinitePLBallPair (ℝ × ℝ) (face i sign) (Z ∪ outer i sign))
    (houter : ∀ i sign, IsFinitePLBallPair ℝ (outer i sign) {center false, center true})
    (hcontact : ∀ i sign, Z ∩ outer i sign = {center false, center true})
    (hrad : ∀ j i sign, IsFinitePLBallPair ℝ (rad j i sign) {center j, corner j i sign})
    (hRadOuter : ∀ j i sign, rad j i sign ⊆ outer i sign)
    (hRadTarget : ∀ j i sign, rad j i sign ⊆ target j)
    (hcorner : ∀ j i sign, center j ≠ corner j i sign)
    (hdis : ∀ i sign, Disjoint (rad false i sign) (rad true i sign))
    (G : ∀ j, signedTubeDiamond ≃ₜ target j) (hG : ∀ j, (G j).IsFinitePL)
    (hGradius : ∀ j i sign (x : signedTubeDiamond),
      (x : ℝ × ℝ) ∈ signedTubeRadius i sign ↔ (G j x : E) ∈ rad j i sign)
    (hGcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j)
    (hGcorner : ∀ j i sign, (G j ⟨signedTubeCorner i sign,
      signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E) = corner j i sign) :
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      axis.IsFinitePL ∧
      (∀ t, (axis t : E) = (b ⟨t, hsub t.property⟩ : E)) ∧
      (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) = center (index j)) ∧
      ∀ i sign, ∃ H : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        H.IsFinitePL ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            b ⟨t, hsub t.property⟩) ∧
        (∀ j (x : signedTubeRadius i sign),
          (H ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              G (index j) ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : (ℝ × ℝ) × ℝ) ∈ signedTubePrismAxis α β ↔ (H x : E) ∈ Z) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : (ℝ × ℝ) × ℝ) ∈ signedTubePrismOuter i sign α β ↔ (H x : E) ∈ outer i sign) := by
  classical
  obtain ⟨α, β, hsub, axis, hlt, hends, haxis, haxisval⟩ :=
    exists_prescribed_axis_restriction b hb hZ hZA hne
  have haxisEnds : ({(axis ⟨α, le_rfl, hlt.le⟩ : E),
      (axis ⟨β, hlt.le, le_rfl⟩ : E)} : Set E) = {center false, center true} := by
    rw [haxisval, haxisval]
    exact hends
  choose er her hkeep using fun j i sign =>
    exists_signed_diamond_radius_restriction (G j) (hG j) i sign
      (hRadTarget j i sign) (hGradius j i sign)
  have herCenter (j : Bool) (i : Fin 2) (sign : Bool) :
      (er j i sign ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = center j :=
    (hkeep j i sign _).trans (hGcenter j)
  have herCorner (j : Bool) (i : Fin 2) (sign : Bool) :
      (er j i sign ⟨signedTubeCorner i sign, right_mem_segment ℝ _ _⟩ : E) = corner j i sign :=
    (hkeep j i sign _).trans (hGcorner j i sign)
  have hConstruct (i : Fin 2) (sign : Bool) :=
    exists_signed_radius_prism_map_in_axis_order i sign α β hlt
      (fun j => rad j i sign) center (fun j => corner j i sign)
      (hface i sign) hZ (houter i sign) (hcontact i sign)
      (fun j => hrad j i sign) (fun j => hRadOuter j i sign) hne
      (fun j => hcorner j i sign) (hdis i sign) axis haxis haxisEnds
      (fun j => er j i sign) (fun j => her j i sign)
      (fun j => herCenter j i sign) (fun j => herCorner j i sign)
  obtain ⟨reverseEnds, H0, hH0, horder0, _⟩ := hConstruct 0 false
  refine ⟨α, β, hlt, hsub, axis, reverseEnds, haxis, haxisval, horder0, ?_⟩
  intro i sign
  obtain ⟨rev, H, hH, horder, hAxisKeep, hEndKeep, hAxisMem, hOuterMem, _⟩ := hConstruct i sign
  have heq : rev = reverseEnds := by
    have h := (horder false).symm.trans (horder0 false)
    cases rev <;> cases reverseEnds
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl
  subst rev
  exact ⟨H, hH,
    fun t => (hAxisKeep t).trans (haxisval t),
    fun j x => (hEndKeep j x).trans (hkeep _ i sign x), hAxisMem, hOuterMem⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcInteriorHalfFaceMaps
section
set_option maxHeartbeats 1200000
/-!
# Interior half-face maps retaining both prescribed joints

The two joint maps are parameters already constructed for the original
edges. Their incident sign transports align the same maps with the
vertex chart. All four half-face extensions retain those end maps and
the literal original arc parameter, with one common end order.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
/-- The actual vertex-axis interval admits a finite PL parameter in the prescribed
joint-centroid order, without parameterizing the whole marked curve. -/
theorem exists_original_interior_axis_parameter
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
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space) :
    let Z := (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space
    IsFinitePLBallPair ℝ Z {(s false).centroid ℝ id, (s true).centroid ℝ id} ∧
      ∃ b : Icc (0 : ℝ) 1 ≃ₜ Z, b.IsFinitePL ∧
        (b ⟨0, le_rfl, zero_le_one⟩ : E) = (s false).centroid ℝ id ∧
        (b ⟨1, zero_le_one, le_rfl⟩ : E) = (s true).centroid ℝ id := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let J := fun j => (K.barycentricDualBlock (s j)).space
  let center := fun j => (s j).centroid ℝ id
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hfeet⟩ := exists_original_signed_tube_faces
      hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet v B
      hsource hface haxis hsheets hregion
  change IsFinitePLBallPair ℝ Z bZ at hZ
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hJV (j : Bool) : J j ⊆ V.space :=
    space_subset_of_le (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJlink (j : Bool) : J j ⊆ (V.link v).space := by
    have hstrict : ({(v : E)} : Finset E) ⊂ s j :=
      (Finset.singleton_subset_iff.mpr (hvs j)).ssubset_of_ne (by
        intro he
        have hc := hcard j
        rw [← he] at hc
        simp at hc)
    simpa only [Finset.centroid_singleton, id_eq] using
      space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset hvK hstrict)
  have hCenterJ (j : Bool) : center j ∈ J j := by
    change (s j).centroid ℝ id ∈ J j
    exact (K.barycentricDualBlock (s j)).vertices_subset_space
      (K.faceCentroid_mem_barycentricDualBlock_vertices (hMK arc (hs j)))
  have hCenterA (j : Bool) : center j ∈ (M arc).space := by
    have hm := ((M arc).barycentricDualBlock (s j)).vertices_subset_space
      ((M arc).faceCentroid_mem_barycentricDualBlock_vertices (hs j))
    exact (M arc).barycentricSubdivision_isSubdivision.space_eq.subset
      (space_subset_of_le ((M arc).barycentricDualBlock_le (s j)) hm)
  have hne : center false ≠ center true := fun he =>
    Set.disjoint_left.mp hdisj (hCenterJ false) (he ▸ hCenterJ true)
  have hboundary : bZ = {center false, center true} := by
    obtain ⟨x, y, hxy, hp⟩ := hZ.exists_boundary_eq_pair
    have hm (j : Bool) : center j ∈ ({x, y} : Set E) := hp.subset
      ⟨⟨hJV j (hCenterJ j), hCenterA j⟩, Or.inl (hJlink j (hCenterJ j))⟩
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = y from h₁]
    · rw [h₀, show center true = x from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  have hZ' : IsFinitePLBallPair ℝ Z {center false, center true} := by
    rw [hboundary] at hZ
    exact hZ
  exact ⟨hZ', hZ'.exists_unitInterval_chart_with_endpoints hne⟩

open Classical in
theorem exists_original_interior_half_face_maps_of_joint_maps_of_axis_superset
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
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hvFr : (g v : X) ∉ frontier R)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {Aaxis : Set E} (bArc : Icc (0 : ℝ) 1 ≃ₜ Aaxis) (hbArc : bArc.IsFinitePL)
    (hZAaxis : (K.barycentricDualBlock {(v : E)}).space ∩ (M arc).space ⊆ Aaxis) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let Z := V.space ∩ (M arc).space
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign => {z | z ∈ face i sign ∧
      (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      axis.IsFinitePL ∧
      (∀ t, (axis t : E) = bArc ⟨t, hsub t.property⟩) ∧
      (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
          (s (index j)).centroid ℝ id) ∧
      ∀ i sign, ∃ map : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        map.IsFinitePL ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            bArc ⟨t, hsub t.property⟩) ∧
        (∀ j (x : signedTubeRadius i sign),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              aligned (index j) ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ signedTubePrismAxis α β ↔ (map x : E) ∈ Z) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ signedTubePrismOuter i sign α β ↔ (map x : E) ∈ outer i sign) := by
  classical
  dsimp only
  let V := K.barycentricDualBlock {(v : E)}
  let D := (M reg).barycentricDualBlock {(v : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let J := fun j => (K.barycentricDualBlock (s j)).space
  let center := fun j => (s j).centroid ℝ id
  let c := fun (i : Fin 2) z => B (g z) i.castSucc
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let outer := fun i sign => {z | z ∈ face i sign ∧
    (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
  let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
  let rad := fun j i sign => signedCoordinateFace (J j) c (fun _ => true) i sign
  let corner := fun j i sign => (aligned j ⟨signedTubeCorner i sign,
    signedTubeRadius_subset_diamond i sign (right_mem_segment ℝ _ _)⟩ : E)
  obtain ⟨C0, L, theta, hC, hcv, hzero, hL, hrep, htheta, hthetaInv,
    hlink, hmarks, hZ, hfaces, hfeet⟩ := exists_original_signed_tube_faces
      hAC hAR S K H g hg hgPL M hMK reg fr arc sheet hreg hfr harc hsheet v B
      hsource hface haxis hsheets hregion
  change IsFinitePLBallPair ℝ Z bZ at hZ
  obtain ⟨hD, hmiss, hinside⟩ := original_interior_vertex_region_eq hAC hAR K H g hg hgPL
    M hMK reg fr arc hreg hfr harc v B hsource hface hvFr
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (space_subset_of_le (K.barycentricDualBlock_le {(v : E)})).trans
      K.barycentricSubdivision_isSubdivision.space_eq.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.exists_original_star_face_of_vertex_dual_face hvK ht
    exact hsource ((K.closedStar v).convexHull_subset_space hu (htu hzt))
  have hJV (j : Bool) : J j ⊆ V.space :=
    space_subset_of_le (K.barycentricDualBlock_antitone (Finset.singleton_subset_iff.mpr (hvs j)))
  have hJlink (j : Bool) : J j ⊆ (V.link v).space := by
    have hstrict : ({(v : E)} : Finset E) ⊂ s j :=
      (Finset.singleton_subset_iff.mpr (hvs j)).ssubset_of_ne (by
        intro he
        have hc := hcard j
        rw [← he] at hc
        simp at hc)
    simpa only [Finset.centroid_singleton, id_eq] using
      space_subset_of_le (K.barycentricDualBlock_le_link_of_ssubset hvK hstrict)
  have hCenterJ (j : Bool) : center j ∈ J j := by
    change (s j).centroid ℝ id ∈ J j
    exact hcenter j ▸ (G j _).property
  have hCenterA (j : Bool) : center j ∈ (M arc).space := by
    have hm := ((M arc).barycentricDualBlock (s j)).vertices_subset_space
      ((M arc).faceCentroid_mem_barycentricDualBlock_vertices (hs j))
    exact (M arc).barycentricSubdivision_isSubdivision.space_eq.subset
      (space_subset_of_le ((M arc).barycentricDualBlock_le (s j)) hm)
  have hne : center false ≠ center true := fun he =>
    Set.disjoint_left.mp hdisj (hCenterJ false) (he ▸ hCenterJ true)
  have hboundary : bZ = {center false, center true} := by
    obtain ⟨x, y, hxy, hp⟩ := hZ.exists_boundary_eq_pair
    have hm (j : Bool) : center j ∈ ({x, y} : Set E) := hp.subset
      ⟨⟨hJV j (hCenterJ j), hCenterA j⟩, Or.inl (hJlink j (hCenterJ j))⟩
    rw [hp]
    rcases hm false with h₀ | h₀ <;> rcases hm true with h₁ | h₁
    · exact False.elim (hne (h₀.trans h₁.symm))
    · simp only [h₀, show center true = y from h₁]
    · rw [h₀, show center true = x from h₁, pair_comm]
    · exact False.elim (hne (h₀.trans h₁.symm))
  have hAligned (j : Bool) : (aligned j).IsFinitePL :=
    signedTubeDiamondReflection_trans_isFinitePL (hG j) (eta j)
  have hAlignedQ (j : Bool) := signedDiamond_reflection_coordinate_quarters (J j) c (eta j) (G j) (hQ j)
  have hAlignedRad (j : Bool) (i : Fin 2) (sign : Bool) (x : signedTubeDiamond) :
      (x : P2) ∈ signedTubeRadius i sign ↔ (aligned j x : E) ∈ rad j i sign :=
    signedDiamond_coordinate_radius_iff (J j) c (aligned j) (hAlignedQ j) i sign x
  have hAlignedCenter (j : Bool) : (aligned j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j := by
    have heq : signedTubeDiamondReflection (eta j)
        ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ =
        ⟨(0, 0), signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ :=
      Subtype.ext (signedTubeReflection_zero (eta j))
    change (G j (signedTubeDiamondReflection (eta j) _) : E) = center j
    rw [heq]
    exact hcenter j
  have hRadTarget (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ J j :=
    fun _ hz => hz.1
  have hrad (j : Bool) (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (rad j i sign) {center j, corner j i sign} := by
    have h := isFinitePLBallPair_signed_diamond_radius_image (aligned j) (hAligned j) i sign
      (hRadTarget j i sign) (hAlignedRad j i sign)
    simpa only [hAlignedCenter] using h
  have hRadOuter (j : Bool) (i : Fin 2) (sign : Bool) : rad j i sign ⊆ outer i sign := by
    intro z hz
    have hzV := hJV j hz.1
    have hzS : z ∈ (M (sheet i)).space := (hsheet i z (hVK hzV)).mpr
      ((hsheets i (g z) (hVB hzV)).mpr ⟨interior_subset (hinside z hzV), hz.2.1⟩)
    exact ⟨⟨hD.superset hzV, hzS, hz.2.2⟩, Or.inl (hJlink j hz.1)⟩
  have hcorner (j : Bool) (i : Fin 2) (sign : Bool) : center j ≠ corner j i sign := by
    intro he
    have hx := (aligned j).injective (Subtype.ext ((hAlignedCenter j).trans he))
    exact signedTube_corner_ne_center i sign (congrArg Subtype.val hx).symm
  have houter (i : Fin 2) (sign : Bool) :
      IsFinitePLBallPair ℝ (outer i sign) {center false, center true} := by
    have h := (hfaces i sign).2
    change IsFinitePLBallPair ℝ (outer i sign) bZ at h
    rw [hboundary] at h
    exact h
  have hcontact (i : Fin 2) (sign : Bool) : Z ∩ outer i sign = {center false, center true} := by
    rw [← hboundary]
    ext z
    exact ⟨fun h => ⟨h.1, h.2.2⟩,
      fun h => ⟨h.1, (hfaces i sign).1.1 (Or.inl h.1), h.2⟩⟩
  have hZ' : IsFinitePLBallPair ℝ Z {center false, center true} := by
    rw [hboundary] at hZ
    exact hZ
  exact exists_signed_endpoint_half_face_maps center corner J rad face outer bArc hbArc
    hZ' hZAaxis hne (fun i sign => (hfaces i sign).1) houter hcontact hrad
    hRadOuter hRadTarget hcorner
    (fun i sign => hdisj.mono (hRadTarget false i sign) (hRadTarget true i sign))
    aligned hAligned hAlignedRad hAlignedCenter (fun _ _ _ => rfl)

open Classical in
theorem exists_original_interior_half_face_maps_of_joint_maps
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
    (hsheet : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.closedStar v).space B.source)
    (hface : (K.closedStar v).AffineOnFaces (fun z => B (g z)))
    (haxis : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (hsheets : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (hregion : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (hvFr : (g v : X) ∉ frontier R)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.barycentricDualBlock (s false)).space
      (K.barycentricDualBlock (s true)).space)
    (G : ∀ j, signedTubeDiamond ≃ₜ (K.barycentricDualBlock (s j)).space)
    (hG : ∀ j, (G j).IsFinitePL) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : signedTubeDiamond),
      (x : P2) ∈ signedTubeQuarter eps delta ↔
        (G j x : E) ∈ signedCoordinateSector (K.barycentricDualBlock (s j)).space
          (fun i z => B (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      signedTubeRadius_subset_diamond 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    (bArc : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (hbArc : bArc.IsFinitePL) :
    let V := K.barycentricDualBlock {(v : E)}
    let D := (M reg).barycentricDualBlock {(v : E)}
    let Z := V.space ∩ (M arc).space
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let outer := fun i sign => {z | z ∈ face i sign ∧
      (z ∈ (V.link v).space ∨ z ∈ (M fr).space)}
    let aligned := fun j => (signedTubeDiamondReflection (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (reverseEnds : Bool),
      let index := fun j : Bool => if reverseEnds then !j else j
      axis.IsFinitePL ∧
      (∀ t, (axis t : E) = bArc ⟨t, hsub t.property⟩) ∧
      (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
          (s (index j)).centroid ℝ id) ∧
      ∀ i sign, ∃ map : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        map.IsFinitePL ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            bArc ⟨t, hsub t.property⟩) ∧
        (∀ j (x : signedTubeRadius i sign),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              aligned (index j) ⟨x, signedTubeRadius_subset_diamond i sign x.property⟩) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ signedTubePrismAxis α β ↔ (map x : E) ∈ Z) ∧
        (∀ x : ↥(signedTubeRadius i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : P2 × ℝ) ∈ signedTubePrismOuter i sign α β ↔ (map x : E) ∈ outer i sign) := by
  exact exists_original_interior_half_face_maps_of_joint_maps_of_axis_superset hAC hAR S K H g hg hgPL M hMK
    reg fr arc sheet hreg hfr harc hsheet v B hsource hface haxis hsheets hregion hvFr
    s hs hcard hvs hdisj G hG eta hQ hcenter bArc hbArc inter_subset_right

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.DoubleArc.OriginalDoubleArcIncidentSectorGeometry
section
set_option maxHeartbeats 1200000
/-!
# Canonical joint quarters in an incident vertex chart

Transport the actual joint construction's geometry through its retained
sign correspondence. The resulting quarter and its radial attaching
interval are literal subsets defined in the incident chart, independent
of any later choice of a parametrizing map.
-/

set_option autoImplicit false

open Set Geometry Geometry.SimplicialComplex

namespace PoincareMT.M76.Dehn

local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)

open Classical in
theorem exists_original_incident_joint_sector_geometry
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
    let J := K.barycentricDualBlock s
    let Q := {z | z ∈ J.space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let U := (Q ∩ (M (sheet 0)).space) ∪ (Q ∩ (M (sheet 1)).space)
    let O := Q ∩ (J.link (s.centroid ℝ id)).space
    ∃ a b : E, a ≠ b ∧ IsFinitePLBallPair P2 Q (O ∪ U) ∧
      IsFinitePLBallPair ℝ U {a, b} ∧
      Q ⊆ ((M reg).barycentricDualBlock {(v : E)}).space ∧
      Q ⊆ ((K.barycentricDualBlock {(v : E)}).link v).space := by
  classical
  obtain ⟨p, T, G, hG, hps, hquarter, hradius, hsheetMap, hcenter, hcorners,
    hquarterMap, hradiusMap, hregJ, hmiss, harcJ, hlinks, hne, hgeometry, hchange⟩ :=
    exists_original_signed_tube_joint_restrictions hAC hAR hAF S K F hF H hH g hg hgPL
      M hMK hfull reg fr arc sheet hreg hfr harc hsheet B hB s hs hcard
  obtain ⟨eta, heta, htransport⟩ := hchange v hvs
  let sourceSigns : Fin 2 → Bool := fun i => signedTubeReindex (eta i) (signs i)
  let sourceQ := {z | z ∈ (K.barycentricDualBlock s).space ∧
    (if sourceSigns 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
    if sourceSigns 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  let Q := {z | z ∈ (K.barycentricDualBlock s).space ∧ ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  have hsign (i : Fin 2) (z : E) (hz : z ∈ (K.barycentricDualBlock s).space) :
      (if sourceSigns i then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
    have ht := htransport i (sourceSigns i) z hz
    cases he : eta i <;> cases hs : signs i <;>
      simpa only [sourceSigns, signedTubeReindex, he, hs, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true] using ht
  have hQ : Q = sourceQ := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hsign 0 z hz).mpr (h 0), (hsign 1 z hz).mpr (h 1)⟩
    · rintro ⟨hz, h₀, h₁⟩
      refine ⟨hz, ?_⟩
      intro i
      fin_cases i
      · exact (hsign 0 z hz).mp h₀
      · exact (hsign 1 z hz).mp h₁
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ (s.centroid ℝ id) (a i sign)
  have hgeom := hgeometry (sourceSigns 0) (sourceSigns 1)
  have hrad₀ : Q ∩ (M (sheet 0)).space = rad 0 (sourceSigns 1) := by
    rw [hQ]
    exact hgeom.2.2.2.2.1
  have hrad₁ : Q ∩ (M (sheet 1)).space = rad 1 (sourceSigns 0) := by
    rw [hQ]
    exact hgeom.2.2.2.2.2.1
  have hends : a 0 (sourceSigns 1) ≠ a 1 (sourceSigns 0) := by
    intro heq
    have h₀ : a 0 (sourceSigns 1) ∈ rad 0 (sourceSigns 1) := right_mem_segment ℝ _ _
    have h₁ : a 0 (sourceSigns 1) ∈ rad 1 (sourceSigns 0) := heq ▸ right_mem_segment ℝ _ _
    exact hne 0 (sourceSigns 1) (hgeom.2.2.2.2.2.2.subset ⟨h₀, h₁⟩)
  refine ⟨a 0 (sourceSigns 1), a 1 (sourceSigns 0), hends, ?_, ?_, ?_, ?_⟩
  · change IsFinitePLBallPair P2 Q ((Q ∩ _) ∪ ((Q ∩ _) ∪ (Q ∩ _)))
    rw [hrad₀, hrad₁, hQ]
    exact hgeom.1
  · change IsFinitePLBallPair ℝ ((Q ∩ _) ∪ (Q ∩ _)) _
    rw [hrad₀, hrad₁]
    exact hgeom.2.1
  · intro z hz
    apply space_subset_of_le ((M reg).barycentricDualBlock_antitone
      (Finset.singleton_subset_iff.mpr hvs))
    exact hregJ.subset hz.1
  · exact fun z hz => hlinks v hvs hz.1

end PoincareMT.M76.Dehn
end
