-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL026
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL044

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Polygons.Mathlib.PolygonalResolutionEndPaths
section
set_option maxHeartbeats 1200000
/-!
# Actual end paths of the polygonal resolutions

Increasing the transverse parameter gives the complete end path of each
Dehn038 strip. The two radial paths and their endpoint-relative homotopy
are constructed in the same closed endpoint square. Mapping this square
into the original mark retains the whole homotopy. This is the local
path calculation in Dehn039, sections 6--7, and Hatcher, printed p. 47.
It is not a homotopy between the old and new whole disk rims.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The entire transverse square at one longitudinal parameter. -/
def endSquare (t : ℝ) : Set C3 :=
  (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ {t}

/-- The actual center of the transverse square. -/
def endCenter (t : ℝ) : endSquare t := ⟨((0, 0), t), by
  norm_num [endSquare]⟩

private theorem convex_endSquare (t : ℝ) : Convex ℝ (endSquare t) :=
  ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod (convex_singleton t)

/-- Construct the literal resolved end path, its two radial paths, and the
homotopy in the whole endpoint square. Every continuous image of that
square inherits the endpoint-relative path identity. In particular the
later original-mark map retains all intermediate points, not just the
four corner values. See Dehn039, sections 6--7. -/
theorem exists_resolution_end_path
    {X : Type*} [TopologicalSpace X] {b : ℝ} (hb : b < 1)
    (t : unitInterval) (alternatePair positive : Bool) :
    ∃ (a c : endSquare (t : ℝ)) (p : Path a c)
      (ra : Path (endCenter t) a) (rc : Path (endCenter t) c),
      (a : C3) = resolutionMap 0 alternatePair positive ((t : ℝ), -1) ∧
      (c : C3) = resolutionMap 0 alternatePair positive ((t : ℝ), 1) ∧
      (∀ s : unitInterval, (p s : C3) =
        resolutionMap b alternatePair positive ((t : ℝ), 2 * (s : ℝ) - 1)) ∧
      (∀ s : unitInterval, (ra s : C3) =
        AffineMap.lineMap ((0, 0), (t : ℝ)) (a : C3) (s : ℝ)) ∧
      (∀ s : unitInterval, (rc s : C3) =
        AffineMap.lineMap ((0, 0), (t : ℝ)) (c : C3) (s : ℝ)) ∧
      p.Homotopic (ra.symm.trans rc) ∧
      ∀ f : C(endSquare (t : ℝ), X),
        (p.map f.continuous).Homotopic
          ((ra.map f.continuous).symm.trans (rc.map f.continuous)) := by
  have hres : Continuous (resolutionMap b alternatePair positive) := by
    cases alternatePair with
    | false => exact (continuous_maps b positive).1
    | true => exact (continuous_maps b positive).2
  have hmem (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      resolutionMap b alternatePair positive ((t : ℝ), u) ∈ endSquare (t : ℝ) := by
    have hp : ((t : ℝ), u) ∈ source := ⟨t.property, hu⟩
    cases alternatePair with
    | false =>
      exact ⟨((mapsTo_tube hb.le positive).1 hp).1, rfl⟩
    | true =>
      exact ⟨((mapsTo_tube hb.le positive).2 hp).1, rfl⟩
  let a : endSquare (t : ℝ) :=
    ⟨resolutionMap b alternatePair positive ((t : ℝ), -1), hmem (-1) (by norm_num)⟩
  let c : endSquare (t : ℝ) :=
    ⟨resolutionMap b alternatePair positive ((t : ℝ), 1), hmem 1 (by norm_num)⟩
  have hparam (s : unitInterval) : 2 * (s : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> nlinarith [s.property.1, s.property.2]
  have hparam_cont : Continuous
      (fun s : unitInterval => ((t : ℝ), 2 * (s : ℝ) - 1)) := by fun_prop
  let p : Path a c :=
    { toFun := fun s =>
        ⟨resolutionMap b alternatePair positive ((t : ℝ), 2 * (s : ℝ) - 1),
          hmem _ (hparam s)⟩
      continuous_toFun := (hres.comp hparam_cont).subtype_mk _
      source' := by apply Subtype.ext; simp [a]
      target' := by apply Subtype.ext; norm_num [c] }
  let ra := Path.segmentIn (endSquare (t : ℝ)) (endCenter t) a
    ((convex_endSquare t).segment_subset (endCenter t).property a.property)
  let rc := Path.segmentIn (endSquare (t : ℝ)) (endCenter t) c
    ((convex_endSquare t).segment_subset (endCenter t).property c.property)
  have hpath : p.Homotopic (ra.symm.trans rc) :=
    Path.homotopic_of_convex_range (convex_endSquare t) Subset.rfl p
      (ra.symm.trans rc) (fun s => (p s).property)
      (fun s => ((ra.symm.trans rc) s).property)
  have hkeep (u : ℝ) (hu : |u| = 1) :
      resolutionMap b alternatePair positive ((t : ℝ), u) =
        resolutionMap 0 alternatePair positive ((t : ℝ), u) := by
    have hbound : b ≤ |((t : ℝ), u).2| := by simpa only [hu] using hb.le
    cases alternatePair with
    | false => exact (eq_zero_of_outer positive _ hbound).1
    | true => exact (eq_zero_of_outer positive _ hbound).2
  refine ⟨a, c, p, ra, rc, hkeep (-1) (by norm_num), hkeep 1 (by norm_num),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, hpath, ?_⟩
  intro f
  have h := hpath.map f
  rw [Path.map_trans, ← Path.map_symm] at h
  exact h

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ResolutionRimWords
section
set_option maxHeartbeats 1200000
/-!
# Based words of the two double-arc resolutions

Use the inverse of the whiskered path class to put multiplication in geometric
path order. The two endpoint whiskers cancel at every junction, giving the
literal nonabelian words in Dehn039, section 7, and Hatcher, printed p. 57.
The lemmas below do not identify a constructed disk's rim with these traversals;
that identification still uses the complete boundary attachment equations.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

variable {X : Type*} [TopologicalSpace X] {b x y z : X}

/-- A path with an actual whisker to each endpoint, based at the original
mark. Inversion compensates for Mathlib's reversed multiplication order. -/
noncomputable def basedPathWord (p : Path b x) (q : Path b y) (a : Path x y) :
    FundamentalGroup X b :=
  (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans a).trans q.symm)))⁻¹

/-- The intermediate endpoint whisker cancels under concatenation. -/
theorem basedPathWord_trans (p : Path b x) (q : Path b y) (r : Path b z)
    (a : Path x y) (c : Path y z) :
    basedPathWord p r (a.trans c) = basedPathWord p q a * basedPathWord q r c := by
  apply inv_injective
  rw [mul_inv_rev]
  simp only [basedPathWord, inv_inv, FundamentalGroup.mul_def,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk q).symm (Path.Homotopic.Quotient.mk q),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- Constant paths contribute the identity with the same endpoint whisker. -/
theorem basedPathWord_refl (p : Path b x) :
    basedPathWord p p (Path.refl x) = 1 := by
  change (p.whiskeredLoopClass (Path.refl x))⁻¹ = 1
  rw [Path.whiskeredLoopClass_refl, inv_one]

/-- Endpoint-relative homotopies preserve the word and both actual whiskers. -/
theorem basedPathWord_congr (p : Path b x) (q : Path b y)
    {a c : Path x y} (h : a.Homotopic c) :
    basedPathWord p q a = basedPathWord p q c := by
  unfold basedPathWord
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr h]

/-- Reversing a path swaps its two whiskers and inverts its word. -/
theorem basedPathWord_symm (p : Path b x) (q : Path b y) (a : Path x y) :
    basedPathWord q p a.symm = (basedPathWord p q a)⁻¹ := by
  have h : basedPathWord p q a * basedPathWord q p a.symm = 1 := by
    rw [← basedPathWord_trans]
    exact (basedPathWord_congr p p (Path.Homotopic.trans_symm a)).trans
      (basedPathWord_refl p)
  exact eq_inv_of_mul_eq_one_right h

/-- At a loop, the word is the inverse of the ordinary whiskered class. -/
theorem basedPathWord_loop (p : Path b x) (a : Path x x) :
    basedPathWord p p a = (p.whiskeredLoopClass a)⁻¹ := rfl

/-- Extending the endpoint whisker along the actual path contributes no word. -/
theorem basedPathWord_extend (p : Path b x) (a : Path x y) :
    basedPathWord p (p.trans a) a = 1 := by
  unfold basedPathWord
  change (FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.mk (p.trans a)).trans
      (Path.Homotopic.Quotient.mk (p.trans a)).symm))⁻¹ = 1
  rw [Path.Homotopic.Quotient.trans_symm]
  rfl

/-- Radial end segments can be moved between the actual path and its endpoint
whiskers without changing the word. -/
theorem basedPathWord_radial {x' y' : X}
    (p : Path b x) (q : Path b y) (r : Path x x') (s : Path y y') (a : Path x' y') :
    basedPathWord (p.trans r) (q.trans s) a =
      basedPathWord p q ((r.trans a).trans s.symm) := by
  rw [basedPathWord_trans p (q.trans s) q,
    basedPathWord_trans p (p.trans r) (q.trans s),
    basedPathWord_symm, basedPathWord_extend, basedPathWord_extend,
    inv_one, one_mul, mul_one]

/-- A resolved end path has trivial based word when compared with the two
radial whiskers in its own endpoint square. Its complete endpoint-relative
homotopy, as constructed by `exists_resolution_end_path`, suffices. -/
theorem basedPathWord_end_path {x' y' : X}
    (p : Path b x) (r : Path x x') (s : Path x y') (a : Path x' y')
    (ha : a.Homotopic (r.symm.trans s)) :
    basedPathWord (p.trans r) (p.trans s) a = 1 := by
  rw [basedPathWord_congr _ _ ha, basedPathWord_trans (p.trans r) p (p.trans s),
    basedPathWord_symm, basedPathWord_extend, basedPathWord_extend, inv_one, one_mul]

/-- The actual four old portions and the two case-(a) traversals have the
three required words, for any retained pair of endpoint whiskers. -/
theorem resolution_words_case_a (p : Path b x) (q : Path b y)
    (a : Path x y) (c : Path y x) (d : Path x x) (β : Path y y) :
    let A := basedPathWord p q a
    let B := basedPathWord q q β
    let C := basedPathWord q p c
    let D := basedPathWord p p d
    basedPathWord p p (((a.trans β).trans c).trans d) = A * B * C * D ∧
      basedPathWord p p (a.trans c) = A * C ∧
      basedPathWord p p (((a.trans β.symm).trans c).trans d.symm) =
        A * B⁻¹ * C * D⁻¹ := by
  dsimp only
  simp only [basedPathWord_trans p p p, basedPathWord_trans p q p,
    basedPathWord_trans p q q, basedPathWord_symm, true_and]

/-- The alternating old portions and the two case-(b) traversals give the
other pair of nonabelian resolution words. -/
theorem resolution_words_case_b (p : Path b x) (q : Path b y)
    (a c : Path x y) (β d : Path y x) :
    let A := basedPathWord p q a
    let B := basedPathWord q p β
    let C := basedPathWord p q c
    let D := basedPathWord q p d
    basedPathWord p p (((a.trans β).trans c).trans d) = A * B * C * D ∧
      basedPathWord p p (a.trans c.symm) = A * C⁻¹ ∧
      basedPathWord p p (((a.trans d).trans c).trans β) = A * D * C * B := by
  dsimp only
  simp only [basedPathWord_trans p q p, basedPathWord_trans p p q,
    basedPathWord_symm, true_and]

/-- One case-(a) traversal remains outside the original normal subgroup,
with the original basepoint and ordinary (uninverted) whiskered class. -/
theorem resolution_excluded_case_a
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y)
    (a : Path x y) (c : Path y x) (d : Path x x) (β : Path y y)
    (hold : p.whiskeredLoopClass (((a.trans β).trans c).trans d) ∉ J) :
    p.whiskeredLoopClass (a.trans c) ∉ J ∨
      p.whiskeredLoopClass (((a.trans β.symm).trans c).trans d.symm) ∉ J := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hOld, hFirst, hSecond⟩ := resolution_words_case_a p q a c d β
  apply hold
  apply J.inv_mem_iff.mp
  change basedPathWord p p (((a.trans β).trans c).trans d) ∈ J
  rw [hOld]
  apply old_word_mem_of_case_a J
  · rw [← hFirst, basedPathWord_loop]
    exact J.inv_mem h.1
  · rw [← hSecond, basedPathWord_loop]
    exact J.inv_mem h.2

/-- One case-(b) traversal remains outside that same normal subgroup. -/
theorem resolution_excluded_case_b
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b x) (q : Path b y)
    (a c : Path x y) (β d : Path y x)
    (hold : p.whiskeredLoopClass (((a.trans β).trans c).trans d) ∉ J) :
    p.whiskeredLoopClass (a.trans c.symm) ∉ J ∨
      p.whiskeredLoopClass (((a.trans d).trans c).trans β) ∉ J := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hOld, hFirst, hSecond⟩ := resolution_words_case_b p q a c β d
  apply hold
  apply J.inv_mem_iff.mp
  change basedPathWord p p (((a.trans β).trans c).trans d) ∈ J
  rw [hOld]
  apply old_word_mem_of_case_b J
  · rw [← hFirst, basedPathWord_loop]
    exact J.inv_mem h.1
  · rw [← hSecond, basedPathWord_loop]
    exact J.inv_mem h.2

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.ResolutionEndWordCalculation
section
set_option maxHeartbeats 1200000
/-!
# Words of the complete end-path traversals

Substitute the endpoint-square radial homotopies in the literal paths of
Dehn039, sections 6--7. Both calculations retain the actual path to the
candidate's initial arm point. Identification of these paths with the complete
source rims is a separate use of the attachment boundary equations.
-/

set_option autoImplicit false

namespace PoincareMT.M76.Dehn

variable {X : Type*} [TopologicalSpace X]
  {b z0 z1 a0 a1 c0 c1 l0 l1 r0 r1 : X}

/-- The case-(a) end paths contribute identity words with their own radial
whiskers. The remaining factors are precisely the four old exterior portions,
including the inverse middle portions in the second traversal. -/
theorem resolution_end_words_case_a
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a0 a1) (β : Path r1 l1) (c : Path c1 c0) (d : Path l0 r0) :
    let A := basedPathWord (p.trans ra0) (q.trans ra1) a
    let B := basedPathWord (q.trans rr1) (q.trans rl1) β
    let C := basedPathWord (q.trans rc1) (p.trans rc0) c
    let D := basedPathWord (p.trans rl0) (p.trans rr0) d
    basedPathWord (p.trans ra0) (p.trans ra0)
        (((a.trans U1).trans c).trans U0.symm) = A * C ∧
      basedPathWord (p.trans ra0) (p.trans ra0)
        (((((((a.trans L1.symm).trans β.symm).trans R1).trans c).trans R0.symm).trans
          d.symm).trans L0) = A * B⁻¹ * C * D⁻¹ := by
  dsimp only
  have hu0 := basedPathWord_end_path p ra0 rc0 U0 hU0
  have hl0 := basedPathWord_end_path p rl0 ra0 L0 hL0
  have hr0 := basedPathWord_end_path p rr0 rc0 R0 hR0
  have hu1 := basedPathWord_end_path q ra1 rc1 U1 hU1
  have hl1 := basedPathWord_end_path q rl1 ra1 L1 hL1
  have hr1 := basedPathWord_end_path q rr1 rc1 R1 hR1
  constructor
  · rw [basedPathWord_trans (p.trans ra0) (p.trans rc0) (p.trans ra0),
      basedPathWord_trans (p.trans ra0) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (p.trans ra0) (q.trans ra1) (q.trans rc1),
      basedPathWord_symm, hu0, hu1, inv_one, mul_one, mul_one]
  · rw [basedPathWord_trans (p.trans ra0) (p.trans rl0) (p.trans ra0),
      basedPathWord_trans (p.trans ra0) (p.trans rr0) (p.trans rl0),
      basedPathWord_trans (p.trans ra0) (p.trans rc0) (p.trans rr0),
      basedPathWord_trans (p.trans ra0) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (p.trans ra0) (q.trans rr1) (q.trans rc1),
      basedPathWord_trans (p.trans ra0) (q.trans rl1) (q.trans rr1),
      basedPathWord_trans (p.trans ra0) (q.trans ra1) (q.trans rl1)]
    simp only [basedPathWord_symm, hl0, hr0, hl1, hr1, inv_one, mul_one]

/-- The case-(b) traversals use the other starting endpoint and the actual
crossed middle boundary portions. Their words are `A C⁻¹` and `A D C B`. -/
theorem resolution_end_words_case_b
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a1 a0) (β : Path r0 l1) (c : Path c1 c0) (d : Path l0 r1) :
    let A := basedPathWord (q.trans ra1) (p.trans ra0) a
    let B := basedPathWord (p.trans rr0) (q.trans rl1) β
    let C := basedPathWord (q.trans rc1) (p.trans rc0) c
    let D := basedPathWord (p.trans rl0) (q.trans rr1) d
    basedPathWord (q.trans ra1) (q.trans ra1)
        (((a.trans U0).trans c.symm).trans U1.symm) = A * C⁻¹ ∧
      basedPathWord (q.trans ra1) (q.trans ra1)
        (((((((a.trans L0.symm).trans d).trans R1).trans c).trans R0.symm).trans
          β).trans L1) = A * D * C * B := by
  dsimp only
  have hu0 := basedPathWord_end_path p ra0 rc0 U0 hU0
  have hl0 := basedPathWord_end_path p rl0 ra0 L0 hL0
  have hr0 := basedPathWord_end_path p rr0 rc0 R0 hR0
  have hu1 := basedPathWord_end_path q ra1 rc1 U1 hU1
  have hl1 := basedPathWord_end_path q rl1 ra1 L1 hL1
  have hr1 := basedPathWord_end_path q rr1 rc1 R1 hR1
  constructor
  · rw [basedPathWord_trans (q.trans ra1) (q.trans rc1) (q.trans ra1),
      basedPathWord_trans (q.trans ra1) (p.trans rc0) (q.trans rc1),
      basedPathWord_trans (q.trans ra1) (p.trans ra0) (p.trans rc0)]
    simp only [basedPathWord_symm, hu0, hu1, inv_one, mul_one]
  · rw [basedPathWord_trans (q.trans ra1) (q.trans rl1) (q.trans ra1),
      basedPathWord_trans (q.trans ra1) (p.trans rr0) (q.trans rl1),
      basedPathWord_trans (q.trans ra1) (p.trans rc0) (p.trans rr0),
      basedPathWord_trans (q.trans ra1) (q.trans rc1) (p.trans rc0),
      basedPathWord_trans (q.trans ra1) (q.trans rr1) (q.trans rc1),
      basedPathWord_trans (q.trans ra1) (p.trans rl0) (q.trans rr1),
      basedPathWord_trans (q.trans ra1) (p.trans ra0) (p.trans rl0)]
    simp only [basedPathWord_symm, hl0, hr0, hl1, hr1, inv_one, mul_one]

/-- The complete case-(a) traversals, with the actual candidate whisker,
cannot both lie in the original normal subgroup when the old four-port rim
is excluded. The word equalities are proved by the end-path calculation. -/
theorem resolution_end_excluded_case_a
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a0 a1) (β : Path r1 l1) (c : Path c1 c0) (d : Path l0 r0)
    (hold : p.whiskeredLoopClass
      (((((ra0.trans a).trans ra1.symm).trans ((rr1.trans β).trans rl1.symm)).trans
        ((rc1.trans c).trans rc0.symm)).trans ((rl0.trans d).trans rr0.symm)) ∉ J) :
    (p.trans ra0).whiskeredLoopClass (((a.trans U1).trans c).trans U0.symm) ∉ J ∨
      (p.trans ra0).whiskeredLoopClass
        (((((((a.trans L1.symm).trans β.symm).trans R1).trans c).trans R0.symm).trans
          d.symm).trans L0) ∉ J := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hFirst, hSecond⟩ := resolution_end_words_case_a p q
    ra0 rc0 rl0 rr0 ra1 rc1 rl1 rr1 U0 L0 R0 U1 L1 R1
    hU0 hL0 hR0 hU1 hL1 hR1 a β c d
  have hOld := (resolution_words_case_a p q
    ((ra0.trans a).trans ra1.symm) ((rc1.trans c).trans rc0.symm)
    ((rl0.trans d).trans rr0.symm) ((rr1.trans β).trans rl1.symm)).1
  rw [← basedPathWord_radial, ← basedPathWord_radial,
    ← basedPathWord_radial, ← basedPathWord_radial] at hOld
  apply hold
  apply J.inv_mem_iff.mp
  change basedPathWord p p _ ∈ J
  rw [hOld]
  apply old_word_mem_of_case_a J
  · rw [← hFirst, basedPathWord_loop]
    exact J.inv_mem h.1
  · rw [← hSecond, basedPathWord_loop]
    exact J.inv_mem h.2

/-- The case-(b) calculation retains the other initial center and radial
whisker while selecting outside the same original normal subgroup. -/
theorem resolution_end_excluded_case_b
    (J : Subgroup (FundamentalGroup X b)) [J.Normal]
    (p : Path b z0) (q : Path b z1)
    (ra0 : Path z0 a0) (rc0 : Path z0 c0) (rl0 : Path z0 l0) (rr0 : Path z0 r0)
    (ra1 : Path z1 a1) (rc1 : Path z1 c1) (rl1 : Path z1 l1) (rr1 : Path z1 r1)
    (U0 : Path a0 c0) (L0 : Path l0 a0) (R0 : Path r0 c0)
    (U1 : Path a1 c1) (L1 : Path l1 a1) (R1 : Path r1 c1)
    (hU0 : U0.Homotopic (ra0.symm.trans rc0))
    (hL0 : L0.Homotopic (rl0.symm.trans ra0))
    (hR0 : R0.Homotopic (rr0.symm.trans rc0))
    (hU1 : U1.Homotopic (ra1.symm.trans rc1))
    (hL1 : L1.Homotopic (rl1.symm.trans ra1))
    (hR1 : R1.Homotopic (rr1.symm.trans rc1))
    (a : Path a1 a0) (β : Path r0 l1) (c : Path c1 c0) (d : Path l0 r1)
    (hold : q.whiskeredLoopClass
      (((((ra1.trans a).trans ra0.symm).trans ((rr0.trans β).trans rl1.symm)).trans
        ((rc1.trans c).trans rc0.symm)).trans ((rl0.trans d).trans rr1.symm)) ∉ J) :
    (q.trans ra1).whiskeredLoopClass (((a.trans U0).trans c.symm).trans U1.symm) ∉ J ∨
      (q.trans ra1).whiskeredLoopClass
        (((((((a.trans L0.symm).trans d).trans R1).trans c).trans R0.symm).trans
          β).trans L1) ∉ J := by
  classical
  by_contra h
  push Not at h
  obtain ⟨hFirst, hSecond⟩ := resolution_end_words_case_b p q
    ra0 rc0 rl0 rr0 ra1 rc1 rl1 rr1 U0 L0 R0 U1 L1 R1
    hU0 hL0 hR0 hU1 hL1 hR1 a β c d
  have hOld := (resolution_words_case_b q p
    ((ra1.trans a).trans ra0.symm) ((rc1.trans c).trans rc0.symm)
    ((rr0.trans β).trans rl1.symm) ((rl0.trans d).trans rr1.symm)).1
  rw [← basedPathWord_radial, ← basedPathWord_radial,
    ← basedPathWord_radial, ← basedPathWord_radial] at hOld
  apply hold
  apply J.inv_mem_iff.mp
  change basedPathWord q q _ ∈ J
  rw [hOld]
  apply old_word_mem_of_case_b J
  · rw [← hFirst, basedPathWord_loop]
    exact J.inv_mem h.1
  · rw [← hSecond, basedPathWord_loop]
    exact J.inv_mem h.2

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.ResolutionEndHomotopies
section
set_option maxHeartbeats 1200000
/-!
# Radial homotopies of the actual marked resolution ends

The original tube map sends each complete endpoint square into the mark.
Its three literal polygonal end paths therefore deform, with endpoints
fixed in that mark, through the same four radial paths at each end.
See Dehn039, sections 6--7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The actual three end paths and their four shared radial paths in the
original target mark, retaining every parameter and all five target points. -/
structure MarkedResolutionEndData {X : Type*} [TopologicalSpace X]
    (Fmark : Set X) (τ : C3 → X) (b : ℝ) (t : unitInterval) where
  z : Fmark
  a : Fmark
  c : Fmark
  l : Fmark
  r : Fmark
  z_val : (z : X) = τ ((0, 0), (t : ℝ))
  a_val : (a : X) = τ ((-1, 1), (t : ℝ))
  c_val : (c : X) = τ ((1, 1), (t : ℝ))
  l_val : (l : X) = τ ((-1, -1), (t : ℝ))
  r_val : (r : X) = τ ((1, -1), (t : ℝ))
  ra : Path z a
  rc : Path z c
  rl : Path z l
  rr : Path z r
  U : Path a c
  L : Path l a
  R : Path r c
  ra_val : ∀ s : unitInterval, (ra s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((-1, 1), (t : ℝ)) (s : ℝ))
  rc_val : ∀ s : unitInterval, (rc s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((1, 1), (t : ℝ)) (s : ℝ))
  rl_val : ∀ s : unitInterval, (rl s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((-1, -1), (t : ℝ)) (s : ℝ))
  rr_val : ∀ s : unitInterval, (rr s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((1, -1), (t : ℝ)) (s : ℝ))
  U_val : ∀ s : unitInterval, (U s : X) = τ (strip b true ((t : ℝ), 2 * (s : ℝ) - 1))
  L_val : ∀ s : unitInterval, (L s : X) = τ (alternate b false ((t : ℝ), 2 * (s : ℝ) - 1))
  R_val : ∀ s : unitInterval, (R s : X) = τ (alternate b true ((t : ℝ), 2 * (s : ℝ) - 1))
  U_homotopic : U.Homotopic (ra.symm.trans rc)
  L_homotopic : L.Homotopic (rl.symm.trans ra)
  R_homotopic : R.Homotopic (rr.symm.trans rc)

/-- Construct the shared radial paths and all three endpoint-relative
homotopies from the original tube map on one complete marked end square. -/
theorem nonempty_marked_resolution_end_data
    {X : Type*} [TopologicalSpace X] {Fmark : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ tube)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    {b : ℝ} (hb : b < 1) (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    Nonempty (MarkedResolutionEndData Fmark τ b t) := by
  have hconv : Convex ℝ (endSquare (t : ℝ)) :=
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_singleton (t : ℝ))
  have htube (x : endSquare (t : ℝ)) : (x : C3) ∈ tube := by
    refine ⟨x.property.1, ?_⟩
    have hx : (x : C3).2 = (t : ℝ) := x.property.2
    rw [hx]
    exact t.property
  let f : C(endSquare (t : ℝ), Fmark) :=
    { toFun := fun x ↦ ⟨τ x, hτmark x (htube x) (by
        have hx : (x : C3).2 = (t : ℝ) := x.property.2
        rwa [hx])⟩
      continuous_toFun :=
        (hτ.comp_continuous continuous_subtype_val htube).subtype_mk _ }
  let a : endSquare (t : ℝ) := ⟨((-1, 1), (t : ℝ)), by norm_num [endSquare]⟩
  let c : endSquare (t : ℝ) := ⟨((1, 1), (t : ℝ)), by norm_num [endSquare]⟩
  let l : endSquare (t : ℝ) := ⟨((-1, -1), (t : ℝ)), by norm_num [endSquare]⟩
  let r : endSquare (t : ℝ) := ⟨((1, -1), (t : ℝ)), by norm_num [endSquare]⟩
  let radial (x : endSquare (t : ℝ)) : Path (endCenter t) x :=
    Path.segmentIn (endSquare (t : ℝ)) (endCenter t) x
      (hconv.segment_subset (endCenter t).property x.property)
  have hpath (alternatePair positive : Bool) (x y : endSquare (t : ℝ))
      (hx : (x : C3) = resolutionMap 0 alternatePair positive ((t : ℝ), -1))
      (hy : (y : C3) = resolutionMap 0 alternatePair positive ((t : ℝ), 1)) :
      ∃ P : Path x y,
        (∀ s : unitInterval, (P s : C3) =
          resolutionMap b alternatePair positive ((t : ℝ), 2 * (s : ℝ) - 1)) ∧
        (P.map f.continuous).Homotopic
          (((radial x).map f.continuous).symm.trans ((radial y).map f.continuous)) := by
    obtain ⟨x', y', P, _, _, hx', hy', hP, _, _, _, _⟩ :=
      exists_resolution_end_path (X := Fmark) hb t alternatePair positive
    have hxx : x = x' := Subtype.ext (hx.trans hx'.symm)
    have hyy : y = y' := Subtype.ext (hy.trans hy'.symm)
    let P' := P.cast hxx hyy
    have hhom : P'.Homotopic ((radial x).symm.trans (radial y)) :=
      Path.homotopic_of_convex_range hconv Subset.rfl P'
        ((radial x).symm.trans (radial y)) (fun s ↦ (P' s).property)
        (fun s ↦ (((radial x).symm.trans (radial y)) s).property)
    refine ⟨P', hP, ?_⟩
    have h := hhom.map f
    rw [Path.map_trans, ← Path.map_symm] at h
    exact h
  obtain ⟨U, hU, hUhom⟩ := hpath false true a c
    (by norm_num [a, resolutionMap, strip, signedHeight, height])
    (by norm_num [c, resolutionMap, strip, signedHeight, height])
  obtain ⟨L, hL, hLhom⟩ := hpath true false l a
    (by norm_num [l, resolutionMap, alternate, signedHeight, height])
    (by norm_num [a, resolutionMap, alternate, signedHeight, height])
  obtain ⟨R, hR, hRhom⟩ := hpath true true r c
    (by norm_num [r, resolutionMap, alternate, signedHeight, height])
    (by norm_num [c, resolutionMap, alternate, signedHeight, height])
  refine ⟨{
    z := f (endCenter t), a := f a, c := f c, l := f l, r := f r
    z_val := rfl, a_val := rfl, c_val := rfl, l_val := rfl, r_val := rfl
    ra := (radial a).map f.continuous, rc := (radial c).map f.continuous
    rl := (radial l).map f.continuous, rr := (radial r).map f.continuous
    U := U.map f.continuous, L := L.map f.continuous, R := R.map f.continuous
    ra_val := fun _ ↦ rfl, rc_val := fun _ ↦ rfl
    rl_val := fun _ ↦ rfl, rr_val := fun _ ↦ rfl
    U_val := ?_, L_val := ?_, R_val := ?_
    U_homotopic := hUhom, L_homotopic := hLhom, R_homotopic := hRhom }⟩
  · intro s
    exact congrArg τ (hU s)
  · intro s
    exact congrArg τ (hL s)
  · intro s
    exact congrArg τ (hR s)

/-- Both marked end squares provide the six radial homotopies needed for
the two actual resolution-word calculations. No end-path homotopy or word
identity is an input: only the original tube map and its full marked ends. -/
theorem exists_marked_resolution_end_word_calculations
    {X : Type*} [TopologicalSpace X] {Fmark : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ tube)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    {b : ℝ} (hb : b < 1) :
    ∃ (E0 : MarkedResolutionEndData Fmark τ b 0)
      (E1 : MarkedResolutionEndData Fmark τ b 1),
      (∀ (base : Fmark) (p : Path base E0.z) (q : Path base E1.z)
        (a : Path E0.a E1.a) (β : Path E1.r E1.l)
        (c : Path E1.c E0.c) (d : Path E0.l E0.r),
        let A := basedPathWord (p.trans E0.ra) (q.trans E1.ra) a
        let B := basedPathWord (q.trans E1.rr) (q.trans E1.rl) β
        let C := basedPathWord (q.trans E1.rc) (p.trans E0.rc) c
        let D := basedPathWord (p.trans E0.rl) (p.trans E0.rr) d
        basedPathWord (p.trans E0.ra) (p.trans E0.ra)
            (((a.trans E1.U).trans c).trans E0.U.symm) = A * C ∧
          basedPathWord (p.trans E0.ra) (p.trans E0.ra)
            (((((((a.trans E1.L.symm).trans β.symm).trans E1.R).trans c).trans
              E0.R.symm).trans d.symm).trans E0.L) = A * B⁻¹ * C * D⁻¹) ∧
      (∀ (base : Fmark) (p : Path base E0.z) (q : Path base E1.z)
        (a : Path E1.a E0.a) (β : Path E0.r E1.l)
        (c : Path E1.c E0.c) (d : Path E0.l E1.r),
        let A := basedPathWord (q.trans E1.ra) (p.trans E0.ra) a
        let B := basedPathWord (p.trans E0.rr) (q.trans E1.rl) β
        let C := basedPathWord (q.trans E1.rc) (p.trans E0.rc) c
        let D := basedPathWord (p.trans E0.rl) (q.trans E1.rr) d
        basedPathWord (q.trans E1.ra) (q.trans E1.ra)
            (((a.trans E0.U).trans c.symm).trans E1.U.symm) = A * C⁻¹ ∧
          basedPathWord (q.trans E1.ra) (q.trans E1.ra)
            (((((((a.trans E0.L.symm).trans d).trans E1.R).trans c).trans
              E0.R.symm).trans β).trans E1.L) = A * D * C * B) := by
  obtain ⟨E0⟩ := nonempty_marked_resolution_end_data τ hτ hτmark hb 0 (Or.inl rfl)
  obtain ⟨E1⟩ := nonempty_marked_resolution_end_data τ hτ hτmark hb 1 (Or.inr rfl)
  refine ⟨E0, E1, ?_, ?_⟩
  · intro base p q a β c d
    exact resolution_end_words_case_a p q E0.ra E0.rc E0.rl E0.rr
      E1.ra E1.rc E1.rl E1.rr E0.U E0.L E0.R E1.U E1.L E1.R
      E0.U_homotopic E0.L_homotopic E0.R_homotopic
      E1.U_homotopic E1.L_homotopic E1.R_homotopic a β c d
  · intro base p q a β c d
    exact resolution_end_words_case_b p q E0.ra E0.rc E0.rl E0.rr
      E1.ra E1.rc E1.rl E1.rr E0.U E0.L E0.R E1.U E1.L E1.R
      E0.U_homotopic E0.L_homotopic E0.R_homotopic
      E1.U_homotopic E1.L_homotopic E1.R_homotopic a β c d

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.StripSourceEndPaths
section
set_option maxHeartbeats 1200000
/-!
# Literal source paths on the two ends of a replacement strip

The same affine interval parameter is used in the source attachment and in
the target end-square homotopies. These paths connect the entire marked rim
of the glued source to the previously computed end words.
See Dehn039, sections 5--7.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The negative and positive corners at one longitudinal parameter. -/
def stripSourceCorner (t : unitInterval) (positive : Bool) : source :=
  ⟨((t : ℝ), if positive then 1 else -1), t.property, by cases positive <;> norm_num⟩

/-- The whole transverse source edge with its literal increasing parameter. -/
def stripSourceEndPath (t : unitInterval) :
    Path (stripSourceCorner t false) (stripSourceCorner t true) where
  toFun s := ⟨((t : ℝ), 2 * (s : ℝ) - 1), t.property, by
    constructor <;> linarith [s.property.1, s.property.2]⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; norm_num [stripSourceCorner]
  target' := by apply Subtype.ext; norm_num [stripSourceCorner]

theorem stripSourceEndPath_val (t s : unitInterval) :
    (stripSourceEndPath t s : P2) = ((t : ℝ), 2 * (s : ℝ) - 1) := rfl

/-- Every source end parameter lies on the complete marked end edges. -/
theorem stripSourceEndPath_mem_ends (t : unitInterval)
    (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    (stripSourceEndPath t s : P2) ∈ stripEnds := by
  refine ⟨?_, (stripSourceEndPath t s).property.2⟩
  simpa only [stripSourceEndPath_val, mem_insert_iff, mem_singleton_iff] using ht

/-- The actual source end path maps entirely to the original target mark. -/
theorem stripSourceEndPath_maps_to_mark
    {X : Type*} {Z : Set X} (τ : C3 → X)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Z)
    {b : ℝ} (hb : b ≤ 1) (alternatePair positive : Bool)
    (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) (s : unitInterval) :
    τ (resolutionMap b alternatePair positive (stripSourceEndPath t s)) ∈ Z :=
  resolution_strip_ends_in_mark τ hτmark hb alternatePair positive
    (stripSourceEndPath_mem_ends t ht s)

/-- The upper path used in the word calculation is the image of this exact
source edge, with every interval parameter unchanged. -/
theorem stripSourceEndPath_upper_value
    {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : C3 → X}
    {b : ℝ} {t : unitInterval} (d : MarkedResolutionEndData Z τ b t) (s : unitInterval) :
    τ (strip b true (stripSourceEndPath t s)) = (d.U s : X) := (d.U_val s).symm

theorem stripSourceEndPath_left_value
    {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : C3 → X}
    {b : ℝ} {t : unitInterval} (d : MarkedResolutionEndData Z τ b t) (s : unitInterval) :
    τ (alternate b false (stripSourceEndPath t s)) = (d.L s : X) := (d.L_val s).symm

theorem stripSourceEndPath_right_value
    {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : C3 → X}
    {b : ℝ} {t : unitInterval} (d : MarkedResolutionEndData Z τ b t) (s : unitInterval) :
    τ (alternate b true (stripSourceEndPath t s)) = (d.R s : X) := (d.R_val s).symm

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.UpperResolutionSources
section
set_option maxHeartbeats 1200000
/-!
# Actual source copies of the upper resolution

Two prescribed attachments and their actual square normalization retain
three complete source copies and exactly their prescribed interval fibers.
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

/-- Actual finite PL copies and the two complete attaching fiber equations. -/
structure UpperResolutionSources
    {EA EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    (SA : Set EA) (SC : Set EC) (Sstrip : Set P2)
    (pA : I01 → EA) (pC : I01 → EC) (pminus pplus : I01 → Sstrip)
    (fA : EA → X) (fS : P2 → X) (fC : EC → X) (g : V2 → X) where
  nA : SA ≃ₜ TR
  nS : Sstrip ≃ₜ TL
  m : T ≃ₜ TR
  nC : SC ≃ₜ TL
  H : D ≃ₜ T
  pl_nA : nA.IsFinitePL
  pl_nS : nS.IsFinitePL
  pl_m : m.IsFinitePL
  pl_nC : nC.IsFinitePL
  pl_H : H.IsFinitePL
  fiberAS : ∀ (x : SA) (y : Sstrip), (nA x : P2) = nS y ↔
    ∃! t : I01, (x : EA) = pA t ∧ y = pminus t
  fiberC : ∀ (x : T) (y : SC), (m x : P2) = nC y ↔
    ∃! t : I01, (x : P2) = nS (pplus t) ∧ (y : EC) = pC t
  keepA : ∀ x : SA, g (H.symm (rightDiskCopy m (rightDiskCopy nA x))) = fA x
  keepS : ∀ x : Sstrip, g (H.symm (rightDiskCopy m (leftDiskCopy nS x))) = fS x
  keepC : ∀ x : SC, g (H.symm (leftDiskCopy nC x)) = fC x

namespace UpperResolutionSources

variable {EA EC X : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {SA : Set EA} {SC : Set EC} {Sstrip : Set P2}
  {pA : I01 → EA} {pC : I01 → EC} {pminus pplus : I01 → Sstrip}
  {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
  (s : UpperResolutionSources SA SC Sstrip pA pC pminus pplus fA fS fC g)

def jA (x : SA) : V2 := s.H.symm (rightDiskCopy s.m (rightDiskCopy s.nA x))

def jS (x : Sstrip) : V2 := s.H.symm (rightDiskCopy s.m (leftDiskCopy s.nS x))

def jC (x : SC) : V2 := s.H.symm (leftDiskCopy s.nC x)

theorem embeddings : Topology.IsEmbedding s.jA ∧ Topology.IsEmbedding s.jS ∧
    Topology.IsEmbedding s.jC := by
  have h := Topology.IsEmbedding.subtypeVal.comp s.H.symm.isEmbedding
  exact ⟨(h.comp (rightDiskCopy_isEmbedding s.m)).comp (rightDiskCopy_isEmbedding s.nA),
    (h.comp (rightDiskCopy_isEmbedding s.m)).comp (leftDiskCopy_isEmbedding s.nS),
    h.comp (leftDiskCopy_isEmbedding s.nC)⟩

/-- The original exterior disks and the complete original strip cover the square. -/
theorem cover : (range s.jA ∪ range s.jS) ∪ range s.jC = D := by
  ext y
  constructor
  · rintro ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;> exact (s.H.symm _).property
  · intro hy
    rcases diskCopies_cover s.m s.nC (s.H ⟨y, hy⟩) with ⟨z, hz⟩ | ⟨x, hx⟩
    · rcases diskCopies_cover s.nA s.nS z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl (Or.inl ⟨x, by
          simpa only [jA, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz⟩)
      · exact Or.inl (Or.inr ⟨x, by
          simpa only [jS, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz⟩)
    · exact Or.inr ⟨x, by
        simpa only [jC, Homeomorph.symm_apply_apply] using
          congrArg (fun z : T ↦ (s.H.symm z : V2)) hx⟩

/-- The exact preimage of every target set under the same normalized map. -/
theorem preimage (U : Set X) : D ∩ g ⁻¹' U =
    (s.jA '' {x : SA | fA x ∈ U} ∪ s.jS '' {x : Sstrip | fS x ∈ U}) ∪
      s.jC '' {x : SC | fC x ∈ U} := by
  ext y
  constructor
  · rintro ⟨hy, hU⟩
    rcases s.cover.symm.subset hy with ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    · exact Or.inl (Or.inl ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jA, s.keepA] using hU, rfl⟩)
    · exact Or.inl (Or.inr ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jS, s.keepS] using hU, rfl⟩)
    · exact Or.inr ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jC, s.keepC] using hU, rfl⟩
  · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact ⟨(s.H.symm _).property, by
        simpa only [mem_preimage, mem_ofPred_eq, jA, s.keepA] using hx⟩
    · exact ⟨(s.H.symm _).property, by
        simpa only [mem_preimage, mem_ofPred_eq, jS, s.keepS] using hx⟩
    · exact ⟨(s.H.symm _).property, by
        simpa only [mem_preimage, mem_ofPred_eq, jC, s.keepC] using hx⟩

end UpperResolutionSources

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedUpperResolution
section
set_option maxHeartbeats 1200000
/-!
# The normalized upper candidate and its actual four-part marked rim

Construct both prescribed attachments and compare the normalized whole rim
inside the original target mark. The old exterior interval parameters and the
two literal strip end parameters give the four-part traversal used in the
normal-subgroup calculation. See Dehn039, sections 5--7.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- Both actual attachments construct the square upper candidate and its
endpoint-relative four-part boundary homotopy in the original mark. -/
theorem exists_normalized_upper_resolution_disk_map_with_sources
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
    ∃ (d0 : MarkedResolutionEndData Z τ (1 / 4) 0)
      (d1 : MarkedResolutionEndData Z τ (1 / 4) 1)
      (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC))
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      Nonempty (UpperResolutionSources SA SC source (fun t ↦ pA t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ strip (1 / 4) true) fC g) ∧
      qA.IsFinitePL ∧ qC.IsFinitePL ∧
      (qA (0 : unitInterval) : EA) = aA ∧ (qA (1 : unitInterval) : EA) = bA ∧
      (qC (0 : unitInterval) : EC) = aC ∧ (qC (1 : unitInterval) : EC) = bC ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      PolyhedralPLInCharts e g D ∧
      g '' D = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      R.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hτmark := fun z hz ht ↦ (hτZ z hz).mpr ht
  obtain ⟨d0⟩ := nonempty_marked_resolution_end_data τ hτ.continuousOn hτmark hb 0 (by simp)
  obtain ⟨d1⟩ := nonempty_marked_resolution_end_data τ hτ.continuousOn hτmark hb 1 (by simp)
  have hSA' : IsFinitePLBallPair P2 SA ((SA ∩ fA ⁻¹' Z) ∪ WA) := hQA ▸ hSA
  have hSC' : IsFinitePLBallPair P2 SC ((SC ∩ fC ⁻¹' Z) ∪ WC) := hQC ▸ hSC
  have hAI := outer_disk_old_rim_is_interval hSA' hWA habA hmarkA
  have hCI := outer_disk_old_rim_is_interval hSC' hWC habC hmarkC
  obtain ⟨qA, hqA, hqA0, hqA1⟩ := hAI.exists_unitInterval_chart_with_endpoints habA
  obtain ⟨qC, hqC, hqC0, hqC1⟩ := hCI.exists_unitInterval_chart_with_endpoints habC
  have hAa : fA aA = (d0.a : X) := by
    rw [d0.a_val]
    simpa only [hpA0] using hleft 0
  have hAb : fA bA = (d1.a : X) := by
    rw [d1.a_val]
    simpa only [hpA1] using hleft 1
  have hCa : fC aC = (d0.c : X) := by
    rw [d0.c_val]
    simpa only [hpC0] using hright 0
  have hCb : fC bC = (d1.c : X) := by
    rw [d1.c_val]
    simpa only [hpC1] using hright 1
  let a : Path d0.a d1.a :=
    { toFun := fun t ↦ ⟨fA (qA t), (qA t).property.2⟩
      continuous_toFun := (hfA.continuousOn.comp_continuous
        (continuous_subtype_val.comp qA.continuous) (fun t ↦ (qA t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fA hqA0).trans hAa)
      target' := Subtype.ext ((congrArg fA hqA1).trans hAb) }
  let cForward : Path d0.c d1.c :=
    { toFun := fun t ↦ ⟨fC (qC t), (qC t).property.2⟩
      continuous_toFun := (hfC.continuousOn.comp_continuous
        (continuous_subtype_val.comp qC.continuous) (fun t ↦ (qC t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fC hqC0).trans hCa)
      target' := Subtype.ext ((congrArg fC hqC1).trans hCb) }
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hL, pL, hpL, hpLval⟩ := exists_arm_parameter (-1)
  obtain ⟨hR, pR, hpR, hpRval⟩ := exists_arm_parameter 1
  have hLQ : arm (-1) ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hRQ : arm 1 ⊆ stripRim := fun _ hx => Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisj : arm (-1) ∩ arm 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hn : x.2 = -1 := hx.1.2
    have hp : x.2 = 1 := hx.2.2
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
  have hQS : stripRim =
      ((source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
    have hpre : source ∩ (τ ∘ strip (1 / 4) true) ⁻¹' Z = stripEnds :=
      resolution_strip_frontier_preimage τ hτZ hb.le false true
    rw [hpre, stripRim_eq_ends_union_arms]
    ac_rfl
  have hmarkL := resolution_strip_arm_frontier_inter τ hτZ hb.le
    (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  have hmarkR := resolution_strip_arm_frontier_inter τ hτZ hb.le
    (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) false true
  obtain ⟨nA, nS, p, gAS, V, q, hnA, hnS, _, _, _, hnAp, hnSp,
      hgAS, hkeepA, hkeepS, himAS, _, hballAS, _, hV, hq, hqval, hcontact⟩ :=
    exists_marked_interval_disk_map e hcompat hSA hrect hWA hL hWAQ hLQ
      habA hends pA pL hpA hpL hpA0 hpA1 (hpLval 0) (hpLval 1)
      hfA hfS hagreeL Z hQA hmarkA hmarkL hR hRQ hdisj pR hpR
      (hpRval 0) (hpRval 1) hQS hmarkR
  let a0 : SA := ⟨pA 0, hSA.1 (hWAQ (pA 0).property)⟩
  let a1 : SA := ⟨pA 1, hSA.1 (hWAQ (pA 1).property)⟩
  let β : Path a0 a1 :=
    { toFun := fun t ↦ ⟨qA t, (qA t).property.1⟩
      continuous_toFun := (continuous_subtype_val.comp qA.continuous).subtype_mk _
      source' := Subtype.ext (hqA0.trans hpA0.symm)
      target' := Subtype.ext (hqA1.trans hpA1.symm) }
  have hβ : ∀ t : I01, fA (β t) ∈ Z := fun t ↦ (qA t).property.2
  have hseam0 : (nS (stripSourceCorner 0 false) : P2) = nA a0 := by
    have heq : (⟨pL 0, hrect.1 (hLQ (pL 0).property)⟩ : source) =
        stripSourceCorner 0 false := Subtype.ext (hpLval 0)
    rw [← heq]
    exact (hnSp 0).trans (hnAp 0).symm
  have hseam1 : (nA a1 : P2) = nS (stripSourceCorner 1 false) := by
    have heq : (⟨pL 1, hrect.1 (hLQ (pL 1).property)⟩ : source) =
        stripSourceCorner 1 false := Subtype.ext (hpLval 1)
    rw [← heq]
    exact (hnAp 1).trans (hnSp 1).symm
  have hqcorner (t : I01) : (q t : P2) = nS (stripSourceCorner t true) := by
    rw [hqval]
    exact congrArg (fun x : source ↦ (nS x : P2)) (Subtype.ext (hpRval t))
  have hqends : (q (0 : unitInterval) : P2) ≠ q (1 : unitInterval) := by
    intro h
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have hV' : IsFinitePLBallPair ℝ V
      {(nS (stripSourceCorner 0 true) : P2), (nS (stripSourceCorner 1 true) : P2)} := by
    simpa only [hqcorner] using hV
  have hends' : (nS (stripSourceCorner 0 true) : P2) ≠ nS (stripSourceCorner 1 true) := by
    simpa only [hqcorner] using hqends
  have hcontact' : V ∩ gAS ⁻¹' Z =
      {(nS (stripSourceCorner 0 true) : P2), (nS (stripSourceCorner 1 true) : P2)} := by
    simpa only [hqcorner] using hcontact
  have hα (t : I01) : (τ ∘ strip (1 / 4) true) ((stripSourceEndPath 0).symm t) ∈ Z :=
    stripSourceEndPath_maps_to_mark τ hτmark hb.le false true 0 (by simp) _
  have hγ (t : I01) : (τ ∘ strip (1 / 4) true) (stripSourceEndPath 1 t) ∈ Z :=
    stripSourceEndPath_maps_to_mark τ hτmark hb.le false true 1 (by simp) t
  obtain ⟨hB, uB, aB, bB, vB, αB, βB, γB, P, hu, ha, hbB, hv,
    hαlift, hβlift, hγlift, hP, hαtarget, hβtarget, hγtarget, _, _⟩ :=
    exists_marked_attachment_traversal nA nS hgAS.continuousOn hkeepA hkeepS
      hseam0 hseam1 (stripSourceEndPath 0).symm β (stripSourceEndPath 1)
      hα hβ hγ hballAS hV' hends' hcontact'
  have hq0u : (q (0 : unitInterval) : P2) = uB := (hqcorner 0).trans hu.symm
  have hq1v : (q (1 : unitInterval) : P2) = vB := (hqcorner 1).trans hv.symm
  let P0 := (P.map continuous_subtype_val).cast hq0u hq1v
  let P1 := (intervalChartPath qC).cast hqC0.symm hqC1.symm
  let U := (d0.U.symm.trans a).trans d1.U
  have hvalue (t : I01) : (U t : X) = gAS (P0 t) := by
    change (U t : X) = gAS (P t)
    rw [hP]
    dsimp only [U]
    simp only [Path.trans_apply]
    split_ifs
    · rw [hαlift, hkeepS]
      exact (d0.U_val _)
    · rw [hβlift, hkeepA]
      rfl
    · rw [hγlift, hkeepS]
      exact d1.U_val _
  have hagreeC (t : I01) : gAS (q t) = fC (pC t) := by
    rw [hqcorner, hkeepS]
    change τ (strip (1 / 4) true ((t : ℝ), 1)) = fC (pC t)
    rw [(arm_endpoints hb (t : ℝ)).2.1]
    exact (hright t).symm
  obtain ⟨g, R, hg, him, hproper, hRval, hRhom, hsources⟩ :=
    exists_normalized_marked_traversal_with_sources e hcompat hballAS hSC hV hWC
      subset_union_right hWCQ hqends habC q pC hq hpC rfl rfl hpC0 hpC1
      hgAS hfC hagreeC Z rfl hQC hcontact hmarkC
      P0 P1 (fun t ↦ (P t).property.1) (fun t ↦ (qC t).property.1)
      (fun t ↦ (P t).property.2) (fun t ↦ (qC t).property.2)
      d0.c d1.c U cForward hvalue (fun _ ↦ rfl)
  refine ⟨d0, d1, qA, qC, a, cForward.symm, g, R,
    ?_, hqA, hqC, hqA0, hqA1, hqC0, hqC1, fun _ ↦ rfl, ?_, hg, ?_,
    hproper, hRval, hRhom⟩
  · obtain ⟨m, nC, H, pC', hsources⟩ := hsources
    dsimp only at hsources
    obtain ⟨hm, hnC, hH, _, _, _, _, _, _, hkeepAS, hkeepC, hfiberC, _⟩ := hsources
    refine ⟨⟨nA, nS, m, nC, H, ?_, ?_, hm, hnC, hH, ?_, ?_, ?_, ?_, hkeepC⟩⟩
    · assumption
    · assumption
    · intro x y
      have hfiber := prescribed_interval_source_eq_iff
        (hWAQ.trans hSA.1) (hLQ.trans hrect.1) nA nS pA pL p hnAp hnSp x y
      constructor
      · intro hxy
        have huniq := prescribed_interval_source_existsUnique
          (hWAQ.trans hSA.1) (hLQ.trans hrect.1) nA nS pA pL p hnAp hnSp x y hxy
        simpa only [hpLval, Subtype.ext_iff] using huniq
      · rintro ⟨t, ht, _⟩
        apply hfiber.mpr
        refine ⟨t, ht.1, ?_⟩
        simpa only [hpLval] using congrArg Subtype.val ht.2
    · intro x y
      have heq : (H.symm (rightDiskCopy m x) : V2) = H.symm (leftDiskCopy nC y) ↔
          (m x : P2) = nC y := by
        constructor
        · intro h
          exact congrArg Subtype.val (H.symm.injective (Subtype.ext h))
        · intro h
          exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext h)
      rw [← heq]
      simpa only [rightDiskCopy, leftDiskCopy, hqcorner, stripSourceCorner, ↓reduceIte] using
        hfiberC x y
    · intro x
      dsimp only [rightDiskCopy]
      rw [hkeepAS, hkeepA]
    · intro x
      dsimp only [rightDiskCopy, leftDiskCopy]
      rw [hkeepAS, hkeepS]
  · intro t
    simp only [Path.symm_symm]
    rfl
  · rw [him, himAS]
    simp only [image_image, Function.comp_def]

/-- Both actual attachments construct the square upper candidate and its
endpoint-relative four-part boundary homotopy in the original mark. -/
theorem exists_normalized_upper_resolution_disk_map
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
    ∃ (d0 : MarkedResolutionEndData Z τ (1 / 4) 0)
      (d1 : MarkedResolutionEndData Z τ (1 / 4) 1)
      (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC))
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      qA.IsFinitePL ∧ qC.IsFinitePL ∧
      (qA (0 : unitInterval) : EA) = aA ∧ (qA (1 : unitInterval) : EA) = bA ∧
      (qC (0 : unitInterval) : EC) = aC ∧ (qC (1 : unitInterval) : EC) = bC ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      PolyhedralPLInCharts e g D ∧
      g '' D = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      R.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c) := by
  obtain ⟨d0, d1, qA, qC, a, c, g, R, _, h⟩ :=
    exists_normalized_upper_resolution_disk_map_with_sources e hcompat hSA hSC hWA hWC
      hWAQ hWCQ habA habC pA pC hpA hpC hpA0 hpA1 hpC0 hpC1 hfA hfC hτ hleft hright
      Z hτZ hQA hQC hmarkA hmarkC
  exact ⟨d0, d1, qA, qC, a, c, g, R, h⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MarkedOutgoingTraversal
section
set_option maxHeartbeats 1200000
/-!
# Actual outgoing attachments carrying marked source traversals

The three original source paths are transported through the constructed
source identifications. Their incoming parameters can be taken in either
order, retaining the same prescribed whole-interval attachment charts.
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
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)

/-- Construct an outgoing marked attachment and an actual retained-rim path
with its literal three-part target traversal. The parameters `s,t` allow
either orientation of the incoming source path without changing the charts. -/
theorem exists_marked_outgoing_traversal_with_sources
    {E0 E1 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 V1 : Set E1}
    {a0 b0 : E0} {a1 b1 c1 d1 : E1}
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
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (hV1 : IsFinitePLBallPair ℝ V1 {c1, d1}) (hV1Q : V1 ⊆ Q1)
    (hdisj : W1 ∩ V1 = ∅) (pV : I01 ≃ₜ V1) (hpV : pV.IsFinitePL)
    (hpV0 : (pV i0 : E1) = c1) (hpV1 : (pV i1 : E1) = d1)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hmarkV : V1 ∩ f1 ⁻¹' Z = {c1, d1})
    (s t : I01) (α : Path c1 (p1 s : E1)) (β : Path (p0 s : E0) (p0 t : E0))
    (γ : Path (p1 t : E1) d1)
    (hαS : ∀ r : I01, α r ∈ S1) (hβS : ∀ r : I01, β r ∈ S0)
    (hγS : ∀ r : I01, γ r ∈ S1)
    (hαZ : ∀ r : I01, f1 (α r) ∈ Z) (hβZ : ∀ r : I01, f0 (β r) ∈ Z)
    (hγZ : ∀ r : I01, f1 (γ r) ∈ Z)
    {x0 x1 x2 x3 : Z} (A : Path x0 x1) (B : Path x1 x2) (C : Path x2 x3)
    (hA : ∀ r : I01, (A r : X) = f1 (α r))
    (hB : ∀ r : I01, (B r : X) = f0 (β r))
    (hC : ∀ r : I01, (C r : X) = f1 (γ r)) :
    ∃ (g : P2 → X) (V : Set P2) (q : I01 ≃ₜ V)
      (P : Path (q i0 : P2) (q i1 : P2)),
      PolyhedralPLInCharts e g T ∧ g '' T = f0 '' S0 ∪ f1 '' S1 ∧
      IsFinitePLBallPair P2 T ((T ∩ g ⁻¹' Z) ∪ V) ∧
      IsFinitePLBallPair ℝ V {(q i0 : P2), (q i1 : P2)} ∧ q.IsFinitePL ∧
      (q i0 : P2) ≠ q i1 ∧ V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} ∧
      (∀ r : I01, g (q r) = f1 (pV r)) ∧
      (∀ r : I01, P r ∈ T) ∧ (∀ r : I01, g (P r) ∈ Z) ∧
      (∀ r : I01, (((A.trans B).trans C) r : X) = g (P r)) ∧
      ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE),
        n0.IsFinitePL ∧ n1.IsFinitePL ∧ p.IsFinitePL ∧
        (∀ r : I01, (n0 ⟨p0 r, hS0.1 (hW0Q (p0 r).property)⟩ : P2) = p r) ∧
        (∀ r : I01, (n1 ⟨p1 r, hS1.1 (hW1Q (p1 r).property)⟩ : P2) = p r) ∧
        Topology.IsEmbedding (fun x : S0 ↦ (n0 x : P2)) ∧
        Topology.IsEmbedding (fun x : S1 ↦ (n1 x : P2)) ∧
        range (fun x : S0 ↦ (n0 x : P2)) ∪ range (fun x : S1 ↦ (n1 x : P2)) = T ∧
        (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
        (∀ (x : S0) (y : S1), (n0 x : P2) = n1 y ↔
          ∃! r : I01, (x : E0) = p0 r ∧ (y : E1) = p1 r) ∧
        (∀ U : Set X, T ∩ g ⁻¹' U =
          (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
          (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
        V = (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1) ∧
        ∀ r : I01, (q r : P2) = n1 ⟨pV r, hS1.1 (hV1Q (pV r).property)⟩ := by
  obtain ⟨n0, n1, p, g, V, q, hn0, hn1, hp, _, _, hn0p, hn1p,
    hg, hg0, hg1, himage, hpre, hball, hVeq, hV, hq, hqval, hcontact⟩ :=
    exists_marked_interval_disk_map e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q hab0 hab1
      p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree Z hQ0 hmark0 hmark1
      hV1 hV1Q hdisj pV hpV hpV0 hpV1 hQ1 hmarkV
  let a0' : S0 := ⟨p0 s, hS0.1 (hW0Q (p0 s).property)⟩
  let b0' : S0 := ⟨p0 t, hS0.1 (hW0Q (p0 t).property)⟩
  let a1' : S1 := ⟨p1 s, hS1.1 (hW1Q (p1 s).property)⟩
  let b1' : S1 := ⟨p1 t, hS1.1 (hW1Q (p1 t).property)⟩
  let u : S1 := ⟨c1, hS1.1 (hV1Q (hV1.1 (Or.inl rfl)))⟩
  let v : S1 := ⟨d1, hS1.1 (hV1Q (hV1.1 (Or.inr rfl)))⟩
  let αS : Path u a1' :=
    { toFun r := ⟨α r, hαS r⟩
      continuous_toFun := α.continuous.subtype_mk _
      source' := Subtype.ext α.source
      target' := Subtype.ext α.target }
  let βS : Path a0' b0' :=
    { toFun r := ⟨β r, hβS r⟩
      continuous_toFun := β.continuous.subtype_mk _
      source' := Subtype.ext β.source
      target' := Subtype.ext β.target }
  let γS : Path b1' v :=
    { toFun r := ⟨γ r, hγS r⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hq0 : (q i0 : P2) = n1 u := by
    rw [hqval]
    exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext hpV0)
  have hq1 : (q i1 : P2) = n1 v := by
    rw [hqval]
    exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext hpV1)
  have hends : (q i0 : P2) ≠ q i1 := by
    intro heq
    have h01 := congrArg (fun r : I01 ↦ (r : ℝ)) (q.injective (Subtype.ext heq))
    norm_num at h01
  have hV' : IsFinitePLBallPair ℝ V {(n1 u : P2), (n1 v : P2)} := by
    simpa only [hq0, hq1] using hV
  have hends' : (n1 u : P2) ≠ n1 v := by simpa only [hq0, hq1] using hends
  have hcontact' : V ∩ g ⁻¹' Z = {(n1 u : P2), (n1 v : P2)} := by
    simpa only [hq0, hq1] using hcontact
  obtain ⟨_, uB, aB, bB, vB, αB, βB, γB, P, hu, _, _, hv,
    hαlift, hβlift, hγlift, hP, _, _, _, _, _⟩ :=
    exists_marked_attachment_traversal n0 n1 hg.continuousOn hg0 hg1
      ((hn1p s).trans (hn0p s).symm) ((hn0p t).trans (hn1p t).symm)
      αS βS γS hαZ hβZ hγZ hball hV' hends' hcontact'
  let P' := (P.map continuous_subtype_val).cast (hq0.trans hu.symm) (hq1.trans hv.symm)
  refine ⟨g, V, q, P', hg, himage, hball, hV, hq, hends, hcontact,
    ?_, fun r ↦ (P r).property.1, fun r ↦ (P r).property.2, ?_,
    n0, n1, p, hn0, hn1, hp, hn0p, hn1p,
    Topology.IsEmbedding.subtypeVal.comp n0.isEmbedding,
    Topology.IsEmbedding.subtypeVal.comp n1.isEmbedding,
    ?_, hg0, hg1, ?_, hpre, hVeq, hqval⟩
  · intro r
    rw [hqval, hg1]
  · intro r
    change (((A.trans B).trans C) r : X) = g (P r)
    rw [hP]
    simp only [Path.trans_apply]
    split_ifs
    · rw [hαlift, hg1]
      exact hA _
    · rw [hβlift, hg0]
      exact hB _
    · rw [hγlift, hg1]
      exact hC _
  · ext y
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Or.inl (n0 x).property
      · exact Or.inr (n1 x).property
    · rintro (hy | hy)
      · exact Or.inl ⟨n0.symm ⟨y, hy⟩, congrArg Subtype.val (n0.apply_symm_apply ⟨y, hy⟩)⟩
      · exact Or.inr ⟨n1.symm ⟨y, hy⟩, congrArg Subtype.val (n1.apply_symm_apply ⟨y, hy⟩)⟩
  · intro x y
    constructor
    · exact prescribed_interval_source_existsUnique (hW0Q.trans hS0.1) (hW1Q.trans hS1.1)
        n0 n1 p0 p1 p hn0p hn1p x y
    · rintro ⟨r, hr, _⟩
      exact (prescribed_interval_source_eq_iff (hW0Q.trans hS0.1) (hW1Q.trans hS1.1)
        n0 n1 p0 p1 p hn0p hn1p x y).mpr ⟨r, hr⟩

/-- Construct an outgoing marked attachment and an actual retained-rim path
with its literal three-part target traversal. The parameters `s,t` allow
either orientation of the incoming source path without changing the charts. -/
theorem exists_marked_outgoing_traversal
    {E0 E1 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (hcompat : ∀ i j, (e i).symm.trans (e j) ∈ piecewiseAffineGroupoid F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 V1 : Set E1}
    {a0 b0 : E0} {a1 b1 c1 d1 : E1}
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
    (hmark0 : W0 ∩ f0 ⁻¹' Z = {a0, b0})
    (hmark1 : W1 ∩ f1 ⁻¹' Z = {a1, b1})
    (hV1 : IsFinitePLBallPair ℝ V1 {c1, d1}) (hV1Q : V1 ⊆ Q1)
    (hdisj : W1 ∩ V1 = ∅) (pV : I01 ≃ₜ V1) (hpV : pV.IsFinitePL)
    (hpV0 : (pV i0 : E1) = c1) (hpV1 : (pV i1 : E1) = d1)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hmarkV : V1 ∩ f1 ⁻¹' Z = {c1, d1})
    (s t : I01) (α : Path c1 (p1 s : E1)) (β : Path (p0 s : E0) (p0 t : E0))
    (γ : Path (p1 t : E1) d1)
    (hαS : ∀ r : I01, α r ∈ S1) (hβS : ∀ r : I01, β r ∈ S0)
    (hγS : ∀ r : I01, γ r ∈ S1)
    (hαZ : ∀ r : I01, f1 (α r) ∈ Z) (hβZ : ∀ r : I01, f0 (β r) ∈ Z)
    (hγZ : ∀ r : I01, f1 (γ r) ∈ Z)
    {x0 x1 x2 x3 : Z} (A : Path x0 x1) (B : Path x1 x2) (C : Path x2 x3)
    (hA : ∀ r : I01, (A r : X) = f1 (α r))
    (hB : ∀ r : I01, (B r : X) = f0 (β r))
    (hC : ∀ r : I01, (C r : X) = f1 (γ r)) :
    ∃ (g : P2 → X) (V : Set P2) (q : I01 ≃ₜ V)
      (P : Path (q i0 : P2) (q i1 : P2)),
      PolyhedralPLInCharts e g T ∧ g '' T = f0 '' S0 ∪ f1 '' S1 ∧
      IsFinitePLBallPair P2 T ((T ∩ g ⁻¹' Z) ∪ V) ∧
      IsFinitePLBallPair ℝ V {(q i0 : P2), (q i1 : P2)} ∧ q.IsFinitePL ∧
      (q i0 : P2) ≠ q i1 ∧ V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} ∧
      (∀ r : I01, g (q r) = f1 (pV r)) ∧
      (∀ r : I01, P r ∈ T) ∧ (∀ r : I01, g (P r) ∈ Z) ∧
      ∀ r : I01, (((A.trans B).trans C) r : X) = g (P r)  := by
  obtain ⟨g, V, q, P, hg, himage, hball, hV, hq, hends, hcontact,
    hqmap, hPS, hPZ, hPval, _⟩ :=
    exists_marked_outgoing_traversal_with_sources e hcompat hS0 hS1 hW0 hW1 hW0Q hW1Q
      hab0 hab1 p0 p1 hp0 hp1 hp00 hp01 hp10 hp11 hf0 hf1 hagree Z hQ0 hmark0 hmark1
      hV1 hV1Q hdisj pV hpV hpV0 hpV1 hQ1 hmarkV s t α β γ hαS hβS hγS hαZ hβZ hγZ
      A B C hA hB hC
  exact ⟨g, V, q, P, hg, himage, hball, hV, hq, hends, hcontact, hqmap, hPS, hPZ, hPval⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Arcs.Mathlib.InteriorIntervalComplement
section
set_option maxHeartbeats 1200000
/-!
# The two ends outside an interior PL subinterval

Use the original interval chart to locate the two ends of a prescribed
interior subinterval. The two closed remaining pieces are finite PL intervals
with exact singleton contacts. This is used for the middle source rim in
Dehn039, sections 3 and 7.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

/-- A closed PL interval strictly inside another leaves two disjoint
closed end intervals. The order of the two interior ends is constructed
from the outer interval, and may agree with either of their given orders. -/
theorem exists_complementary_end_intervals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J W : Set E} {a b u v : E}
    (hJ : IsFinitePLBallPair ℝ J {a, b}) (hW : IsFinitePLBallPair ℝ W {u, v})
    (hWJ : W ⊆ J) (hab : a ≠ b) (huv : u ≠ v)
    (hends : Disjoint W {a, b}) :
    ∃ (L R : Set E) (c d : E),
      ({c, d} : Set E) = {u, v} ∧ c ≠ d ∧
      IsFinitePLBallPair ℝ L {a, c} ∧ IsFinitePLBallPair ℝ R {d, b} ∧
      Disjoint L R ∧ (L ∪ W) ∪ R = J ∧ L ∩ W = {c} ∧ W ∩ R = {d} := by
  obtain ⟨e, he, hea, heb⟩ := hJ.exists_unitInterval_chart_with_endpoints hab
  obtain ⟨f, hf, hval⟩ := he
  have hi : InjOn f (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have himage : f '' Icc (0 : ℝ) 1 = J := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hval ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      exact (hval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))
  have hf0 : f 0 = a := (hval 0).symm.trans hea
  have hf1 : f 1 = b := (hval 1).symm.trans heb
  let tu := e.symm ⟨u, hWJ (hW.1 (Or.inl rfl))⟩
  let tv := e.symm ⟨v, hWJ (hW.1 (Or.inr rfl))⟩
  have htu : f tu = u :=
    (hval tu).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have htv : f tv = v :=
    (hval tv).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have htne : (tu : ℝ) ≠ tv := by
    intro h
    exact huv (htu.symm.trans ((congrArg f h).trans htv))
  let α : ℝ := min tu tv
  let β : ℝ := max tu tv
  have hαβ : α < β := min_lt_max.mpr htne
  have hα : α ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min tu.property.1 tv.property.1, (min_le_left _ _).trans tu.property.2⟩
  have hβ : β ∈ Icc (0 : ℝ) 1 :=
    ⟨tu.property.1.trans (le_max_left _ _), max_le tu.property.2 tv.property.2⟩
  have hpair : ({f α, f β} : Set E) = {u, v} := by
    rcases le_total (tu : ℝ) tv with h | h
    · simp only [α, β, min_eq_left h, max_eq_right h, htu, htv]
    · simp only [α, β, min_eq_right h, max_eq_left h, htu, htv, pair_comm]
  have hαW : f α ∈ W := hW.1 (hpair.subset (Or.inl rfl))
  have hβW : f β ∈ W := hW.1 (hpair.subset (Or.inr rfl))
  have h0α : 0 < α := by
    by_contra h
    have heq : α = 0 := le_antisymm (le_of_not_gt h) hα.1
    exact Set.disjoint_left.mp hends hαW (by rw [heq, hf0]; exact Or.inl rfl)
  have hβ1 : β < 1 := by
    by_contra h
    have heq : β = 1 := le_antisymm hβ.2 (le_of_not_gt h)
    exact Set.disjoint_left.mp hends hβW (by rw [heq, hf1]; exact Or.inr rfl)
  have hmiddle : Icc α β ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hα.1.trans ht.1, ht.2.trans hβ.2⟩
  have hleft : Icc 0 α ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨ht.1, ht.2.trans hα.2⟩
  have hright : Icc β 1 ⊆ Icc (0 : ℝ) 1 :=
    fun _ ht => ⟨hβ.1.trans ht.1, ht.2⟩
  have hWimage : W = f '' Icc α β := by
    have hW' : IsFinitePLBallPair ℝ W {f α, f β} := hpair.symm ▸ hW
    exact hW'.eq_image_Icc_of_subset hf hi hαβ hmiddle (hWJ.trans himage.symm.subset)
  refine ⟨f '' Icc 0 α, f '' Icc β 1, f α, f β, hpair,
    fun h => hαβ.ne (hi hα hβ h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [image_pair, hf0] using
      (isFinitePLBallPair_Icc h0α).image_of_subset hf hleft hi
  · simpa only [image_pair, hf1] using
      (isFinitePLBallPair_Icc hβ1).image_of_subset hf hright hi
  · apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq := hi (hright hy) (hleft hx) hyx
    have hβα := hy.1.trans (heq ▸ hx.2)
    exact hαβ.not_ge hβα
  · have hcover : (Icc 0 α ∪ Icc α β) ∪ Icc β 1 = Icc (0 : ℝ) 1 := by
      rw [Icc_union_Icc_eq_Icc h0α.le hαβ.le,
        Icc_union_Icc_eq_Icc hβ.1 hβ1.le]
    rw [hWimage, ← image_union, ← image_union, hcover, himage]
  · have hinter : Icc 0 α ∩ Icc α β = ({α} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hα.1, le_rfl⟩, ⟨le_rfl, hαβ.le⟩⟩
    have hmap : f '' (Icc 0 α ∩ Icc α β) = f '' Icc 0 α ∩ f '' Icc α β :=
      image_inter_on fun x hx y hy hxy => hi (hmiddle hx) (hleft hy) hxy
    rw [hWimage, ← hmap, hinter, image_singleton]
  · have hinter : Icc α β ∩ Icc β 1 = ({β} : Set ℝ) := by
      ext t
      constructor
      · intro ht
        exact le_antisymm ht.1.2 ht.2.1
      · rintro rfl
        exact ⟨⟨hαβ.le, le_rfl⟩, ⟨le_rfl, hβ.2⟩⟩
    have hmap : f '' (Icc α β ∩ Icc β 1) = f '' Icc α β ∩ f '' Icc β 1 :=
      image_inter_on fun x hx y hy hxy => hi (hright hx) (hmiddle hy) hxy
    rw [hWimage, ← hmap, hinter, image_singleton]

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.MiddleRimIntervals
section
set_option maxHeartbeats 1200000
/-!
# The two retained intervals on the middle exterior disk

Remove the first whole attachment arm from the middle disk's rim.
The second arm lies strictly inside the complementary interval, so its
two complements are the literal old-rim portions. Their endpoint order
is derived from the circle, including the possible crossed order.
See Dehn039, sections 3 and 7, and Hatcher, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn

/-- The two disjoint attachment arms of the middle disk leave exactly
two disjoint old-rim intervals, with all four singleton arm contacts. -/
theorem exists_middle_disk_old_rim_intervals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M Q W Z : Set E} {a b u v : E}
    (hM : IsFinitePLBallPair (ℝ × ℝ) M (((M ∩ Q) ∪ W) ∪ Z))
    (hW : IsFinitePLBallPair ℝ W {a, b}) (hZ : IsFinitePLBallPair ℝ Z {u, v})
    (hab : a ≠ b) (huv : u ≠ v) (hWZ : Disjoint W Z)
    (hWQ : W ∩ Q = {a, b}) (hZQ : Z ∩ Q = {u, v}) :
    ∃ (L R : Set E) (c d : E),
      ({c, d} : Set E) = {u, v} ∧ c ≠ d ∧
      IsFinitePLBallPair ℝ L {a, c} ∧ IsFinitePLBallPair ℝ R {d, b} ∧
      Disjoint L R ∧ L ∪ R = M ∩ Q ∧
      L ∩ W = {a} ∧ R ∩ W = {b} ∧ L ∩ Z = {c} ∧ R ∩ Z = {d} := by
  obtain ⟨J, hJ, hWJcover, hWJi⟩ := hM.exists_boundary_arc_complement hW
    (subset_union_right.trans subset_union_left) hab
  have hZJ : Z ⊆ J := by
    intro x hxZ
    rcases hWJcover.symm.subset (Or.inr hxZ) with hxW | hxJ
    · exact False.elim (Set.disjoint_left.mp hWZ hxW hxZ)
    · exact hxJ
  have hZends : Disjoint Z {a, b} := hWZ.symm.mono Subset.rfl hW.1
  obtain ⟨L, R, c, d, hpair, hcd, hL, hR, hLR, hJcover, hLZ, hZR⟩ :=
    exists_complementary_end_intervals hJ hZ hZJ hab huv hZends
  have hLJ : L ⊆ J := (subset_union_left.trans subset_union_left).trans hJcover.subset
  have hRJ : R ⊆ J := subset_union_right.trans hJcover.subset
  have hLa : a ∈ L := hL.1 (Or.inl rfl)
  have hRb : b ∈ R := hR.1 (Or.inr rfl)
  have hWa : a ∈ W := hW.1 (Or.inl rfl)
  have hWb : b ∈ W := hW.1 (Or.inr rfl)
  have hLW : L ∩ W = {a} := by
    ext x
    constructor
    · rintro ⟨hxL, hxW⟩
      rcases hWJi.subset ⟨hxW, hLJ hxL⟩ with hxa | hxb
      · exact hxa
      · exact False.elim (Set.disjoint_left.mp hLR hxL (hxb ▸ hRb))
    · rintro rfl
      exact ⟨hLa, hWa⟩
  have hRW : R ∩ W = {b} := by
    ext x
    constructor
    · rintro ⟨hxR, hxW⟩
      rcases hWJi.subset ⟨hxW, hRJ hxR⟩ with hxa | hxb
      · exact False.elim (Set.disjoint_left.mp hLR (hxa ▸ hLa) hxR)
      · exact hxb
    · rintro rfl
      exact ⟨hRb, hWb⟩
  have hRZ : R ∩ Z = {d} := by rwa [inter_comm] at hZR
  have hJM : J ⊆ M := (subset_union_right.trans hWJcover.subset).trans hM.1
  have hcQ : c ∈ Q := (hZQ.symm.subset (hpair.subset (Or.inl rfl))).2
  have hdQ : d ∈ Q := (hZQ.symm.subset (hpair.subset (Or.inr rfl))).2
  have hLQ : L ⊆ Q := by
    intro x hxL
    rcases hWJcover.subset (Or.inr (hLJ hxL)) with (hxQ | hxW) | hxZ
    · exact hxQ.2
    · exact (hWQ.symm.subset (hWJi.subset ⟨hxW, hLJ hxL⟩)).2
    · have heq : x = c := hLZ.subset ⟨hxL, hxZ⟩
      exact heq ▸ hcQ
  have hRQ : R ⊆ Q := by
    intro x hxR
    rcases hWJcover.subset (Or.inr (hRJ hxR)) with (hxQ | hxW) | hxZ
    · exact hxQ.2
    · exact (hWQ.symm.subset (hWJi.subset ⟨hxW, hRJ hxR⟩)).2
    · have heq : x = d := hRZ.subset ⟨hxR, hxZ⟩
      exact heq ▸ hdQ
  have hold : L ∪ R = M ∩ Q := by
    apply Subset.antisymm
    · rintro x (hxL | hxR)
      · exact ⟨hJM (hLJ hxL), hLQ hxL⟩
      · exact ⟨hJM (hRJ hxR), hRQ hxR⟩
    · intro x hxQ
      have hxJ : x ∈ J := by
        rcases hWJcover.symm.subset (Or.inl (Or.inl hxQ)) with hxW | hxJ
        · exact (hWJi.symm.subset (hWQ.subset ⟨hxW, hxQ.2⟩)).2
        · exact hxJ
      rcases hJcover.symm.subset hxJ with (hxL | hxZ) | hxR
      · exact Or.inl hxL
      · have hxend := hpair.symm.subset (hZQ.subset ⟨hxZ, hxQ.2⟩)
        rcases hxend with hxc | hxd
        · exact Or.inl (hxc ▸ hL.1 (Or.inr rfl))
        · exact Or.inr (hxd ▸ hR.1 (Or.inl rfl))
      · exact Or.inr hxR
  exact ⟨L, R, c, d, hpair, hcd, hL, hR, hLR, hold, hLW, hRW, hLZ, hRZ⟩

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.AlternateResolutionSources
section
set_option maxHeartbeats 1200000
/-!
# Actual source copies for a chain of four disk attachments

The recorded homeomorphisms determine all five copies in the normalized
disk. Recursive unique-parameter equations record every identification.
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


/-- All actual finite PL source identifications, with complete recursive fibers. -/
structure AlternateResolutionSources
    {EA EM EC X : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    (SA : Set EA) (SM : Set EM) (SC : Set EC) (Sstrip : Set P2)
    (pA : I01 → EA) (pL pR : I01 → EM) (pC : I01 → EC)
    (pminus pplus : I01 → Sstrip)
    (fA : EA → X) (fL : P2 → X) (fM : EM → X) (fR : P2 → X) (fC : EC → X)
    (g : V2 → X) where
  nA : SA ≃ₜ TR
  nL : Sstrip ≃ₜ TL
  mL : T ≃ₜ TR
  nM : SM ≃ₜ TL
  nAML : T ≃ₜ TR
  nR : Sstrip ≃ₜ TL
  mR : T ≃ₜ TR
  nC : SC ≃ₜ TL
  H : D ≃ₜ T
  pl_nA : nA.IsFinitePL
  pl_nL : nL.IsFinitePL
  pl_mL : mL.IsFinitePL
  pl_nM : nM.IsFinitePL
  pl_nAML : nAML.IsFinitePL
  pl_nR : nR.IsFinitePL
  pl_mR : mR.IsFinitePL
  pl_nC : nC.IsFinitePL
  pl_H : H.IsFinitePL
  pR_mem : ∀ t : I01, pR t ∈ SM
  fiberAL : ∀ (x : SA) (y : Sstrip), (nA x : P2) = nL y ↔
    ∃! t : I01, (x : EA) = pA t ∧ y = pplus t
  fiberM : ∀ (x : T) (y : SM), (mL x : P2) = nM y ↔
    ∃! t : I01, (x : P2) = nL (pminus t) ∧ (y : EM) = pL t
  fiberR : ∀ (x : T) (y : Sstrip), (nAML x : P2) = nR y ↔
    ∃! t : I01, (x : P2) = nM ⟨pR t, pR_mem t⟩ ∧ y = pminus t
  fiberC : ∀ (x : T) (y : SC), (mR x : P2) = nC y ↔
    ∃! t : I01, (x : P2) = nR (pplus t) ∧ (y : EC) = pC t
  keepA : ∀ x : SA, g (H.symm (rightDiskCopy mR
    (rightDiskCopy nAML (rightDiskCopy mL (rightDiskCopy nA x))))) = fA x
  keepL : ∀ x : Sstrip, g (H.symm (rightDiskCopy mR
    (rightDiskCopy nAML (rightDiskCopy mL (leftDiskCopy nL x))))) = fL x
  keepM : ∀ x : SM, g (H.symm (rightDiskCopy mR
    (rightDiskCopy nAML (leftDiskCopy nM x)))) = fM x
  keepR : ∀ x : Sstrip, g (H.symm (rightDiskCopy mR (leftDiskCopy nR x))) = fR x
  keepC : ∀ x : SC, g (H.symm (leftDiskCopy nC x)) = fC x


namespace AlternateResolutionSources

variable {EA EM EC X : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  {SA : Set EA} {SM : Set EM} {SC : Set EC} {Sstrip : Set P2}
  {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
  {pminus pplus : I01 → Sstrip}
  {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
  {g : V2 → X}
  (s : AlternateResolutionSources SA SM SC Sstrip pA pL pR pC pminus pplus
    fA fL fM fR fC g)

def jA (x : SA) : V2 := s.H.symm (rightDiskCopy s.mR
  (rightDiskCopy s.nAML (rightDiskCopy s.mL (rightDiskCopy s.nA x))))

def jL (x : Sstrip) : V2 := s.H.symm (rightDiskCopy s.mR
  (rightDiskCopy s.nAML (rightDiskCopy s.mL (leftDiskCopy s.nL x))))

def jM (x : SM) : V2 := s.H.symm (rightDiskCopy s.mR
  (rightDiskCopy s.nAML (leftDiskCopy s.nM x)))

def jR (x : Sstrip) : V2 := s.H.symm (rightDiskCopy s.mR (leftDiskCopy s.nR x))

def jC (x : SC) : V2 := s.H.symm (leftDiskCopy s.nC x)

theorem embeddings : Topology.IsEmbedding s.jA ∧ Topology.IsEmbedding s.jL ∧
    Topology.IsEmbedding s.jM ∧ Topology.IsEmbedding s.jR ∧ Topology.IsEmbedding s.jC := by
  have h := Topology.IsEmbedding.subtypeVal.comp s.H.symm.isEmbedding
  exact ⟨(((h.comp (rightDiskCopy_isEmbedding s.mR)).comp
    (rightDiskCopy_isEmbedding s.nAML)).comp (rightDiskCopy_isEmbedding s.mL)).comp
      (rightDiskCopy_isEmbedding s.nA),
    (((h.comp (rightDiskCopy_isEmbedding s.mR)).comp
    (rightDiskCopy_isEmbedding s.nAML)).comp (rightDiskCopy_isEmbedding s.mL)).comp
      (leftDiskCopy_isEmbedding s.nL),
    ((h.comp (rightDiskCopy_isEmbedding s.mR)).comp
      (rightDiskCopy_isEmbedding s.nAML)).comp (leftDiskCopy_isEmbedding s.nM),
    (h.comp (rightDiskCopy_isEmbedding s.mR)).comp (leftDiskCopy_isEmbedding s.nR),
    h.comp (leftDiskCopy_isEmbedding s.nC)⟩

/-- The five actual copies cover every point of the normalized source disk. -/
theorem cover : (((range s.jA ∪ range s.jL) ∪ range s.jM) ∪ range s.jR) ∪
    range s.jC = D := by
  ext y
  constructor
  · rintro ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
      exact (s.H.symm _).property
  · intro hy
    rcases diskCopies_cover s.mR s.nC (s.H ⟨y, hy⟩) with ⟨z3, hz3⟩ | ⟨x, hx⟩
    · rcases diskCopies_cover s.nAML s.nR z3 with ⟨z2, rfl⟩ | ⟨x, rfl⟩
      · rcases diskCopies_cover s.mL s.nM z2 with ⟨z1, rfl⟩ | ⟨x, rfl⟩
        · rcases diskCopies_cover s.nA s.nL z1 with ⟨x, rfl⟩ | ⟨x, rfl⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, by
              simpa only [jA, Homeomorph.symm_apply_apply] using
                congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, by
              simpa only [jL, Homeomorph.symm_apply_apply] using
                congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x, by
            simpa only [jM, Homeomorph.symm_apply_apply] using
              congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩))
      · exact Or.inl (Or.inr ⟨x, by
          simpa only [jR, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)
    · exact Or.inr ⟨x, by
        simpa only [jC, Homeomorph.symm_apply_apply] using
          congrArg (fun z : T ↦ (s.H.symm z : V2)) hx⟩

/-- All target-set preimages, for the very same normalized map. -/
theorem preimage (U : Set X) : D ∩ g ⁻¹' U =
    (((s.jA '' {x : SA | fA x ∈ U} ∪ s.jL '' {x : Sstrip | fL x ∈ U}) ∪
      s.jM '' {x : SM | fM x ∈ U}) ∪ s.jR '' {x : Sstrip | fR x ∈ U}) ∪
      s.jC '' {x : SC | fC x ∈ U} := by
  ext y
  constructor
  · rintro ⟨hy, hU⟩
    rcases s.cover.symm.subset hy with
      ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jA, s.keepA] using hU, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jL, s.keepL] using hU, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jM, s.keepM] using hU, rfl⟩))
    · exact Or.inl (Or.inr ⟨x, by
        simpa only [mem_preimage, mem_ofPred_eq, jR, s.keepR] using hU, rfl⟩)
    · exact Or.inr ⟨x, by simpa only [mem_preimage, mem_ofPred_eq, jC, s.keepC] using hU, rfl⟩
  · rintro ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
      ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact ⟨(s.H.symm _).property, by simpa only [mem_preimage, mem_ofPred_eq, jA, s.keepA] using hx⟩
    · exact ⟨(s.H.symm _).property, by simpa only [mem_preimage, mem_ofPred_eq, jL, s.keepL] using hx⟩
    · exact ⟨(s.H.symm _).property, by simpa only [mem_preimage, mem_ofPred_eq, jM, s.keepM] using hx⟩
    · exact ⟨(s.H.symm _).property, by simpa only [mem_preimage, mem_ofPred_eq, jR, s.keepR] using hx⟩
    · exact ⟨(s.H.symm _).property, by simpa only [mem_preimage, mem_ofPred_eq, jC, s.keepC] using hx⟩

end AlternateResolutionSources

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedAlternateResolution
section
set_option maxHeartbeats 1200000
/-!
# The normalized alternate resolution and both complete marked rim traversals

Construct all four actual attachments and derive the two retained middle
intervals from the original disk boundary. Both possible endpoint pairings
give the full eight-part marked rim homotopy of the actual normalized disk.
See Dehn039, sections 6--7, and Hatcher, section 3.1, printed pp. 56--57.
-/

set_option autoImplicit false

open Set Metric Geometry TriangleDiskModel

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range rightTriangle)
local notation "TL" => convexHull ℝ (range leftTriangle)
local notation "T" => (TR ∪ TL : Set P2)

/-- The actual alternate square disk retains the four old-rim interval
charts and has the complete eight-part marked traversal for whichever
middle endpoint pairing its original source geometry determines. -/
theorem exists_normalized_alternate_resolution_disk_map_with_sources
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
    (Z : Set X) (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (hmarkA : WA ∩ fA ⁻¹' Z = {aA, bA})
    (hmarkL : LM ∩ fM ⁻¹' Z = {aL, bL})
    (hmarkR : RM ∩ fM ⁻¹' Z = {aR, bR})
    (hmarkC : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : MarkedResolutionEndData Z τ (1 / 4) 0)
      (d1 : MarkedResolutionEndData Z τ (1 / 4) 1)
      (J K : Set EM) (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC)) (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      Nonempty (AlternateResolutionSources SA SM SC source
        (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC g) ∧
      qA.IsFinitePL ∧ qC.IsFinitePL ∧ qD.IsFinitePL ∧ qB.IsFinitePL ∧
      (qA i0 : EA) = aA ∧ (qA i1 : EA) = bA ∧
      (qC i0 : EC) = aC ∧ (qC i1 : EC) = bC ∧
      (qD i0 : EM) = aL ∧ (qB i1 : EM) = bL ∧
      Disjoint J K ∧ J ∪ K = SM ∩ fM ⁻¹' Z ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      PolyhedralPLInCharts e g D ∧
      g '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      ((∃ (d : Path d0.l d0.r) (β : Path d1.r d1.l),
        (qD i1 : EM) = aR ∧ (qB i0 : EM) = bR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
          d1.L.symm).trans β.symm).trans d1.R).trans c)) ∨
      (∃ (d : Path d0.l d1.r) (β : Path d0.r d1.l),
        (qD i1 : EM) = bR ∧ (qB i0 : EM) = aR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a.symm).trans
          d0.L.symm).trans d).trans d1.R).trans c))) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have hτmark := fun z hz ht ↦ (hτZ z hz).mpr ht
  obtain ⟨d0⟩ := nonempty_marked_resolution_end_data τ hτ.continuousOn hτmark hb 0 (by simp)
  obtain ⟨d1⟩ := nonempty_marked_resolution_end_data τ hτ.continuousOn hτmark hb 1 (by simp)
  have hAI := outer_disk_old_rim_is_interval (hQA ▸ hSA) hWA habA hmarkA
  have hCI := outer_disk_old_rim_is_interval (hQC ▸ hSC) hWC habC hmarkC
  obtain ⟨qA, hqA, hqA0, hqA1⟩ := hAI.exists_unitInterval_chart_with_endpoints habA
  obtain ⟨qC, hqC, hqC0, hqC1⟩ := hCI.exists_unitInterval_chart_with_endpoints habC
  have hAa : fA aA = (d0.a : X) := by
    rw [d0.a_val]
    simpa only [hpA0] using hA i0
  have hAb : fA bA = (d1.a : X) := by
    rw [d1.a_val]
    simpa only [hpA1] using hA i1
  have hCa : fC aC = (d0.c : X) := by
    rw [d0.c_val]
    simpa only [hpC0] using hC i0
  have hCb : fC bC = (d1.c : X) := by
    rw [d1.c_val]
    simpa only [hpC1] using hC i1
  have hLa : fM aL = (d0.l : X) := by
    rw [d0.l_val]
    simpa only [hpL0] using hL i0
  have hLb : fM bL = (d1.l : X) := by
    rw [d1.l_val]
    simpa only [hpL1] using hL i1
  have hRa : fM aR = (d0.r : X) := by
    rw [d0.r_val]
    simpa only [hpR0] using hR i0
  have hRb : fM bR = (d1.r : X) := by
    rw [d1.r_val]
    simpa only [hpR1] using hR i1
  let a : Path d0.a d1.a :=
    { toFun t := ⟨fA (qA t), (qA t).property.2⟩
      continuous_toFun := (hfA.continuousOn.comp_continuous
        (continuous_subtype_val.comp qA.continuous) (fun t ↦ (qA t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fA hqA0).trans hAa)
      target' := Subtype.ext ((congrArg fA hqA1).trans hAb) }
  let cForward : Path d0.c d1.c :=
    { toFun t := ⟨fC (qC t), (qC t).property.2⟩
      continuous_toFun := (hfC.continuousOn.comp_continuous
        (continuous_subtype_val.comp qC.continuous) (fun t ↦ (qC t).property.1)).subtype_mk _
      source' := Subtype.ext ((congrArg fC hqC0).trans hCa)
      target' := Subtype.ext ((congrArg fC hqC1).trans hCb) }
  have hrect : IsFinitePLBallPair P2 source stripRim :=
    (isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)).prod
      (isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨hminus, pminus, hpminus, hpminusVal⟩ := exists_arm_parameter (-1)
  obtain ⟨hplus, pplus, hpplus, hpplusVal⟩ := exists_arm_parameter 1
  have hminusQ : arm (-1) ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have hplusQ : arm 1 ⊆ stripRim := fun _ hx ↦ Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisjStrip : arm (-1) ∩ arm 1 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hn : x.2 = -1 := hx.1.2
    have hp : x.2 = 1 := hx.2.2
    linarith
  have hends (u : ℝ) : ((0, u) : P2) ≠ (1, u) := by
    intro heq
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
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
    have hpre := resolution_strip_frontier_preimage τ hτZ hb.le true positive
    simp only [resolutionMap, ↓reduceIte] at hpre
    rw [hpre]
    exact stripRim_eq_ends_union_arms
  have hmark (positive : Bool) (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
      arm u ∩ (τ ∘ alternate (1 / 4) positive) ⁻¹' Z = {(0, u), (1, u)} :=
    resolution_strip_arm_frontier_inter τ hτZ hb.le hu true positive
  have hmarkEnd (positive : Bool) (t : I01) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
      (s : I01) : (τ ∘ alternate (1 / 4) positive) (stripSourceEndPath t s) ∈ Z :=
    stripSourceEndPath_maps_to_mark τ hτmark hb.le true positive t ht s
  have hagreeA (t : I01) : fA (pA t) =
      (τ ∘ alternate (1 / 4) false) (pplus t) := by
    change fA (pA t) = τ (alternate (1 / 4) false (pplus t))
    rw [hpplusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  let αL := ((stripSourceEndPath 0).map continuous_subtype_val).cast rfl (hpplusVal 0)
  let βA := (intervalChartPath qA).cast (hpA0.trans hqA0.symm) (hpA1.trans hqA1.symm)
  let γL := ((stripSourceEndPath 1).symm.map continuous_subtype_val).cast (hpplusVal 1) rfl
  obtain ⟨gAL, V1, q1, PAL, hgAL, himAL, hballAL, hV1, hq1, hq1ends, hcontact1,
    hq1map, hPALS, hPALZ, hPALval, hsAL⟩ :=
    exists_marked_outgoing_traversal_with_sources e hcompat hSA hrect hWA hplus hWAQ hplusQ
      habA (hends 1) pA pplus hpA hpplus hpA0 hpA1 (hpplusVal 0) (hpplusVal 1)
      hfA (hstrip false) hagreeA Z hQA hmarkA (hmark false 1 (by norm_num))
      hminus hminusQ (by rw [inter_comm]; exact hdisjStrip)
      pminus hpminus (hpminusVal 0) (hpminusVal 1) (hrim false)
      (hmark false (-1) (by norm_num)) 0 1 αL βA γL
      (fun t ↦ (stripSourceEndPath 0 t).property) (fun t ↦ (qA t).property.1)
      (fun t ↦ ((stripSourceEndPath 1).symm t).property)
      (hmarkEnd false 0 (by simp)) (fun t ↦ (qA t).property.2)
      (fun t ↦ hmarkEnd false 1 (by simp) _)
      d0.L a d1.L.symm (fun t ↦ d0.L_val t) (fun _ ↦ rfl) (fun t ↦ d1.L_val _)
  let UAL := (d0.L.trans a).trans d1.L.symm
  have hagreeM (t : I01) : gAL (q1 t) = fM (pL t) := by
    rw [hq1map]
    change τ (alternate (1 / 4) false (pminus t)) = fM (pL t)
    rw [hpminusVal, (arm_endpoints hb (t : ℝ)).2.2.2.2.2.2.1]
    exact (hL t).symm
  have hfinish (s t : I01) (P : Path (q1 s : P2) (q1 t : P2))
      (hPS : ∀ r : I01, P r ∈ T) (hPZ : ∀ r : I01, gAL (P r) ∈ Z)
      {z1 z2 : Z} (B : Path z1 z2) (hB : ∀ r : I01, (B r : X) = gAL (P r))
      (αM : Path aR (pL s : EM)) (γM : Path (pL t : EM) bR)
      (hαS : ∀ r : I01, αM r ∈ SM) (hγS : ∀ r : I01, γM r ∈ SM)
      (hαZ : ∀ r : I01, fM (αM r) ∈ Z) (hγZ : ∀ r : I01, fM (γM r) ∈ Z)
      (A : Path d0.r z1) (C : Path z2 d1.r)
      (hAval : ∀ r : I01, (A r : X) = fM (αM r))
      (hCval : ∀ r : I01, (C r : X) = fM (γM r)) :
      ∃ (g : V2 → X) (R : Path d0.c d0.c),
        Nonempty (AlternateResolutionSources SA SM SC source
          (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
          (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
          (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
          fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC g) ∧
        PolyhedralPLInCharts e g D ∧
        g '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
          fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
        (∀ r : I01, (R r : X) = g (squareRimLoop r)) ∧
        R.Homotopic (((d0.R.symm.trans ((A.trans B).trans C)).trans d1.R).trans
          cForward.symm) := by
    obtain ⟨gAML, VM, qM, PM, hgAML, himAML, hballAML, hVM, hqM, hqMends,
      hcontactM, hqMmap, hPMS, hPMZ, hPMval, hsM⟩ :=
      exists_marked_outgoing_traversal_with_sources e hcompat hballAL hSM hV1 hLM
        subset_union_right hLMQ hq1ends habL q1 pL hq1 hpL rfl rfl hpL0 hpL1
        hgAL hfM hagreeM Z rfl hcontact1 hmarkL hRM hRMQ
        (Set.disjoint_iff_inter_eq_empty.mp hdisj) pR hpR hpR0 hpR1 hQM hmarkR
        s t αM P γM hαS hPS hγS hαZ hPZ hγZ A B C hAval hB hCval
    have hagreeR (r : I01) : gAML (qM r) =
        (τ ∘ alternate (1 / 4) true) (pminus r) := by
      rw [hqMmap]
      change fM (pR r) = τ (alternate (1 / 4) true (pminus r))
      rw [hpminusVal, (arm_endpoints hb (r : ℝ)).2.2.2.2.1]
      exact hR r
    have hrimR : stripRim =
        ((source ∩ (τ ∘ alternate (1 / 4) true) ⁻¹' Z) ∪ arm 1) ∪ arm (-1) := by
      rw [hrim true]
      ac_rfl
    let αR := ((stripSourceEndPath 0).symm.map continuous_subtype_val).cast
      rfl (hpminusVal 0)
    let γR := ((stripSourceEndPath 1).map continuous_subtype_val).cast (hpminusVal 1) rfl
    obtain ⟨gAMLR, VC, qLast, PLast, hgAMLR, himAMLR, hballAMLR, hVC, hqLast,
      hqLastends, hcontactLast, hqLastmap, hPLastS, hPLastZ, hPLastval, hsR⟩ :=
      exists_marked_outgoing_traversal_with_sources e hcompat hballAML hrect hVM hminus
        subset_union_right hminusQ hqMends (hends (-1)) qM pminus hqM hpminus rfl rfl
        (hpminusVal 0) (hpminusVal 1) hgAML (hstrip true) hagreeR Z rfl hcontactM
        (hmark true (-1) (by norm_num)) hplus hplusQ hdisjStrip pplus hpplus
        (hpplusVal 0) (hpplusVal 1) hrimR (hmark true 1 (by norm_num))
        0 1 αR PM γR (fun r ↦ ((stripSourceEndPath 0).symm r).property) hPMS
        (fun r ↦ (stripSourceEndPath 1 r).property)
        (fun r ↦ hmarkEnd true 0 (by simp) _) hPMZ (hmarkEnd true 1 (by simp))
        d0.R.symm ((A.trans B).trans C) d1.R
        (fun r ↦ d0.R_val _) hPMval (fun r ↦ d1.R_val r)
    have hagreeC (r : I01) : gAMLR (qLast r) = fC (pC r) := by
      rw [hqLastmap]
      change τ (alternate (1 / 4) true (pplus r)) = fC (pC r)
      rw [hpplusVal, (arm_endpoints hb (r : ℝ)).2.2.2.2.2.1]
      exact (hC r).symm
    obtain ⟨g, R, hg, him, hproper, hRval, hRhom, hsC⟩ :=
      exists_normalized_marked_traversal_with_sources e hcompat hballAMLR hSC hVC hWC
        subset_union_right hWCQ hqLastends habC qLast pC hqLast hpC rfl rfl hpC0 hpC1
        hgAMLR hfC hagreeC Z rfl hQC hcontactLast hmarkC PLast
        ((intervalChartPath qC).cast hqC0.symm hqC1.symm)
        hPLastS (fun r ↦ (qC r).property.1) hPLastZ (fun r ↦ (qC r).property.2)
        d0.c d1.c ((d0.R.symm.trans ((A.trans B).trans C)).trans d1.R) cForward
        hPLastval (fun _ ↦ rfl)
    refine ⟨g, R, ?_, hg, ?_, hproper, hRval, hRhom⟩
    · obtain ⟨nA, nL, pAL, hnA, hnL, _, _, _, _, _, _, hkeepA, hkeepL,
        hfiberAL, _, _, hq1val⟩ := hsAL
      obtain ⟨mL, nM, pM, hmL, hnM, _, _, _, _, _, _, hkeepAL, hkeepM,
        hfiberM, _, _, hqMval⟩ := hsM
      obtain ⟨nAML, nR, pR', hnAML, hnR, _, _, _, _, _, _, hkeepAML, hkeepR,
        hfiberR, _, _, hqLastval⟩ := hsR
      obtain ⟨mR, nC, H, pC', hsC⟩ := hsC
      dsimp only at hsC
      obtain ⟨hmR, hnC, hH, _, _, _, _, _, _, hkeepAMLR, hkeepC, hfiberC, _⟩ := hsC
      refine ⟨⟨nA, nL, mL, nM, nAML, nR, mR, nC, H,
        hnA, hnL, hmL, hnM, hnAML, hnR, hmR, hnC, hH,
        fun t ↦ hSM.1 (hRMQ (pR t).property),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hkeepC⟩⟩
      · intro x y
        simpa only [hpplusVal, Subtype.ext_iff] using hfiberAL x y
      · intro x y
        simpa only [hq1val, hpminusVal] using hfiberM x y
      · intro x y
        simpa only [hqMval, hpminusVal, Subtype.ext_iff] using hfiberR x y
      · intro x y
        have heq : (H.symm (rightDiskCopy mR x) : V2) =
            H.symm (leftDiskCopy nC y) ↔ (mR x : P2) = nC y := by
          constructor
          · intro h
            exact congrArg Subtype.val (H.symm.injective (Subtype.ext h))
          · intro h
            exact congrArg (fun z : T ↦ (H.symm z : V2)) (Subtype.ext h)
        rw [← heq]
        simpa only [rightDiskCopy, leftDiskCopy, hqLastval, hpplusVal] using hfiberC x y
      · intro x
        dsimp only [rightDiskCopy, leftDiskCopy]
        rw [hkeepAMLR, hkeepAML, hkeepAL, hkeepA]
      · intro x
        dsimp only [rightDiskCopy, leftDiskCopy]
        rw [hkeepAMLR, hkeepAML, hkeepAL, hkeepL]
      · intro x
        dsimp only [rightDiskCopy, leftDiskCopy]
        rw [hkeepAMLR, hkeepAML, hkeepM]
      · intro x
        dsimp only [rightDiskCopy, leftDiskCopy]
        rw [hkeepAMLR, hkeepR]
    · rw [him, himAMLR, himAML, himAL]
      simp only [image_image, Function.comp_def]
  have habR : aR ≠ bR := by
    intro heq
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ))
      (pR.injective (Subtype.ext (hpR0.trans (heq.trans hpR1.symm))))
    norm_num at h01
  have hSM' : IsFinitePLBallPair P2 SM (((SM ∩ fM ⁻¹' Z) ∪ LM) ∪ RM) := by
    have h := hQM ▸ hSM
    convert h using 1
    ac_rfl
  obtain ⟨J, K, u, v, huvpair, huv, hJ, hK, hJKdisj, hJK, _, _, _, _⟩ :=
    exists_middle_disk_old_rim_intervals hSM' hLM hRM habL habR hdisj hmarkL hmarkR
  have huR : u ∈ RM := hRM.1 (huvpair.subset (Or.inl rfl))
  have hvR : v ∈ RM := hRM.1 (huvpair.subset (Or.inr rfl))
  have haLu : aL ≠ u := fun heq ↦
    Set.disjoint_left.mp hdisj (hLM.1 (Or.inl rfl)) (heq.symm ▸ huR)
  have hvbL : v ≠ bL := fun heq ↦
    Set.disjoint_left.mp hdisj (hLM.1 (Or.inr rfl)) (heq ▸ hvR)
  obtain ⟨qD, hqD, hqD0, hqD1⟩ := hJ.exists_unitInterval_chart_with_endpoints haLu
  obtain ⟨qB, hqB, hqB0, hqB1⟩ := hK.exists_unitInterval_chart_with_endpoints hvbL
  have hJmark : J ⊆ SM ∩ fM ⁻¹' Z := subset_union_left.trans hJK.subset
  have hKmark : K ⊆ SM ∩ fM ⁻¹' Z := subset_union_right.trans hJK.subset
  rcases Set.pair_eq_pair_iff.mp huvpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · let d : Path d0.l d0.r :=
      { toFun t := ⟨fM (qD t), (hJmark (qD t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qD.continuous)
          (fun t ↦ (hJmark (qD t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM hqD0).trans hLa)
        target' := Subtype.ext ((congrArg fM hqD1).trans hRa) }
    let β : Path d1.r d1.l :=
      { toFun t := ⟨fM (qB t), (hKmark (qB t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qB.continuous)
          (fun t ↦ (hKmark (qB t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM hqB0).trans hRb)
        target' := Subtype.ext ((congrArg fM hqB1).trans hLb) }
    let αM := (intervalChartPath qD).symm.cast hqD1.symm (hpL0.trans hqD0.symm)
    let γM := (intervalChartPath qB).symm.cast (hpL1.trans hqB1.symm) hqB0.symm
    obtain ⟨g, R, hsources, hg, him, hproper, hRval, hRhom⟩ :=
      hfinish 0 1 PAL hPALS hPALZ UAL hPALval αM γM
        (fun t ↦ (hJmark (qD _).property).1) (fun t ↦ (hKmark (qB _).property).1)
        (fun t ↦ (hJmark (qD _).property).2) (fun t ↦ (hKmark (qB _).property).2)
        d.symm β.symm (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨d0, d1, J, K, qA, qC, qD, qB, a, cForward.symm, g, R,
      hsources, hqA, hqC, hqD, hqB, hqA0, hqA1, hqC0, hqC1, hqD0, hqB1,
      hJKdisj, hJK, fun _ ↦ rfl, ?_, hg, him, hproper, hRval,
      Or.inl ⟨d, β, hqD1, hqB0, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
    · intro t
      simp only [Path.symm_symm]
      rfl
    · apply hRhom.trans
      apply Path.Homotopic.Quotient.eq.mp
      simp only [UAL, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · let d : Path d0.l d1.r :=
      { toFun t := ⟨fM (qD t), (hJmark (qD t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qD.continuous)
          (fun t ↦ (hJmark (qD t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM hqD0).trans hLa)
        target' := Subtype.ext ((congrArg fM hqD1).trans hRb) }
    let β : Path d0.r d1.l :=
      { toFun t := ⟨fM (qB t), (hKmark (qB t).property).2⟩
        continuous_toFun := (hfM.continuousOn.comp_continuous
          (continuous_subtype_val.comp qB.continuous)
          (fun t ↦ (hKmark (qB t).property).1)).subtype_mk _
        source' := Subtype.ext ((congrArg fM hqB0).trans hRa)
        target' := Subtype.ext ((congrArg fM hqB1).trans hLb) }
    let αM := (intervalChartPath qB).cast hqB0.symm (hpL1.trans hqB1.symm)
    let γM := (intervalChartPath qD).cast (hpL0.trans hqD0.symm) hqD1.symm
    obtain ⟨g, R, hsources, hg, him, hproper, hRval, hRhom⟩ :=
      hfinish 1 0 PAL.symm (fun t ↦ hPALS _) (fun t ↦ hPALZ _) UAL.symm
        (fun t ↦ hPALval _) αM γM
        (fun t ↦ (hKmark (qB t).property).1) (fun t ↦ (hJmark (qD t).property).1)
        (fun t ↦ (hKmark (qB t).property).2) (fun t ↦ (hJmark (qD t).property).2)
        β d (fun _ ↦ rfl) (fun _ ↦ rfl)
    refine ⟨d0, d1, J, K, qA, qC, qD, qB, a, cForward.symm, g, R,
      hsources, hqA, hqC, hqD, hqB, hqA0, hqA1, hqC0, hqC1, hqD0, hqB1,
      hJKdisj, hJK, fun _ ↦ rfl, ?_, hg, him, hproper, hRval,
      Or.inr ⟨d, β, hqD1, hqB0, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩⟩
    · intro t
      simp only [Path.symm_symm]
      rfl
    · apply hRhom.trans
      apply Path.Homotopic.Quotient.eq.mp
      simp only [UAL, Path.trans_symm, Path.symm_symm,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- The actual alternate square disk retains the four old-rim interval
charts and has the complete eight-part marked traversal for whichever
middle endpoint pairing its original source geometry determines. -/
theorem exists_normalized_alternate_resolution_disk_map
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
    (Z : Set X) (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (hmarkA : WA ∩ fA ⁻¹' Z = {aA, bA})
    (hmarkL : LM ∩ fM ⁻¹' Z = {aL, bL})
    (hmarkR : RM ∩ fM ⁻¹' Z = {aR, bR})
    (hmarkC : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : MarkedResolutionEndData Z τ (1 / 4) 0)
      (d1 : MarkedResolutionEndData Z τ (1 / 4) 1)
      (J K : Set EM) (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC)) (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
      (a : Path d0.a d1.a) (c : Path d1.c d0.c) (g : V2 → X) (R : Path d0.c d0.c),
      qA.IsFinitePL ∧ qC.IsFinitePL ∧ qD.IsFinitePL ∧ qB.IsFinitePL ∧
      (qA i0 : EA) = aA ∧ (qA i1 : EA) = bA ∧
      (qC i0 : EC) = aC ∧ (qC i1 : EC) = bC ∧
      (qD i0 : EM) = aL ∧ (qB i1 : EM) = bL ∧
      Disjoint J K ∧ J ∪ K = SM ∩ fM ⁻¹' Z ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      PolyhedralPLInCharts e g D ∧
      g '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, g x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (R t : X) = g (squareRimLoop t)) ∧
      ((∃ (d : Path d0.l d0.r) (β : Path d1.r d1.l),
        (qD i1 : EM) = aR ∧ (qB i0 : EM) = bR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
          d1.L.symm).trans β.symm).trans d1.R).trans c)) ∨
      (∃ (d : Path d0.l d1.r) (β : Path d0.r d1.l),
        (qD i1 : EM) = bR ∧ (qB i0 : EM) = aR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        R.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a.symm).trans
          d0.L.symm).trans d).trans d1.R).trans c))) := by
  obtain ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, g, R, _, h⟩ :=
    exists_normalized_alternate_resolution_disk_map_with_sources e hcompat hSA hSM hSC
      hWA hLM hRM hWC hWAQ hLMQ hRMQ hWCQ hdisj habA habL habC
      pA pL pR pC hpA hpL hpR hpC hpA0 hpA1 hpL0 hpL1 hpR0 hpR1 hpC0 hpC1
      hfA hfM hfC hτ hA hL hR hC Z hτZ hQA hQM hQC hmarkA hmarkL hmarkR hmarkC
  exact ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, g, R, h⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.OldResolutionEndPaths
section
set_option maxHeartbeats 1200000
/-!
# The actual old diagonal paths in the marked end squares

The two old sheets cross each endpoint square along its diagonals.
Their literal affine parameters and the shared radial homotopies identify
the complete eight-part old traversal with the four exterior words.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "C3" => ((ℝ × ℝ) × ℝ)

/-- The two old-sheet diagonals at one actual marked end. -/
structure MarkedResolutionOldEndData {X : Type*} [TopologicalSpace X]
    {Fmark : Set X} {τ : C3 → X} {b : ℝ} {t : unitInterval}
    (d : MarkedResolutionEndData Fmark τ b t) where
  AR : Path d.a d.r
  CL : Path d.c d.l
  AR_val : ∀ s : unitInterval, (AR s : X) =
    τ ((-1 + 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ))
  CL_val : ∀ s : unitInterval, (CL s : X) =
    τ ((1 - 2 * (s : ℝ), 1 - 2 * (s : ℝ)), (t : ℝ))
  AR_homotopic : AR.Homotopic (d.ra.symm.trans d.rr)
  CL_homotopic : CL.Homotopic (d.rc.symm.trans d.rl)

/-- The full marked endpoint square constructs both old diagonal paths
and their homotopies to the already retained radial paths. -/
theorem nonempty_marked_resolution_old_end_data
    {X : Type*} [TopologicalSpace X] {Fmark : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ tube)
    (hτmark : ∀ z ∈ tube, z.2 = 0 ∨ z.2 = 1 → τ z ∈ Fmark)
    {b : ℝ} (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1)
    (d : MarkedResolutionEndData Fmark τ b t) :
    Nonempty (MarkedResolutionOldEndData d) := by
  have hconv : Convex ℝ (endSquare (t : ℝ)) :=
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_singleton (t : ℝ))
  have htube (x : endSquare (t : ℝ)) : (x : C3) ∈ tube := by
    refine ⟨x.property.1, ?_⟩
    have hx : (x : C3).2 = (t : ℝ) := x.property.2
    rw [hx]
    exact t.property
  let f : C(endSquare (t : ℝ), Fmark) :=
    { toFun := fun x ↦ ⟨τ x, hτmark x (htube x) (by
        have hx : (x : C3).2 = (t : ℝ) := x.property.2
        rwa [hx])⟩
      continuous_toFun :=
        (hτ.comp_continuous continuous_subtype_val htube).subtype_mk _ }
  let a : endSquare (t : ℝ) := ⟨((-1, 1), (t : ℝ)), by norm_num [endSquare]⟩
  let c : endSquare (t : ℝ) := ⟨((1, 1), (t : ℝ)), by norm_num [endSquare]⟩
  let l : endSquare (t : ℝ) := ⟨((-1, -1), (t : ℝ)), by norm_num [endSquare]⟩
  let r : endSquare (t : ℝ) := ⟨((1, -1), (t : ℝ)), by norm_num [endSquare]⟩
  let seg (x y : endSquare (t : ℝ)) : Path x y :=
    Path.segmentIn (endSquare (t : ℝ)) x y
      (hconv.segment_subset x.property y.property)
  have hz : d.z = f (endCenter t) := Subtype.ext d.z_val
  have ha : d.a = f a := Subtype.ext d.a_val
  have hc : d.c = f c := Subtype.ext d.c_val
  have hl : d.l = f l := Subtype.ext d.l_val
  have hr : d.r = f r := Subtype.ext d.r_val
  have hdiag (x y : endSquare (t : ℝ)) {u v : Fmark}
      (hu : u = f x) (hv : v = f y)
      (rx : Path d.z u) (ry : Path d.z v)
      (hrx : ∀ s : unitInterval, (rx s : X) =
        τ (AffineMap.lineMap ((0, 0), (t : ℝ)) (x : C3) (s : ℝ)))
      (hry : ∀ s : unitInterval, (ry s : X) =
        τ (AffineMap.lineMap ((0, 0), (t : ℝ)) (y : C3) (s : ℝ))) :
      (((seg x y).map f.continuous).cast hu hv).Homotopic (rx.symm.trans ry) := by
    have h := (Path.homotopic_of_convex_range hconv Subset.rfl (seg x y)
      ((seg (endCenter t) x).symm.trans (seg (endCenter t) y))
      (fun s ↦ ((seg x y) s).property)
      (fun s ↦ (((seg (endCenter t) x).symm.trans (seg (endCenter t) y)) s).property)).map f
    have hx : ((seg (endCenter t) x).map f.continuous).cast hz hu = rx := by
      apply Path.ext
      funext s
      exact Subtype.ext (hrx s).symm
    have hy : ((seg (endCenter t) y).map f.continuous).cast hz hv = ry := by
      apply Path.ext
      funext s
      exact Subtype.ext (hry s).symm
    have H := h.pathCast hu hv
    simpa only [Path.map_trans, ← Path.map_symm, Path.cast_trans _ _ hu hz hv,
      Path.cast_symm, hx, hy] using H
  let AR := ((seg a r).map f.continuous).cast ha hr
  let CL := ((seg c l).map f.continuous).cast hc hl
  refine ⟨{
    AR := AR
    CL := CL
    AR_val := ?_
    CL_val := ?_
    AR_homotopic := hdiag a r ha hr d.ra d.rr d.ra_val d.rr_val
    CL_homotopic := hdiag c l hc hl d.rc d.rl d.rc_val d.rl_val }⟩
  · intro s
    change τ (AffineMap.lineMap ((-1, 1), (t : ℝ)) ((1, -1), (t : ℝ)) (s : ℝ)) = _
    congr 1
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring
  · intro s
    change τ (AffineMap.lineMap ((1, 1), (t : ℝ)) ((-1, -1), (t : ℝ)) (s : ℝ)) = _
    congr 1
    ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] <;> ring

/-- The literal old eight-part traversal in the first exterior pairing has
the word `A B C D`, with its original radial whisker. -/
theorem old_resolution_end_word_case_a
    {X : Type*} [TopologicalSpace X] {Fmark : Set X} {τ : C3 → X} {b : ℝ}
    (E0 : MarkedResolutionEndData Fmark τ b 0)
    (E1 : MarkedResolutionEndData Fmark τ b 1)
    (D0 : MarkedResolutionOldEndData E0) (D1 : MarkedResolutionOldEndData E1)
    (base : Fmark) (p : Path base E0.z) (q : Path base E1.z)
    (a : Path E0.a E1.a) (β : Path E1.r E1.l)
    (c : Path E1.c E0.c) (d : Path E0.l E0.r) :
    let A := basedPathWord (p.trans E0.ra) (q.trans E1.ra) a
    let B := basedPathWord (q.trans E1.rr) (q.trans E1.rl) β
    let C := basedPathWord (q.trans E1.rc) (p.trans E0.rc) c
    let D := basedPathWord (p.trans E0.rl) (p.trans E0.rr) d
    basedPathWord (p.trans E0.ra) (p.trans E0.ra)
      (((((((a.trans D1.AR).trans β).trans D1.CL.symm).trans c).trans D0.CL).trans d).trans
        D0.AR.symm) = A * B * C * D := by
  dsimp only
  have har0 := basedPathWord_end_path p E0.ra E0.rr D0.AR D0.AR_homotopic
  have hcl0 := basedPathWord_end_path p E0.rc E0.rl D0.CL D0.CL_homotopic
  have har1 := basedPathWord_end_path q E1.ra E1.rr D1.AR D1.AR_homotopic
  have hcl1 := basedPathWord_end_path q E1.rc E1.rl D1.CL D1.CL_homotopic
  rw [basedPathWord_trans (p.trans E0.ra) (p.trans E0.rr) (p.trans E0.ra),
    basedPathWord_trans (p.trans E0.ra) (p.trans E0.rl) (p.trans E0.rr),
    basedPathWord_trans (p.trans E0.ra) (p.trans E0.rc) (p.trans E0.rl),
    basedPathWord_trans (p.trans E0.ra) (q.trans E1.rc) (p.trans E0.rc),
    basedPathWord_trans (p.trans E0.ra) (q.trans E1.rl) (q.trans E1.rc),
    basedPathWord_trans (p.trans E0.ra) (q.trans E1.rr) (q.trans E1.rl),
    basedPathWord_trans (p.trans E0.ra) (q.trans E1.ra) (q.trans E1.rr)]
  simp only [basedPathWord_symm, har0, hcl0, har1, hcl1, inv_one, mul_one]

/-- The other exterior pairing has the same old word, retaining its
opposite A endpoint and all four literal old diagonal portions. -/
theorem old_resolution_end_word_case_b
    {X : Type*} [TopologicalSpace X] {Fmark : Set X} {τ : C3 → X} {b : ℝ}
    (E0 : MarkedResolutionEndData Fmark τ b 0)
    (E1 : MarkedResolutionEndData Fmark τ b 1)
    (D0 : MarkedResolutionOldEndData E0) (D1 : MarkedResolutionOldEndData E1)
    (base : Fmark) (p : Path base E0.z) (q : Path base E1.z)
    (a : Path E1.a E0.a) (β : Path E0.r E1.l)
    (c : Path E1.c E0.c) (d : Path E0.l E1.r) :
    let A := basedPathWord (q.trans E1.ra) (p.trans E0.ra) a
    let B := basedPathWord (p.trans E0.rr) (q.trans E1.rl) β
    let C := basedPathWord (q.trans E1.rc) (p.trans E0.rc) c
    let D := basedPathWord (p.trans E0.rl) (q.trans E1.rr) d
    basedPathWord (q.trans E1.ra) (q.trans E1.ra)
      (((((((a.trans D0.AR).trans β).trans D1.CL.symm).trans c).trans D0.CL).trans d).trans
        D1.AR.symm) = A * B * C * D := by
  dsimp only
  have har0 := basedPathWord_end_path p E0.ra E0.rr D0.AR D0.AR_homotopic
  have hcl0 := basedPathWord_end_path p E0.rc E0.rl D0.CL D0.CL_homotopic
  have har1 := basedPathWord_end_path q E1.ra E1.rr D1.AR D1.AR_homotopic
  have hcl1 := basedPathWord_end_path q E1.rc E1.rl D1.CL D1.CL_homotopic
  rw [basedPathWord_trans (q.trans E1.ra) (q.trans E1.rr) (q.trans E1.ra),
    basedPathWord_trans (q.trans E1.ra) (p.trans E0.rl) (q.trans E1.rr),
    basedPathWord_trans (q.trans E1.ra) (p.trans E0.rc) (p.trans E0.rl),
    basedPathWord_trans (q.trans E1.ra) (q.trans E1.rc) (p.trans E0.rc),
    basedPathWord_trans (q.trans E1.ra) (q.trans E1.rl) (q.trans E1.rc),
    basedPathWord_trans (q.trans E1.ra) (p.trans E0.rr) (q.trans E1.rl),
    basedPathWord_trans (q.trans E1.ra) (p.trans E0.ra) (p.trans E0.rr)]
  simp only [basedPathWord_symm, har0, hcl0, har1, hcl1, inv_one, mul_one]

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Loops.Mathlib.ResolutionEndUniqueness
section
set_option maxHeartbeats 1200000
/-!
# Uniqueness of the prescribed whole end paths

Every point and every path in the end data has a literal prescribed value.
Thus the upper, alternate and original-rim constructions retain exactly the
same end data even when their existence proofs choose witnesses separately.
Exterior interval charts are compared by homotopies in the original mark.
-/

set_option autoImplicit false

open Set

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

/-- Complete endpoint formulas determine the entire marked end datum. -/
theorem MarkedResolutionEndData.eq
    {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : ((ℝ × ℝ) × ℝ) → X}
    {b : ℝ} {t : unitInterval} (d e : MarkedResolutionEndData Z τ b t) : d = e := by
  rcases d with ⟨z, a, c, l, r, hz, ha, hc, hl, hr,
    ra, rc, rl, rr, U, L, R, hra, hrc, hrl, hrr, hU, hL, hR, _, _, _⟩
  rcases e with ⟨z', a', c', l', r', hz', ha', hc', hl', hr',
    ra', rc', rl', rr', U', L', R', hra', hrc', hrl', hrr', hU', hL', hR', _, _, _⟩
  have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
  have ea : a' = a := Subtype.ext (ha'.trans ha.symm)
  have ec : c' = c := Subtype.ext (hc'.trans hc.symm)
  have el : l' = l := Subtype.ext (hl'.trans hl.symm)
  have er : r' = r := Subtype.ext (hr'.trans hr.symm)
  subst z' a' c' l' r'
  have era : ra = ra' := Path.ext (funext fun s ↦ Subtype.ext ((hra s).trans (hra' s).symm))
  have erc : rc = rc' := Path.ext (funext fun s ↦ Subtype.ext ((hrc s).trans (hrc' s).symm))
  have erl : rl = rl' := Path.ext (funext fun s ↦ Subtype.ext ((hrl s).trans (hrl' s).symm))
  have err : rr = rr' := Path.ext (funext fun s ↦ Subtype.ext ((hrr s).trans (hrr' s).symm))
  have eU : U = U' := Path.ext (funext fun s ↦ Subtype.ext ((hU s).trans (hU' s).symm))
  have eL : L = L' := Path.ext (funext fun s ↦ Subtype.ext ((hL s).trans (hL' s).symm))
  have eR : R = R' := Path.ext (funext fun s ↦ Subtype.ext ((hR s).trans (hR' s).symm))
  subst ra' rc' rl' rr' U' L' R'
  rfl

/-- The old-sheet diagonals also have unique complete parameters. -/
theorem MarkedResolutionOldEndData.eq
    {X : Type*} [TopologicalSpace X] {Z : Set X} {τ : ((ℝ × ℝ) × ℝ) → X}
    {b : ℝ} {t : unitInterval} {d : MarkedResolutionEndData Z τ b t}
    (v w : MarkedResolutionOldEndData d) : v = w := by
  rcases v with ⟨AR, CL, hAR, hCL, _, _⟩
  rcases w with ⟨AR', CL', hAR', hCL', _, _⟩
  have eAR : AR = AR' := Path.ext (funext fun s ↦ Subtype.ext ((hAR s).trans (hAR' s).symm))
  have eCL : CL = CL' := Path.ext (funext fun s ↦ Subtype.ext ((hCL s).trans (hCL' s).symm))
  subst AR' CL'
  rfl

end PoincareMT.M76.Dehn.PolygonalCrossingResolution

namespace PoincareMT.M76.Dehn

/-- Independently chosen ordered charts of the same actual exterior
interval yield homotopic target paths inside the original mark. -/
theorem marked_interval_chart_paths_homotopic
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {W : Set E} {Z : Set X} {a b : E}
    (p q : Icc (0 : ℝ) 1 ≃ₜ W)
    (hp0 : (p (0 : unitInterval) : E) = a) (hp1 : (p (1 : unitInterval) : E) = b)
    (hq0 : (q (0 : unitInterval) : E) = a) (hq1 : (q (1 : unitInterval) : E) = b)
    (f : E → X) (hf : ContinuousOn f W) (hfZ : MapsTo f W Z)
    {x y : Z} (P Q : Path x y)
    (hP : ∀ s, (P s : X) = f (p s)) (hQ : ∀ s, (Q s : X) = f (q s)) :
    P.Homotopic Q :=
  marked_interval_paths_homotopic p f hf hfZ
    ((intervalChartPath p).cast hp0.symm hp1.symm)
    ((intervalChartPath q).cast hq0.symm hq1.symm)
    (fun s ↦ (p s).property) (fun s ↦ (q s).property) P Q hP hQ

end PoincareMT.M76.Dehn
end

-- PoincareLib.Topology.Manifold.Smoothing.Dehn.Disks.Mathlib.NormalizedResolutionPair
section
set_option maxHeartbeats 1200000
/-!
# Both actual normalized candidates with common exterior paths

The two attachment constructions make independent chart choices. Their
literal end data agree, and their outer interval paths are homotopic in
the original mark. Thus both complete candidate rims use one common set
of exterior paths, as required by the nonabelian word selection.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.Dehn.PolygonalCrossingResolution

local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)

/-- Construct both candidate maps and their complete boundary homotopies
using common outer paths and the actual middle pairing of the source. -/
theorem exists_normalized_resolution_pair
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
    (Z : Set X) (hτZ : ∀ z ∈ tube, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1)
    (hQA : QA = (SA ∩ fA ⁻¹' Z) ∪ WA)
    (hQM : QM = ((SM ∩ fM ⁻¹' Z) ∪ RM) ∪ LM)
    (hQC : QC = (SC ∩ fC ⁻¹' Z) ∪ WC)
    (hmarkA : WA ∩ fA ⁻¹' Z = {aA, bA})
    (hmarkL : LM ∩ fM ⁻¹' Z = {aL, bL})
    (hmarkR : RM ∩ fM ⁻¹' Z = {aR, bR})
    (hmarkC : WC ∩ fC ⁻¹' Z = {aC, bC}) :
    ∃ (d0 : MarkedResolutionEndData Z τ (1 / 4) 0)
      (d1 : MarkedResolutionEndData Z τ (1 / 4) 1)
      (J K : Set EM) (qA : I01 ≃ₜ (SA ∩ fA ⁻¹' Z : Set EA))
      (qC : I01 ≃ₜ (SC ∩ fC ⁻¹' Z : Set EC)) (qD : I01 ≃ₜ J) (qB : I01 ≃ₜ K)
      (a : Path d0.a d1.a) (c : Path d1.c d0.c)
      (gU gV : V2 → X) (RU RV : Path d0.c d0.c),
      Nonempty (UpperResolutionSources SA SC source
        (fun t ↦ pA t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ strip (1 / 4) true) fC gU) ∧
      Nonempty (AlternateResolutionSources SA SM SC source
        (fun t ↦ pA t) (fun t ↦ pL t) (fun t ↦ pR t) (fun t ↦ pC t)
        (fun t ↦ ⟨((t : ℝ), -1), t.property, by norm_num⟩)
        (fun t ↦ ⟨((t : ℝ), 1), t.property, by norm_num⟩)
        fA (τ ∘ alternate (1 / 4) false) fM (τ ∘ alternate (1 / 4) true) fC gV) ∧
      qA.IsFinitePL ∧ qC.IsFinitePL ∧ qD.IsFinitePL ∧ qB.IsFinitePL ∧
      (qA i0 : EA) = aA ∧ (qA i1 : EA) = bA ∧
      (qC i0 : EC) = aC ∧ (qC i1 : EC) = bC ∧
      (qD i0 : EM) = aL ∧ (qB i1 : EM) = bL ∧
      Disjoint J K ∧ J ∪ K = SM ∩ fM ⁻¹' Z ∧
      (∀ t : I01, (a t : X) = fA (qA t)) ∧
      (∀ t : I01, (c.symm t : X) = fC (qC t)) ∧
      PolyhedralPLInCharts e gU D ∧ PolyhedralPLInCharts e gV D ∧
      gU '' D = (fA '' SA ∪ τ '' (strip (1 / 4) true '' source)) ∪ fC '' SC ∧
      gV '' D = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      (∀ x ∈ D, gU x ∈ Z ↔ x ∈ Q) ∧ (∀ x ∈ D, gV x ∈ Z ↔ x ∈ Q) ∧
      (∀ t : I01, (RU t : X) = gU (squareRimLoop t)) ∧
      (∀ t : I01, (RV t : X) = gV (squareRimLoop t)) ∧
      RU.Homotopic (((d0.U.symm.trans a).trans d1.U).trans c) ∧
      ((∃ (d : Path d0.l d0.r) (β : Path d1.r d1.l),
        (qD i1 : EM) = aR ∧ (qB i0 : EM) = bR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        RV.Homotopic (((((((d0.R.symm.trans d.symm).trans d0.L).trans a).trans
          d1.L.symm).trans β.symm).trans d1.R).trans c)) ∨
      (∃ (d : Path d0.l d1.r) (β : Path d0.r d1.l),
        (qD i1 : EM) = bR ∧ (qB i0 : EM) = aR ∧
        (∀ t : I01, (d t : X) = fM (qD t)) ∧
        (∀ t : I01, (β t : X) = fM (qB t)) ∧
        RV.Homotopic (((((((d0.R.symm.trans β).trans d1.L).trans a.symm).trans
          d0.L.symm).trans d).trans d1.R).trans c))) := by
  obtain ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, gV, RV, sourcesV,
      hqA, hqC, hqD, hqB, hqA0, hqA1, hqC0, hqC1, hqD0, hqB1,
      hJK, hJKcover, haval, hcval, hgV, himV, hproperV, hRV, hcases⟩ :=
    exists_normalized_alternate_resolution_disk_map_with_sources
      e hcompat hSA hSM hSC hWA hLM hRM hWC
      hWAQ hLMQ hRMQ hWCQ hdisj habA habL habC pA pL pR pC hpA hpL hpR hpC
      hpA0 hpA1 hpL0 hpL1 hpR0 hpR1 hpC0 hpC1 hfA hfM hfC hτ hA hL hR hC
      Z hτZ hQA hQM hQC hmarkA hmarkL hmarkR hmarkC
  obtain ⟨u0, u1, qAU, qCU, aU, cU, gU, RU, sourcesU,
      _, _, hqAU0, hqAU1, hqCU0, hqCU1, haUval, hcUval,
      hgU, himU, hproperU, hRU, hRUhom⟩ :=
    exists_normalized_upper_resolution_disk_map_with_sources e hcompat hSA hSC hWA hWC
      hWAQ hWCQ habA habC pA pC hpA hpC hpA0 hpA1 hpC0 hpC1
      hfA hfC hτ hA hC Z hτZ hQA hQC hmarkA hmarkC
  have hu0 : u0 = d0 := u0.eq d0
  have hu1 : u1 = d1 := u1.eq d1
  subst u0 u1
  have ha : aU.Homotopic a := marked_interval_chart_paths_homotopic
    qAU qA hqAU0 hqAU1 hqA0 hqA1 fA (hfA.continuousOn.mono inter_subset_left)
    (fun _ hx ↦ hx.2) aU a haUval haval
  have hc : cU.Homotopic c := by
    have h := marked_interval_chart_paths_homotopic
      qCU qC hqCU0 hqCU1 hqC0 hqC1 fC (hfC.continuousOn.mono inter_subset_left)
      (fun _ hx ↦ hx.2) cU.symm c.symm hcUval hcval
    simpa only [Path.symm_symm] using h.symm₂
  have hhom := (((Path.Homotopic.refl d0.U.symm).hcomp ha).hcomp
    (Path.Homotopic.refl d1.U)).hcomp hc
  exact ⟨d0, d1, J, K, qA, qC, qD, qB, a, c, gU, gV, RU, RV, sourcesU, sourcesV,
    hqA, hqC, hqD, hqB, hqA0, hqA1, hqC0, hqC1, hqD0, hqB1,
    hJK, hJKcover, haval, hcval, hgU, hgV, himU, himV, hproperU, hproperV,
    hRU, hRV, hRUhom.trans hhom, hcases⟩

end PoincareMT.M76.Dehn.PolygonalCrossingResolution
end
