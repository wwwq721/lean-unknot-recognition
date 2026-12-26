-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import MyMathProject.TopologyPilot.HKPL001
import MyMathProject.TopologyPilot.HKPL003
import MyMathProject.TopologyPilot.HKPL005
import MyMathProject.TopologyPilot.HKPL006
import MyMathProject.TopologyPilot.HKPL007
import MyMathProject.TopologyPilot.HKPL011
import MyMathProject.TopologyPilot.HKPL014
import MyMathProject.TopologyPilot.HKPL020
import MyMathProject.TopologyPilot.HKPL021
import MyMathProject.TopologyPilot.HKPL023
import MyMathProject.TopologyPilot.HKPL031
import MyMathProject.TopologyPilot.HKPL032
import MyMathProject.TopologyPilot.HKPL034
import MyMathProject.TopologyPilot.HKPL050
import MyMathProject.TopologyPilot.HKPL066

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalDualSideRestrictions
section
/-!
# Both coherent original sides and their complete face restrictions

Original square purity exhausts the vertex, edge and triangle cases.
Dual antitonicity then retains the whole positive and negative halves
under each actual face inclusion. See rigidity024, section5.
-/

set_option autoImplicit false

open Set Geometry SignType

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Every original disk face has one complete sign on its entire
region dual, using only the already fixed labels. See rigidity024. -/
theorem sign_eq_on_dualRegion
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    EqOn (fun x => sign (T.height p x)) (fun x => sign (T.height q x))
      (T.dualRegion s) := by
  classical
  have hbound := T.disk_face_card_le hs
  have hpos := Finset.card_pos.mpr ((T.marked 2).nonempty_of_mem_faces hs)
  have hcases : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with hcard | hcard | hcard
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    have hp : (p : T.index → ℝ × V3) = x := by
      simpa only [hx, Finset.mem_singleton] using hps
    have hq : (q : T.index → ℝ × V3) = x := by
      simpa only [hx, Finset.mem_singleton] using hqs
    have hpq : p = q := Subtype.ext (hp.trans hq.symm)
    subst q
    exact fun _ _ => rfl
  · exact T.sign_eq_on_edge_dualRegion p q hs hcard hps hqs
  · let : Fintype T.ambient.faces := T.finite.fintype
    exact (T.sign_eq_on_triangle_dualBlock p q hs hcard hps hqs).mono inter_subset_left

/-- Both complete closed halves are independent of the chosen
original vertex label, including every zero point. See rigidity024. -/
theorem dualRegion_halves_eq
    (p q : (T.marked 2).vertices) {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqs : (q : T.index → ℝ × V3) ∈ s) :
    (T.dualRegion s ∩ {x | 0 ≤ T.height p x} =
      T.dualRegion s ∩ {x | 0 ≤ T.height q x}) ∧
    (T.dualRegion s ∩ {x | T.height p x ≤ 0} =
      T.dualRegion s ∩ {x | T.height q x ≤ 0}) := by
  have heq := T.sign_eq_on_dualRegion p q hs hps hqs
  constructor
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change 0 ≤ T.height p x ↔ 0 ≤ T.height q x
    rw [← sign_nonneg_iff (a := T.height p x),
      ← sign_nonneg_iff (a := T.height q x), hsign]
  · ext x
    apply and_congr_right
    intro hx
    have hsign : sign (T.height p x) = sign (T.height q x) := heq hx
    change T.height p x ≤ 0 ↔ T.height q x ≤ 0
    rw [← sign_nonpos_iff (a := T.height p x),
      ← sign_nonpos_iff (a := T.height q x), hsign]

/-- The entire positive half restricts exactly to the positive half
of each smaller original dual, with arbitrary incident labels.
See rigidity024, section5. -/
theorem positive_dualRegion_restriction
    {s t : Finset (T.index → ℝ × V3)} (ht : t ∈ (T.marked 2).faces)
    (hst : s ⊆ t) (p q : (T.marked 2).vertices)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqt : (q : T.index → ℝ × V3) ∈ t) :
    (T.dualRegion s ∩ {x | 0 ≤ T.height p x}) ∩ T.dualRegion t =
      T.dualRegion t ∩ {x | 0 ≤ T.height q x} := by
  have h := (T.dualRegion_halves_eq p q ht (hst hps) hqt).1
  apply Subset.antisymm
  · intro x hx
    exact h.subset ⟨hx.2, hx.1.2⟩
  · intro x hx
    exact ⟨⟨T.dualRegion_antitone hst hx.1, (h.symm.subset hx).2⟩, hx.1⟩

/-- The entire negative half has the same exact restriction, with
the whole central disk retained. See rigidity024, section5. -/
theorem negative_dualRegion_restriction
    {s t : Finset (T.index → ℝ × V3)} (ht : t ∈ (T.marked 2).faces)
    (hst : s ⊆ t) (p q : (T.marked 2).vertices)
    (hps : (p : T.index → ℝ × V3) ∈ s) (hqt : (q : T.index → ℝ × V3) ∈ t) :
    (T.dualRegion s ∩ {x | T.height p x ≤ 0}) ∩ T.dualRegion t =
      T.dualRegion t ∩ {x | T.height q x ≤ 0} := by
  have h := (T.dualRegion_halves_eq p q ht (hst hps) hqt).2
  apply Subset.antisymm
  · intro x hx
    exact h.subset ⟨hx.2, hx.1.2⟩
  · intro x hx
    exact ⟨⟨T.dualRegion_antitone hst hx.1, (h.symm.subset hx).2⟩, hx.1⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.HamiltonProperDiskSignedFiber
section
/-!
# A marked signed parameter of the whole actual normal interval

An endpoint-ordered finite PL interval chart is reparametrized at its
actual central point. The entire original interval and both labelled
endpoints remain unchanged. This constructs triangle and boundary-edge
fibers for the same T. See Hudson pp.15--19, 58--63 and derivation351d.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1

private theorem exists_centered_interval_parameter {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    ∃ r : ℝ → ℝ, FinitePiecewiseAffineOn r I ∧ StrictMonoOn r I ∧ r '' I = J ∧
      r 0 = θ ∧ r (-1) = 0 ∧ r 1 = 1 := by
  let r : ℝ → ℝ := fun t => if t ≤ 0 then θ * (t + 1) else θ + (1 - θ) * t
  let l : ℝ →ᴬ[ℝ] ℝ := θ •
    (ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ 1)
  let u : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ θ +
    (1 - θ) • ContinuousAffineMap.id ℝ ℝ
  have hPLleft : FinitePiecewiseAffineOn r (Icc (-1 : ℝ) 0) := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      isFinitePLBallPair_Icc (show (-1 : ℝ) < 0 by norm_num)
    apply (show FinitePiecewiseAffineOn l (Icc (-1 : ℝ) 0) from
      ⟨K, hK, hKs, K.affineOnFaces_affine l⟩).congr
    intro x hx
    change θ * (x + 1) = r x
    simp only [r, if_pos hx.2]
  have hPLright : FinitePiecewiseAffineOn r J := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
      isFinitePLBallPair_Icc (show (0 : ℝ) < 1 by norm_num)
    apply (show FinitePiecewiseAffineOn u J from
      ⟨K, hK, hKs, K.affineOnFaces_affine u⟩).congr
    intro x hx
    change θ + (1 - θ) * x = r x
    by_cases h : x ≤ 0
    · have hx0 : x = 0 := le_antisymm h hx.1
      simp only [r, hx0, zero_add, mul_one, mul_zero, add_zero, le_refl, if_true]
    · simp only [r, if_neg h]
  have hcover : Icc (-1 : ℝ) 0 ∪ J = I := by
    ext x
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith
    · intro h
      exact (le_total x 0).elim (fun ht => Or.inl ⟨h.1, ht⟩) (fun ht => Or.inr ⟨ht, h.2⟩)
  have hPL : FinitePiecewiseAffineOn r I := by
    rw [← hcover]
    exact finitePiecewiseAffineOn_union hPLleft hPLright
  have hmono : StrictMonoOn r I := by
    intro x _ y _ hxy
    dsimp only [r]
    split_ifs with hx hy hy
    · nlinarith [mul_pos hθ.1 (sub_pos.mpr hxy)]
    · have hy0 : 0 < y := lt_of_not_ge hy
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hθ.1.le hx,
        mul_pos (sub_pos.mpr hθ.2) hy0]
    · exact False.elim (hx (hxy.le.trans hy))
    · nlinarith [mul_pos (sub_pos.mpr hθ.2) (sub_pos.mpr hxy)]
  have hzero : r 0 = θ := by simp [r]
  have hminus : r (-1) = 0 := by norm_num [r]
  have hplus : r 1 = 1 := by norm_num [r]
  have himage : r '' I = J := by
    have h := hPL.continuousOn.image_Icc_of_monotoneOn
      (show (-1 : ℝ) ≤ 1 by norm_num) hmono.monotoneOn
    simpa only [hminus, hplus] using h
  exact ⟨r, hPL, hmono, himage, hzero, hminus, hplus⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual signed normal interval has one finite PL coordinate
on [-1,1], retaining the center and both complete endpoint marks.
No affine formula for the original bent interval is required.
See Hudson pp.15--19 and derivation351d. -/
theorem exists_signed_interval_fiber {N : Set E} {cn cs cp : E}
    (hN : IsFinitePLBallPair ℝ N {cn, cp}) (f : E → ℝ)
    (hf : ContinuousOn f N) (hzero : N ∩ {x | f x = 0} = {cs})
    (hn : f cn < 0) (hp : 0 < f cp) :
    ∃ F : ℝ → E, FinitePiecewiseAffineOn F I ∧ InjOn F I ∧ F '' I = N ∧
      F 0 = cs ∧ F (-1) = cn ∧ F 1 = cp ∧
      (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
      ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
  have hcs : cs ∈ N := (hzero.symm.subset rfl).1
  have hcszero : f cs = 0 := (hzero.symm.subset rfl).2
  have hncp : cn ≠ cp := by intro h; rw [h] at hn; exact (not_lt_of_ge hp.le hn)
  obtain ⟨e, he, he0, he1⟩ := hN.exists_unitInterval_chart_with_endpoints hncp
  obtain ⟨g, hg, heval⟩ := he
  have hgi : InjOn g J := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((heval ⟨x, hx⟩).trans (hxy.trans (heval ⟨y, hy⟩).symm))))
  have hgimage : g '' J = N := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact (heval ⟨t, ht⟩) ▸ (e ⟨t, ht⟩).property
    · intro x hx
      refine ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
      exact (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  have hg0 : g 0 = cn := (heval ⟨0, by norm_num⟩).symm.trans he0
  have hg1 : g 1 = cp := (heval ⟨1, by norm_num⟩).symm.trans he1
  let θ : ℝ := e.symm ⟨cs, hcs⟩
  have hθ : θ ∈ J := (e.symm ⟨cs, hcs⟩).property
  have hgθ : g θ = cs :=
    (heval _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨cs, hcs⟩))
  have hθpos : 0 < θ := by
    by_contra h
    have ht : θ = 0 := le_antisymm (le_of_not_gt h) hθ.1
    have heq : cn = cs := hg0.symm.trans (ht ▸ hgθ)
    rw [heq, hcszero] at hn
    exact lt_irrefl _ hn
  have hθone : θ < 1 := by
    by_contra h
    have ht : θ = 1 := le_antisymm hθ.2 (le_of_not_gt h)
    have heq : cp = cs := hg1.symm.trans (ht ▸ hgθ)
    rw [heq, hcszero] at hp
    exact lt_irrefl _ hp
  have hleft : Icc 0 θ ⊆ J := fun _ hx => ⟨hx.1, hx.2.trans hθ.2⟩
  have hright : Icc θ 1 ⊆ J := fun _ hx => ⟨hθ.1.trans hx.1, hx.2⟩
  have hleftBall : IsFinitePLBallPair ℝ (g '' Icc 0 θ) {cn, cs} := by
    simpa only [image_pair, hg0, hgθ] using
      (isFinitePLBallPair_Icc hθpos).image_of_subset hg hleft hgi
  have hrightBall : IsFinitePLBallPair ℝ (g '' Icc θ 1) {cs, cp} := by
    simpa only [image_pair, hgθ, hg1] using
      (isFinitePLBallPair_Icc hθone).image_of_subset hg hright hgi
  have hleftN : g '' Icc 0 θ ⊆ N := (image_mono hleft).trans hgimage.subset
  have hrightN : g '' Icc θ 1 ⊆ N := (image_mono hright).trans hgimage.subset
  have hleftSign : MapsTo f (g '' Icc 0 θ) (Iic 0) := by
    apply hleftBall.mapsTo_nonpos_of_zeros_in_boundary f (hf.mono hleftN)
    · exact fun x hx => Or.inr (hzero.subset ⟨hleftN hx.1, hx.2⟩)
    · exact ⟨cn, hleftBall.1 (Or.inl rfl), hn⟩
  have hrightSign : MapsTo f (g '' Icc θ 1) (Ici 0) := by
    apply hrightBall.mapsTo_nonneg_of_zeros_in_boundary f (hf.mono hrightN)
    · exact fun x hx => Or.inl (hzero.subset ⟨hrightN hx.1, hx.2⟩)
    · exact ⟨cp, hrightBall.1 (Or.inr rfl), hp⟩
  have hgzero (t : ℝ) (ht : t ∈ J) : f (g t) = 0 ↔ t = θ := by
    constructor
    · intro hz
      have heq : g t = cs := hzero.subset ⟨hgimage.subset ⟨t, ht, rfl⟩, hz⟩
      exact hgi ht hθ (heq.trans hgθ.symm)
    · rintro rfl
      rw [hgθ, hcszero]
  have hgpos (t : ℝ) (ht : t ∈ J) : 0 ≤ f (g t) ↔ θ ≤ t := by
    constructor
    · intro h
      by_contra hnle
      have hlt : t < θ := lt_of_not_ge hnle
      have hneg : f (g t) ≤ 0 := hleftSign ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
      exact hlt.ne ((hgzero t ht).mp (le_antisymm hneg h))
    · intro h
      exact hrightSign ⟨t, ⟨h, ht.2⟩, rfl⟩
  have hgneg (t : ℝ) (ht : t ∈ J) : f (g t) ≤ 0 ↔ t ≤ θ := by
    constructor
    · intro h
      by_contra hnle
      have hlt : θ < t := lt_of_not_ge hnle
      have hpos : 0 ≤ f (g t) := hrightSign ⟨t, ⟨hlt.le, ht.2⟩, rfl⟩
      exact hlt.ne' ((hgzero t ht).mp (le_antisymm h hpos))
    · intro h
      exact hleftSign ⟨t, ⟨ht.1, h⟩, rfl⟩
  obtain ⟨r, hr, hrmono, hrimage, hr0, hrn, hrp⟩ :=
    exists_centered_interval_parameter ⟨hθpos, hθone⟩
  have hrJ : MapsTo r I J := fun t ht => hrimage.subset ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ I := by norm_num
  refine ⟨g ∘ r, hg.comp hr hrJ, hgi.comp hrmono.injOn hrJ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image_comp, hrimage, hgimage]
  · exact (congrArg g hr0).trans hgθ
  · exact (congrArg g hrn).trans hg0
  · exact (congrArg g hrp).trans hg1
  · intro t ht
    change 0 ≤ f (g (r t)) ↔ 0 ≤ t
    rw [hgpos (r t) (hrJ ht), ← hr0]
    constructor
    · intro h
      by_contra hnle
      exact not_lt_of_ge h (hrmono ht h0 (lt_of_not_ge hnle))
    · exact fun h => hrmono.monotoneOn h0 ht h
  · intro t ht
    change f (g (r t)) ≤ 0 ↔ t ≤ 0
    rw [hgneg (r t) (hrJ ht), ← hr0]
    constructor
    · intro h
      by_contra hnle
      exact not_lt_of_ge h (hrmono h0 ht (lt_of_not_ge hnle))
    · exact fun h => hrmono.monotoneOn ht h0 h

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.Mathlib.PairedSignedFiber
section
/-!
# A signed parameter with the complete unordered endpoint mark

The checked marked-interval construction orders the actual endpoints
by their opposite signs and keeps the original center and full image.
See Hudson1969, pp.15--19 and rigidity025, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "I" => Icc (-1 : ℝ) 1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- An actual finite PL interval with opposite endpoint signs has
one complete centered signed parameter. The whole endpoint preimage
is retained in both directions. See rigidity025, section2. -/
theorem exists_finitePL_fiber_of_paired_ends {N : Set E} {a z q : E}
    (hN : IsFinitePLBallPair ℝ N {a, z}) (f : E → ℝ)
    (hf : ContinuousOn f N) (hzero : N ∩ {x | f x = 0} = {q})
    (hsign : (f a < 0 ∧ 0 < f z) ∨ (0 < f a ∧ f z < 0)) :
    ∃ F : ℝ → E, FinitePiecewiseAffineOn F I ∧ InjOn F I ∧ F '' I = N ∧
      F 0 = q ∧ (∀ t ∈ I, F t ∈ ({a, z} : Set E) ↔ t ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
      ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
  have hordered {an ap : E} (hpair : IsFinitePLBallPair ℝ N {an, ap})
      (hn : f an < 0) (hp : 0 < f ap) :
      ∃ F : ℝ → E, FinitePiecewiseAffineOn F I ∧ InjOn F I ∧ F '' I = N ∧
        F 0 = q ∧ (∀ t ∈ I, F t ∈ ({an, ap} : Set E) ↔
          t ∈ ({-1, 1} : Set ℝ)) ∧
        (∀ t ∈ I, 0 ≤ f (F t) ↔ 0 ≤ t) ∧
        ∀ t ∈ I, f (F t) ≤ 0 ↔ t ≤ 0 := by
    obtain ⟨F, hF, hi, him, h0, hnval, hpval, hpos, hneg⟩ :=
      HamiltonIndexOne.exists_signed_interval_fiber hpair f hf hzero hn hp
    refine ⟨F, hF, hi, him, h0, ?_, hpos, hneg⟩
    intro t ht
    constructor
    · rintro (he | he)
      · exact Or.inl (hi ht (by norm_num) (he.trans hnval.symm))
      · exact Or.inr (hi ht (by norm_num) (he.trans hpval.symm))
    · rintro (rfl | rfl)
      · exact Or.inl hnval
      · exact Or.inr hpval
  rcases hsign with h | h
  · exact hordered hN h.1 h.2
  · obtain ⟨F, hF, hi, him, h0, hrim, hpos, hneg⟩ :=
      hordered (by simpa only [pair_comm] using hN) h.2 h.1
    exact ⟨F, hF, hi, him, h0, by simpa only [pair_comm] using hrim, hpos, hneg⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleFiber
section
/-!
# Complete prescribed fibers over original disk triangles

The actual two tetrahedral cofaces give opposite endpoint signs in
the same original labelled chart. The whole interval retains its
centroid, both rim times and every incident vertex label.
See Hudson1969, pp.15--19,58--63 and rigidity025, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- An original triangle's entire ambient dual misses the whole
old-boundary mark. See rigidity025, section3. -/
theorem triangle_dualBlock_inter_boundary {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.barycentricDualBlock s).space ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  change (T.ambient.barycentricDualBlock s).space ∩ (T.marked 1).space = ∅
  rw [T.ambient.barycentricDualBlock_space_inter_subcomplex
    (T.marked 1) (T.marked_le 1) s]
  exact (T.marked 1).barycentricDualBlock_space_eq_empty_of_not_face
    ((T.marked 2).nonempty_of_mem_faces hs) (T.disk_triangle_not_boundary hs hcard)

/-- The full region dual of an original triangle has empty contact
with the complete old-frontier carrier. See rigidity025, section3. -/
theorem triangle_dualRegion_inter_boundary {s : Finset (T.index → ℝ × V3)}
    (hs : s ∈ (T.marked 2).faces) (hcard : s.card = 3) :
    T.dualRegion s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact (T.triangle_dualBlock_inter_boundary hs hcard).subset ⟨hx.1.1, hx.2⟩

/-- The original triangle constructs one entire finite PL signed
fiber with all fixed vertex labels. No interval or orientation
premise is supplied. See rigidity025, section3. -/
theorem exists_triangle_fiber [T2Space X]
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 3) :
    ∃ F : ℝ → (T.index → ℝ × V3), FinitePiecewiseAffineOn F I ∧ InjOn F I ∧
      F '' I = T.dualRegion s ∧ F 0 = s.centroid ℝ id ∧
      (∀ r ∈ I, F r ∈ T.dualRegionRim s ↔ r ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        0 ≤ T.height p (F r) ↔ 0 ≤ r) ∧
      ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
        T.height p (F r) ≤ 0 ↔ r ≤ 0 := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  obtain ⟨p0, hp0⟩ := (T.marked 2).nonempty_of_mem_faces hs
  let p : (T.marked 2).vertices := ⟨p0, (T.marked 2).face_subset_vertices hs hp0⟩
  have hps : (p : T.index → ℝ × V3) ∈ s := hp0
  let N := T.ambient.barycentricDualBlock s
  have hNR : N.space ⊆ (T.marked 0).space := T.triangle_dualBlock_subset_region hs hcard
  have hN : T.dualRegion s = N.space := inter_eq_left.mpr hNR
  obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, _, hpair, _, hlink⟩ :=
    T.exists_triangle_normal_interval hs hcard
  have hNF : N.space ∩ (T.marked 1).space = ∅ :=
    T.triangle_dualBlock_inter_boundary hs hcard
  have hQR : (N.link (s.centroid ℝ id)).space ⊆ (T.marked 0).space := by
    rw [hlink]
    exact hpair.1.trans hNR
  have hQ : T.dualRegionRim s = {t.centroid ℝ id, u.centroid ℝ id} := by
    change ((N.link (s.centroid ℝ id)).space ∩ (T.marked 0).space) ∪
      (N.space ∩ (T.marked 1).space) = _
    rw [inter_eq_left.mpr hQR, hNF, union_empty]
    exact hlink
  have hzero : T.dualRegion s ∩ {x | T.height p x = 0} = {s.centroid ℝ id} := by
    rw [← T.triangle_base_eq_singleton hs hcard]
    ext x
    exact and_congr_right (fun hx => T.height_eq_zero_iff_on_dualRegion p hps hx)
  let ell : C3 →ₗ[ℝ] ℝ :=
    T.weight (T.chart_index p) • LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((0, 0), 1)) he
    apply T.weight_nonzero (T.chart_index p)
    change T.weight (T.chart_index p) * 1 = 0 at hz
    simpa only [mul_one] using hz
  have hstar {v : Finset (T.index → ℝ × V3)} (hv : v ∈ T.ambient.faces)
      (hsv : s ⊆ v) : v ∈ (T.ambient.closedStar p).faces :=
    ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
  have hvertexzero : ∀ x ∈ s, ell (T.chart (T.chart_index p) (T.inverse x)) = 0 := by
    intro x hx
    change T.height p x = 0
    have hxD := (T.marked 2).subset_space hs hx
    exact (T.height_eq_zero_iff p
      ((T.ambient.closedStar p).subset_space (hstar (T.marked_le 2 hs) Subset.rfl) hx)
      (T.disk_space_subset_region hxD)).mpr hxD
  have hsign := (T.star_affine p).opposite_centroid_signs
    (T.star_injective p) (hstar (T.marked_le 2 hs) Subset.rfl)
    (hstar ht hst) (hstar hu hsu)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using hcard)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using htc)
    (by simpa only [Module.finrank_prod, Module.finrank_self] using huc)
    hst hsu htu ell.toAffineMap hell hvertexzero
  obtain ⟨F, hF, hi, him, h0, hrim, hpos, hneg⟩ :=
    exists_finitePL_fiber_of_paired_ends (hN.symm ▸ hpair) (T.height p)
      (T.continuousOn_height_dualRegion p hps) hzero hsign
  refine ⟨F, hF, hi, him, h0, ?_, ?_, ?_⟩
  · simpa only [hQ] using hrim
  · intro q hqs r hr
    have hx : F r ∈ T.dualRegion s := him.subset (mem_image_of_mem F hr)
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).1
    have he : 0 ≤ T.height q (F r) ↔ 0 ≤ T.height p (F r) :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hpos r hr)
  · intro q hqs r hr
    have hx : F r ∈ T.dualRegion s := him.subset (mem_image_of_mem F hr)
    have heq := (T.dualRegion_halves_eq p q hs hps hqs).2
    have he : T.height q (F r) ≤ 0 ↔ T.height p (F r) ≤ 0 :=
      ⟨fun h => (heq.symm.subset ⟨hx, h⟩).2, fun h => (heq.subset ⟨hx, h⟩).2⟩
    exact he.trans (hneg r hr)

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleFibers
section
/-!
# The once-chosen family of original triangle fibers

Each actual fiber is produced from the retained original model before
any incident edge is extended. No geometric supplier is added.
See Hudson1969, pp.58--63 and rigidity025, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- The actual complete triangle fibers retained once for every
later incident edge. Existence below constructs them from T alone.
See rigidity025, section3. -/
structure OriginalTriangleFibers (T : OriginalProperDiskTriangulation e R j) where
  map : Finset (T.index → ℝ × V3) → ℝ → (T.index → ℝ × V3)
  piecewiseAffine : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    FinitePiecewiseAffineOn (map s) I
  injective : ∀ s ∈ (T.marked 2).faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s '' I = T.dualRegion s
  central : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s 0 = s.centroid ℝ id
  rim : ∀ s ∈ (T.marked 2).faces, s.card = 3 → ∀ r ∈ I,
    map s r ∈ T.dualRegionRim s ↔ r ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
      0 ≤ T.height p (map s r) ↔ 0 ≤ r
  negative : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s → ∀ r ∈ I,
      T.height p (map s r) ≤ 0 ↔ r ≤ 0

/-- The original geometry constructs the whole retained triangle
fiber family. No fiber, side or interval premise occurs.
See rigidity025, section3. -/
theorem OriginalProperDiskTriangulation.exists_triangle_fibers [T2Space X]
    (T : OriginalProperDiskTriangulation e R j) : Nonempty (OriginalTriangleFibers T) := by
  classical
  let S := {s : Finset (T.index → ℝ × V3) // s ∈ (T.marked 2).faces ∧ s.card = 3}
  choose F hF hi him h0 hrim hpos hneg using
    fun s : S => T.exists_triangle_fiber s.property.1 s.property.2
  let f : Finset (T.index → ℝ × V3) → ℝ → (T.index → ℝ × V3) := fun s =>
    if h : s ∈ (T.marked 2).faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hrim ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hpos ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hneg ⟨s, hs, hc⟩

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Polygons.OriginalTriangleProducts
section
/-!
# Literal full products on the singleton original triangle bases

Each map is exactly the previously chosen entire triangle fiber,
including every parameter value and the complete old-boundary test.
See Hudson1969, pp.58--63 and rigidity026, sections3--4.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- One actual full product piece over an original disk dual base.
The constructed triangle and edge maps inhabit this record; no
existence is assumed. See rigidity026, section3. -/
structure OriginalDiskFaceProduct (T : OriginalProperDiskTriangulation e R j)
    (s : Finset (T.index → ℝ × V3)) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  piecewiseAffine : FinitePiecewiseAffineOn map
    ((T.dualRegion s ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map ((T.dualRegion s ∩ (T.marked 2).space) ×ˢ I)
  image_eq : map '' ((T.dualRegion s ∩ (T.marked 2).space) ×ˢ I) = T.dualRegion s
  central : ∀ x ∈ T.dualRegion s ∩ (T.marked 2).space, map (x, 0) = x
  proper : ∀ x ∈ (T.dualRegion s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ x ∈ (T.dualRegion s ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ T.dualRegionRim s ↔ x.1 ∈ T.dualRegionRim s ∩ (T.marked 2).space ∨
      x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ (T.dualRegion s ∩ (T.marked 2).space) ×ˢ I,
      0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ (T.dualRegion s ∩ (T.marked 2).space) ×ˢ I,
      T.height p (map x) ≤ 0 ↔ x.2 ≤ 0

/-- A retained triangle fiber is its literal complete product over
the singleton original base. No value of the chosen map changes.
See rigidity026, section4. -/
theorem OriginalTriangleFibers.exists_triangle_product
    {T : OriginalProperDiskTriangulation e R j} (F : OriginalTriangleFibers T)
    {s : Finset (T.index → ℝ × V3)} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 3) :
    ∃ P : OriginalDiskFaceProduct T s, ∀ x, P.map x = F.map s x.2 := by
  classical
  let B := T.dualRegion s ∩ (T.marked 2).space
  have hbase : B = {s.centroid ℝ id} := T.triangle_base_eq_singleton hs hcard
  have hF := F.piecewiseAffine s hs hcard
  obtain ⟨K, hK, hKs, _⟩ := hF
  let a : ℝ →ᴬ[ℝ] (T.index → ℝ × V3) × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (s.centroid ℝ id)).prod (ContinuousAffineMap.id ℝ ℝ)
  have ha : InjOn a K.space := by
    intro x _ y _ h
    exact congrArg (fun z : (T.index → ℝ × V3) × ℝ => z.2) h
  let L := (K.affineOnFaces_affine a).embeddedImage ha
  have hL : L.faces.Finite := (K.affineOnFaces_affine a).embeddedImage_finite ha hK
  have hLs : L.space = B ×ˢ I := by
    rw [(K.affineOnFaces_affine a).embeddedImage_space ha, hKs, hbase]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨rfl, hr⟩
    · rintro ⟨hx, hr⟩
      exact ⟨x.2, hr, Prod.ext hx.symm rfl⟩
  have hproj : FinitePiecewiseAffineOn (Prod.snd : (T.index → ℝ × V3) × ℝ → ℝ)
      (B ×ˢ I) :=
    ⟨L, hL, hLs, L.affineOnFaces_affine
      (ContinuousLinearMap.snd ℝ (T.index → ℝ × V3) ℝ).toContinuousAffineMap⟩
  let g : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3) := fun x => F.map s x.2
  have hg : FinitePiecewiseAffineOn g (B ×ˢ I) :=
    (F.piecewiseAffine s hs hcard).comp hproj (fun _ hx => hx.2)
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    apply Prod.ext
    · exact (hbase.subset hx.1).trans (hbase.subset hy.1).symm
    · exact F.injective s hs hcard hx.2 hy.2 he
  have him : g '' (B ×ˢ I) = T.dualRegion s := by
    rw [← F.image_eq s hs hcard]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(s.centroid ℝ id, r), ⟨hbase.symm.subset rfl, hr⟩, rfl⟩
  have hcentral : ∀ x ∈ B, g (x, 0) = x := by
    intro x hx
    exact (F.central s hs hcard).trans (hbase.subset hx).symm
  have hnotrim : s.centroid ℝ id ∉ T.dualRegionRim s := by
    intro hx
    have hr := (F.rim s hs hcard 0 (by norm_num)).mp
      ((F.central s hs hcard).symm ▸ hx)
    norm_num at hr
  have hboundary := T.triangle_dualRegion_inter_boundary hs hcard
  refine ⟨⟨g, hg, hi, him, hcentral, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    exact iff_of_false
      (fun h => hboundary.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
      (fun h => hboundary.subset ⟨hx.1.1, h⟩)
  · intro x hx
    have hn : x.1 ∉ T.dualRegionRim s ∩ (T.marked 2).space := by
      intro h
      exact hnotrim ((hbase.subset hx.1) ▸ h.1)
    simpa only [g, hn, false_or] using F.rim s hs hcard x.2 hx.2
  · intro p hp x hx
    exact F.positive s hs hcard p hp x.2 hx.2
  · intro p hp x hx
    exact F.negative s hs hcard p hp x.2 hx.2

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalLowerProducts
section
/-!
# The complete retained family of original edge and triangle products

All carriers are literal intersections in the one original model.
The next module constructs every field, including complete shared
images; this record is not a named geometric input.
See Hudson1969, pp.58--63 and rigidity027.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

/-- The whole disk contact of the same original region dual.
See rigidity027, sections1--3. -/
noncomputable def OriginalProperDiskTriangulation.diskDualBase
    (T : OriginalProperDiskTriangulation e R j) (s : Finset (T.index → ℝ × V3)) :
    Set (T.index → ℝ × V3) := T.dualRegion s ∩ (T.marked 2).space

/-- One actual lower family on the original model, with complete
shared-source and shared-image equations. Its producer has only T
as geometric input. See rigidity027, section4. -/
structure OriginalLowerProducts (T : OriginalProperDiskTriangulation e R j) where
  map : Finset (T.index → ℝ × V3) → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  piecewiseAffine : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    FinitePiecewiseAffineOn (map s) (T.diskDualBase s ×ˢ I)
  injective : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → InjOn (map s) (T.diskDualBase s ×ˢ I)
  image_eq : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    map s '' (T.diskDualBase s ×ˢ I) = T.dualRegion s
  central : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ x ∈ T.diskDualBase s, map s (x, 0) = x
  proper : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.diskDualBase s ×ˢ I,
    map s x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  rim : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → ∀ x ∈ T.diskDualBase s ×ˢ I,
    map s x ∈ T.dualRegionRim s ↔
      x.1 ∈ T.dualRegionRim s ∩ (T.marked 2).space ∨ x.2 ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ T.diskDualBase s ×ˢ I, 0 ≤ T.height p (map s x) ↔ 0 ≤ x.2
  negative : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ p : (T.marked 2).vertices, (p : T.index → ℝ × V3) ∈ s →
      ∀ x ∈ T.diskDualBase s ×ˢ I, T.height p (map s x) ≤ 0 ↔ x.2 ≤ 0
  restrict : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, s ⊆ t → ∀ x ∈ T.diskDualBase t ×ˢ I, map s x = map t x
  agrees : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      ∀ x ∈ (T.diskDualBase s ∩ T.diskDualBase t) ×ˢ I, map s x = map t x
  overlap_image : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card →
    ∀ t ∈ (T.marked 2).faces, 2 ≤ t.card →
      map s '' ((T.diskDualBase s ∩ T.diskDualBase t) ×ˢ I) =
        T.dualRegion s ∩ T.dualRegion t
  boundary_image : ∀ s ∈ (T.marked 2).faces, s.card = 2 → s ∈ (T.marked 1).faces →
    (fun r : ℝ => map s (s.centroid ℝ id, r)) '' I =
      T.dualRegion s ∩ (T.marked 1).space

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalVertexProducts
section
/-!
# One original vertex family with complete overlap images

The finite pieces use the same original model and all four marks.
The next module constructs this internal record from the actual
lower family and whole vertex bands. See Hudson1969, pp.58--63
and rigidity033.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

open Classical in
/-- The constructed full vertex products on one original model.
Whole intersection images, including nonface cases, are retained
for global injectivity. See rigidity033, sections1--3. -/
structure OriginalVertexProducts (T : OriginalProperDiskTriangulation e R j) where
  map : (T.marked 2).vertices → (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  piecewiseAffine : ∀ p : (T.marked 2).vertices,
    FinitePiecewiseAffineOn (map p) (T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I)
  injective : ∀ p : (T.marked 2).vertices,
    InjOn (map p) (T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I)
  image_eq : ∀ p : (T.marked 2).vertices,
    map p '' (T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I) =
      T.dualRegion {(p : T.index → ℝ × V3)}
  central : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.diskDualBase {(p : T.index → ℝ × V3)} → map p (x, 0) = x
  proper : ∀ (p : (T.marked 2).vertices) x,
    x ∈ T.diskDualBase {(p : T.index → ℝ × V3)} ×ˢ I →
    (map p x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space)
  agrees : ∀ (p q : (T.marked 2).vertices) x,
    x ∈ (T.diskDualBase {(p : T.index → ℝ × V3)} ∩
      T.diskDualBase {(q : T.index → ℝ × V3)}) ×ˢ I → map p x = map q x
  overlap_image : ∀ p q : (T.marked 2).vertices,
    map p '' ((T.diskDualBase {(p : T.index → ℝ × V3)} ∩
      T.diskDualBase {(q : T.index → ℝ × V3)}) ×ˢ I) =
        T.dualRegion {(p : T.index → ℝ × V3)} ∩ T.dualRegion {(q : T.index → ℝ × V3)}

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalModelProduct
section
/-!
# Glue the complete vertex products on the original finite model

The exact shared-image equations prove cross-piece injectivity.
The full image is retained as the actual union of region duals.
See Hudson1969, pp.15--19,58--63 and rigidity034, sections1--2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}

open Classical in
/-- The entire original disk mark is the union of its whole vertex
bases. No ambient interior is required. See rigidity034, section1. -/
theorem OriginalProperDiskTriangulation.vertex_bases_cover
    (T : OriginalProperDiskTriangulation e R j) :
    (⋃ p : (T.marked 2).vertices, T.diskDualBase {(p : T.index → ℝ × V3)}) =
      (T.marked 2).space := by
  classical
  let : Fintype (T.marked 2).faces := (T.marked_finite 2).fintype
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp hx
    exact hp.2
  · intro hx
    have hxn := (T.marked 2).space_subset_barycentricNeighborhood
      (show T.marked 2 ≤ T.marked 2 from le_rfl) hx
    rw [(T.marked 2).barycentricNeighborhood_space_eq_iUnion_dualBlocks] at hxn
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxn
    refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
    exact (T.dualRegion_inter_disk {p}).symm.subset hxp

open Classical in
/-- Paste one original vertex family, retaining its complete image,
literal central section and whole old-frontier iff. See rigidity034. -/
theorem OriginalVertexProducts.exists_model_product
    {T : OriginalProperDiskTriangulation e R j} (P : OriginalVertexProducts T) :
    ∃ g : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3),
      FinitePiecewiseAffineOn g ((T.marked 2).space ×ˢ I) ∧
      InjOn g ((T.marked 2).space ×ˢ I) ∧
      g '' ((T.marked 2).space ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.dualRegion {(p : T.index → ℝ × V3)} ∧
      (∀ x ∈ (T.marked 2).space, g (x, 0) = x) ∧
      ∀ x ∈ (T.marked 2).space ×ˢ I,
        g x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space := by
  classical
  let E := T.index → ℝ × V3
  let : Finite (T.marked 2).vertices :=
    ((T.marked 2).finite_vertices_of_finite_faces (T.marked_finite 2)).to_subtype
  let S : (T.marked 2).vertices → Set (E × ℝ) := fun p => T.diskDualBase {(p : E)} ×ˢ I
  have hcover : (⋃ p, S p) = (T.marked 2).space ×ˢ I := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      exact ⟨T.vertex_bases_cover.subset (mem_iUnion.mpr ⟨p, hp.1⟩), hp.2⟩
    · rintro ⟨hx, ht⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (T.vertex_bases_cover.symm.subset hx)
      exact mem_iUnion.mpr ⟨p, hp, ht⟩
  let g : E × ℝ → E := fun x => if hx : x ∈ ⋃ p, S p then
    P.map (mem_iUnion.mp hx).choose x else 0
  have hvalue (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      g x = P.map p x := by
    have hu : x ∈ ⋃ q, S q := mem_iUnion.mpr ⟨p, hx⟩
    dsimp only [g]
    rw [dif_pos hu]
    exact P.agrees _ p x ⟨⟨(mem_iUnion.mp hu).choose_spec.1, hx.1⟩, hx.2⟩
  have hPL : FinitePiecewiseAffineOn g ((T.marked 2).space ×ˢ I) := by
    rw [← hcover]
    exact FinitePiecewiseAffineOn.iUnion fun p =>
      (P.piecewiseAffine p).congr fun x hx => (hvalue p x hx).symm
  have htarget (p : (T.marked 2).vertices) (x : E × ℝ) (hx : x ∈ S p) :
      P.map p x ∈ T.dualRegion {(p : E)} :=
    (P.image_eq p).subset ⟨x, hx, rfl⟩
  have hinj : InjOn g ((T.marked 2).space ×ˢ I) := by
    intro x hx y hy hxy
    obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    obtain ⟨q, hyq⟩ := mem_iUnion.mp (hcover.symm.subset hy)
    have hmaps : P.map p x = P.map q y :=
      (hvalue p x hxp).symm.trans (hxy.trans (hvalue q y hyq))
    have hint : P.map p x ∈ T.dualRegion {(p : E)} ∩ T.dualRegion {(q : E)} :=
      ⟨htarget p x hxp, hmaps.symm ▸ htarget q y hyq⟩
    obtain ⟨z, hz, hzx⟩ := (P.overlap_image p q).symm.subset hint
    have hzx' : z = x := P.injective p ⟨hz.1.1, hz.2⟩ hxp hzx
    subst z
    exact P.injective q ⟨hz.1.2, hz.2⟩ hyq ((P.agrees p q x hz).symm.trans hmaps)
  refine ⟨g, hPL, hinj, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
      rw [hvalue p x hp]
      exact mem_iUnion.mpr ⟨p, htarget p x hp⟩
    · intro hy
      obtain ⟨p, hp⟩ := mem_iUnion.mp hy
      obtain ⟨x, hx, hxy⟩ := (P.image_eq p).symm.subset hp
      exact ⟨x, hcover.subset (mem_iUnion.mpr ⟨p, hx⟩), (hvalue p x hx).trans hxy⟩
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (T.vertex_bases_cover.symm.subset hx)
    exact (hvalue p (x, 0) ⟨hp, by norm_num⟩).trans (P.central p x hp)
  · intro x hx
    obtain ⟨p, hp⟩ := mem_iUnion.mp (hcover.symm.subset hx)
    rw [hvalue p x hp]
    exact P.proper p x hp

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Disks.OriginalDiskParameterInverse
section
/-!
# Invert the literal original square parameter

The complete finite disk image is identified with the original
square. Its finite PL inverse retains every original disk value
and the whole original rim. See Hudson1969, pp.15--19 and rigidity034.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The whole original square has an actual finite PL inverse
parameter, with its literal original-X values and full rim test.
See rigidity034, section3. -/
theorem exists_disk_parameter_inverse :
    ∃ b : V2 → (T.index → ℝ × V3), FinitePiecewiseAffineOn b D ∧
      InjOn b D ∧ b '' D = (T.marked 2).space ∧
      (∀ z ∈ D, T.parameter (b z) = z) ∧
      (∀ z ∈ D, (T.inverse (b z) : X) = j z) ∧
      ∀ z ∈ D, b z ∈ (T.marked 1).space ↔ z ∈ Q := by
  classical
  have hu : FinitePiecewiseAffineOn T.parameter (T.marked 2).space :=
    ⟨T.marked 2, T.marked_finite 2, rfl,
      fun s hs => T.parameter_affine s (T.marked_le 2 hs)⟩
  obtain ⟨H0, _, hH0val⟩ := hu.exists_homeomorph_image T.disk_parameter_image.1
  let H : (T.marked 2).space ≃ₜ D :=
    H0.trans (Homeomorph.setCongr T.disk_parameter_image.2)
  have hHval (x : (T.marked 2).space) : (H x : V2) = T.parameter x := hH0val x
  have hH : H.IsFinitePL := ⟨T.parameter, hu, hHval⟩
  obtain ⟨b, hb, hvalue⟩ := hH.symm
  have hmem (z : V2) (hz : z ∈ D) : b z ∈ (T.marked 2).space := by
    rw [← hvalue ⟨z, hz⟩]
    exact (H.symm ⟨z, hz⟩).property
  have hparam (z : V2) (hz : z ∈ D) : T.parameter (b z) = z := by
    rw [← hvalue ⟨z, hz⟩, ← hHval (H.symm ⟨z, hz⟩), H.apply_symm_apply]
  refine ⟨b, hb, ?_, ?_, hparam, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (hparam x hx).symm.trans ((congrArg T.parameter hxy).trans (hparam y hy))
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hmem z hz
    · intro hx
      refine ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, ?_⟩
      rw [← hvalue (H ⟨x, hx⟩), H.symm_apply_apply]
  · intro z hz
    have hj := (T.parameter_disk_point (hmem z hz)).2
    rw [hparam z hz] at hj
    exact hj.symm
  · intro z hz
    have hrim := T.parameter_mem_rim_iff (hmem z hz)
    rw [hparam z hz, ← T.disk_boundary_inter] at hrim
    exact (and_iff_right (hmem z hz)).symm.trans hrim.symm

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Products.OriginalParameterProduct
section
/-!
# The model product with the literal original disk parameter

Precompose the glued map by the actual finite PL inverse parameter.
Keep the complete image and original boundary test before returning
to X. See Hudson1969, pp.15--19,58--63 and rigidity034, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

open Classical in
/-- The same original square parametrizes the entire glued product.
The exact full dual union remains its image. See rigidity034, section3. -/
theorem OriginalVertexProducts.exists_parameter_product (P : OriginalVertexProducts T) :
    ∃ k : V2 × ℝ → (T.index → ℝ × V3),
      FinitePiecewiseAffineOn k (D ×ˢ I) ∧ InjOn k (D ×ˢ I) ∧
      k '' (D ×ˢ I) =
        ⋃ p : (T.marked 2).vertices, T.dualRegion {(p : T.index → ℝ × V3)} ∧
      (∀ z ∈ D, (T.inverse (k (z, 0)) : X) = j z) ∧
      ∀ x ∈ D ×ˢ I, k x ∈ (T.marked 1).space ↔ x.1 ∈ Q := by
  classical
  let E := T.index → ℝ × V3
  obtain ⟨g, hg, hgi, hgimage, hgc, hgp⟩ := P.exists_model_product
  obtain ⟨b, hb, hbi, hbimage, _, hbcentral, hbproper⟩ := T.exists_disk_parameter_inverse
  have hbm : MapsTo b D (T.marked 2).space := fun z hz =>
    hbimage.subset ⟨z, hz, rfl⟩
  have hid : FinitePiecewiseAffineOn (id : ℝ → ℝ) I := by
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
      isFinitePLBallPair_Icc (show (-1 : ℝ) < 1 by norm_num)
    exact ⟨K, hK, hKI, K.affineOnFaces_affine (ContinuousAffineMap.id ℝ ℝ)⟩
  let F : V2 × ℝ → E × ℝ := Prod.map b id
  have hF : MapsTo F (D ×ˢ I) ((T.marked 2).space ×ˢ I) :=
    fun x hx => ⟨hbm hx.1, hx.2⟩
  have hFimage : F '' (D ×ˢ I) = (T.marked 2).space ×ˢ I := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hF hx
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      obtain ⟨z, hz, hzx⟩ := hbimage.symm.subset hx
      refine ⟨(z, t), ⟨hz, ht⟩, ?_⟩
      exact Prod.ext hzx rfl
  refine ⟨g ∘ F, hg.comp (hb.prodMap hid) hF, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hFxy : F x = F y := hgi (hF hx) (hF hy) hxy
    exact Prod.ext (hbi hx.1 hy.1 (congrArg (fun z : E × ℝ => z.1) hFxy))
      (congrArg (fun z : E × ℝ => z.2) hFxy)
  · rw [Set.image_comp, hFimage, hgimage]
  · intro z hz
    change (T.inverse (g (b z, 0)) : X) = j z
    rw [hgc (b z) (hbm hz)]
    exact hbcentral z hz
  · intro x hx
    change g (F x) ∈ (T.marked 1).space ↔ x.1 ∈ Q
    rw [hgp (F x) (hF hx)]
    exact hbproper x.1 hx.1

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexBand
section
/-!
# The exact whole original side band consumed by vertex extension

Its producer pastes all incident lower products and the complete
old-frontier product on the same original model. The whole vertex rim
need not be its image. See Hudson1969, pp.58--63 and rigidity031.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  {T : OriginalProperDiskTriangulation e R j}

open Classical in
/-- The whole original base-rim band with every previously assigned
higher-face product and full old-frontier contact retained. Its
producer uses the actual lower family. See rigidity031, sections3--5. -/
structure OriginalVertexBand (P : OriginalLowerProducts T)
    (p : (T.marked 2).vertices) where
  map : (T.index → ℝ × V3) × ℝ → (T.index → ℝ × V3)
  piecewiseAffine : FinitePiecewiseAffineOn map
    ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
  injective : InjOn map
    ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
  inside : MapsTo map
    ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)
    (T.dualRegionRim {(p : T.index → ℝ × V3)})
  central : ∀ x ∈ T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space,
    map (x, 0) = x
  positive : ∀ x ∈ (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    0 ≤ T.height p (map x) ↔ 0 ≤ x.2
  negative : ∀ x ∈ (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    T.height p (map x) ≤ 0 ↔ x.2 ≤ 0
  proper : ∀ x ∈ (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I,
    map x ∈ (T.marked 1).space ↔ x.1 ∈ (T.marked 1).space
  keep_face : ∀ s ∈ (T.marked 2).faces, 2 ≤ s.card → (p : T.index → ℝ × V3) ∈ s →
    ∀ x ∈ T.diskDualBase s ×ˢ I, map x = P.map s x
  frontier_image_subset : (T.vertexBlock p).space ∩ (T.marked 1).space ⊆
    map '' ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ×ˢ I)

end PoincareMT.M76
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexIncidence
section
/-!
# Interior original vertices keep their whole dual blocks in the region

The exact boundary mark excludes the entire old frontier from the
dual. Connectedness of its actual original-X image then retains the
whole region interior. See Hudson1969, pp.58--63 and rigidity021, section2.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Every point of the actual vertex dual is in the unchanged
ambient carrier. See rigidity021, section1. -/
theorem vertexBlock_subset_ambient (p : (T.marked 2).vertices) :
    (T.vertexBlock p).space ⊆ T.ambient.space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  exact (SimplicialComplex.space_subset_of_le
    (T.ambient.barycentricDualBlock_le {p.val})).trans
      T.ambient.barycentricSubdivision_isSubdivision.space_eq.subset

/-- Away from the original frontier, the entire actual vertex dual
maps into the original region interior, even for a selected boundary
chart. See rigidity021, section2. -/
theorem vertexBlock_subset_original_interior [T2Space X]
    (p : (T.marked 2).vertices) (hpfront : (T.inverse p : X) ∉ frontier R) :
    MapsTo (fun x => (T.inverse x : X)) (T.vertexBlock p).space (interior R) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.marked_finite 1).fintype
  let N := T.vertexBlock p
  obtain ⟨_, hpN, hstar, _, _⟩ := T.vertexBlock_centered_chart p
  have hstar' : N.closedStar p = N := hstar
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.vertices := T.marked_le 2 p.property
  have hspace : N.space ∩ (T.marked 1).space = ∅ := by
    have hnot : {p.val} ∉ (T.marked 1).faces := by
      intro hp
      exact hpfront ((T.inverse_mem_boundary_iff
        (T.ambient.vertices_subset_space hpK)).mpr
          ((T.marked 1).vertices_subset_space hp))
    calc
      N.space ∩ (T.marked 1).space =
          ((T.marked 1).barycentricDualBlock {p.val}).space :=
        T.ambient.barycentricDualBlock_space_inter_subcomplex
          (T.marked 1) (T.marked_le 1) {p.val}
      _ = ∅ := (T.marked 1).barycentricDualBlock_space_eq_empty_of_not_face
        (Finset.singleton_nonempty _) hnot
  have hconv : StarConvex ℝ (p : T.index → ℝ × V3) N.space := by
    have h := N.starConvex_closedFaceStar {p.val} (p := p.val) (by
      simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff])
    simpa only [N.closedFaceStar_singleton_eq_closedStar, hstar'] using h
  have hpS : (p : T.index → ℝ × V3) ∈ N.space := N.vertices_subset_space hpN
  have hgc : ContinuousOn (fun x => (T.inverse x : X)) N.space :=
    continuous_subtype_val.comp_continuousOn
      (T.inverse_continuous.mono (T.vertexBlock_subset_ambient p))
  have hconn := (hconv.isPathConnected hpS).isConnected.isPreconnected.image
    (fun x => (T.inverse x : X)) hgc
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.inverse_mem_disk_iff (T.ambient.vertices_subset_space hpK)).mpr
      ((T.marked 2).vertices_subset_space p.property)
  have hpR : (T.inverse p : X) ∈ R := by
    obtain ⟨z, hz, hzp⟩ := hpD
    exact hzp ▸ T.disk_in_region hz
  have hpint : (T.inverse p : X) ∈ interior R := by
    by_contra hnot
    exact hpfront ⟨subset_closure hpR, hnot⟩
  have hdisjoint : Disjoint (frontier (interior R))
      ((fun x => (T.inverse x : X)) '' N.space) := by
    apply Set.disjoint_left.mpr
    rintro _ hxfront ⟨x, hx, rfl⟩
    exact hspace.subset ⟨hx, (T.inverse_mem_boundary_iff
      (T.vertexBlock_subset_ambient p hx)).mp (frontier_interior_subset hxfront)⟩
  have hsub := hconn.m76_subset_of_disjoint_frontier isOpen_interior hdisjoint
    ⟨T.inverse p, ⟨p, hpS, rfl⟩, hpint⟩
  exact fun x hx => hsub ⟨x, hx, rfl⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Coordinates.ClosedStarCoordinateCaps
section
/-!
# Actual outer disks of vertex half-blocks

The same marked convex chart identifies the original link caps and
quarter-caps, including their entire zero-plane rims. These are the
complementary boundary disks used by the relative vertex extension.
See Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

private theorem nonpos_iff_of_zero_nonneg {a b : ℝ}
    (hz : a = 0 ↔ b = 0) (hp : 0 ≤ a ↔ 0 ≤ b) : a ≤ 0 ↔ b ≤ 0 := by
  constructor
  · intro ha
    by_contra hb
    have hbpos : 0 < b := lt_of_not_ge hb
    have ha0 : a = 0 := le_antisymm ha (hp.mpr hbpos.le)
    exact hbpos.ne' (hz.mp ha0)
  · intro hb
    by_contra ha
    have hapos : 0 < a := lt_of_not_ge ha
    have hb0 : b = 0 := le_antisymm hb (hp.mp hapos.le)
    exact hapos.ne' (hz.mpr hb0)

/-- The complete normal caps and region/normal quarter-caps of an
actual three-dimensional vertex link are finite PL disks with their
literal zero-plane rims. Alignment is constructed internally and
the original link carrier is unchanged. See derivation351. -/
theorem isFinitePLBallPair_closedStar_coordinate_caps
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hz : (0 : (ℝ × ℝ) × ℝ) ∈ K.vertices)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior K.space)
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    (∀ j : Bool, IsFinitePLBallPair (ℝ × ℝ)
      ((K.link 0).space ∩ {x | if j then x.2 ≤ 0 else 0 ≤ x.2})
      ((K.link 0).space ∩ {x | x.2 = 0})) ∧
    ∀ i j : Bool, IsFinitePLBallPair (ℝ × ℝ)
      ((K.link 0).space ∩ {x | (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧
        (if j then x.2 ≤ 0 else 0 ≤ x.2)})
      (((K.link 0).space ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        ((K.link 0).space ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})) := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F : Bool → ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := fun j => if j then B else A
  obtain ⟨C, _, H, hC, hcv, hC0, _, _, hH, hboundary, hmarks⟩ :=
    K.exists_finitePL_closedStar_chart_preserving_cut_family hK hz hint c F
  obtain ⟨g, ⟨J, hJ, hJC, hg⟩, hginv⟩ := hH.symm
  have hgfull : FinitePiecewiseAffineOn g C := ⟨J, hJ, hJC, hg⟩
  have hgin (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) : g x ∈ (K.closedStar 0).space := by
    rw [← hginv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have hforward (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (H ⟨g x, hgin x hx⟩ : (ℝ × ℝ) × ℝ) = x := by
    have he : (⟨g x, hgin x hx⟩ : (K.closedStar 0).space) = H.symm ⟨x, hx⟩ :=
      Subtype.ext (hginv ⟨x, hx⟩).symm
    rw [he, H.apply_symm_apply]
  have hback (x : (K.closedStar 0).space) : g (H x) = x := by
    rw [← hginv (H x), H.symm_apply_apply]
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hginv] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have hX (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (x.1.1 = 0 ↔ (g x).1.1 = 0) ∧ (0 ≤ x.1.1 ↔ 0 ≤ (g x).1.1) := by
    have h := hmarks false ⟨g x, hgin x hx⟩
    change ((H ⟨g x, hgin x hx⟩ : (ℝ × ℝ) × ℝ).1.1 = 0 ↔ (g x).1.1 = 0) ∧
      (0 ≤ (H ⟨g x, hgin x hx⟩ : (ℝ × ℝ) × ℝ).1.1 ↔ 0 ≤ (g x).1.1) at h
    rwa [hforward x hx] at h
  have hZ (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (x.2 = 0 ↔ (g x).2 = 0) ∧ (0 ≤ x.2 ↔ 0 ≤ (g x).2) := by
    have h := hmarks true ⟨g x, hgin x hx⟩
    change ((H ⟨g x, hgin x hx⟩ : (ℝ × ℝ) × ℝ).2 = 0 ↔ (g x).2 = 0) ∧
      (0 ≤ (H ⟨g x, hgin x hx⟩ : (ℝ × ℝ) × ℝ).2 ↔ 0 ≤ (g x).2) at h
    rwa [hforward x hx] at h
  have hXs (i : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ↔
        (if i then (g x).1.1 ≤ 0 else 0 ≤ (g x).1.1) := by
    cases i
    · exact (hX x hx).2
    · exact nonpos_iff_of_zero_nonneg (hX x hx).1 (hX x hx).2
  have hZs (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (if j then x.2 ≤ 0 else 0 ≤ x.2) ↔
        (if j then (g x).2 ≤ 0 else 0 ≤ (g x).2) := by
    cases j
    · exact (hZ x hx).2
    · exact nonpos_iff_of_zero_nonneg (hZ x hx).1 (hZ x hx).2
  have hlinksub : (K.link 0).space ⊆ (K.closedStar 0).space :=
    space_subset_of_le (K.link_le_closedStar 0)
  have himage (P : ((ℝ × ℝ) × ℝ) → Prop)
      (hP : ∀ x ∈ C, P x ↔ P (g x)) :
      g '' (frontier C ∩ {x | P x}) = (K.link 0).space ∩ {x | P x} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxC := hC.isClosed.frontier_subset hx.1
      refine ⟨(hboundary ⟨g x, hgin x hxC⟩).mpr ?_, (hP x hxC).mp hx.2⟩
      rw [hforward x hxC]
      exact hx.1
    · intro hy
      let z : (K.closedStar 0).space := ⟨y, hlinksub hy.1⟩
      refine ⟨H z, ⟨(hboundary z).mp hy.1, ?_⟩, hback z⟩
      apply (hP (H z) (H z).property).mpr
      rw [hback z]
      exact hy.2
  have hpull (P Q : ((ℝ × ℝ) × ℝ) → Prop)
      (hP : ∀ x ∈ C, P x ↔ P (g x)) (hQ : ∀ x ∈ C, Q x ↔ Q (g x))
      (hb : IsFinitePLBallPair (ℝ × ℝ)
        (frontier C ∩ {x | P x}) (frontier C ∩ {x | Q x})) :
      IsFinitePLBallPair (ℝ × ℝ)
        ((K.link 0).space ∩ {x | P x}) ((K.link 0).space ∩ {x | Q x}) := by
    have hr := hb.image_of_subset hgfull
      (show frontier C ∩ {x | P x} ⊆ C from
        fun _ hx => hC.isClosed.frontier_subset hx.1) hginj
    simpa only [himage P hP, himage Q hQ] using hr
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × ℝ) + 1 := by simp [Module.finrank_prod]
  obtain ⟨_, qn, _, hqn, _, _, _, hqnB⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hC0 A (-B)
      (v := ((0, 0), -1)) rfl (by norm_num [B])
  obtain ⟨_, qp, _, hqp, _, _, _, hqpB⟩ :=
    hC.exists_frontier_and_interior_linear_sign hcv hC0 A B
      (v := ((0, 0), 1)) rfl (by norm_num [B])
  have hcap (j : Bool) : IsFinitePLBallPair (ℝ × ℝ)
      (frontier C ∩ {x | if j then x.2 ≤ 0 else 0 ≤ x.2})
      (frontier C ∩ {x | x.2 = 0}) := by
    cases j
    · exact J.isFinitePLBallPair_convex_frontier_affine_cap hJ hC hcv hJC
        B.toAffineMap ⟨qn, hqn, neg_pos.mp hqnB⟩ ⟨0, hC0, B.map_zero⟩ hdim
    · have h := J.isFinitePLBallPair_convex_frontier_affine_cap hJ hC hcv hJC
        (-B).toAffineMap (F := ℝ × ℝ) ⟨qp, hqp, neg_neg_of_pos hqpB⟩
        ⟨0, hC0, (-B).map_zero⟩ hdim
      simpa only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, neg_nonneg,
        neg_eq_zero, B, LinearMap.snd_apply, ite_true] using h
  obtain ⟨hn, hnC⟩ := hC.gauge_inv_smul_mem_frontier hcv hC0
    (show (((0, -1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  obtain ⟨hp, hpC⟩ := hC.gauge_inv_smul_mem_frontier hcv hC0
    (show (((0, 1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  let a := -(gauge C (((0, -1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  let b := (gauge C (((0, 1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  have ha : a < 0 := neg_neg_of_pos hn
  have hb : 0 < b := hp
  have haC : ((0, a), 0) ∈ frontier C := by simpa [a, smul_eq_mul] using hnC
  have hbC : ((0, b), 0) ∈ frontier C := by simpa [b, smul_eq_mul] using hpC
  obtain ⟨_, _, hquad⟩ := J.isFinitePLBallPair_coordinate_frontier_quadrants
    hJ hC hcv hJC hC0 ha hb haC hbC
  refine ⟨?_, ?_⟩
  · intro j
    exact hpull _ _ (hZs j) (fun x hx => (hZ x hx).1) (hcap j)
  · intro i j
    let P : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
      (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)
    let Q : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
      (x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)) ∨
        (x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1))
    have hrim (S : Set ((ℝ × ℝ) × ℝ)) :
        (S ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
          (S ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)}) =
          S ∩ {x | Q x} := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
      tauto
    have hq := hquad i j
    rw [hrim] at hq
    rw [hrim]
    exact hpull P Q (fun x hx => (hXs i x hx).and (hZs j x hx))
      (fun x hx => ((hX x hx).1.and (hZs j x hx)).or
        ((hZ x hx).1.and (hXs i x hx))) hq

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.FinitePLConicalOuterCaps
section
/-!
# Outer faces of the actual charted vertex block

Transport the complete link caps through the original face-affine
chart inverse. The whole original link and every active-plane rim
are retained. See Hudson 1969, pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]

/-- The actual outer faces of a charted vertex half-block are disks,
with rims given by its literal coordinate cuts. The chart's whole
carrier inverse is used, so the original link is retained pointwise
as a set. See Hudson pp.58--63 and derivation351. -/
theorem AffineOnFaces.isFinitePLBallPair_conical_outer_caps
    {K : SimplicialComplex ℝ E} {f : E → ((ℝ × ℝ) × ℝ)}
    (hf : K.AffineOnFaces f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hfp : f p = 0)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior (f '' K.space))
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    (∀ j : Bool, IsFinitePLBallPair (ℝ × ℝ)
      ((K.link p).space ∩ {x | if j then (f x).2 ≤ 0 else 0 ≤ (f x).2})
      ((K.link p).space ∩ {x | (f x).2 = 0})) ∧
    ∀ i j : Bool, IsFinitePLBallPair (ℝ × ℝ)
      ((K.link p).space ∩ {x | (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1) ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)})
      (((K.link p).space ∩ {x | (f x).1.1 = 0 ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)}) ∪
        ((K.link p).space ∩ {x | (f x).2 = 0 ∧
          (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1)})) := by
  classical
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hK
  have hJs : J.space = f '' K.space := hf.embeddedImage_space hinj
  have hJlink : (J.link 0).space = f '' (K.link p).space := by
    have h := hf.embeddedImage_link_space hinj hp
    change (J.link (f p)).space = f '' (K.link p).space at h
    simpa only [hfp] using h
  have hzJ : (0 : (ℝ × ℝ) × ℝ) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices hinj]
    exact ⟨p, hp, hfp⟩
  obtain ⟨hcaps, hquads⟩ := J.isFinitePLBallPair_closedStar_coordinate_caps
    hJ hzJ (hJs.symm ▸ hint) c
  let g : ((ℝ × ℝ) × ℝ) → E := Function.invFunOn f K.space
  have hleft : LeftInvOn g f K.space := hinj.leftInvOn_invFunOn
  have hback (x : (ℝ × ℝ) × ℝ) (hx : x ∈ J.space) :
      g x ∈ K.space ∧ f (g x) = x := by
    obtain ⟨y, hy, rfl⟩ := hJs.subset hx
    rw [hleft hy]
    exact ⟨hy, rfl⟩
  have hg : FinitePiecewiseAffineOn g J.space :=
    (hf.invFunOn_embeddedImage hinj).finitePiecewiseAffineOn hJ
  have hginj : InjOn g J.space := by
    intro x hx y hy hxy
    exact (hback x hx).2.symm.trans ((congrArg f hxy).trans (hback y hy).2)
  have hlinksub : (K.link p).space ⊆ K.space :=
    space_subset_of_le (fun _ hs => hs.1)
  have hJlinksub : (J.link 0).space ⊆ J.space :=
    space_subset_of_le (fun _ hs => hs.1)
  have himage (P : ((ℝ × ℝ) × ℝ) → Prop) :
      g '' ((J.link 0).space ∩ {x | P x}) =
        (K.link p).space ∩ {x | P (f x)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hJlink.subset hy.1
      refine ⟨?_, ?_⟩
      · rw [← hzy, hleft (hlinksub hz)]
        exact hz
      · change P (f (g y))
        rw [(hback y (hJlinksub hy.1)).2]
        exact hy.2
    · intro hx
      exact ⟨f x, ⟨hJlink.symm.subset (mem_image_of_mem f hx.1), hx.2⟩,
        hleft (hlinksub hx.1)⟩
  have hpull (P Q : ((ℝ × ℝ) × ℝ) → Prop)
      (hb : IsFinitePLBallPair (ℝ × ℝ)
        ((J.link 0).space ∩ {x | P x}) ((J.link 0).space ∩ {x | Q x})) :
      IsFinitePLBallPair (ℝ × ℝ)
        ((K.link p).space ∩ {x | P (f x)})
        ((K.link p).space ∩ {x | Q (f x)}) := by
    have hr := hb.image_of_subset hg
      (show (J.link 0).space ∩ {x | P x} ⊆ J.space from
        fun _ hx => hJlinksub hx.1) hginj
    simpa only [himage P, himage Q] using hr
  refine ⟨fun j => hpull _ _ (hcaps j), ?_⟩
  intro i j
  let P : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
    (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)
  let Q : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
    (x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)) ∨
      (x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1))
  have hq := hquads i j
  have hrim :
      ((J.link 0).space ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        ((J.link 0).space ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)}) =
        (J.link 0).space ∩ {x | Q x} := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
    tauto
  rw [hrim] at hq
  have htarget :
      ((K.link p).space ∩ {x | (f x).1.1 = 0 ∧
        (if j then (f x).2 ≤ 0 else 0 ≤ (f x).2)}) ∪
        ((K.link p).space ∩ {x | (f x).2 = 0 ∧
          (if i then (f x).1.1 ≤ 0 else 0 ≤ (f x).1.1)}) =
        (K.link p).space ∩ {x | Q (f x)} := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
    tauto
  rw [htarget]
  exact hpull P Q hq

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Maps.FinitePLConicalBlockExtension
section
/-!
# Relative extension across actual vertex half-blocks

Recognize the literal half-block and its outer cap, then extend the
already assigned whole active-face map. At a boundary vertex the
active faces include the entire old-boundary piece. See Hudson 1969,
pp.58--63 and M76 derivation351.
-/

set_option autoImplicit false

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The positive normal half of an actual charted block, with the
region halfspace retained at a boundary vertex. See derivation351. -/
def chartedHalfBlock (S : Set E) (f : E → ((ℝ × ℝ) × ℝ)) (boundary : Bool) : Set E :=
  S ∩ {x | (boundary = true → 0 ≤ (f x).1.1) ∧ 0 ≤ (f x).2}

/-- The original-link portion of the same actual half-block.
This is its complementary outer boundary disk. See derivation351. -/
def chartedHalfBlockOuter (L : Set E) (f : E → ((ℝ × ℝ) × ℝ))
    (boundary : Bool) : Set E := chartedHalfBlock L f boundary

/-- The complete active-plane faces of the same actual half-block:
its whole disk base and, at a boundary vertex, its old-boundary face.
These faces keep their assigned values during extension. See351. -/
def chartedHalfBlockActive (S : Set E) (f : E → ((ℝ × ℝ) × ℝ))
    (boundary : Bool) : Set E :=
  S ∩ {x | (boundary = true → 0 ≤ (f x).1.1) ∧ 0 ≤ (f x).2 ∧
    ((boundary = true ∧ (f x).1.1 = 0) ∨ (f x).2 = 0)}

/-- Both actual vertex half-blocks have their full outer/active
boundary decomposition, and the outer face is a disk with precisely
the active contact as rim. No half-ball or outer-cap certificate is
assumed. See Hudson pp.58--63 and derivation351. -/
theorem AffineOnFaces.conical_halfBlock_ball_pairs
    [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → ((ℝ × ℝ) × ℝ)}
    (hf : K.AffineOnFaces f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hstar : K.closedStar p = K) (hfp : f p = 0)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior (f '' K.space))
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (boundary : Bool) :
    IsFinitePLBallPair ((ℝ × ℝ) × ℝ) (chartedHalfBlock K.space f boundary)
      (chartedHalfBlockOuter (K.link p).space f boundary ∪
        chartedHalfBlockActive K.space f boundary) ∧
    IsFinitePLBallPair (ℝ × ℝ) (chartedHalfBlockOuter (K.link p).space f boundary)
      (chartedHalfBlockOuter (K.link p).space f boundary ∩
        chartedHalfBlockActive K.space f boundary) := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have hlinksub : (K.link p).space ⊆ K.space :=
    space_subset_of_le (fun _ hs => hs.1)
  obtain ⟨hcaps, hquads⟩ := hf.isFinitePLBallPair_conical_outer_caps hK hinj hp hfp hint c
  cases boundary
  · have hball := hf.isFinitePLBallPair_conical_halfspaces hK hinj hp hstar hfp hint c
      (fun _ : Unit => B) ⟨((0, 0), 1), fun _ => by norm_num [B]⟩
    have hbody : chartedHalfBlock K.space f false = K.space ∩ {x | 0 ≤ (f x).2} := by
      ext x
      simp [chartedHalfBlock]
    have hrim : {x | x ∈ K.space ∧ (0 ≤ (f x).2) ∧
        (x ∈ (K.link p).space ∨ (f x).2 = 0)} =
        chartedHalfBlockOuter (K.link p).space f false ∪
          chartedHalfBlockActive K.space f false := by
      ext x
      simp only [chartedHalfBlockOuter, chartedHalfBlock, chartedHalfBlockActive,
        mem_union, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true,
        false_implies, false_and, false_or, true_and]
      constructor
      · rintro ⟨hxs, hn, hl | he⟩
        · exact Or.inl ⟨hl, hn⟩
        · exact Or.inr ⟨hxs, hn, he⟩
      · rintro (⟨hl, hn⟩ | ⟨hxs, hn, he⟩)
        · exact ⟨hlinksub hl, hn, Or.inl hl⟩
        · exact ⟨hxs, hn, Or.inr he⟩
    have hcontact : chartedHalfBlockOuter (K.link p).space f false ∩
        chartedHalfBlockActive K.space f false = (K.link p).space ∩ {x | (f x).2 = 0} := by
      ext x
      simp only [chartedHalfBlockOuter, chartedHalfBlock, chartedHalfBlockActive,
        mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, false_implies,
        false_and, false_or, true_and]
      constructor
      · rintro ⟨⟨hl, _⟩, _, _, he⟩
        exact ⟨hl, he⟩
      · rintro ⟨hl, he⟩
        have hn : 0 ≤ (f x).2 := he ▸ le_rfl
        exact ⟨⟨hl, hn⟩, hlinksub hl, hn, he⟩
    refine ⟨?_, ?_⟩
    · rw [hbody, ← hrim]
      simpa [B] using hball
    · rw [hcontact]
      simpa [chartedHalfBlockOuter, chartedHalfBlock] using hcaps false
  · let F : Bool → ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := fun j => if j then B else A
    have hball := hf.isFinitePLBallPair_conical_halfspaces hK hinj hp hstar hfp hint c
      F ⟨((1, 0), 1), fun j => by cases j <;> norm_num [F, A, B]⟩
    have hbody : chartedHalfBlock K.space f true =
        K.space ∩ {x | 0 ≤ (f x).1.1 ∧ 0 ≤ (f x).2} := by
      ext x
      simp [chartedHalfBlock]
    have hrim : {x | x ∈ K.space ∧ (0 ≤ (f x).1.1 ∧ 0 ≤ (f x).2) ∧
        (x ∈ (K.link p).space ∨ (f x).1.1 = 0 ∨ (f x).2 = 0)} =
        chartedHalfBlockOuter (K.link p).space f true ∪
          chartedHalfBlockActive K.space f true := by
      ext x
      simp only [chartedHalfBlockOuter, chartedHalfBlock, chartedHalfBlockActive,
        mem_union, mem_inter_iff, mem_ofPred_eq, true_implies,
        true_and]
      constructor
      · rintro ⟨hxs, hx, hl | he⟩
        · exact Or.inl ⟨hl, hx⟩
        · exact Or.inr ⟨hxs, hx.1, hx.2, he⟩
      · rintro (⟨hl, hx⟩ | ⟨hxs, ha, hb, he⟩)
        · exact ⟨hlinksub hl, hx, Or.inl hl⟩
        · exact ⟨hxs, ⟨ha, hb⟩, Or.inr he⟩
    have hcontact : chartedHalfBlockOuter (K.link p).space f true ∩
        chartedHalfBlockActive K.space f true =
        ((K.link p).space ∩ {x | (f x).1.1 = 0 ∧ 0 ≤ (f x).2}) ∪
          ((K.link p).space ∩ {x | (f x).2 = 0 ∧ 0 ≤ (f x).1.1}) := by
      ext x
      simp only [chartedHalfBlockOuter, chartedHalfBlock, chartedHalfBlockActive,
        mem_union, mem_inter_iff, mem_ofPred_eq, true_implies,
        true_and]
      constructor
      · rintro ⟨⟨hl, ha, hb⟩, _, _, _, he | he⟩
        · exact Or.inl ⟨hl, he, hb⟩
        · exact Or.inr ⟨hl, he, ha⟩
      · rintro (⟨hl, he, hb⟩ | ⟨hl, he, ha⟩)
        · have ha : 0 ≤ (f x).1.1 := he ▸ le_rfl
          exact ⟨⟨hl, ha, hb⟩, hlinksub hl, ha, hb, Or.inl he⟩
        · have hb : 0 ≤ (f x).2 := he ▸ le_rfl
          exact ⟨⟨hl, ha, hb⟩, hlinksub hl, ha, hb, Or.inr he⟩
    refine ⟨?_, ?_⟩
    · rw [hbody, ← hrim]
      simpa [F, A, B] using hball
    · rw [hcontact]
      simpa [chartedHalfBlockOuter, chartedHalfBlock] using hquads false false

/-- Extend the entire assigned active-face map across the actual
vertex half-block. At a boundary vertex this fixes its full lateral
piece as well as its complete central disk base. The target's explicit
ball and complementary disk are the product-block data of the finite
induction, not a global collar hypothesis. See derivation351. -/
theorem AffineOnFaces.exists_conical_halfBlock_extension
    [DecidableEq E] {K : SimplicialComplex ℝ E} {f : E → ((ℝ × ℝ) × ℝ)}
    (hf : K.AffineOnFaces f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (hstar : K.closedStar p = K) (hfp : f p = 0)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior (f '' K.space))
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (boundary : Bool)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {t b d q : Set Y} (ht : IsFinitePLBallPair ((ℝ × ℝ) × ℝ) t (b ∪ d))
    (hb : IsFinitePLBallPair (ℝ × ℝ) b q) (hcontact : b ∩ d = q)
    (e : chartedHalfBlockActive K.space f boundary ≃ₜ d) (he : e.IsFinitePL)
    (hmem : ∀ x : chartedHalfBlockActive K.space f boundary,
      (x : E) ∈ chartedHalfBlockOuter (K.link p).space f boundary ↔ (e x : Y) ∈ q) :
    ∃ H : chartedHalfBlock K.space f boundary ≃ₜ t, H.IsFinitePL ∧
      (∀ (x : chartedHalfBlock K.space f boundary)
        (hx : (x : E) ∈ chartedHalfBlockActive K.space f boundary),
        (H x : Y) = e ⟨x, hx⟩) ∧
      (∀ x : chartedHalfBlock K.space f boundary,
        (x : E) ∈ chartedHalfBlockOuter (K.link p).space f boundary ↔ (H x : Y) ∈ b) ∧
      ∀ x : chartedHalfBlock K.space f boundary,
        (x : E) ∈ chartedHalfBlockActive K.space f boundary ↔ (H x : Y) ∈ d := by
  obtain ⟨hs, ho⟩ := hf.conical_halfBlock_ball_pairs hK hinj hp hstar hfp hint c boundary
  obtain ⟨H, hH, hkeep, houter, hactive⟩ :=
    hs.exists_extension_of_boundary_piece ht ho hb rfl hcontact e he (by
      intro x
      simpa only [mem_inter_iff, x.property, and_true] using hmem x)
  refine ⟨H, hH, ?_, houter, hactive⟩
  intro x hx
  exact congrArg Subtype.val (hkeep ⟨x, hx⟩)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.OriginalVertexHalfCharts
section
/-!
# Weighted whole vertex charts with the original marked equations

Center the same original chart and rescale only its normal coordinate.
Actual original frontier incidence determines whether its region cut
is present. See Hudson1969, pp.58--63 and rigidity021, section3.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- The literal weighted original chart retains all three complete
mark equations on its whole vertex dual. No chart or side is supplied
as an extra premise. See rigidity021, section3. -/
theorem exists_vertex_half_chart (p : (T.marked 2).vertices)
    (w : ℝ) (hw : w ≠ 0) :
    ∃ (boundary : Bool) (g : (T.index → ℝ × V3) → C3),
      (T.vertexBlock p).AffineOnFaces g ∧ InjOn g (T.vertexBlock p).space ∧
      g p = 0 ∧ (0 : C3) ∈ interior (g '' (T.vertexBlock p).space) ∧
      (∀ x, (g x).2 = w * (T.chart (T.chart_index p) (T.inverse x)).2) ∧
      (∀ x ∈ (T.vertexBlock p).space,
        x ∈ (T.marked 0).space ↔ (boundary = true → 0 ≤ (g x).1.1)) ∧
      (∀ x ∈ (T.vertexBlock p).space,
        x ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (g x).1.1) ∧ (g x).2 = 0) ∧
      ∀ x ∈ (T.vertexBlock p).space,
        x ∈ (T.marked 1).space ↔ boundary = true ∧ (g x).1.1 = 0 := by
  classical
  let N := T.vertexBlock p
  let H := T.chart (T.chart_index p)
  obtain ⟨_, hpN, _, hNS, f, hf, hfi, hfp, hint, hform⟩ :=
    T.vertexBlock_centered_chart p
  have hpH : (T.inverse p : X) ∈ H.source := hNS (N.vertices_subset_space hpN)
  have hpK : (p : T.index → ℝ × V3) ∈ T.ambient.space :=
    T.vertexBlock_subset_ambient p (N.vertices_subset_space hpN)
  have hpD : (T.inverse p : X) ∈ j '' closedBall (0 : V2) 1 :=
    (T.inverse_mem_disk_iff hpK).mpr ((T.marked 2).vertices_subset_space p.property)
  have hpzero : (H (T.inverse p)).2 = 0 := by
    rcases T.chart_model (T.chart_index p) with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact (hd _ hpH).mp hpD
    · exact ((hd _ hpH).mp hpD).2
  let S : C3 ≃L[ℝ] C3 :=
    ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
      (LinearEquiv.smulOfNeZero ℝ ℝ w hw)).toContinuousLinearEquiv
  let g : (T.index → ℝ × V3) → C3 := fun x => S (f x)
  have hg : N.AffineOnFaces g := hf.postcomp S.toContinuousLinearMap.toContinuousAffineMap
  have hgi : InjOn g N.space := by
    intro x hx y hy he
    exact hfi hx hy (S.injective he)
  have hgp : g p = 0 := by simp only [g, hfp, map_zero]
  have hgint : (0 : C3) ∈ interior (g '' N.space) := by
    have hopen : IsOpen (S '' interior (f '' N.space)) :=
      S.toHomeomorph.isOpenMap _ isOpen_interior
    have hsub : S '' interior (f '' N.space) ⊆ g '' N.space := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := interior_subset hz
      exact ⟨x, hx, rfl⟩
    exact interior_maximal hsub hopen ⟨0, hint, S.map_zero⟩
  have hnormal (x : T.index → ℝ × V3) : (g x).2 = w * (H (T.inverse x)).2 := by
    change w * (f x).2 = w * (H (T.inverse x)).2
    rw [hform]
    change w * ((H (T.inverse x)).2 - (H (T.inverse p)).2) = w * (H (T.inverse x)).2
    rw [hpzero, sub_zero]
  have hnormal0 (x : T.index → ℝ × V3) : (g x).2 = 0 ↔ (H (T.inverse x)).2 = 0 := by
    rw [hnormal]
    exact mul_eq_zero.trans (or_iff_right hw)
  have hfirst (x : T.index → ℝ × V3) :
      (g x).1.1 = (H (T.inverse x)).1.1 - (H (T.inverse p)).1.1 := by
    change (f x).1.1 = _
    rw [hform]
    rfl
  by_cases hpF : (T.inverse p : X) ∈ frontier R
  · have hhalf : ∀ x ∈ H.source, x ∈ R ↔ 0 ≤ (H x).1.1 := by
      rcases T.chart_model (T.chart_index p) with ⟨hinside, _⟩ | ⟨hhalf, _⟩
      · exact False.elim (hpF.2 (hinside hpH))
      · exact hhalf
    have hdisk : ∀ x ∈ H.source,
        x ∈ j '' closedBall (0 : V2) 1 ↔ 0 ≤ (H x).1.1 ∧ (H x).2 = 0 := by
      rcases T.chart_model (T.chart_index p) with ⟨hinside, _⟩ | ⟨_, hdisk⟩
      · exact False.elim (hpF.2 (hinside hpH))
      · exact hdisk
    let ell : C3 →L[ℝ] ℝ :=
      { toFun := fun z => z.1.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        cont := by fun_prop }
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ => m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    have hfront := H.isImage_frontier_of_affine_nonneg ell.toContinuousAffineMap hell hhalf
    have hpfirst : (H (T.inverse p)).1.1 = 0 := (hfront.apply_mem_iff hpH).mpr hpF
    have hfirst' (x : T.index → ℝ × V3) : (g x).1.1 = (H (T.inverse x)).1.1 := by
      rw [hfirst, hpfirst, sub_zero]
    refine ⟨true, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      have h := (T.inverse_mem_region_iff (T.vertexBlock_subset_ambient p hx)).symm.trans
        (hhalf _ (hNS hx))
      simpa only [true_implies, hfirst'] using h
    · intro x hx
      have h := (T.inverse_mem_disk_iff (T.vertexBlock_subset_ambient p hx)).symm.trans
        (hdisk _ (hNS hx))
      simpa only [true_implies, hfirst', hnormal0] using h
    · intro x hx
      have h := (T.inverse_mem_boundary_iff (T.vertexBlock_subset_ambient p hx)).symm.trans
        (hfront.apply_mem_iff (hNS hx)).symm
      change x ∈ (T.marked 1).space ↔ (H (T.inverse x)).1.1 = 0 at h
      simpa only [true_and, hfirst'] using h
  · have hNint := T.vertexBlock_subset_original_interior p hpF
    have hNR (x : T.index → ℝ × V3) (hx : x ∈ N.space) : (T.inverse x : X) ∈ R :=
      interior_subset (hNint hx)
    have hDnormal (x : T.index → ℝ × V3) (hx : x ∈ N.space) :
        x ∈ (T.marked 2).space ↔ (H (T.inverse x)).2 = 0 := by
      rw [← T.inverse_mem_disk_iff (T.vertexBlock_subset_ambient p hx)]
      rcases T.chart_model (T.chart_index p) with ⟨_, hd⟩ | ⟨hr, hd⟩
      · exact hd _ (hNS hx)
      · have hR := (hr _ (hNS hx)).mp (hNR x hx)
        simpa only [hR, true_and] using hd _ (hNS hx)
    refine ⟨false, g, hg, hgi, hgp, hgint, hnormal, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Bool.false_eq_true, false_implies, iff_true]
      exact (T.inverse_mem_region_iff (T.vertexBlock_subset_ambient p hx)).mp (hNR x hx)
    · intro x hx
      simpa only [Bool.false_eq_true, false_implies, true_and, hnormal0] using hDnormal x hx
    · intro x hx
      simp only [Bool.false_eq_true, false_and, iff_false]
      intro hxB
      exact ((T.inverse_mem_boundary_iff (T.vertexBlock_subset_ambient p hx)).mpr hxB).2
        (hNint hx)

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexHalfBlocks
section
/-!
# Actual original vertex half-balls and whole outer caps

The original weighted half-chart identifies the complete conical
half-block, its full old-frontier and disk faces, and its whole link
cap. See Hudson1969, pp.58--63 and rigidity021, section4.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Both actual ball pairs of a vertex normal half retain the whole
original boundary face and complete disk base. An actual point of the
outer cap off those active faces is constructed. See rigidity021, section4. -/
theorem vertex_half_ball_pairs (p : (T.marked 2).vertices) (w : ℝ) (hw : w ≠ 0) :
    let N := T.vertexBlock p
    let Z : Set (T.index → ℝ × V3) :=
      {x | 0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2}
    let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
    let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
    IsFinitePLBallPair C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
      IsFinitePLBallPair (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty := by
  classical
  let N := T.vertexBlock p
  let Z : Set (T.index → ℝ × V3) :=
    {x | 0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  change IsFinitePLBallPair C3 ((N.space ∩ (T.marked 0).space) ∩ Z) (O ∪ C) ∧
    IsFinitePLBallPair (ℝ × ℝ) O (O ∩ C) ∧ (O \ C).Nonempty
  obtain ⟨hN, hpN, hstar, _, _⟩ := T.vertexBlock_centered_chart p
  obtain ⟨boundary, g, hg, hgi, hgp, hgint, hnormal, hregion, hdisk, hfront⟩ :=
    T.exists_vertex_half_chart p w hw
  let c : C3 ≃L[ℝ] (Fin 3 → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  obtain ⟨hhalf, hcap⟩ :=
    hg.conical_halfBlock_ball_pairs hN hgi hpN hstar hgp hgint c boundary
  have hlinksub : (N.link p).space ⊆ N.space :=
    SimplicialComplex.space_subset_of_le (show N.link p ≤ N from fun _ hs => hs.1)
  have hbody : SimplicialComplex.chartedHalfBlock N.space g boundary =
      (N.space ∩ (T.marked 0).space) ∩ Z := by
    ext x
    change (x ∈ N.space ∧ (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ N.space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2)
    by_cases hxN : x ∈ N.space
    · rw [← hregion x hxN, hnormal]
      tauto
    · tauto
  have hout : SimplicialComplex.chartedHalfBlockOuter (N.link p).space g boundary = O := by
    ext x
    change (x ∈ (N.link p).space ∧
        (boundary = true → 0 ≤ (g x).1.1) ∧ 0 ≤ (g x).2) ↔
      ((x ∈ (N.link p).space ∧ x ∈ (T.marked 0).space) ∧
        0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2)
    by_cases hxL : x ∈ (N.link p).space
    · rw [← hregion x (hlinksub hxL), hnormal]
      tauto
    · tauto
  have hactive : SimplicialComplex.chartedHalfBlockActive N.space g boundary = C := by
    ext x
    constructor
    · rintro ⟨hxN, hr, hn, hF | hD⟩
      · have hn' : x ∈ Z := by
          change 0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2
          rwa [hnormal x] at hn
        exact Or.inl ⟨⟨hxN, (hfront x hxN).mpr hF⟩, hn'⟩
      · exact Or.inr ⟨hxN, (hdisk x hxN).mpr ⟨hr, hD⟩⟩
    · rintro (⟨⟨hxN, hxF⟩, hn⟩ | ⟨hxN, hxD⟩)
      · have hxG := (hfront x hxN).mp hxF
        refine ⟨hxN, ?_, (hnormal x).symm ▸ hn, Or.inl hxG⟩
        intro _
        exact hxG.2.ge
      · obtain ⟨hr, hz⟩ := (hdisk x hxN).mp hxD
        exact ⟨hxN, hr, hz.ge, Or.inr hz⟩
  rw [hbody, hout, hactive] at hhalf
  rw [hout, hactive] at hcap
  obtain ⟨x, hx, hnot⟩ := hcap.sdiff_nonempty
  exact ⟨hhalf, hcap, x, hx, fun hC => hnot ⟨hx, hC⟩⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexBaseSets
section
/-!
# Literal original vertex bases and their complete rims

The same full disk mark lies in the same region mark. Thus the vertex
base and both complete parts of its rim are literal intersections in
the one retained model. See Hudson1969, pp.58--63 and rigidity028, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- The whole vertex base is exactly the disk contact of the original
ambient vertex block. See rigidity028, section1. -/
theorem vertex_base_eq_inter (p : (T.marked 2).vertices) :
    T.diskDualBase {(p : T.index → ℝ × V3)} =
      (T.vertexBlock p).space ∩ (T.marked 2).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  change ((T.vertexBlock p).space ∩ (T.marked 0).space) ∩
    (T.marked 2).space = (T.vertexBlock p).space ∩ (T.marked 2).space
  exact Set.ext (fun _ => ⟨fun h => ⟨h.1.1, h.2⟩,
    fun h => ⟨⟨h.1, T.disk_space_subset_region h.2⟩, h.2⟩⟩)

open Classical in
/-- The complete base rim is the union of its entire original link
contact and entire old-boundary contact. See rigidity028, section1. -/
theorem vertex_base_rim_eq (p : (T.marked 2).vertices) :
    T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space =
      (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space) ∪
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.vertexBlock p
  have hlink : (N.link p).space ⊆ N.space :=
    SimplicialComplex.space_subset_of_le (show N.link p ≤ N from fun _ hs => hs.1)
  have hrim : T.dualRegionRim {(p : T.index → ℝ × V3)} =
      ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
    dsimp only [dualRegionRim]
    rw [Finset.centroid_singleton]
    rfl
  rw [hrim, T.vertex_base_eq_inter]
  change (((N.link p).space ∩ (T.marked 0).space) ∪
      (N.space ∩ (T.marked 1).space)) ∩ (T.marked 2).space =
    ((N.space ∩ (T.marked 2).space) ∩ (N.link p).space) ∪
      ((N.space ∩ (T.marked 2).space) ∩ (T.marked 1).space)
  ext x
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact Or.inl ⟨⟨hlink hx.1, hxD⟩, hx.1⟩
    · exact Or.inr ⟨⟨hx.1, hxD⟩, hx.2⟩
  · rintro (hx | hx)
    · exact ⟨Or.inl ⟨hx.2, T.disk_space_subset_region hx.1.2⟩, hx.1.2⟩
    · exact ⟨Or.inr ⟨hx.1.1, hx.2⟩, hx.1.2⟩

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.Coordinates.OriginalVertexBaseCharts
section
/-!
# The original vertex convex chart with all complete marked cuts

The actual weighted whole-block chart embeds into C3. The checked
finite cut-family construction in that genuine three-dimensional
target preserves the old boundary, region, disk and labelled normal.
See Hudson1969, pp.12--19,58--63 and rigidity028, section2.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

/-- Construct one finite PL convex chart from the actual original
vertex block, retaining its whole link and every original marked cut.
Only the chart target C3 is assigned dimension three.
See rigidity028, section2. -/
theorem exists_vertex_base_convex_chart (p : (T.marked 2).vertices) :
    ∃ (boundary : Bool) (C : Set C3) (L : (Fin 3 ⊕ Fin 3) → C3 →ₗ[ℝ] ℝ)
      (G : (T.vertexBlock p).space ≃ₜ C),
      IsCompact C ∧ Convex ℝ C ∧ (0 : C3) ∈ interior C ∧
      C = {x | ∀ i, L i x ≤ 1} ∧ G.IsFinitePL ∧
      (boundary = true ↔ (p : T.index → ℝ × V3) ∈ (T.marked 1).space) ∧
      (∀ x : (T.vertexBlock p).space,
        (x : T.index → ℝ × V3) ∈ ((T.vertexBlock p).link p).space ↔
          (G x : C3) ∈ frontier C) ∧
      (∀ x : (T.vertexBlock p).space,
        ((G x : C3).2 = 0 ↔ T.height p x = 0) ∧
          (0 ≤ (G x : C3).2 ↔ 0 ≤ T.height p x)) ∧
      (∀ x : (T.vertexBlock p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 0).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1)) ∧
      (∀ x : (T.vertexBlock p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔
          (boundary = true → 0 ≤ (G x : C3).1.1) ∧ (G x : C3).2 = 0) ∧
      ∀ x : (T.vertexBlock p).space,
        (x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔
          boundary = true ∧ (G x : C3).1.1 = 0 := by
  classical
  let N := T.vertexBlock p
  obtain ⟨hN, hpN, hstar, _⟩ := T.vertexBlock_centered_chart p
  obtain ⟨boundary, f, hf, hinj, hfp, hint, hheight, hregion, hdisk, hboundary⟩ :=
    T.exists_vertex_half_chart p (T.weight (T.chart_index p))
      (T.weight_nonzero (T.chart_index p))
  let J := hf.embeddedImage hinj
  have hJ : J.faces.Finite := hf.embeddedImage_finite hinj hN
  have hJs : J.space = f '' N.space := hf.embeddedImage_space hinj
  have hJstar : (J.closedStar 0).space = f '' N.space := by
    have h := hf.embeddedImage_closedStar_space hinj hpN
    simpa only [hfp, hstar] using h
  have hJlink : (J.link 0).space = f '' (N.link p).space := by
    have h := hf.embeddedImage_link_space hinj hpN
    simpa only [hfp] using h
  have hzJ : (0 : C3) ∈ J.vertices := by
    rw [hf.embeddedImage_vertices hinj]
    exact ⟨p, hpN, hfp⟩
  let c : C3 ≃L[ℝ] V3 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod])
  let A : Bool → C3 →ₗ[ℝ] ℝ := fun k => if k then LinearMap.snd ℝ P2 ℝ else
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ P2 ℝ)
  obtain ⟨C, L, H, hC, hcv, hz, _, hrep, hH, hHlink, hcuts⟩ :=
    J.exists_finitePL_closedStar_chart_preserving_cut_family hJ hzJ
      (hJs.symm ▸ hint) c A
  let u : N.space ≃ₜ (J.closedStar 0).space :=
    (hf.homeomorphImage hN hinj).trans (Homeomorph.setCongr hJstar.symm)
  have hu : u.IsFinitePL := ⟨f, hf.finitePiecewiseAffineOn hN, fun _ => rfl⟩
  let G := u.trans H
  have hG : G.IsFinitePL := hu.trans hH
  have hlinksub : (N.link p).space ⊆ N.space :=
    SimplicialComplex.space_subset_of_le (show N.link p ≤ N from fun _ hs => hs.1)
  have hlink (x : N.space) : (x : T.index → ℝ × V3) ∈ (N.link p).space ↔
      (G x : C3) ∈ frontier C := by
    have hfx : f x ∈ (J.link 0).space ↔ (x : T.index → ℝ × V3) ∈ (N.link p).space := by
      rw [hJlink]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyx := hinj (hlinksub hy) x.property hxy
        simpa only [hyx] using hy
      · exact fun hx => mem_image_of_mem f hx
    exact hfx.symm.trans (hHlink (u x))
  have hnormal (x : N.space) : (G x : C3).2 = 0 ↔ (f x).2 = 0 :=
    (hcuts true (u x)).1
  have hnormalpos (x : N.space) : 0 ≤ (G x : C3).2 ↔ 0 ≤ (f x).2 :=
    (hcuts true (u x)).2
  have hfirstzero (x : N.space) : (G x : C3).1.1 = 0 ↔ (f x).1.1 = 0 :=
    (hcuts false (u x)).1
  have hfirstnonneg (x : N.space) : 0 ≤ (G x : C3).1.1 ↔ 0 ≤ (f x).1.1 :=
    (hcuts false (u x)).2
  have hboundaryp : boundary = true ↔
      (p : T.index → ℝ × V3) ∈ (T.marked 1).space := by
    have h := hboundary p (N.vertices_subset_space hpN)
    simpa only [hfp, Prod.zero_eq_mk, and_true] using h.symm
  refine ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hboundaryp, hlink, ?_, ?_, ?_, ?_⟩
  · intro x
    have h0 := hnormal x
    have hpos := hnormalpos x
    rw [hheight] at h0 hpos
    exact ⟨h0, hpos⟩
  · intro x
    rw [hregion x x.property, hfirstnonneg x]
  · intro x
    rw [hdisk x x.property, hfirstnonneg x, hnormal x]
  · intro x
    rw [hboundary x x.property, hfirstzero x]

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Triangulation.Disks.HamiltonProperDiskVertexBaseModel
section
/-!
# The concrete convex base of a proper-disk vertex block

The normal-zero section and its region-positive half are actual
polyhedral disks. The complete axis interval and outer frontier arc
have the same two distinct endpoints. These are the literal models
pulled back through the retained chart in351c.
See Hudson1969, pp.12--19,58--63 and M76 derivation351c.
-/

set_option autoImplicit false

open Set Metric Geometry

namespace PoincareMT.M76.HamiltonIndexOne

private theorem convex_section_model
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Finite ι]
    {C : Set E} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : E) ∈ interior C) (L : ι → E →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1})
    (a : F →ᴬ[ℝ] E) (r : E →ᴬ[ℝ] F)
    (hleft : Function.LeftInverse r a) (ha0 : a 0 = 0) :
    IsCompact (a ⁻¹' C) ∧ Convex ℝ (a ⁻¹' C) ∧
      (0 : F) ∈ interior (a ⁻¹' C) ∧
      (∃ K : SimplicialComplex ℝ F, K.faces.Finite ∧ K.space = a ⁻¹' C) ∧
      IsFinitePLBallPair F (C ∩ range a) (frontier C ∩ range a) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hright : LeftInvOn a r (range a) := by
    rintro x ⟨y, rfl⟩
    rw [hleft y]
  have hrange : range a = {x | a (r x) = x} := by
    ext x
    exact ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
  have hclosed : IsClosed (range a) := by
    rw [hrange]
    exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
  have himage : r '' (C ∩ range a) = a ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change a (r x) ∈ C
      rw [hright hx.2]
      exact hx.1
    · intro hy
      exact ⟨a y, ⟨hy, mem_range_self y⟩, hleft y⟩
  have hCp : IsCompact (a ⁻¹' C) := himage ▸ (hC.inter_right hclosed).image r.continuous
  have hcvp : Convex ℝ (a ⁻¹' C) := hcv.affine_preimage a.toAffineMap
  have hz : (0 : F) ∈ interior (a ⁻¹' C) := by
    apply preimage_interior_subset_interior_preimage a.continuous
    change a 0 ∈ interior C
    rwa [ha0]
  let forms : Finset (F →ᵃ[ℝ] ℝ) := Finset.univ.image
    (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ F 1)
  have hforms : a ⁻¹' C = {x | ∀ A ∈ forms, A x ≤ 0} := by
    ext x
    simp only [mem_preimage, hrep, mem_ofPred_eq, forms, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      AffineMap.coe_sub, Pi.sub_apply, AffineMap.comp_apply, AffineMap.const_apply,
      LinearMap.coe_toAffineMap, sub_nonpos]
    rfl
  obtain ⟨K, hK, hKs⟩ := hCp.exists_finite_triangulation_of_halfspaces forms hforms
  have hball := isFinitePLBallPair_of_compact_convex hCp hcvp ⟨0, hz⟩ K hK hKs
  have h := hball.affine_image a hleft.injective.injOn
  rw [a.frontier_preimage_convex hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩,
    image_preimage_eq_inter_range, image_preimage_eq_inter_range] at h
  exact ⟨hCp, hcvp, hz, ⟨K, hK, hKs⟩, h⟩

local notation "P2" => (ℝ × ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)

/-- The actual convex chart gives both possible vertex-base disks.
At a boundary vertex its old-boundary interval and its full link arc
have the same two distinct endpoints and exact intersection. No disk
or interval certificate is supplied. See Hudson pp.58--63 and351c. -/
theorem exists_convex_vertex_base_models {ι : Type*} [Finite ι]
    {C : Set V} (hC : IsCompact C) (hcv : Convex ℝ C)
    (hzero : (0 : V) ∈ interior C) (L : ι → V →ₗ[ℝ] ℝ)
    (hrep : C = {x | ∀ i, L i x ≤ 1}) :
    IsFinitePLBallPair P2 (C ∩ {x | x.2 = 0})
      (frontier C ∩ {x | x.2 = 0}) ∧
    IsFinitePLBallPair P2 (C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1})
      ((frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) ∪
        (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0})) ∧
    ∃ q0 q1 : V, q0 ≠ q1 ∧
      IsFinitePLBallPair ℝ (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0}) {q0, q1} ∧
      IsFinitePLBallPair ℝ (frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) {q0, q1} ∧
      (C ∩ {x | x.2 = 0 ∧ x.1.1 = 0}) ∩
        (frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1}) = {q0, q1} := by
  classical
  let a : P2 →ᴬ[ℝ] V :=
    ((ContinuousLinearMap.id ℝ P2).prod (0 : P2 →L[ℝ] ℝ)).toContinuousAffineMap
  let r := (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  have hleft : Function.LeftInverse r a := fun _ => rfl
  have ha0 : a 0 = 0 := rfl
  have harange : range a = {x : V | x.2 = 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hx
      exact ⟨x.1, Prod.ext rfl hx.symm⟩
  let C0 := a ⁻¹' C
  obtain ⟨hC0, hcv0, hz0, ⟨K, hK, hKs⟩, hfull⟩ :=
    convex_section_model hC hcv hzero L hrep a r hleft ha0
  rw [harange] at hfull
  have hfront0 : frontier C0 = a ⁻¹' frontier C :=
    a.frontier_preimage_convex hC.isClosed hcv ⟨0, ha0.symm ▸ hzero⟩
  let A : P2 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have hAne : A ≠ 0 := by
    intro he
    have h := congrArg (fun f : P2 →ₗ[ℝ] ℝ => f (1, 0)) he
    exact one_ne_zero h
  have hhalfint : interior {x : P2 | 0 ≤ x.1} = {x | 0 < x.1} := by
    have h := (-A.toAffineMap).interior_nonpos (by simpa using hAne)
    simpa only [AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
      A, LinearMap.fst_apply, neg_nonpos, neg_lt_zero] using h
  obtain ⟨epsilon, hepsilon, hsmall⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz0
  have hpos : (epsilon / 2, 0) ∈ interior C0 := by
    apply hsmall
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by simpa only [Real.norm_eq_abs, abs_of_pos (half_pos hepsilon)] using
      half_lt_self hepsilon, by simpa using hepsilon⟩
  have hneg : (-epsilon / 2, 0) ∈ interior C0 := by
    apply hsmall
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    constructor
    · rw [Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (half_pos hepsilon)]
      exact half_lt_self hepsilon
    · simpa using hepsilon
  let Cplus : Set P2 := C0 ∩ {x | 0 ≤ x.1}
  have hCp : IsCompact Cplus := hC0.inter_right
    (isClosed_le continuous_const continuous_fst)
  have hcvp : Convex ℝ Cplus := hcv0.inter ((convex_Ici (0 : ℝ)).linear_preimage A)
  have hCpint : interior Cplus = interior C0 ∩ {x | 0 < x.1} := by
    change interior (C0 ∩ {x | 0 ≤ x.1}) = _
    rw [interior_inter, hhalfint]
  have hCpne : (interior Cplus).Nonempty :=
    ⟨(epsilon / 2, 0), hCpint.symm.subset ⟨hpos, half_pos hepsilon⟩⟩
  obtain ⟨Kplus, hKplus, hKpluss⟩ :=
    K.exists_finite_triangulation_inter_halfspaces hK {(-A).toAffineMap}
  have hKp : Kplus.space = Cplus := by
    rw [hKpluss, hKs]
    ext x
    simp only [Cplus, C0, mem_inter_iff, mem_ofPred_eq, Finset.mem_singleton,
      forall_eq, LinearMap.coe_toAffineMap, LinearMap.neg_apply, A,
      LinearMap.fst_apply, neg_nonpos]
  have hplus := isFinitePLBallPair_of_compact_convex hCp hcvp hCpne Kplus hKplus hKp
  have hfrontplus : frontier Cplus = (frontier C0 ∩ {x | 0 ≤ x.1}) ∪
      (C0 ∩ {x | x.1 = 0}) := by
    rw [frontier, hCp.isClosed.closure_eq, hCpint]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      by_cases hi : x ∈ interior C0
      · right
        exact ⟨hx.1, le_antisymm (not_lt.mp (fun h => hn ⟨hi, h⟩)) hx.2⟩
      · exact Or.inl ⟨⟨hC0.isClosed.closure_eq.symm.subset hx.1, hi⟩, hx.2⟩
    · rintro (hx | hx)
      · exact ⟨⟨hC0.isClosed.frontier_subset hx.1, hx.2⟩, fun hi => hx.1.2 hi.1⟩
      · exact ⟨⟨hx.1, hx.2.ge⟩, fun hi => (lt_irrefl (0 : ℝ)) (hx.2 ▸ hi.2)⟩
  have hcutimage : a '' Cplus = C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have hcapimage : a '' (frontier C0 ∩ {x | 0 ≤ x.1}) =
      frontier C ∩ {x | x.2 = 0 ∧ 0 ≤ x.1.1} := by
    rw [hfront0]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ frontier C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have haxisimage : a '' (C0 ∩ {x | x.1 = 0}) =
      C ∩ {x | x.2 = 0 ∧ x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have haxisfront : a '' (frontier C0 ∩ {x | x.1 = 0}) =
      frontier C ∩ {x | x.2 = 0 ∧ x.1.1 = 0} := by
    rw [hfront0]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy.1, rfl, hy.2⟩
    · intro hx
      refine ⟨x.1, ⟨?_, hx.2.2⟩, Prod.ext rfl hx.2.1.symm⟩
      change (x.1, 0) ∈ frontier C
      rw [show ((x.1, 0) : V) = x from Prod.ext rfl hx.2.1.symm]
      exact hx.1
  have hplusimage := hplus.affine_image a hleft.injective.injOn
  rw [hcutimage, hfrontplus, image_union, hcapimage, haxisimage] at hplusimage
  have hcap := K.isFinitePLBallPair_convex_frontier_affine_cap (F := ℝ) hK hC0 hcv0
    hKs A.toAffineMap ⟨(-epsilon / 2, 0), hneg, by change -epsilon / 2 < 0; linarith⟩
      ⟨0, hz0, rfl⟩ (by simp [Module.finrank_prod])
  have hcap3 := hcap.affine_image a hleft.injective.injOn
  change IsFinitePLBallPair ℝ (a '' (frontier C0 ∩ {x | 0 ≤ x.1}))
    (a '' (frontier C0 ∩ {x | x.1 = 0})) at hcap3
  rw [hcapimage, haxisfront] at hcap3
  let axis : ℝ →ᴬ[ℝ] V :=
    (((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)).prod
      (0 : ℝ →L[ℝ] ℝ)).toContinuousAffineMap
  let axisRet : V →ᴬ[ℝ] ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ P2 ℝ)).toContinuousAffineMap
  have haxisrange : range axis = {x : V | x.2 = 0 ∧ x.1.1 = 0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro hx
      exact ⟨x.1.2, Prod.ext (Prod.ext hx.2.symm rfl) hx.1.symm⟩
  obtain ⟨_, _, _, _, haxis⟩ := convex_section_model hC hcv hzero L hrep axis axisRet
    (fun _ => rfl) rfl
  rw [haxisrange] at haxis
  obtain ⟨q0, q1, hq, hboundary⟩ := haxis.exists_boundary_eq_pair
  refine ⟨hfull, hplusimage, q0, q1, hq, ?_, ?_, ?_⟩
  · rwa [hboundary] at haxis
  · rwa [hboundary] at hcap3
  · rw [← hboundary]
    ext x
    constructor
    · intro hx
      exact ⟨hx.2.1, hx.1.2⟩
    · intro hx
      exact ⟨⟨hC.isClosed.frontier_subset hx.1, hx.2⟩, hx.1, hx.2.1, hx.2.2.ge⟩

end PoincareMT.M76.HamiltonIndexOne
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexBase
section
/-!
# Actual original vertex base disks and both whole boundary intervals

Pull back the constructed convex sections through the same finite PL
inverse. The entire old-boundary interval and outer interval retain
their two actual common endpoints. See Hudson1969, pp.12--19,58--63
and rigidity028, section3.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Construct the full base disk and both complete boundary intervals
from the same original vertex chart. No base certificate is a premise.
See rigidity028, sections3--4. -/
theorem vertex_base_certificates (p : (T.marked 2).vertices) :
    IsFinitePLBallPair P2 (T.diskDualBase {(p : T.index → ℝ × V3)})
      (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) ∧
    ((p : T.index → ℝ × V3) ∈ (T.marked 1).space →
      ∃ a z : T.index → ℝ × V3, a ≠ z ∧
        IsFinitePLBallPair ℝ
          (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) {a, z} ∧
        IsFinitePLBallPair ℝ
          (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space)
          {a, z} ∧
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
          (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space) =
            {a, z}) := by
  classical
  let N := T.vertexBlock p
  let B := T.diskDualBase {(p : T.index → ℝ × V3)}
  have hBN : B ⊆ N.space := (T.vertex_base_eq_inter p).subset.trans inter_subset_left
  have hBD (x : N.space) : (x : T.index → ℝ × V3) ∈ B ↔
      (x : T.index → ℝ × V3) ∈ (T.marked 2).space := by
    change (x : T.index → ℝ × V3) ∈ T.diskDualBase {(p : T.index → ℝ × V3)} ↔ _
    rw [T.vertex_base_eq_inter]
    exact and_iff_right x.property
  obtain ⟨boundary, C, L, G, hC, hcv, hz, hrep, hG, hbp, hlink, _, _, hdisk, hfront⟩ :=
    T.exists_vertex_base_convex_chart p
  have hinter (hp : (p : T.index → ℝ × V3) ∉ (T.marked 1).space) (x : N.space) :
      ((x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔ (G x : C3).2 = 0) ∧
        (x : T.index → ℝ × V3) ∉ (T.marked 1).space := by
    have hfalse : boundary ≠ true := fun h => hp (hbp.mp h)
    constructor
    · simpa only [hfalse, Bool.false_eq_true, false_implies, true_and] using hdisk x
    · exact fun h => hfalse ((hfront x).mp h).1
  have hboundary (hp : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) (x : N.space) :
      ((x : T.index → ℝ × V3) ∈ (T.marked 2).space ↔
        (G x : C3).2 = 0 ∧ 0 ≤ (G x : C3).1.1) ∧
      ((x : T.index → ℝ × V3) ∈ (T.marked 1).space ↔ (G x : C3).1.1 = 0) := by
    have htrue := hbp.mpr hp
    constructor
    · simpa only [htrue, true_implies, and_comm] using hdisk x
    · simpa only [htrue, true_and] using hfront x
  obtain ⟨hfull, hplus, q0, q1, hq, haxis, hcap, hmeet⟩ :=
    HamiltonIndexOne.exists_convex_vertex_base_models hC hcv hz L hrep
  obtain ⟨g, hg, hgval⟩ := hG.symm
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : G.symm ⟨x, hx⟩ = G.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hgval] using hxy
    exact congrArg Subtype.val (G.symm.injective he)
  have himage (U : Set C3) (S : Set (T.index → ℝ × V3))
      (hUC : U ⊆ C) (hSN : S ⊆ N.space)
      (hiff : ∀ x : N.space, (G x : C3) ∈ U ↔ (x : T.index → ℝ × V3) ∈ S) :
      g '' U = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : (G.symm ⟨y, hUC hy⟩ : T.index → ℝ × V3) ∈ S := (hiff _).mp (by
        simpa only [G.apply_symm_apply] using hy)
      rwa [hgval] at h
    · intro hx
      refine ⟨G ⟨x, hSN hx⟩, (hiff _).mpr hx, ?_⟩
      rw [← hgval, G.symm_apply_apply]
  have houterC : frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1} ⊆ C :=
    fun _ hx => hC.isClosed.frontier_subset hx.1
  by_cases hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((hboundary hpfront x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((hboundary hpfront x).1).mp ((hBD x).mp hx)⟩⟩
    have houter : g '' (frontier C ∩ {x : C3 | x.2 = 0 ∧ 0 ≤ x.1.1}) =
        B ∩ (N.link p).space := by
      apply himage _ _ houterC (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hboundary hpfront x).1).mpr hx.2), (hlink x).mpr hx.1⟩
      · intro hx
        exact ⟨(hlink x).mp hx.2, ((hboundary hpfront x).1).mp ((hBD x).mp hx.1)⟩
    have hfrontimage : g '' (C ∩ {x : C3 | x.2 = 0 ∧ x.1.1 = 0}) =
        B ∩ (T.marked 1).space := by
      apply himage _ _ inter_subset_left (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hboundary hpfront x).1).mpr ⟨hx.2.1, hx.2.2.ge⟩),
          ((hboundary hpfront x).2).mpr hx.2.2⟩
      · intro hx
        exact ⟨(G x).property, (((hboundary hpfront x).1).mp ((hBD x).mp hx.1)).1,
          ((hboundary hpfront x).2).mp hx.2⟩
    have hball := hplus.image_of_subset hg inter_subset_left hginj
    rw [hbase, image_union, houter, hfrontimage] at hball
    refine ⟨?_, fun _ => ?_⟩
    · rwa [T.vertex_base_rim_eq]
    · have hq0 : q0 ∈ C := (haxis.1 (by simp)).1
      have hq1 : q1 ∈ C := (haxis.1 (by simp)).1
      refine ⟨g q0, g q1, fun heq => hq (hginj hq0 hq1 heq), ?_, ?_, ?_⟩
      · have h := haxis.image_of_subset hg inter_subset_left hginj
        simpa only [hfrontimage, image_pair] using h
      · have h := hcap.image_of_subset hg houterC hginj
        simpa only [houter, image_pair] using h
      · rw [← hfrontimage, ← houter, ← hginj.image_inter inter_subset_left houterC,
          hmeet, image_pair]
  · have hbase : g '' (C ∩ {x : C3 | x.2 = 0}) = B := by
      apply himage _ _ inter_subset_left hBN
      intro x
      exact ⟨fun hx => (hBD x).mpr (((hinter hpfront x).1).mpr hx.2),
        fun hx => ⟨(G x).property, ((hinter hpfront x).1).mp ((hBD x).mp hx)⟩⟩
    have houter : g '' (frontier C ∩ {x : C3 | x.2 = 0}) =
        B ∩ (N.link p).space := by
      apply himage _ _ (fun _ hx => hC.isClosed.frontier_subset hx.1)
        (inter_subset_left.trans hBN)
      intro x
      constructor
      · intro hx
        exact ⟨(hBD x).mpr (((hinter hpfront x).1).mpr hx.2), (hlink x).mpr hx.1⟩
      · intro hx
        exact ⟨(hlink x).mp hx.2, ((hinter hpfront x).1).mp ((hBD x).mp hx.1)⟩
    have hfrontempty : B ∩ (T.marked 1).space = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (hinter hpfront ⟨x, hBN hx.1⟩).2 hx.2
    have hball := hfull.image_of_subset hg inter_subset_left hginj
    rw [hbase, houter] at hball
    refine ⟨?_, fun hp => (hpfront hp).elim⟩
    rwa [T.vertex_base_rim_eq, hfrontempty, union_empty]

open Classical in
/-- The actual vertex base is a finite PL disk with its full original
region-dual rim. See rigidity028, section4. -/
theorem vertex_base_ballPair (p : (T.marked 2).vertices) :
    IsFinitePLBallPair P2 (T.diskDualBase {(p : T.index → ℝ × V3)})
      (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ (T.marked 2).space) :=
  (T.vertex_base_certificates p).1

open Classical in
/-- Both complete base-rim pieces at an old-boundary vertex are actual
intervals with the same two distinct endpoints. See rigidity028, section4. -/
theorem exists_boundary_vertex_base_intervals (p : (T.marked 2).vertices)
    (hpfront : (p : T.index → ℝ × V3) ∈ (T.marked 1).space) :
    ∃ a z : T.index → ℝ × V3, a ≠ z ∧
      IsFinitePLBallPair ℝ
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) {a, z} ∧
      IsFinitePLBallPair ℝ
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space)
        {a, z} ∧
      (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ (T.marked 1).space) ∩
        (T.diskDualBase {(p : T.index → ℝ × V3)} ∩ ((T.vertexBlock p).link p).space) =
          {a, z} :=
  (T.vertex_base_certificates p).2 hpfront

end PoincareMT.M76.OriginalProperDiskTriangulation
end

-- PoincareLib.Topology.Manifold.Smoothing.Rigidity.General.OriginalVertexHalfGeometry
section
/-!
# Both complete original vertex half-balls and actual outer points

The checked conical half-block retains both old-boundary and disk
faces. Their exact union is the original rim half together with the
whole base. See Hudson1969, pp.58--63 and rigidity032, section1.
-/

set_option autoImplicit false

open Set Geometry

namespace PoincareMT.M76.OriginalProperDiskTriangulation

local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)

variable {X ι : Type*} [TopologicalSpace X] [T2Space X]
  {e : ι → OpenPartialHomeomorph X V3} {R : Set X} {j : V2 → X}
  (T : OriginalProperDiskTriangulation e R j)

open Classical in
/-- Each actual weighted half has its entire original rim half and
whole central base as boundary, with an actual boundary point outside
the base. See rigidity032, section1. -/
theorem vertex_half_ballPair_and_outside (p : (T.marked 2).vertices)
    (w : ℝ) (hw : w ≠ 0) :
    let Z : Set (T.index → ℝ × V3) :=
      {x | 0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2}
    IsFinitePLBallPair C3 (T.dualRegion {(p : T.index → ℝ × V3)} ∩ Z)
      ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ Z) ∪
        T.diskDualBase {(p : T.index → ℝ × V3)}) ∧
      (((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ Z) ∪
          T.diskDualBase {(p : T.index → ℝ × V3)}) \
        T.diskDualBase {(p : T.index → ℝ × V3)}).Nonempty := by
  classical
  let N := T.vertexBlock p
  let Z : Set (T.index → ℝ × V3) :=
    {x | 0 ≤ w * (T.chart (T.chart_index p) (T.inverse x)).2}
  let O := ((N.link p).space ∩ (T.marked 0).space) ∩ Z
  let C := ((N.space ∩ (T.marked 1).space) ∩ Z) ∪ (N.space ∩ (T.marked 2).space)
  obtain ⟨hhalf, _, hout⟩ := T.vertex_half_ball_pairs p w hw
  have hrim : O ∪ C = (T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ Z) ∪
      T.diskDualBase {(p : T.index → ℝ × V3)} := by
    have hq : T.dualRegionRim {(p : T.index → ℝ × V3)} =
        ((N.link p).space ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space) := by
      dsimp only [dualRegionRim]
      rw [Finset.centroid_singleton]
      rfl
    rw [hq, T.vertex_base_eq_inter]
    ext x
    change (x ∈ O ∨ x ∈ C) ↔ _
    simp only [O, C, mem_union, mem_inter_iff]
    tauto
  have hball : IsFinitePLBallPair C3 (T.dualRegion {(p : T.index → ℝ × V3)} ∩ Z)
      ((T.dualRegionRim {(p : T.index → ℝ × V3)} ∩ Z) ∪
        T.diskDualBase {(p : T.index → ℝ × V3)}) := by
    change IsFinitePLBallPair C3 (T.dualRegion {(p : T.index → ℝ × V3)} ∩ Z)
      (O ∪ C) at hhalf
    rwa [hrim] at hhalf
  refine ⟨hball, ?_⟩
  obtain ⟨x, hx, hnot⟩ := hout
  refine ⟨x, hrim.subset (Or.inl hx), ?_⟩
  intro hxB
  exact hnot (Or.inr ((T.vertex_base_eq_inter p).subset hxB))

end PoincareMT.M76.OriginalProperDiskTriangulation
end
