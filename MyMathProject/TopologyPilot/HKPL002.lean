-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Real.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MyMathProject.TopologyPilot.HKPL000
import MyMathProject.TopologyPilot.HKPL001

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Polyhedral.FiniteOrderComplexPivots
section
/-!
# Coordinate pivots for finite flag representatives

Strictly nested barycentric supports provide a coordinate which belongs only to
the largest member of every nonempty subchain.  This elementary elimination
lemma is the affine-independence step in the finite section flag construction.
-/

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace Poincare.Topology

theorem affineIndependent_of_chain_coordinate_pivots
    {I : Type u} [PartialOrder I]
    {V : Type v} (c : I → V → Real)
    (hpivot : ∀ (t : Finset I), t.Nonempty →
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) →
      ∃ i ∈ t, ∃ v : V,
        (∀ j ∈ t, j ≠ i → c j v = 0) ∧ c i v ≠ 0)
    (t : Finset I)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    AffineIndependent Real (fun i : t => c i) := by
  classical
  apply LinearIndependent.affineIndependent
  rw [linearIndependent_iff']
  intro s w hsum i hi
  by_contra hwi
  let u : Finset t := s.filter (fun j => w j ≠ 0)
  have hu : u.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  let vset : Finset I := u.image Subtype.val
  have hvchain : ∀ i ∈ vset, ∀ j ∈ vset, i ≤ j ∨ j ≤ i := by
    intro j hj k hk
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hk
    exact hchain j' j'.property k' k'.property
  obtain ⟨j, hj, v, hrest, hcj⟩ := hpivot vset (hu.image Subtype.val) hvchain
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
  have hjw : w j' ≠ 0 := (Finset.mem_filter.mp hj').2
  have heval : ∑ k ∈ s, w k * c k v = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrArg (fun q : V → Real => q v) hsum
  have hcollapse : ∑ k ∈ s, w k * c k v = w j' * c j' v := by
    apply Finset.sum_eq_single j'
    · intro k hk hkj
      by_cases hwk : w k = 0
      · simp only [hwk, zero_mul]
      · have hkv : k.val ∈ vset := Finset.mem_image.mpr
          ⟨k, Finset.mem_filter.mpr ⟨hk, hwk⟩, rfl⟩
        have hne : k.val ≠ j'.val := fun h => hkj (Subtype.ext h)
        rw [hrest k hkv hne, mul_zero]
    · intro hjnot
      exact (hjnot (Finset.mem_filter.mp hj').1).elim
  rw [hcollapse] at heval
  exact (mul_ne_zero hjw hcj) heval

theorem chain_weighted_coordinates_unique
    {I : Type u} [PartialOrder I]
    {V : Type v} (c : I → V → Real)
    (hpivot : ∀ (t : Finset I), t.Nonempty →
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) →
      ∃ i ∈ t, ∃ v : V,
        (∀ j ∈ t, j ≠ i → c j v = 0) ∧ c i v ≠ 0)
    (t : Finset I)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (z z' : t → Real) (hz : ∑ i, z i = 1) (hz' : ∑ i, z' i = 1)
    (heq : ∑ i, z i • c i = ∑ i, z' i • c i) :
    ∀ i, z i = z' i := by
  have hi := affineIndependent_of_chain_coordinate_pivots c hpivot t hchain
  intro i
  apply hi.eq_of_sum_eq_sum (s := (Finset.univ : Finset t))
    (w₁ := z) (w₂ := z') ?_ ?_ i (Finset.mem_univ i)
  · simpa using hz.trans hz'.symm
  · simpa using heq

theorem affineIndependent_of_chain_support_pivots
    {I : Type u} [PartialOrder I]
    {V : Type v} (c : I → V → Real) (support : I → Finset V)
    (hc : ∀ i v, c i v ≠ 0 ↔ v ∈ support i)
    (hpivot : ∀ (t : Finset I), t.Nonempty →
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) →
      ∃ i ∈ t, ∃ v ∈ support i,
        ∀ j ∈ t, j ≠ i → v ∉ support j)
    (t : Finset I)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    AffineIndependent Real (fun i : t => c i) := by
  apply affineIndependent_of_chain_coordinate_pivots c
  · intro u hu huc
    obtain ⟨i, hi, v, hvi, hnot⟩ := hpivot u hu huc
    refine ⟨i, hi, v, ?_, (hc i v).2 hvi⟩
    intro j hj hji
    exact not_ne_iff.mp ((hc j v).not.mpr (hnot j hj hji))
  · exact hchain

theorem exists_chain_coordinate_pivot_of_strict_supports
    {I : Type u} [PartialOrder I]
    {V : Type v} (support : I → Finset V)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (t : Finset I) (ht : t.Nonempty)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    ∃ i ∈ t, ∃ v ∈ support i,
      ∀ j ∈ t, j ≠ i → v ∉ support j := by
  classical
  obtain ⟨i, hi⟩ := Finset.exists_maximal ht
  have hi_mem : i ∈ t := hi.1
  by_cases hempty : t.erase i = ∅
  · obtain ⟨v, hv⟩ := hsupport i
    refine ⟨i, hi_mem, v, hv, ?_⟩
    intro j hj hji
    have hjempty : j ∉ t.erase i := by simp [hempty]
    exact (hjempty (Finset.mem_erase.mpr ⟨hji, hj⟩)).elim
  · have hneerase : (t.erase i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨j, hj⟩ := Finset.exists_maximal hneerase
    have hj_mem : j ∈ t := Finset.mem_of_mem_erase hj.1
    have hji_le_or : j ≤ i ∨ i ≤ j := hchain j hj_mem i hi_mem
    have hji : j < i := by
      rcases hji_le_or with hle | hle
      · exact lt_of_le_of_ne hle (fun heq => (Finset.mem_erase.mp hj.1).1 heq)
      · have heq : i = j := hi.eq_of_le hj_mem hle
        exact ((Finset.mem_erase.mp hj.1).1 heq.symm).elim
    obtain ⟨hsub, hnsub⟩ := hstrict hji
    have hnot : ¬ support i ⊆ support j := by
      intro h
      exact hnsub h
    obtain ⟨v, hvi, hvj⟩ := Finset.not_subset.mp hnot
    refine ⟨i, hi_mem, v, hvi, ?_⟩
    intro k hk hki
    have hki_le : k ≤ i := by
      rcases hchain k hk i hi_mem with hle | hle
      · exact hle
      · exact (hi.eq_of_le hk hle).symm.le
    have hki_lt : k < i := lt_of_le_of_ne hki_le hki
    have hkj_or : k ≤ j ∨ j ≤ k := hchain k hk j hj_mem
    rcases hkj_or with hkj | hkj
    · intro hvk
      by_cases hkj' : k = j
      · exact hvj (hkj' ▸ hvk)
      · have hlt : k < j := lt_of_le_of_ne hkj hkj'
        obtain ⟨hsubkj, _⟩ := hstrict hlt
        exact hvj (hsubkj hvk)
    · have heq : j = k := hj.eq_of_le (Finset.mem_erase.mpr ⟨hki, hk⟩) hkj
      simpa [heq] using hvj

theorem affineIndependent_of_strict_supports
    {I : Type u} [PartialOrder I]
    {V : Type v} (c : I → V → Real) (support : I → Finset V)
    (hc : ∀ i v, c i v ≠ 0 ↔ v ∈ support i)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (t : Finset I)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    AffineIndependent Real (fun i : t => c i) := by
  apply affineIndependent_of_chain_support_pivots c support hc
    (fun u hu huc => exists_chain_coordinate_pivot_of_strict_supports
      support hsupport hstrict u hu huc) t hchain

theorem chain_representatives_injective_of_strict_supports
    {I : Type u} [PartialOrder I]
    {V : Type v} (c : I → V → Real) (support : I → Finset V)
    (hc : ∀ i v, c i v ≠ 0 ↔ v ∈ support i)
    (hsupport : ∀ i, (support i).Nonempty)
    (hstrict : ∀ {i j : I}, i < j → support i ⊂ support j)
    (t : Finset I)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) :
    Set.InjOn c (t : Set I) := by
  have hi := affineIndependent_of_strict_supports c support hc hsupport hstrict t hchain
  intro i hi' j hj' heq
  have hij : (⟨i, hi'⟩ : t) = ⟨j, hj'⟩ :=
    hi.injective (show c ((⟨i, hi'⟩ : t) : I) = c ((⟨j, hj'⟩ : t) : I) from heq)
  exact congrArg Subtype.val hij

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Flags.FiniteFlagCoordinates
section
/-!
# Nonnegative coordinates on finite flags

This file records the coefficient uniqueness needed when a section is assembled
from nested finite faces.  The proof uses only positivity on the prescribed
supports, nonnegativity elsewhere, and the support order; it does not assume a
common chain for the two coefficient families in advance.
-/

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace Poincare.Topology

theorem weights_zero_of_nonnegative_coordinates
    {I : Type u} {V : Type v}
    (support : I → Finset V) (c : I → V → Real)
    (hsupport : ∀ i, (support i).Nonempty)
    (hc_nonneg : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i)
    (s : Finset I) (w : I → Real)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (heq : (∑ i ∈ s, w i • c i) = 0) :
    ∀ i ∈ s, w i = 0 := by
  intro i hi
  obtain ⟨v, hv⟩ := hsupport i
  have hcv : 0 < c i v := (hc_pos i v).2 hv
  have heval : (∑ k ∈ s, w k • c k) v = 0 :=
    congrArg (fun q : V → Real => q v) heq
  have heval' : ∑ k ∈ s, w k * c k v = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using heval
  have hzero : ∀ k ∈ s, w k * c k v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => mul_nonneg (hw k hk) (hc_nonneg k v))).mp heval'
  rcases mul_eq_zero.mp (hzero i hi) with hwi | hci
  · exact hwi
  · exact (ne_of_gt hcv hci).elim

theorem nonnegative_chain_weighted_sum_unique
    {I : Type u} [PartialOrder I]
    {V : Type v}
    (support : I → Finset V) (c : I → V → Real)
    (hsupport : ∀ i, (support i).Nonempty)
    (horder : ∀ i j, i ≤ j ↔ support i ⊆ support j)
    (hc_nonneg : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i)
    (s : Finset I) (w w' : I → Real)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw' : ∀ i ∈ s, 0 ≤ w' i)
    (hchain : ∀ i ∈ s, ∀ j ∈ s, w i ≠ 0 → w j ≠ 0 → i ≤ j ∨ j ≤ i)
    (hchain' : ∀ i ∈ s, ∀ j ∈ s, w' i ≠ 0 → w' j ≠ 0 → i ≤ j ∨ j ≤ i)
    (heq : (∑ i ∈ s, w i • c i) = ∑ i ∈ s, w' i • c i) :
    ∀ i ∈ s, w i = w' i := by
  classical
  let hstrict : ∀ {i j : I}, i < j → support i ⊂ support j := by
    intro i j hij
    refine ⟨(horder i j).mp hij.le, ?_⟩
    intro hsub
    exact (not_le_of_gt hij) ((horder j i).mpr hsub)
  refine Finset.strongInduction
    (p := fun t => ∀ (a a' : I → Real),
      (∀ i ∈ t, 0 ≤ a i) → (∀ i ∈ t, 0 ≤ a' i) →
      (∀ i ∈ t, ∀ j ∈ t, a i ≠ 0 → a j ≠ 0 → i ≤ j ∨ j ≤ i) →
      (∀ i ∈ t, ∀ j ∈ t, a' i ≠ 0 → a' j ≠ 0 → i ≤ j ∨ j ≤ i) →
      (∑ i ∈ t, a i • c i) = ∑ i ∈ t, a' i • c i →
      ∀ i ∈ t, a i = a' i)
    (fun t ih a a' ha ha' hca hca' heqa => by
      let A : Finset I := t.filter (fun i => a i ≠ 0)
      let B : Finset I := t.filter (fun i => a' i ≠ 0)
      have hAchain : ∀ i ∈ A, ∀ j ∈ A, i ≤ j ∨ j ≤ i := by
        intro i hi j hj
        exact hca i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hBchain : ∀ i ∈ B, ∀ j ∈ B, i ≤ j ∨ j ≤ i := by
        intro i hi j hj
        exact hca' i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
          (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      by_cases hAempty : A = ∅
      · have hazero : ∀ i ∈ t, a i = 0 := by
          intro i hi
          by_contra hne
          have hmem : i ∈ A := Finset.mem_filter.mpr ⟨hi, hne⟩
          simp [hAempty] at hmem
        have hsum : (∑ i ∈ t, a' i • c i) = 0 := by
          rw [← heqa]
          apply Finset.sum_eq_zero
          intro i hi
          simp [hazero i hi]
        have ha'zero := weights_zero_of_nonnegative_coordinates support c hsupport
          hc_nonneg hc_pos t a' ha' hsum
        intro i hi
        exact (hazero i hi).trans (ha'zero i hi).symm
      · have hAnonempty : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
        by_cases hBempty : B = ∅
        · have hbzero : ∀ i ∈ t, a' i = 0 := by
            intro i hi
            by_contra hne
            have hmem : i ∈ B := Finset.mem_filter.mpr ⟨hi, hne⟩
            simp [hBempty] at hmem
          have hsum : (∑ i ∈ t, a i • c i) = 0 := by
            rw [heqa]
            apply Finset.sum_eq_zero
            intro i hi
            simp [hbzero i hi]
          have hazero := weights_zero_of_nonnegative_coordinates support c hsupport
            hc_nonneg hc_pos t a ha hsum
          intro i hi
          exact (hazero i hi).trans (hbzero i hi).symm
        · have hBnonempty : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBempty
          obtain ⟨ia, hia⟩ := Finset.exists_maximal hAnonempty
          obtain ⟨ib, hib⟩ := Finset.exists_maximal hBnonempty
          have hiaA : ia ∈ A := hia.1
          have hibB : ib ∈ B := hib.1
          have hmaxA : ∀ k ∈ A, k ≤ ia := by
            intro k hk
            rcases hAchain k hk ia hiaA with hki | hik
            · exact hki
            · exact hia.2 hk hik
          have hmaxB : ∀ k ∈ B, k ≤ ib := by
            intro k hk
            rcases hBchain k hk ib hibB with hki | hik
            · exact hki
            · exact hib.2 hk hik
          have hia_t : ia ∈ t := (Finset.mem_filter.mp hiaA).1
          have hib_t : ib ∈ t := (Finset.mem_filter.mp hibB).1
          have htopAB : support ia ⊆ support ib := by
            intro v hv
            by_contra hvb
            have hRzero : ∑ k ∈ t, a' k * c k v = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              by_cases hkw : a' k = 0
              · simp [hkw]
              · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hkle : k ≤ ib := hmaxB k hkB
                have hsub := (horder k ib).mp hkle
                have hvk : v ∉ support k := fun hvk => hvb (hsub hvk)
                have hck : c k v = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hvk ((hc_pos k v).mp hpos))
                  · exact hc_nonneg k v
                simp [hck]
            have hwi : 0 < a ia := by
              exact lt_of_le_of_ne (ha ia hia_t)
                (fun h => (Finset.mem_filter.mp hiaA).2 h.symm)
            have hci : 0 < c ia v := (hc_pos ia v).2 hv
            have hLpos : 0 < ∑ k ∈ t, a k * c k v := by
              have hterm : 0 < a ia * c ia v := mul_pos hwi hci
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (fun k hk => mul_nonneg (ha k hk) (hc_nonneg k v)) hia_t)
            have heval : (∑ k ∈ t, a k • c k) v = (∑ k ∈ t, a' k • c k) v :=
              congrArg (fun q : V → Real => q v) heqa
            have heval' : (∑ k ∈ t, a k * c k v) = ∑ k ∈ t, a' k * c k v := by
              simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
            have : (∑ k ∈ t, a k * c k v) = 0 := heval'.trans hRzero
            exact (ne_of_gt hLpos) this
          have htopBA : support ib ⊆ support ia := by
            intro v hv
            by_contra hva
            have hLzero : ∑ k ∈ t, a k * c k v = 0 := by
              apply Finset.sum_eq_zero
              intro k hk
              by_cases hkw : a k = 0
              · simp [hkw]
              · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hkle : k ≤ ia := hmaxA k hkA
                have hsub := (horder k ia).mp hkle
                have hvk : v ∉ support k := fun hvk => hva (hsub hvk)
                have hck : c k v = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hvk ((hc_pos k v).mp hpos))
                  · exact hc_nonneg k v
                simp [hck]
            have hwi : 0 < a' ib := by
              exact lt_of_le_of_ne (ha' ib hib_t)
                (fun h => (Finset.mem_filter.mp hibB).2 h.symm)
            have hci : 0 < c ib v := (hc_pos ib v).2 hv
            have hRpos : 0 < ∑ k ∈ t, a' k * c k v := by
              have hterm : 0 < a' ib * c ib v := mul_pos hwi hci
              exact lt_of_lt_of_le hterm (Finset.single_le_sum
                (fun k hk => mul_nonneg (ha' k hk) (hc_nonneg k v)) hib_t)
            have heval : (∑ k ∈ t, a k • c k) v = (∑ k ∈ t, a' k • c k) v :=
              congrArg (fun q : V → Real => q v) heqa
            have heval' : (∑ k ∈ t, a k * c k v) = ∑ k ∈ t, a' k * c k v := by
              simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
            have : (∑ k ∈ t, a' k * c k v) = 0 := hLzero ▸ heval'.symm
            exact (ne_of_gt hRpos) this
          have hiab : ia = ib := by
            apply le_antisymm
            · exact (horder ia ib).mpr htopAB
            · exact (horder ib ia).mpr htopBA
          have hstrictA := exists_chain_coordinate_pivot_of_strict_supports
            support hsupport hstrict A hAnonempty hAchain
          obtain ⟨ip, hip, vp, hvp, hvnot⟩ := hstrictA
          have hip_eq : ip = ia := by
            by_contra hne
            have hle : ip ≤ ia := hmaxA ip hip
            have hlt : ip < ia := lt_of_le_of_ne hle hne
            obtain ⟨hsub, _⟩ := hstrict hlt
            exact hvnot ia hiaA (Ne.symm hne) (hsub hvp)
          have hstrictB := exists_chain_coordinate_pivot_of_strict_supports
            support hsupport hstrict B hBnonempty hBchain
          obtain ⟨jp, hjp, vq, hvq, hvnot'⟩ := hstrictB
          have hjp_eq : jp = ib := by
            by_contra hne
            have hle : jp ≤ ib := hmaxB jp hjp
            have hlt : jp < ib := lt_of_le_of_ne hle hne
            obtain ⟨hsub, _⟩ := hstrict hlt
            exact hvnot' ib hibB (Ne.symm hne) (hsub hvq)
          subst ib
          subst jp
          subst ip
          have hia_pos : 0 < c ia vp := (hc_pos ia vp).2 hvp
          have hsumA : ∑ k ∈ t, a k * c k vp = a ia * c ia vp := by
            apply Finset.sum_eq_single ia
            · intro k hk hki
              by_cases hkw : a k = 0
              · simp [hkw]
              · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hnotk : vp ∉ support k := hvnot k hkA hki
                have hck : c k vp = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hnotk ((hc_pos k vp).mp hpos))
                  · exact hc_nonneg k vp
                simp [hck]
            · intro hia_not
              exact (hia_not hia_t).elim
          have hsumB_le : a' ia * c ia vp ≤ ∑ k ∈ t, a' k * c k vp :=
            Finset.single_le_sum
              (fun k hk => mul_nonneg (ha' k hk) (hc_nonneg k vp)) hia_t
          have heval : (∑ k ∈ t, a k • c k) vp = (∑ k ∈ t, a' k • c k) vp :=
            congrArg (fun q : V → Real => q vp) heqa
          have heval' : (∑ k ∈ t, a k * c k vp) = ∑ k ∈ t, a' k * c k vp := by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
          have hle : a' ia * c ia vp ≤ a ia * c ia vp := by
            calc
              a' ia * c ia vp ≤ ∑ k ∈ t, a' k * c k vp := hsumB_le
              _ = ∑ k ∈ t, a k * c k vp := heval'.symm
              _ = a ia * c ia vp := hsumA
          have htop_le : a' ia ≤ a ia := le_of_mul_le_mul_right hle hia_pos
          have hsumB : ∑ k ∈ t, a' k * c k vq = a' ia * c ia vq := by
            apply Finset.sum_eq_single ia
            · intro k hk hki
              by_cases hkw : a' k = 0
              · simp [hkw]
              · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨hk, hkw⟩
                have hnotk : vq ∉ support k := hvnot' k hkB hki
                have hck : c k vq = 0 := by
                  apply le_antisymm
                  · exact not_lt.mp (fun hpos => hnotk ((hc_pos k vq).mp hpos))
                  · exact hc_nonneg k vq
                simp [hck]
            · intro hia_not
              exact (hia_not hia_t).elim
          have hsumA_le : a ia * c ia vq ≤ ∑ k ∈ t, a k * c k vq :=
            Finset.single_le_sum
              (fun k hk => mul_nonneg (ha k hk) (hc_nonneg k vq)) hia_t
          have hevalq : (∑ k ∈ t, a k • c k) vq = (∑ k ∈ t, a' k • c k) vq :=
            congrArg (fun q : V → Real => q vq) heqa
          have hevalq' : (∑ k ∈ t, a k * c k vq) = ∑ k ∈ t, a' k * c k vq := by
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hevalq
          have hle' : a ia * c ia vq ≤ a' ia * c ia vq := by
            calc
              a ia * c ia vq ≤ ∑ k ∈ t, a k * c k vq := hsumA_le
              _ = ∑ k ∈ t, a' k * c k vq := hevalq'
              _ = a' ia * c ia vq := hsumB
          have htop_le' : a ia ≤ a' ia :=
            le_of_mul_le_mul_right hle' ((hc_pos ia vq).2 hvq)
          have htop_eq : a ia = a' ia := le_antisymm htop_le' htop_le
          have heq_erase : (∑ k ∈ t.erase ia, a k • c k) =
              ∑ k ∈ t.erase ia, a' k • c k := by
            have hsumAfull := Finset.sum_erase_add t (fun k => a k • c k) hia_t
            have hsumBfull := Finset.sum_erase_add t (fun k => a' k • c k) hia_t
            have hboth :
                (∑ k ∈ t.erase ia, a k • c k) + a ia • c ia =
                  (∑ k ∈ t.erase ia, a' k • c k) + a ia • c ia := by
              calc
                (∑ k ∈ t.erase ia, a k • c k) + a ia • c ia =
                    ∑ k ∈ t, a k • c k := hsumAfull
                _ = ∑ k ∈ t, a' k • c k := heqa
                _ = (∑ k ∈ t.erase ia, a' k • c k) + a' ia • c ia := hsumBfull.symm
                _ = (∑ k ∈ t.erase ia, a' k • c k) + a ia • c ia := by rw [htop_eq]
            exact add_right_cancel hboth
          have hsub := ih (t.erase ia) (Finset.erase_ssubset hia_t)
            a a' (fun k hk => ha k (Finset.mem_of_mem_erase hk))
            (fun k hk => ha' k (Finset.mem_of_mem_erase hk))
            (fun k hk l hl hkw hlw => hca k (Finset.mem_of_mem_erase hk)
              l (Finset.mem_of_mem_erase hl) hkw hlw)
            (fun k hk l hl hkw hlw => hca' k (Finset.mem_of_mem_erase hk)
              l (Finset.mem_of_mem_erase hl) hkw hlw) heq_erase
          intro k hk
          by_cases hki : k = ia
          · exact hki ▸ htop_eq
          · exact hsub k (Finset.mem_erase.mpr ⟨hki, hk⟩))
    s w w' hw hw' hchain hchain' heq

theorem finiteOrderComplexMap_injective_of_supports
    {I : Type u} [PartialOrder I] [Fintype I]
    {V : Type v} [Fintype V] (c : I → V → Real) (support : I → Finset V)
    (hsupport : ∀ i, (support i).Nonempty)
    (horder : ∀ i j, i ≤ j ↔ support i ⊆ support j)
    (hc_nonneg : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i) :
    Function.Injective (finiteOrderComplexMap I c) := by
  intro z z' heq
  apply Subtype.ext
  funext i
  have hz := (finiteOrderComplex_space I z.val).mp z.property
  have hz' := (finiteOrderComplex_space I z'.val).mp z'.property
  have heq' :
      (∑ k ∈ (Finset.univ : Finset I), z.val k • c k) =
        ∑ k ∈ (Finset.univ : Finset I), z'.val k • c k := by
    simpa [finiteOrderComplexMap_apply] using heq
  have huniq := nonnegative_chain_weighted_sum_unique support c hsupport horder
    hc_nonneg hc_pos (Finset.univ : Finset I) z.val z'.val
    (fun k hk => hz.1 k) (fun k hk => hz'.1 k)
    (fun k hk l hl hkw hlw => hz.2.2 k l hkw hlw)
    (fun k hk l hl hkw hlw => hz'.2.2 k l hkw hlw) heq'
  exact huniq i (Finset.mem_univ i)

theorem finiteOrderComplex_space_isCompact
    {I : Type u} [PartialOrder I] [Fintype I] :
    IsCompact ((finiteOrderComplex I).space) := by
  let K := finiteOrderComplex I
  have hfinite : K.faces.Finite := finiteOrderComplex_finite I
  let : Finite K.faces := hfinite.to_subtype
  have hspace : K.space = ⋃ s : K.faces, convexHull ℝ (s.val : Set (I → Real)) := by
    ext x
    simp [Geometry.SimplicialComplex.space]
  rw [hspace]
  apply isCompact_iUnion
  intro s
  apply Set.Finite.isCompact_convexHull ℝ
  exact s.val.finite_toSet

noncomputable def finiteOrderComplexMap_homeomorph_range_of_supports
    {I : Type u} [PartialOrder I] [Fintype I]
    {V : Type v} [Fintype V] (c : I → V → Real) (support : I → Finset V)
    (hsupport : ∀ i, (support i).Nonempty)
    (horder : ∀ i j, i ≤ j ↔ support i ⊆ support j)
    (hc_nonneg : ∀ i v, 0 ≤ c i v)
    (hc_pos : ∀ i v, 0 < c i v ↔ v ∈ support i) :
    (finiteOrderComplex I).space ≃ₜ Set.range (finiteOrderComplexMap I c) := by
  let K := finiteOrderComplex I
  have hcomp : IsCompact K.space := finiteOrderComplex_space_isCompact (I := I)
  letI : CompactSpace K.space := isCompact_iff_compactSpace.mp hcomp
  let e : K.space ≃ Set.range (finiteOrderComplexMap I c) :=
    Equiv.ofInjective (finiteOrderComplexMap I c)
      (finiteOrderComplexMap_injective_of_supports c support hsupport horder hc_nonneg hc_pos)
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (Continuous.subtype_mk (finiteOrderComplexMap I c).continuous
      (fun z => Set.mem_range_self z))

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Flags.GeometricFlags
section
/-!
# Embedded flags of positive simplex centers

Positive centers of nested faces determine an injective flag realization.
An equality in the ambient space first determines the same simplex coordinates;
strict supports then determine the same flag coefficients.
-/

set_option autoImplicit false

open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]
variable {I : Type v} [PartialOrder I] [Fintype I]

private theorem order_simplex_support_max
    (z : (finiteOrderComplex I).space) :
    ∃ j : I, z.val j ≠ 0 ∧ ∀ i, z.val i ≠ 0 → i ≤ j := by
  classical
  let s := Finset.univ.filter (fun i => z.val i ≠ 0)
  have hz := (finiteOrderComplex_space I z.val).mp z.property
  have hs : s.Nonempty := by
    by_contra h
    have hzero (i : I) : z.val i = 0 := by
      by_contra hi
      exact h ⟨i, by simp [s, hi]⟩
    have heq := hz.2.1
    simp only [hzero, Finset.sum_const_zero] at heq
    exact zero_ne_one heq
  obtain ⟨j, hj, hmax⟩ := Finset.exists_maximal hs
  have hzj : z.val j ≠ 0 := (Finset.mem_filter.mp hj).2
  refine ⟨j, hzj, ?_⟩
  intro i hi
  rcases hz.2.2 i j hi hzj with hij | hji
  · exact hij
  · exact hmax (by simp [s, hi]) hji

theorem finiteOrderComplexMap_injective_of_geometric_faces
    (K : Geometry.SimplicialComplex Real E) (s : I → Finset E)
    (hs : ∀ i, s i ∈ K.faces)
    (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (w : I → E → Real)
    (hw : ∀ i x, 0 ≤ w i x)
    (hwpos : ∀ i x, 0 < w i x ↔ x ∈ s i)
    (hwsum : ∀ i, ∑ x ∈ s i, w i x = 1) :
    Function.Injective (finiteOrderComplexMap I (fun i => ∑ x ∈ s i, w i x • x)) := by
  classical
  have hwzero (i : I) (x : E) (hx : x ∉ s i) : w i x = 0 :=
    le_antisymm (not_lt.mp (fun h => hx ((hwpos i x).mp h))) (hw i x)
  let weights (z : (finiteOrderComplex I).space) : E → Real :=
    ∑ i, z.val i • w i
  have hweights (z : (finiteOrderComplex I).space) (j : I)
      (hj : ∀ i, z.val i ≠ 0 → i ≤ j) :
      (∀ x, 0 ≤ weights z x) ∧
      (∀ x, x ∉ s j → weights z x = 0) ∧
      (∑ x ∈ s j, weights z x) = 1 ∧
      (∑ x ∈ s j, weights z x • x) =
        finiteOrderComplexMap I (fun i => ∑ x ∈ s i, w i x • x) z := by
    have hz := (finiteOrderComplex_space I z.val).mp z.property
    have hcoeff (i : I) : (∑ x ∈ s j, z.val i * w i x) = z.val i := by
      by_cases hi : z.val i = 0
      · simp only [hi, zero_mul, Finset.sum_const_zero]
      · have hsub : s i ⊆ s j := (horder i j).mp (hj i hi)
        have heq : ∑ x ∈ s j, w i x = 1 := by
          rw [← hwsum i]
          exact (Finset.sum_subset hsub (fun x _ hx => hwzero i x hx)).symm
        rw [← Finset.mul_sum, heq, mul_one]
    have hvector (i : I) : (∑ x ∈ s j, (z.val i * w i x) • x) =
        z.val i • ∑ x ∈ s i, w i x • x := by
      by_cases hi : z.val i = 0
      · simp only [hi, zero_mul, zero_smul, Finset.sum_const_zero]
      · have hsub : s i ⊆ s j := (horder i j).mp (hj i hi)
        rw [Finset.smul_sum]
        simp only [smul_smul]
        apply (Finset.sum_subset hsub _).symm
        intro x _ hx
        rw [hwzero i x hx, mul_zero, zero_smul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      change 0 ≤ (∑ i, z.val i • w i) x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg (hz.1 i) (hw i x))
    · intro x hx
      simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : z.val i = 0
      · rw [hi, zero_mul]
      · have hxi : x ∉ s i := fun h => hx ((horder i j).mp (hj i hi) h)
        rw [hwzero i x hxi, mul_zero]
    · simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact (Finset.sum_congr rfl (fun i _ => hcoeff i)).trans hz.2.1
    · simp only [weights, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => hvector i)
  intro z z' heq
  obtain ⟨j, _, hj⟩ := order_simplex_support_max z
  obtain ⟨j', _, hj'⟩ := order_simplex_support_max z'
  obtain ⟨hznonneg, hzzero, hzsum, hzval⟩ := hweights z j hj
  obtain ⟨hz'nonneg, hz'zero, hz'sum, hz'val⟩ := hweights z' j' hj'
  have heqweights : weights z = weights z' :=
    simplicialComplex_convex_weights_unique K (hs j) (hs j') (weights z) (weights z')
      (fun x _ => hznonneg x) (fun x _ => hz'nonneg x) hzsum hz'sum hzzero hz'zero
      (hzval.trans (heq.trans hz'val.symm))
  have hz := (finiteOrderComplex_space I z.val).mp z.property
  have hz' := (finiteOrderComplex_space I z'.val).mp z'.property
  have hcoeff := nonnegative_chain_weighted_sum_unique s w
    (fun i => K.nonempty_of_mem_faces (hs i)) horder hw hwpos Finset.univ z.val z'.val
    (fun i _ => hz.1 i) (fun i _ => hz'.1 i)
    (fun i _ j _ hi hj => hz.2.2 i j hi hj)
    (fun i _ j _ hi hj => hz'.2.2 i j hi hj) heqweights
  apply Subtype.ext
  funext i
  exact hcoeff i (Finset.mem_univ i)

noncomputable def geometricFlagHomeomorphRange
    (K : Geometry.SimplicialComplex Real E) (s : I → Finset E)
    (hs : ∀ i, s i ∈ K.faces)
    (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (c : I → E)
    (hc : ∀ i, ∃ w : E → Real, (∀ x ∈ s i, 0 < w x) ∧
      (∑ x ∈ s i, w x) = 1 ∧ (∑ x ∈ s i, w x • x) = c i) :
    (finiteOrderComplex I).space ≃ₜ Set.range (finiteOrderComplexMap I c) := by
  classical
  choose w hw hwsum hwval using hc
  let w' (i : I) (x : E) := if x ∈ s i then w i x else 0
  have hnonneg (i : I) (x : E) : 0 ≤ w' i x := by
    dsimp [w']
    split_ifs with hx
    · exact (hw i x hx).le
    · exact le_refl _
  have hpos (i : I) (x : E) : 0 < w' i x ↔ x ∈ s i := by
    by_cases hx : x ∈ s i
    · simp only [w', if_pos hx, hx, iff_true]
      exact hw i x hx
    · simp only [w', if_neg hx, lt_self_iff_false, hx]
  have hsum (i : I) : ∑ x ∈ s i, w' i x = 1 :=
    (Finset.sum_congr rfl (fun x hx => if_pos hx)).trans (hwsum i)
  have hval : (fun i => ∑ x ∈ s i, w' i x • x) = c := by
    funext i
    exact (Finset.sum_congr rfl (fun x hx => by simp only [w', if_pos hx])).trans (hwval i)
  have hinj : Function.Injective (finiteOrderComplexMap I c) := by
    rw [← hval]
    exact finiteOrderComplexMap_injective_of_geometric_faces K s hs horder w' hnonneg hpos hsum
  letI : CompactSpace (finiteOrderComplex I).space :=
    isCompact_iff_compactSpace.mp finiteOrderComplex_space_isCompact
  let e := Equiv.ofInjective (finiteOrderComplexMap I c) hinj
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    ((finiteOrderComplexMap I c).continuous.subtype_mk _)

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.FiniteOrderComplex
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (finiteOrderComplex finiteOrderComplex_faces finiteOrderComplex_finite finiteOrderComplex_space finiteOrderComplex_dimension finiteOrderComplexMap finiteOrderComplexMap_apply)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.FiniteGeometricCoordinates
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (simplicialComplex_convex_weights_unique finite_simplicialComplex_vertices finiteGeometricCoordinates finiteGeometricCoordinates_faces finiteGeometricCoordinates_finite finiteGeometricCoordinates_space geometricVertexWeights geometricVertexWeights_apply geometricVertexWeights_sum geometricVertexWeights_sum_smul geometricVertexWeights_support finiteGeometricEvaluation finiteGeometricEvaluation_injective finiteGeometricEvaluation_mem finiteGeometricEvaluation_surjective finiteGeometricCoordinates_isCompact finiteGeometricHomeomorph finiteGeometricHomeomorph_apply)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.FiniteOrderComplexPivots
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (affineIndependent_of_chain_coordinate_pivots chain_weighted_coordinates_unique affineIndependent_of_chain_support_pivots exists_chain_coordinate_pivot_of_strict_supports affineIndependent_of_strict_supports chain_representatives_injective_of_strict_supports)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.FiniteFlagCoordinates
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (weights_zero_of_nonnegative_coordinates nonnegative_chain_weighted_sum_unique finiteOrderComplexMap_injective_of_supports finiteOrderComplex_space_isCompact finiteOrderComplexMap_homeomorph_range_of_supports)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.GeometricFlags
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (finiteOrderComplexMap_injective_of_geometric_faces geometricFlagHomeomorphRange)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Flags.AffineSectionFlags
section
/-!
# Flags covering an affine section of a finite simplex

Active faces are the coordinate supports realized by actual points of the
affine section. Centers are chosen from those witnesses. The minimum coordinate
ratio reduces any other section point to a proper active face.
-/

set_option autoImplicit false

open scoped BigOperators
open Set

noncomputable section

universe u v

namespace Poincare.Topology

def finiteCoordinateSupport {V : Type u} [Fintype V] (z : V → Real) : Finset V :=
  Finset.univ.filter (fun v => z v ≠ 0)

theorem mem_finiteCoordinateSupport {V : Type u} [Fintype V]
    (z : V → Real) (v : V) : v ∈ finiteCoordinateSupport z ↔ z v ≠ 0 := by
  simp [finiteCoordinateSupport]

def affineCoordinateSection {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) : Set (V → Real) :=
  {z | z ∈ stdSimplex Real V ∧ finiteCoordinateSupport z ⊆ s ∧ A z = 0}

abbrev AffineSectionFace {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) :=
  {t : Finset V // ∃ z ∈ affineCoordinateSection A s, finiteCoordinateSupport z = t}

def affineSectionCenter {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) (t : AffineSectionFace A s) : V → Real :=
  t.property.choose

theorem affineSectionCenter_spec {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) (t : AffineSectionFace A s) :
    affineSectionCenter A s t ∈ affineCoordinateSection A s ∧
      finiteCoordinateSupport (affineSectionCenter A s t) = t.val :=
  t.property.choose_spec

theorem finiteCoordinateSupport_nonempty {V : Type u} [Fintype V]
    (z : V → Real) (hz : z ∈ stdSimplex Real V) :
    (finiteCoordinateSupport z).Nonempty := by
  by_contra hne
  have hzero : ∀ v, z v = 0 := by
    intro v
    by_contra hv
    exact hne ⟨v, (mem_finiteCoordinateSupport z v).mpr hv⟩
  have hsum := hz.2
  simp only [hzero, Finset.sum_const_zero] at hsum
  exact zero_ne_one hsum

theorem exists_affine_section_face_residual
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (z c : V → Real) (hz : z ∈ affineCoordinateSection A s)
    (hc : c ∈ affineCoordinateSection A s)
    (hsupport : finiteCoordinateSupport z = finiteCoordinateSupport c)
    (hne : z ≠ c) :
    ∃ (a : Real) (y : V → Real), 0 ≤ a ∧ a < 1 ∧
      y ∈ affineCoordinateSection A s ∧
      finiteCoordinateSupport y ⊂ finiteCoordinateSupport z ∧
      z = a • c + (1 - a) • y := by
  classical
  let t := finiteCoordinateSupport z
  have ht : t.Nonempty := finiteCoordinateSupport_nonempty z hz.1
  have hcp (v : V) (hv : v ∈ t) : 0 < c v := by
    have hcv : c v ≠ 0 := (mem_finiteCoordinateSupport c v).mp (hsupport ▸ hv)
    exact lt_of_le_of_ne (hc.1.1 v) (Ne.symm hcv)
  obtain ⟨v0, hv0, hmin⟩ := t.exists_min_image (fun v => z v / c v) ht
  let a := z v0 / c v0
  have ha : 0 ≤ a := div_nonneg (hz.1.1 v0) (hc.1.1 v0)
  have hle (v : V) : a * c v ≤ z v := by
    by_cases hv : v ∈ t
    · exact (le_div_iff₀ (hcp v hv)).mp (hmin v hv)
    · have hzv : z v = 0 := not_ne_iff.mp ((mem_finiteCoordinateSupport z v).not.mp hv)
      have hcv : c v = 0 := by
        apply not_ne_iff.mp
        intro h
        apply hv
        change v ∈ finiteCoordinateSupport z
        rw [hsupport]
        exact (mem_finiteCoordinateSupport c v).mpr h
      simp [hzv, hcv]
  have ha1 : a ≤ 1 := by
    have hsum := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) => hle v)
    simpa only [← Finset.mul_sum, hc.1.2, hz.1.2, mul_one] using hsum
  have halt : a < 1 := by
    refine lt_of_le_of_ne ha1 ?_
    intro heq
    apply hne
    have hpoint := (Finset.sum_eq_sum_iff_of_le
      (fun v (_ : v ∈ (Finset.univ : Finset V)) => hle v)).mp (by
        simp only [← Finset.mul_sum, hc.1.2, hz.1.2, mul_one, heq])
    funext v
    simpa only [heq, one_mul] using (hpoint v (Finset.mem_univ v)).symm
  have hb : 0 < 1 - a := sub_pos.mpr halt
  let y : V → Real := (1 - a)⁻¹ • (z - a • c)
  have hy_apply (v : V) : y v = (z v - a * c v) / (1 - a) := by
    simp only [y, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hynonneg (v : V) : 0 ≤ y v := by
    rw [hy_apply]
    exact div_nonneg (sub_nonneg.mpr (hle v)) hb.le
  have hysum : ∑ v, y v = 1 := by
    simp only [hy_apply, div_eq_mul_inv, ← Finset.sum_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum,
      hz.1.2, hc.1.2, mul_one]
    exact mul_inv_cancel₀ hb.ne'
  have hyplane : A y = 0 := by
    have hy : y = (1 - a)⁻¹ • (z - c) +ᵥ c := by
      funext v
      change (1 - a)⁻¹ * (z v - a * c v) = (1 - a)⁻¹ * (z v - c v) + c v
      field_simp
      ring
    have hlinear : A.linear (z - c) = 0 := by
      simpa only [vsub_eq_sub, hz.2.2, hc.2.2, sub_self] using A.linearMap_vsub z c
    rw [hy, A.map_vadd, map_smul, hlinear, smul_zero, hc.2.2, zero_vadd]
  have hsub : finiteCoordinateSupport y ⊆ t := by
    intro v hv
    by_contra hvt
    have hzv : z v = 0 := not_ne_iff.mp ((mem_finiteCoordinateSupport z v).not.mp hvt)
    have hcv : c v = 0 := by
      apply not_ne_iff.mp
      intro h
      apply hvt
      change v ∈ finiteCoordinateSupport z
      rw [hsupport]
      exact (mem_finiteCoordinateSupport c v).mpr h
    exact ((mem_finiteCoordinateSupport y v).mp hv) (by simp [hy_apply, hzv, hcv])
  have hyv0 : y v0 = 0 := by
    rw [hy_apply]
    have hprod : a * c v0 = z v0 := by
      exact div_mul_cancel₀ _ (hcp v0 hv0).ne'
    rw [hprod, sub_self, zero_div]
  have hstrict : finiteCoordinateSupport y ⊂ t := by
    refine lt_of_le_of_ne hsub ?_
    intro heq
    exact ((mem_finiteCoordinateSupport y v0).mp (heq ▸ hv0)) hyv0
  refine ⟨a, y, ha, halt, ⟨⟨hynonneg, hysum⟩, hsub.trans hz.2.1, hyplane⟩,
    hstrict, ?_⟩
  funext v
  change z v = a * c v + (1 - a) * y v
  rw [hy_apply, mul_div_cancel₀ _ hb.ne']
  ring

theorem exists_affine_section_flag
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (z : V → Real) (hz : z ∈ affineCoordinateSection A s) :
    ∃ t : Finset (AffineSectionFace A s), t.Nonempty ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
      (∀ i ∈ t, i.val ⊆ finiteCoordinateSupport z) ∧
      z ∈ convexHull Real (affineSectionCenter A s '' (t : Set (AffineSectionFace A s))) := by
  classical
  have H : ∀ q : Finset V, ∀ z : V → Real,
      z ∈ affineCoordinateSection A s → finiteCoordinateSupport z = q →
      ∃ t : Finset (AffineSectionFace A s), t.Nonempty ∧
        (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
        (∀ i ∈ t, i.val ⊆ finiteCoordinateSupport z) ∧
        z ∈ convexHull Real
          (affineSectionCenter A s '' (t : Set (AffineSectionFace A s))) := by
    apply Finset.strongInduction
    intro q ih z hz hq
    let i : AffineSectionFace A s := ⟨q, z, hz, hq⟩
    have hcenter := affineSectionCenter_spec A s i
    by_cases hzi : z = affineSectionCenter A s i
    · refine ⟨{i}, Finset.singleton_nonempty i, ?_, ?_, ?_⟩
      · intro j hj k hk
        obtain rfl := Finset.mem_singleton.mp hj
        obtain rfl := Finset.mem_singleton.mp hk
        exact Or.inl le_rfl
      · intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        change q ⊆ finiteCoordinateSupport z
        exact hq.symm.subset
      · rw [hzi]
        exact subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_singleton_self i))
    · obtain ⟨a, y, ha, ha1, hy, hsub, hdecomp⟩ :=
        exists_affine_section_face_residual A s z (affineSectionCenter A s i)
          hz hcenter.1 (hq.trans hcenter.2.symm) hzi
      have hyq : finiteCoordinateSupport y ⊂ q := by simpa only [hq] using hsub
      obtain ⟨t, ht, hchain, hsmall, hyhull⟩ :=
        ih (finiteCoordinateSupport y) hyq y hy rfl
      refine ⟨insert i t, Finset.insert_nonempty i t, ?_, ?_, ?_⟩
      · intro j hj k hk
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl le_rfl
          · exact Or.inr (show k.val ⊆ q from (hsmall k hk).trans hyq.subset)
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl (show j.val ⊆ q from (hsmall j hj).trans hyq.subset)
          · exact hchain j hj k hk
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · change q ⊆ finiteCoordinateSupport z
          exact hq.symm.subset
        · exact (hsmall j hj).trans hsub.subset
      · have hc_mem : affineSectionCenter A s i ∈ convexHull Real
            (affineSectionCenter A s '' (↑(insert i t) : Set (AffineSectionFace A s))) :=
          subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_insert_self i t))
        have hy_mem : y ∈ convexHull Real
            (affineSectionCenter A s '' (↑(insert i t) : Set (AffineSectionFace A s))) := by
          apply convexHull_mono _ hyhull
          exact Set.image_mono (by
            intro j hj
            exact Finset.mem_insert_of_mem hj)
        rw [hdecomp]
        exact (convex_convexHull Real _) hc_mem hy_mem ha (sub_nonneg.mpr ha1.le) (by ring)
  exact H (finiteCoordinateSupport z) z hz rfl

theorem convex_affineCoordinateSection
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) :
    Convex Real (affineCoordinateSection A s) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(convex_stdSimplex Real V) hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · intro v hv
    by_contra hvs
    have hxv : x v = 0 := by
      apply not_ne_iff.mp
      intro hvx
      exact hvs (hx.2.1 ((mem_finiteCoordinateSupport x v).mpr hvx))
    have hyv : y v = 0 := by
      apply not_ne_iff.mp
      intro hvy
      exact hvs (hy.2.1 ((mem_finiteCoordinateSupport y v).mpr hvy))
    exact ((mem_finiteCoordinateSupport (a • x + b • y) v).mp hv) (by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxv, hyv, mul_zero, add_zero])
  · have hfiber : Convex Real {z : V → Real | A z = 0} :=
      (convex_singleton (0 : F)).affine_preimage A
    exact hfiber hx.2.2 hy.2.2 ha hb hab

open scoped Classical in
theorem affineSectionFlagMap_range
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) :
    Set.range (finiteOrderComplexMap (AffineSectionFace A s) (affineSectionCenter A s)) =
      affineCoordinateSection A s := by
  classical
  let I := AffineSectionFace A s
  let c := affineSectionCenter A s
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    have hw := (finiteOrderComplex_space I w.val).mp w.property
    exact (convex_affineCoordinateSection A s).sum_mem
      (fun i _ => hw.1 i) hw.2.1 (fun i _ => (affineSectionCenter_spec A s i).1)
  · intro z hz
    obtain ⟨t, ht, hchain, _, hzhull⟩ := exists_affine_section_flag A s z hz
    let L : (I → Real) →ₗ[Real] (V → Real) := Fintype.linearCombination Real c
    let basisPoint : I → I → Real := fun i => Pi.single i 1
    have himage : L '' convexHull Real (basisPoint '' (t : Set I)) =
        convexHull Real (c '' (t : Set I)) := by
      rw [L.image_convexHull, Set.image_image]
      congr 1
      have heval : (fun i => L (basisPoint i)) = c := by
        funext i
        simp only [L, basisPoint, Fintype.linearCombination_apply_single, one_smul]
      exact congrArg (fun f : I → V → Real => f '' (t : Set I)) heval
    have hzimage : z ∈ L '' convexHull Real (basisPoint '' (t : Set I)) := by
      rw [himage]
      exact hzhull
    obtain ⟨w, hw, hwz⟩ := hzimage
    have hface : t.image basisPoint ∈ (finiteOrderComplex I).faces := by
      apply (finiteOrderComplex_faces I _).mpr
      refine ⟨t, ht, hchain, ?_⟩
      apply Finset.image_congr
      intro i hi
      funext j
      simp only [basisPoint, Pi.single_apply]
      split_ifs <;> rfl
    have hwspace : w ∈ (finiteOrderComplex I).space := by
      apply Geometry.SimplicialComplex.convexHull_subset_space hface
      simpa only [Finset.coe_image] using hw
    refine ⟨⟨w, hwspace⟩, ?_⟩
    exact hwz

open scoped Classical in
def affineSectionFlagHomeomorph
    {V : Type u} [Fintype V]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V) :
    (finiteOrderComplex (AffineSectionFace A s)).space ≃ₜ affineCoordinateSection A s := by
  let I := AffineSectionFace A s
  let c := affineSectionCenter A s
  have hsupport : ∀ i : I, (i.val).Nonempty := by
    intro i
    have hs := affineSectionCenter_spec A s i
    rw [← hs.2]
    exact finiteCoordinateSupport_nonempty (c i) hs.1.1
  have hc_nonneg : ∀ (i : I) v, 0 ≤ c i v :=
    fun i v => (affineSectionCenter_spec A s i).1.1.1 v
  have hc_pos : ∀ (i : I) v, 0 < c i v ↔ v ∈ i.val := by
    intro i v
    rw [← (affineSectionCenter_spec A s i).2, mem_finiteCoordinateSupport]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hc_nonneg i v) (Ne.symm h)⟩
  let h := finiteOrderComplexMap_homeomorph_range_of_supports c Subtype.val
    hsupport (fun i j => Iff.rfl) hc_nonneg hc_pos
  exact h.trans (Homeomorph.setCongr (affineSectionFlagMap_range A s))

end Poincare.Topology
end
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Flags.AffineSectionPositiveFlags
section
/-!
# Affine section flags with prescribed positive centers

Every realized support may use any point with precisely that support. This
allows the coherent averages of minimal sections to serve as flag vertices,
while the residual-coordinate induction still proves actual coverage.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

universe u v

namespace Poincare.Topology

theorem exists_affine_section_flag_of_centers
    {V : Type u} [Fintype V] {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (c : AffineSectionFace A s → V → Real)
    (hc : ∀ i, c i ∈ affineCoordinateSection A s ∧ finiteCoordinateSupport (c i) = i.val)
    (z : V → Real) (hz : z ∈ affineCoordinateSection A s) :
    ∃ t : Finset (AffineSectionFace A s), t.Nonempty ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
      (∀ i ∈ t, i.val ⊆ finiteCoordinateSupport z) ∧
      z ∈ convexHull Real (c '' (t : Set (AffineSectionFace A s))) := by
  classical
  have H : ∀ q : Finset V, ∀ z : V → Real,
      z ∈ affineCoordinateSection A s → finiteCoordinateSupport z = q →
      ∃ t : Finset (AffineSectionFace A s), t.Nonempty ∧
        (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
        (∀ i ∈ t, i.val ⊆ finiteCoordinateSupport z) ∧
        z ∈ convexHull Real (c '' (t : Set (AffineSectionFace A s))) := by
    apply Finset.strongInduction
    intro q ih z hz hq
    let i : AffineSectionFace A s := ⟨q, z, hz, hq⟩
    by_cases hzi : z = c i
    · refine ⟨{i}, Finset.singleton_nonempty i, ?_, ?_, ?_⟩
      · intro j hj k hk
        obtain rfl := Finset.mem_singleton.mp hj
        obtain rfl := Finset.mem_singleton.mp hk
        exact Or.inl le_rfl
      · intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        change q ⊆ finiteCoordinateSupport z
        exact hq.symm.subset
      · rw [hzi]
        exact subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_singleton_self i))
    · obtain ⟨a, y, ha, ha1, hy, hsub, hdecomp⟩ :=
        exists_affine_section_face_residual A s z (c i) hz (hc i).1
          (hq.trans (hc i).2.symm) hzi
      have hyq : finiteCoordinateSupport y ⊂ q := by simpa only [hq] using hsub
      obtain ⟨t, ht, hchain, hsmall, hyhull⟩ :=
        ih (finiteCoordinateSupport y) hyq y hy rfl
      refine ⟨insert i t, Finset.insert_nonempty i t, ?_, ?_, ?_⟩
      · intro j hj k hk
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl le_rfl
          · exact Or.inr (show k.val ⊆ q from (hsmall k hk).trans hyq.subset)
        · rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl (show j.val ⊆ q from (hsmall j hj).trans hyq.subset)
          · exact hchain j hj k hk
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · change q ⊆ finiteCoordinateSupport z
          exact hq.symm.subset
        · exact (hsmall j hj).trans hsub.subset
      · have hc_mem : c i ∈ convexHull Real
            (c '' (↑(insert i t) : Set (AffineSectionFace A s))) :=
          subset_convexHull Real _ (Set.mem_image_of_mem _ (Finset.mem_insert_self i t))
        have hy_mem : y ∈ convexHull Real
            (c '' (↑(insert i t) : Set (AffineSectionFace A s))) := by
          apply convexHull_mono _ hyhull
          exact Set.image_mono (fun j hj => Finset.mem_insert_of_mem hj)
        rw [hdecomp]
        exact (convex_convexHull Real _) hc_mem hy_mem ha (sub_nonneg.mpr ha1.le) (by ring)
  exact H (finiteCoordinateSupport z) z hz rfl

open scoped Classical in
theorem affineSectionFlagMap_range_of_centers
    {V : Type u} [Fintype V] {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (c : AffineSectionFace A s → V → Real)
    (hc : ∀ i, c i ∈ affineCoordinateSection A s ∧ finiteCoordinateSupport (c i) = i.val) :
    Set.range (finiteOrderComplexMap (AffineSectionFace A s) c) =
      affineCoordinateSection A s := by
  classical
  let I := AffineSectionFace A s
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    have hw := (finiteOrderComplex_space I w.val).mp w.property
    exact (convex_affineCoordinateSection A s).sum_mem
      (fun i _ => hw.1 i) hw.2.1 (fun i _ => (hc i).1)
  · intro z hz
    obtain ⟨t, ht, hchain, _, hzhull⟩ := exists_affine_section_flag_of_centers A s c hc z hz
    let L : (I → Real) →ₗ[Real] (V → Real) := Fintype.linearCombination Real c
    let basisPoint : I → I → Real := fun i => Pi.single i 1
    have himage : L '' convexHull Real (basisPoint '' (t : Set I)) =
        convexHull Real (c '' (t : Set I)) := by
      rw [L.image_convexHull, Set.image_image]
      congr 1
      have heval : (fun i => L (basisPoint i)) = c := by
        funext i
        simp only [L, basisPoint, Fintype.linearCombination_apply_single, one_smul]
      exact congrArg (fun f : I → V → Real => f '' (t : Set I)) heval
    have hzimage : z ∈ L '' convexHull Real (basisPoint '' (t : Set I)) := by
      rw [himage]
      exact hzhull
    obtain ⟨w, hw, hwz⟩ := hzimage
    have hface : t.image basisPoint ∈ (finiteOrderComplex I).faces := by
      apply (finiteOrderComplex_faces I _).mpr
      refine ⟨t, ht, hchain, ?_⟩
      apply Finset.image_congr
      intro i hi
      funext j
      simp only [basisPoint, Pi.single_apply]
      split_ifs <;> rfl
    have hwspace : w ∈ (finiteOrderComplex I).space := by
      apply Geometry.SimplicialComplex.convexHull_subset_space hface
      simpa only [Finset.coe_image] using hw
    exact ⟨⟨w, hwspace⟩, hwz⟩

open scoped Classical in
def affineSectionFlagHomeomorphOfCenters
    {V : Type u} [Fintype V] {F : Type v} [AddCommGroup F] [Module Real F]
    (A : (V → Real) →ᵃ[Real] F) (s : Finset V)
    (c : AffineSectionFace A s → V → Real)
    (hc : ∀ i, c i ∈ affineCoordinateSection A s ∧ finiteCoordinateSupport (c i) = i.val) :
    (finiteOrderComplex (AffineSectionFace A s)).space ≃ₜ affineCoordinateSection A s := by
  let I := AffineSectionFace A s
  have hsupport : ∀ i : I, (i.val).Nonempty := by
    intro i
    rw [← (hc i).2]
    exact finiteCoordinateSupport_nonempty (c i) (hc i).1.1
  have hc_nonneg : ∀ (i : I) v, 0 ≤ c i v := fun i v => (hc i).1.1.1 v
  have hc_pos : ∀ (i : I) v, 0 < c i v ↔ v ∈ i.val := by
    intro i v
    rw [← (hc i).2, mem_finiteCoordinateSupport]
    exact ⟨ne_of_gt, fun h => lt_of_le_of_ne (hc_nonneg i v) (Ne.symm h)⟩
  let h := finiteOrderComplexMap_homeomorph_range_of_supports c Subtype.val
    hsupport (fun i j => Iff.rfl) hc_nonneg hc_pos
  exact h.trans (Homeomorph.setCongr (affineSectionFlagMap_range_of_centers A s c hc))

end Poincare.Topology
end
end

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Flags.GeometricAffineFlags
section
/-!
# Coverage of geometric affine sections by positive flags

Coordinates on one ambient face identify its affine section with a standard
simplex section. The realized coordinate supports are actual active subfaces,
so positive centers on the ambient faces give full geometric flag coverage.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped BigOperators

universe u v w

namespace Poincare.Topology

private theorem evaluation_mem_support_hull
    {V : Type u} [Fintype V]
    {E : Type v} [AddCommGroup E] [Module Real E]
    (p : V → E) (z : V → Real) (hz : z ∈ stdSimplex Real V) :
    (Fintype.linearCombination Real p) z ∈
      convexHull Real (p '' (finiteCoordinateSupport z : Set V)) := by
  classical
  let t := finiteCoordinateSupport z
  have hsum : ∑ v ∈ t, z v = 1 := by
    calc
      ∑ v ∈ t, z v = ∑ v, z v := Finset.sum_subset (Finset.subset_univ t)
        (fun v _ hv => by_contra fun h => hv ((mem_finiteCoordinateSupport z v).mpr h))
      _ = 1 := hz.2
  have heval : ∑ v ∈ t, z v • p v = (Fintype.linearCombination Real p) z := by
    change (∑ v ∈ t, z v • p v) = ∑ v, z v • p v
    apply Finset.sum_subset (Finset.subset_univ t)
    intro v _ hv
    have hzero : z v = 0 := by_contra fun h => hv ((mem_finiteCoordinateSupport z v).mpr h)
    rw [hzero, zero_smul]
  rw [← heval, ← Finset.centerMass_eq_of_sum_1 _ _ hsum]
  exact t.centerMass_mem_convexHull (fun v _ => hz.1 v) (by rw [hsum]; exact zero_lt_one)
    (fun v hv => Set.mem_image_of_mem p hv)

theorem exists_geometric_affine_section_flag
    {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : E →ᵃ[Real] F) (U : Set (Finset E))
    (hclosed : ∀ s ∈ U, ∀ t : Finset E, t ⊆ s →
      (∃ x ∈ convexHull Real (t : Set E), A x = 0) → t ∈ U)
    (c : U → E)
    (hc : ∀ i : U, A (c i) = 0 ∧
      ∃ w : E → Real, (∀ v ∈ i.val, 0 < w v) ∧
        (∑ v ∈ i.val, w v) = 1 ∧ (∑ v ∈ i.val, w v • v) = c i)
    (s : U) (x : E) (hx : x ∈ convexHull Real (s.val : Set E)) (hAx : A x = 0) :
    ∃ t : Finset U, t.Nonempty ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
      (∀ i ∈ t, i.val ⊆ s.val) ∧ x ∈ convexHull Real (c '' (t : Set U)) := by
  classical
  let L : (s.val → Real) →ₗ[Real] E := Fintype.linearCombination Real Subtype.val
  let B := A.comp L.toAffineMap
  let J := AffineSectionFace B (Finset.univ : Finset s.val)
  let idxFace (i : J) : Finset E := i.val.image Subtype.val
  have hidxsub (i : J) : idxFace i ⊆ s.val := by
    intro v hv
    obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
    exact v'.property
  have hidxmem (i : J) : idxFace i ∈ U := by
    have hz := affineSectionCenter_spec B (Finset.univ : Finset s.val) i
    apply hclosed s s.property (idxFace i) (hidxsub i)
    refine ⟨L (affineSectionCenter B Finset.univ i), ?_, hz.1.2.2⟩
    have h := evaluation_mem_support_hull Subtype.val
      (affineSectionCenter B (Finset.univ : Finset s.val) i) hz.1.1
    change L (affineSectionCenter B (Finset.univ : Finset s.val) i) ∈
      convexHull Real (idxFace i : Set E)
    simpa only [idxFace, L, hz.2, Finset.coe_image] using h
  let idx (i : J) : U := ⟨idxFace i, hidxmem i⟩
  have hidxmono : Monotone idx := by
    intro i j hij
    exact Finset.image_subset_image hij
  choose cw hcw hcwSum hcwVal using fun i : J => (hc (idx i)).2
  let zc (i : J) (v : s.val) : Real := if v ∈ i.val then cw i v.val else 0
  have hzcpos (i : J) (v : s.val) : 0 < zc i v ↔ v ∈ i.val := by
    by_cases hv : v ∈ i.val
    · simp only [zc, if_pos hv, hv, iff_true]
      exact hcw i v (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    · simp only [zc, if_neg hv, hv, lt_self_iff_false]
  have hzc_nonneg (i : J) (v : s.val) : 0 ≤ zc i v := by
    dsimp [zc]
    split_ifs with hv
    · exact (hcw i v (Finset.mem_image.mpr ⟨v, hv, rfl⟩)).le
    · exact le_rfl
  have hzcSum (i : J) : ∑ v : s.val, zc i v = 1 := by
    have hsum : ∑ v ∈ i.val, cw i v.val = 1 := by
      have h := hcwSum i
      change (∑ v ∈ i.val.image Subtype.val, cw i v) = 1 at h
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at h
      exact h
    calc
      ∑ v : s.val, zc i v = ∑ v ∈ i.val, zc i v :=
        (Finset.sum_subset (Finset.subset_univ i.val)
          (fun v _ hv => by simp only [zc, if_neg hv])).symm
      _ = ∑ v ∈ i.val, cw i v.val :=
        Finset.sum_congr rfl (fun v hv => if_pos hv)
      _ = 1 := hsum
  have hzcVal (i : J) : L (zc i) = c (idx i) := by
    have hval : ∑ v ∈ i.val, cw i v.val • (v : E) = c (idx i) := by
      have h := hcwVal i
      change (∑ v ∈ i.val.image Subtype.val, cw i v • v) = c (idx i) at h
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at h
      exact h
    change (∑ v : s.val, zc i v • (v : E)) = c (idx i)
    calc
      ∑ v : s.val, zc i v • (v : E) = ∑ v ∈ i.val, zc i v • (v : E) :=
        (Finset.sum_subset (Finset.subset_univ i.val)
          (fun v _ hv => by simp only [zc, if_neg hv, zero_smul])).symm
      _ = ∑ v ∈ i.val, cw i v.val • (v : E) :=
        Finset.sum_congr rfl (fun v hv => by rw [show zc i v = cw i v.val from if_pos hv])
      _ = c (idx i) := hval
  have hzc (i : J) : zc i ∈ affineCoordinateSection B Finset.univ ∧
      finiteCoordinateSupport (zc i) = i.val := by
    refine ⟨⟨⟨hzc_nonneg i, hzcSum i⟩, Finset.subset_univ _, ?_⟩, ?_⟩
    · change A (L (zc i)) = 0
      rw [hzcVal]
      exact (hc (idx i)).1
    · ext v
      rw [mem_finiteCoordinateSupport]
      exact ⟨fun h => (hzcpos i v).mp (lt_of_le_of_ne (hzc_nonneg i v) (Ne.symm h)),
        fun h => ne_of_gt ((hzcpos i v).mpr h)⟩
  obtain ⟨w, hw, hwsum, hwval⟩ := Finset.mem_convexHull'.mp hx
  let z : s.val → Real := fun v => w v.val
  have hzSum : ∑ v : s.val, z v = 1 := by
    rw [Finset.sum_coe_sort]
    exact hwsum
  have hzVal : L z = x := by
    change (∑ v : s.val, w v.val • (v : E)) = x
    exact (Finset.sum_coe_sort s.val (fun v : E => w v • v)).trans hwval
  have hz : z ∈ affineCoordinateSection B Finset.univ :=
    ⟨⟨fun v => hw v v.property, hzSum⟩, Finset.subset_univ _, by
      change A (L z) = 0
      rw [hzVal, hAx]⟩
  obtain ⟨t, ht, hchain, _, hzhull⟩ :=
    exists_affine_section_flag_of_centers B Finset.univ zc hzc z hz
  refine ⟨t.image idx, ht.image idx, ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact (hchain i' hi' j' hj').imp (fun h => hidxmono h) (fun h => hidxmono h)
  · intro i hi
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
    exact hidxsub i'
  · have h := Set.mem_image_of_mem L hzhull
    rw [L.image_convexHull, Set.image_image] at h
    rw [← hzVal]
    apply convexHull_mono _ h
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨idx i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, (hzcVal i).symm⟩

theorem mem_range_finiteOrderComplexMap_iff
    {I : Type u} [PartialOrder I] [Fintype I]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace Real E]
    (c : I → E) (x : E) :
    x ∈ Set.range (finiteOrderComplexMap I c) ↔
      ∃ t : Finset I, t.Nonempty ∧
        (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
        x ∈ convexHull Real (c '' (t : Set I)) := by
  classical
  let L : (I → Real) →ₗ[Real] E := Fintype.linearCombination Real c
  let basisPoint : I → I → Real := fun i => Pi.single i 1
  have himage (t : Finset I) : L '' convexHull Real (basisPoint '' (t : Set I)) =
      convexHull Real (c '' (t : Set I)) := by
    rw [L.image_convexHull, Set.image_image]
    congr 1
    have heval : (fun i => L (basisPoint i)) = c := by
      funext i
      simp only [L, basisPoint, Fintype.linearCombination_apply_single, one_smul]
    exact congrArg (fun f : I → E => f '' (t : Set I)) heval
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨f, hf, hzf⟩ := Geometry.SimplicialComplex.mem_space_iff.mp z.property
    obtain ⟨t, ht, hchain, hft⟩ := (finiteOrderComplex_faces I f).mp hf
    refine ⟨t, ht, hchain, ?_⟩
    rw [← himage]
    refine ⟨z.val, ?_, rfl⟩
    simpa only [hft, Finset.coe_image] using hzf
  · rintro ⟨t, ht, hchain, hx⟩
    rw [← himage] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have hface : t.image basisPoint ∈ (finiteOrderComplex I).faces := by
      apply (finiteOrderComplex_faces I _).mpr
      refine ⟨t, ht, hchain, ?_⟩
      apply Finset.image_congr
      intro i hi
      funext j
      simp only [basisPoint, Pi.single_apply]
    have hzspace : z ∈ (finiteOrderComplex I).space := by
      apply Geometry.SimplicialComplex.convexHull_subset_space hface
      simpa only [Finset.coe_image] using hz
    exact ⟨⟨z, hzspace⟩, hzx⟩

theorem geometricAffineFlagMap_range
    {E : Type u} [NormedAddCommGroup E] [NormedSpace Real E]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : E →ᵃ[Real] F) (U : Set (Finset E)) [Fintype U]
    (hclosed : ∀ s ∈ U, ∀ t : Finset E, t ⊆ s →
      (∃ x ∈ convexHull Real (t : Set E), A x = 0) → t ∈ U)
    (c : U → E)
    (hc : ∀ i : U, A (c i) = 0 ∧
      ∃ w : E → Real, (∀ v ∈ i.val, 0 < w v) ∧
        (∑ v ∈ i.val, w v) = 1 ∧ (∑ v ∈ i.val, w v • v) = c i) :
    Set.range (finiteOrderComplexMap U c) =
      {x | ∃ s : U, x ∈ convexHull Real (s.val : Set E) ∧ A x = 0} := by
  classical
  ext x
  rw [mem_range_finiteOrderComplexMap_iff]
  constructor
  · rintro ⟨t, ht, hchain, hx⟩
    obtain ⟨s, hs, hsmax⟩ := Finset.exists_maximal ht
    have hsub (i : U) (hi : i ∈ t) : i.val ⊆ s.val := by
      rcases hchain i hi s hs with hle | hle
      · exact hle
      · exact hsmax hi hle
    refine ⟨s, ?_, ?_⟩
    · apply convexHull_min _ (convex_convexHull Real _) hx
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨w, hw, hsum, hval⟩ := (hc i).2
      exact convexHull_mono (hsub i hi)
        (Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)
    · have hfiber : Convex Real {z : E | A z = 0} :=
        (convex_singleton (0 : F)).affine_preimage A
      apply convexHull_min _ hfiber hx
      rintro _ ⟨i, hi, rfl⟩
      exact (hc i).1
  · rintro ⟨s, hx, hAx⟩
    obtain ⟨t, ht, hchain, _, hx⟩ :=
      exists_geometric_affine_section_flag A U hclosed c hc s x hx hAx
    exact ⟨t, ht, hchain, hx⟩

end Poincare.Topology
end
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.AffineSectionFlags
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (finiteCoordinateSupport mem_finiteCoordinateSupport affineCoordinateSection AffineSectionFace affineSectionCenter affineSectionCenter_spec finiteCoordinateSupport_nonempty exists_affine_section_face_residual exists_affine_section_flag convex_affineCoordinateSection affineSectionFlagMap_range affineSectionFlagHomeomorph)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.AffineSectionPositiveFlags
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (exists_affine_section_flag_of_centers affineSectionFlagMap_range_of_centers affineSectionFlagHomeomorphOfCenters)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.GeometricAffineFlags
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (exists_geometric_affine_section_flag mem_range_finiteOrderComplexMap_iff geometricAffineFlagMap_range)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.DerivedSubdivision
section
/-!
# Derived subdivisions at positive face centers

The geometric realization of the face order complex is an actual
subdivision, with the same carrier and dimension bound. This is
Hudson 1969, Chapter 1, pp. 8--9; see M76 derivation 74.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

open PoincareMT.Proofs.M02.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
  (c : K.faces → E)
  (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
    (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)

include hc in
private theorem faceCenterMap_injOn :
    InjOn (Fintype.linearCombination ℝ c).toContinuousLinearMap
      (finiteOrderComplex K.faces).space := by
  let e := geometricFlagHomeomorphRange K Subtype.val (fun s => s.property)
    (fun _ _ => Iff.rfl) c hc
  intro x hx y hy hxy
  have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext hxy
  exact congrArg Subtype.val (e.injective he)

/-- The positive centers of nonempty face chains form the first
derived subdivision. See Hudson p. 9 and M76 derivation 74. -/
noncomputable def derivedSubdivision : SimplicialComplex ℝ E :=
  (finiteOrderComplex K.faces).embeddedLinearImage
    (Fintype.linearCombination ℝ c).toContinuousLinearMap (K.faceCenterMap_injOn c hc)

/-- Derived faces are precisely the images of nonempty chains of
coarse faces. See Hudson p. 9 and M76 derivation 74. -/
theorem derivedSubdivision_faces [DecidableEq E] (t : Finset E) :
    t ∈ (K.derivedSubdivision c hc).faces ↔
      ∃ s : Finset K.faces, s.Nonempty ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧ t = s.image c := by
  classical
  rw [derivedSubdivision, embeddedLinearImage_faces]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs, hchain, rfl⟩ := (finiteOrderComplex_faces K.faces u).mp hu
    refine ⟨s, hs, hchain, ?_⟩
    simp only [Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Fintype.linearCombination_apply_single, one_smul]
  · rintro ⟨s, hs, hchain, rfl⟩
    refine ⟨s.image (fun i => Pi.single i (1 : ℝ)),
      (finiteOrderComplex_faces K.faces _).mpr ⟨s, hs, hchain, ?_⟩, ?_⟩
    · apply Finset.image_congr
      intro i _
      funext j
      by_cases h : j = i <;> simp [h]
    · simp only [Finset.image_image]
      apply Finset.image_congr
      intro i _
      simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Fintype.linearCombination_apply_single, one_smul]

/-- A first derived subdivision of a finite complex is finite.
See Hudson p. 9 and M76 derivation 74. -/
theorem derivedSubdivision_finite : (K.derivedSubdivision c hc).faces.Finite := by
  classical
  rw [derivedSubdivision, embeddedLinearImage_faces]
  exact (finiteOrderComplex_finite K.faces).image _

/-- Positive-center flag coverage preserves the entire geometric
carrier. See Hudson p. 9 and M76 derivation 74. -/
theorem derivedSubdivision_space : (K.derivedSubdivision c hc).space = K.space := by
  classical
  rw [derivedSubdivision, embeddedLinearImage_space]
  have hclosed (s : Finset E) (hs : s ∈ K.faces) (t : Finset E) (hts : t ⊆ s)
      (ht : ∃ x ∈ convexHull ℝ (t : Set E), (0 : E →ᵃ[ℝ] ℝ) x = 0) :
      t ∈ K.faces := by
    obtain ⟨x, hx, _⟩ := ht
    exact K.down_closed hs hts
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩))
  have hcov := geometricAffineFlagMap_range (0 : E →ᵃ[ℝ] ℝ) K.faces
    hclosed c (fun s => ⟨rfl, hc s⟩)
  have himage : (Fintype.linearCombination ℝ c).toContinuousLinearMap ''
      (finiteOrderComplex K.faces).space = range (finiteOrderComplexMap K.faces c) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
  rw [himage, hcov]
  ext x
  constructor
  · rintro ⟨s, hs, _⟩
    exact K.convexHull_subset_space s.property hs
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, hxs, rfl⟩

/-- Every derived simplex lies in its largest coarse face, and
the carriers agree. See Hudson pp. 5, 9 and M76 derivation 74. -/
theorem derivedSubdivision_isSubdivision : (K.derivedSubdivision c hc).IsSubdivision K := by
  classical
  refine ⟨K.derivedSubdivision_space c hc, ?_⟩
  intro t ht
  obtain ⟨s, hs, hchain, rfl⟩ := (K.derivedSubdivision_faces c hc t).mp ht
  obtain ⟨m, hm, hmax⟩ := Finset.exists_maximal hs
  refine ⟨m.val, m.property, convexHull_min ?_ (convex_convexHull ℝ _)⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have his : i.val ⊆ m.val := by
    rcases hchain i hi m hm with h | h
    · exact h
    · exact hmax hi h
  obtain ⟨w, hw, hsum, hval⟩ := hc i
  exact convexHull_mono his
    (Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)

/-- A uniform bound on coarse face cardinality is retained by
derived subdivision. See Hudson p. 9 and M76 derivation 74. -/
theorem derivedSubdivision_card_le {N : ℕ}
    (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∀ s ∈ (K.derivedSubdivision c hc).faces, s.card ≤ N + 1 := by
  classical
  intro t ht
  rw [derivedSubdivision, embeddedLinearImage_faces] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  have hr : StrictMono (fun i : K.faces => i.val.card) := by
    intro i j hij
    exact Finset.card_lt_card hij
  have hbound := finiteOrderComplex_dimension K.faces (fun i => i.val.card) hr
    1 (N + 1) (fun i => ⟨K.nonempty_of_mem_faces i.property |>.card_pos,
      hN i.val i.property⟩) s hs
  exact (Finset.card_image_le).trans (by omega)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.CentroidMesh
section
/-!
# Distance between centroids of nested finite sets

Nested face centroids give the contraction estimate for barycentric
subdivision. See Hudson 1969, p. 9 and M76 derivation 74.
-/

set_option autoImplicit false

open Set Metric
open scoped BigOperators

namespace Finset

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty finite centroid is the average of its points.
See Hudson p. 9 and M76 derivation 74. -/
theorem centroid_eq_inv_card_smul_sum (s : Finset ι) (hs : s.Nonempty) (p : ι → E) :
    s.centroid ℝ p = (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i := by
  rw [centroid_def, affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [centroidWeights_apply, smul_sum]

/-- The centroid displacement from a nested face is controlled by
the proportion of vertices outside that face. See Hudson p. 9 and
M76 derivation 74. -/
theorem dist_centroid_le_sdiff_ratio [DecidableEq E] {s t : Finset E}
    (hs : s.Nonempty) (hst : s ⊆ t) {D : ℝ}
    (hdiam : diam (convexHull ℝ (t : Set E)) ≤ D) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤
      ((t \ s).card : ℝ) / (t.card : ℝ) * D := by
  have ht : t.Nonempty := hs.mono hst
  have hsc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have htc : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  have hscent : ∑ v ∈ s, (v - s.centroid ℝ id) = 0 := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      s.centroid_eq_inv_card_smul_sum hs, smul_smul, mul_inv_cancel₀ hsc, one_smul]
    simp only [id_eq, sub_self]
  have hdiff : t.centroid ℝ id - s.centroid ℝ id =
      (t.card : ℝ)⁻¹ • ∑ v ∈ t \ s, (v - s.centroid ℝ id) := by
    have he : ∑ v ∈ t, (v - s.centroid ℝ id) =
        ∑ v ∈ t \ s, (v - s.centroid ℝ id) := by
      rw [← sum_sdiff hst, hscent, add_zero]
    rw [← he, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ htc, one_smul,
      t.centroid_eq_inv_card_smul_sum ht]
    rfl
  have hcs : s.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono hst (s.centroid_mem_convexHull hs)
  have hnorm : ∀ v ∈ t \ s, ‖v - s.centroid ℝ id‖ ≤ D := by
    intro v hv
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ (mem_sdiff.mp hv).1) hcs).trans hdiam
  calc
    dist (s.centroid ℝ id) (t.centroid ℝ id) =
        ‖t.centroid ℝ id - s.centroid ℝ id‖ := by rw [dist_comm, dist_eq_norm]
    _ = (t.card : ℝ)⁻¹ * ‖∑ v ∈ t \ s, (v - s.centroid ℝ id)‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ (t.card : ℝ)⁻¹ * ∑ v ∈ t \ s, ‖v - s.centroid ℝ id‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (t.card : ℝ)⁻¹ * ∑ _v ∈ t \ s, D :=
      mul_le_mul_of_nonneg_left (sum_le_sum hnorm) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((t \ s).card : ℝ) / (t.card : ℝ) * D := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ring

/-- A dimension bound gives a uniform strict contraction factor
for centroids of nested faces. See Hudson p. 9 and M76 derivation 74. -/
theorem dist_centroid_le_mesh_factor {s t : Finset E}
    (hs : s.Nonempty) (hst : s ⊆ t) {N : ℕ} (htN : t.card ≤ N + 1)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : diam (convexHull ℝ (t : Set E)) ≤ D) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤
      (N : ℝ) / ((N : ℝ) + 1) * D := by
  classical
  have ht : t.Nonempty := hs.mono hst
  have htc : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hNc : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hcard : ((t \ s).card : ℝ) = (t.card : ℝ) - (s.card : ℝ) := by
    rw [card_sdiff_of_subset hst, Nat.cast_sub (card_le_card hst)]
  have htN' : (t.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast htN
  have hratio : ((t \ s).card : ℝ) / (t.card : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ htc hNc, hcard]
    nlinarith
  exact (dist_centroid_le_sdiff_ratio hs hst hdiam).trans (mul_le_mul_of_nonneg_right hratio hD)

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.PositiveAffineCenters
section
/-!
# Positive simplex centers on an affine hyperplane

An opposite-sign segment from a simplex point to a positive center
crosses the hyperplane at another positive center. This is the
center-selection step of Hudson 1969, Lemma 1.5, pp. 12--13;
see M76 derivation 75.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A segment from a simplex point to a positive center crosses
an affine hyperplane at a positive center when the endpoint values
have opposite signs. See Hudson pp. 12--13 and M76 derivation 75. -/
theorem exists_positive_center_affine_zero (s : Finset E) (A : E →ᵃ[ℝ] ℝ)
    {c x : E}
    (hc : ∃ u : E → ℝ, (∀ v ∈ s, 0 < u v) ∧
      (∑ v ∈ s, u v) = 1 ∧ (∑ v ∈ s, u v • v) = c)
    (hx : x ∈ convexHull ℝ (s : Set E)) (hAx : A x < 0) (hAc : 0 < A c) :
    ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = z) ∧ A z = 0 := by
  obtain ⟨u, hu, husum, huval⟩ := hc
  obtain ⟨w, hw, hwsum, hwval⟩ := mem_convexHull'.mp hx
  let r : ℝ := -A x / (A c - A x)
  have hden : 0 < A c - A x := by linarith
  have hr : 0 < r := div_pos (neg_pos.mpr hAx) hden
  have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
  refine ⟨AffineMap.lineMap x c r,
    ⟨fun v => (1 - r) * w v + r * u v, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hr1).le (hw v hv))
      (mul_pos hr (hu v hv))
  · simp only [sum_add_distrib, ← mul_sum, hwsum, husum, mul_one]
    ring
  · simp only [add_smul, mul_smul, sum_add_distrib, ← smul_sum, hwval, huval,
      AffineMap.lineMap_apply_module]
  · rw [A.apply_lineMap, AffineMap.lineMap_apply_ring']
    dsimp only [r]
    field_simp
    ring

/-- Nested positive centers selected on a hyperplane whenever
possible cannot lie strictly on opposite sides. See Hudson
pp. 12--13 and M76 derivation 75. -/
theorem positive_centers_same_side {s t : Finset E} (hst : s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {x y : E}
    (hx : ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧
      (∑ v ∈ s, w v) = 1 ∧ (∑ v ∈ s, w v • v) = x)
    (hy : ∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧
      (∑ v ∈ t, w v) = 1 ∧ (∑ v ∈ t, w v • v) = y)
    (hzero : (∃ z : E, (∃ w : E → ℝ, (∀ v ∈ t, 0 < w v) ∧
      (∑ v ∈ t, w v) = 1 ∧ (∑ v ∈ t, w v • v) = z) ∧ A z = 0) → A y = 0) :
    (A x ≤ 0 ∧ A y ≤ 0) ∨ (0 ≤ A x ∧ 0 ≤ A y) := by
  have hxt : x ∈ convexHull ℝ (t : Set E) := by
    obtain ⟨w, hw, hsum, hval⟩ := hx
    exact convexHull_mono hst
      (mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)
  have hnegpos : ¬(A x < 0 ∧ 0 < A y) := by
    rintro ⟨hAx, hAy⟩
    have he := hzero (t.exists_positive_center_affine_zero A hy hxt hAx hAy)
    linarith
  have hposneg : ¬(0 < A x ∧ A y < 0) := by
    rintro ⟨hAx, hAy⟩
    obtain ⟨z, hz, hAz⟩ := t.exists_positive_center_affine_zero (-A) hy hxt
      (by change -A x < 0; linarith) (by change 0 < -A y; linarith)
    change -(A z) = 0 at hAz
    have he := hzero ⟨z, hz, neg_eq_zero.mp hAz⟩
    linarith
  rcases le_total (A x) 0 with h | h
  · by_cases hy0 : A y ≤ 0
    · exact Or.inl ⟨h, hy0⟩
    · exact Or.inr ⟨by by_contra hx0; exact hnegpos ⟨lt_of_not_ge hx0, lt_of_not_ge hy0⟩,
        (lt_of_not_ge hy0).le⟩
  · by_cases hy0 : 0 ≤ A y
    · exact Or.inr ⟨h, hy0⟩
    · exact Or.inl ⟨by by_contra hx0; exact hposneg ⟨lt_of_not_ge hx0, lt_of_not_ge hy0⟩,
        (lt_of_not_ge hy0).le⟩

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.HyperplaneSubdivision
section
/-!
# Derived subdivisions adapted to affine hyperplanes

Choose face centers on a hyperplane whenever positive coordinates
permit it. Every derived simplex then lies in one closed halfspace.
Iterating handles any finite family of hyperplanes. See Hudson 1969,
Lemma 1.5, pp. 12--13 and M76 derivation 75.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every simplex lies in one of the two closed halfspaces of
the affine zero set. Constant affine functions are allowed.
See Hudson pp. 12--13 and M76 derivation 75. -/
def RespectsAffineHyperplane (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) : Prop :=
  ∀ s ∈ K.faces,
    (∀ x ∈ convexHull ℝ (s : Set E), A x ≤ 0) ∨
      (∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ A x)

/-- Subsequent subdivisions preserve alignment with an affine
hyperplane. See Hudson pp. 12--13 and M76 derivation 75. -/
theorem IsSubdivision.respectsAffineHyperplane {K L : SimplicialComplex ℝ E}
    (hKL : K.IsSubdivision L) {A : E →ᵃ[ℝ] ℝ} (hA : L.RespectsAffineHyperplane A) :
    K.RespectsAffineHyperplane A := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hKL.face_subset s hs
  exact (hA t ht).imp (fun h x hx => h x (hst hx)) (fun h x hx => h x (hst hx))

/-- A finite complex admits a dimension-preserving subdivision
adapted to a prescribed affine hyperplane. See Hudson Lemma 1.5,
pp. 12--13 and M76 derivation 75. -/
theorem exists_subdivision_respectsAffineHyperplane (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (A : E →ᵃ[ℝ] ℝ) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧ L.RespectsAffineHyperplane A := by
  classical
  let : Fintype K.faces := hfinite.fintype
  have hcenters (s : K.faces) : ∃ c : E,
      (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c) ∧
      ((∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
        (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0) →
        A c = 0) := by
    by_cases hz : ∃ z : E, (∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = z) ∧ A z = 0
    · obtain ⟨z, hw, hAz⟩ := hz
      exact ⟨z, hw, fun _ => hAz⟩
    · have hs := K.nonempty_of_mem_faces s.property
      refine ⟨s.val.centroid ℝ id, ⟨s.val.centroidWeights ℝ, ?_,
        s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩, fun h => (hz h).elim⟩
      · intro v _
        simp only [Finset.centroidWeights_apply, inv_pos]
        exact_mod_cast hs.card_pos
      · rw [Finset.centroid_eq_inv_card_smul_sum _ hs]
        simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
  choose c hc hzero using hcenters
  refine ⟨K.derivedSubdivision c hc, K.derivedSubdivision_finite c hc,
    K.derivedSubdivision_isSubdivision c hc, K.derivedSubdivision_card_le c hc hN, ?_⟩
  intro s hs
  obtain ⟨t, _, hchain, rfl⟩ := (K.derivedSubdivision_faces c hc s).mp hs
  have hpair (i : K.faces) (hi : i ∈ t) (j : K.faces) (hj : j ∈ t) :
      (A (c i) ≤ 0 ∧ A (c j) ≤ 0) ∨ (0 ≤ A (c i) ∧ 0 ≤ A (c j)) := by
    rcases hchain i hi j hj with h | h
    · exact Finset.positive_centers_same_side h A (hc i) (hc j) (hzero j)
    · exact (Finset.positive_centers_same_side h A (hc j) (hc i) (hzero i)).imp
        And.symm And.symm
  by_cases hpos : ∃ i ∈ t, 0 < A (c i)
  · obtain ⟨i, hi, hAi⟩ := hpos
    right
    apply convexHull_min _ ((convex_Ici (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rcases hpair i hi j hj with h | h
    · exact (not_lt_of_ge h.1 hAi).elim
    · exact h.2
  · left
    apply convexHull_min _ ((convex_Iic (0 : ℝ)).affine_preimage A)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact le_of_not_gt (fun h => hpos ⟨j, hj, h⟩)

/-- A single finite subdivision can be adapted to finitely many
affine hyperplanes simultaneously. See Hudson pp. 12--14 and
M76 derivation 75. -/
theorem exists_subdivision_respectsAffineHyperplanes (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    (H : Finset (E →ᵃ[ℝ] ℝ)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ A ∈ H, L.RespectsAffineHyperplane A := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨K, hfinite, IsSubdivision.refl K, hN, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨L, hL, hLK, hLN, hLH⟩ := ih
    obtain ⟨R, hR, hRL, hRN, hRA⟩ := L.exists_subdivision_respectsAffineHyperplane hL hLN A
    refine ⟨R, hR, hRL.trans hLK, hRN, ?_⟩
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact hRA
    · exact hRL.respectsAffineHyperplane (hLH B hB)

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexFaceCoordinates
section
/-!
# Coordinate support of simplex faces

An affine basis identifies affine faces with vanishing coordinates.
For convex faces the remaining coordinates must be nonnegative.
See Cairns 1940, pp. 804--806 and M76 derivation 68.
-/

set_option autoImplicit false

open Set

namespace AffineBasis

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A coordinate omitted from an affine face vanishes on its
whole span. See Cairns pp. 804--806 and M76 derivation 68. -/
theorem coord_eq_zero_of_mem_affineSpan_image (b : AffineBasis ι ℝ E)
    {s : Set ι} {i : ι} (hi : i ∉ s) {x : E}
    (hx : x ∈ affineSpan ℝ (b '' s)) : b.coord i x = 0 := by
  refine affineSpan_induction hx ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    exact b.coord_apply_ne (fun h => hi (h.symm ▸ hj))
  · intro c u v w hu hv hw
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub]
    simp only [hu, hv, hw, vsub_self, smul_zero, zero_vadd]

/-- Coordinate support exactly characterizes the affine span
of any subfamily of a finite affine basis. See Cairns pp. 804--806
and M76 derivation 68. -/
theorem mem_affineSpan_image_iff_coord_eq_zero [Finite ι]
    (b : AffineBasis ι ℝ E) (s : Set ι) (x : E) :
    x ∈ affineSpan ℝ (b '' s) ↔ ∀ i, i ∉ s → b.coord i x = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  constructor
  · exact fun hx i hi => b.coord_eq_zero_of_mem_affineSpan_image hi hx
  · intro hx
    simpa only [b.affineCombination_coord_eq_self] using
      affineCombination_mem_affineSpan_image (b.sum_coord_apply_eq_one x)
        (fun i _ hi => hx i hi) b

/-- Nonnegative coordinates with the prescribed support exactly
characterize a convex face. See Cairns pp. 804--806 and M76
derivation 68. -/
theorem mem_convexHull_image_iff_coord [Finite ι]
    (b : AffineBasis ι ℝ E) (s : Set ι) (x : E) :
    x ∈ convexHull ℝ (b '' s) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ (∀ i, i ∉ s → b.coord i x = 0) := by
  classical
  constructor
  · intro hx
    have hxfull := convexHull_mono (image_subset_range b s) hx
    rw [b.convexHull_eq_nonneg_coord] at hxfull
    exact ⟨hxfull, fun i hi => b.coord_eq_zero_of_mem_affineSpan_image hi
      (convexHull_subset_affineSpan _ hx)⟩
  · rintro ⟨hnonneg, hzero⟩
    obtain ⟨t, w, ht, hw, hcomb⟩ := eq_affineCombination_of_mem_affineSpan_image
      ((b.mem_affineSpan_image_iff_coord_eq_zero s x).mpr hzero)
    rw [hcomb, affineCombination_eq_centerMass hw]
    apply t.centerMass_mem_convexHull
    · intro i hi
      simpa only [hcomb, b.coord_apply_combination_of_mem hi hw] using hnonneg i
    · rw [hw]
      exact one_pos
    · intro i hi
      exact mem_image_of_mem b (ht hi)

end AffineBasis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplexHalfspaces
section
/-!
# Finite affine inequalities for an embedded simplex

Extend the independent vertices to an affine basis. Nonnegative
coordinates and zero omitted coordinates give a finite halfspace
description, also for a lower-dimensional or empty simplex.
See Hudson 1969, pp. 12--14 and M76 derivation 75.
-/

set_option autoImplicit false

open Set

namespace Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite independent simplex is the intersection of finitely
many closed affine halfspaces in its ambient space. No full
dimension is required. See Hudson pp. 12--14 and M76 derivation 75. -/
theorem exists_affine_halfspaces_convexHull (s : Finset E)
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    ∃ H : Finset (E →ᵃ[ℝ] ℝ), convexHull ℝ (s : Set E) =
      {x | ∀ A ∈ H, A x ≤ 0} := by
  classical
  obtain ⟨t, hst, ht, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ E := ⟨Subtype.val, ht, by simpa using hspan⟩
  let : Finite t := b.finite
  let : Fintype t := Fintype.ofFinite t
  let S : Set t := {i | (i : E) ∈ s}
  have hS : b '' S = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      exact ⟨⟨x, hst hx⟩, hx, rfl⟩
  let H : Finset (E →ᵃ[ℝ] ℝ) :=
    Finset.univ.image (fun i : t => -(b.coord i)) ∪
      (Finset.univ.filter (fun i : t => i ∉ S)).image (fun i => b.coord i)
  refine ⟨H, ?_⟩
  ext x
  rw [← hS, b.mem_convexHull_image_iff_coord]
  constructor
  · rintro ⟨hpos, hzero⟩ A hA
    rcases mem_union.mp hA with hA | hA
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hA
      change -(b.coord i x) ≤ 0
      exact neg_nonpos.mpr (hpos i)
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hA
      exact (hzero i (mem_filter.mp hi).2).le
  · intro hx
    have hpos (i : t) : 0 ≤ b.coord i x := by
      have h := hx (-(b.coord i)) (mem_union_left _ (mem_image.mpr ⟨i, mem_univ i, rfl⟩))
      change -(b.coord i x) ≤ 0 at h
      exact neg_nonpos.mp h
    refine ⟨hpos, fun i hi => ?_⟩
    have h := hx (b.coord i) (mem_union_right _
      (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, rfl⟩))
    exact le_antisymm h (hpos i)

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineCentroidSign
section
/-!
# The sign of an affine function at a simplex centroid

When vertex values have one weak sign, the centroid determines
the halfspace containing the whole simplex. See Hudson 1969,
pp. 12--14 and M76 derivation 75.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sign at a nonempty centroid determines the nonpositive
halfspace for all of a simplex, provided its vertices have one
weak sign. See Hudson pp. 12--14 and M76 derivation 75. -/
theorem affine_nonpos_on_hull_of_centroid (s : Finset E) (hs : s.Nonempty)
    (A : E →ᵃ[ℝ] ℝ)
    (hside : (∀ v ∈ s, A v ≤ 0) ∨ (∀ v ∈ s, 0 ≤ A v))
    (hcent : A (s.centroid ℝ id) ≤ 0) :
    ∀ x ∈ convexHull ℝ (s : Set E), A x ≤ 0 := by
  have hvertices : ∀ v ∈ s, A v ≤ 0 := by
    rcases hside with h | h
    · exact h
    · have hws := s.sum_centroidWeights_eq_one_of_nonempty ℝ hs
      have hav : A (s.centroid ℝ id) = (s.card : ℝ)⁻¹ * ∑ v ∈ s, A v := by
        rw [centroid_def, map_affineCombination _ _ _ hws,
          affineCombination_eq_linear_combination _ _ _ hws]
        simp only [centroidWeights_apply, Function.comp_apply, id_eq, smul_eq_mul, mul_sum]
      have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
      have hsum : ∑ v ∈ s, A v = 0 := by
        have hle : ∑ v ∈ s, A v ≤ 0 := by
          rw [hav] at hcent
          have hle : (s.card : ℝ)⁻¹ * ∑ v ∈ s, A v ≤ (s.card : ℝ)⁻¹ * 0 := by
            simpa only [mul_zero] using hcent
          exact (mul_le_mul_iff_right₀ (inv_pos.mpr hcard)).mp hle
        exact le_antisymm hle (sum_nonneg h)
      exact fun v hv => ((sum_eq_zero_iff_of_nonneg h).mp hsum v hv).le
  exact convexHull_min hvertices ((convex_Iic (0 : ℝ)).affine_preimage A)

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.CommonSimplicialRefinement
section
/-!
# Finite common simplicial refinements

Hyperplane-adapted derived subdivisions refine any finite cover
by independent simplices. In particular, two finite geometric
complexes with equal carriers have a common finite subdivision.
See Hudson 1969, Lemma 1.5 and Corollary 1.6, pp. 12--14,
and M76 derivation 75.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A finite simplicial cover can be refined by an actual finite
subdivision without increasing the dimension bound. The covering
simplices need not form a complex. See Hudson Lemma 1.5,
pp. 12--13 and M76 derivation 75. -/
theorem exists_subdivision_refines_finite_cover (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] (T : ι → Finset E)
    (hT : ∀ i, AffineIndependent ℝ ((↑) : T i → E))
    (hcover : ∀ x ∈ K.space, ∃ i, x ∈ convexHull ℝ (T i : Set E)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, ∃ i, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (T i : Set E) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose H hH using fun i => (T i).exists_affine_halfspaces_convexHull (hT i)
  let Htotal := Finset.univ.biUnion H
  obtain ⟨L, hL, hLK, hLN, hLH⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hfinite hN Htotal
  refine ⟨L, hL, hLK, hLN, fun s hs => ?_⟩
  have hsne := L.nonempty_of_mem_faces hs
  have hcL : s.centroid ℝ id ∈ L.space :=
    L.convexHull_subset_space hs (s.centroid_mem_convexHull hsne)
  have hcK : s.centroid ℝ id ∈ K.space := hLK.space_eq ▸ hcL
  obtain ⟨i, hi⟩ := hcover _ hcK
  refine ⟨i, fun x hx => ?_⟩
  rw [hH i] at hi ⊢
  intro A hA
  have hAtotal : A ∈ Htotal := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
  have hside := (hLH A hAtotal s hs).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  exact s.affine_nonpos_on_hull_of_centroid hsne A hside (hi A hA) x hx

/-- Two finite geometric complexes with the same carrier have
a common finite subdivision. See Hudson Corollary 1.6,
pp. 13--14 and M76 derivation 75. -/
theorem exists_common_finite_subdivision (K L : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hspace : K.space = L.space) :
    ∃ R : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.IsSubdivision K ∧ R.IsSubdivision L := by
  classical
  let : Fintype L.faces := hL.fintype
  let N := hK.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  have hcover (x : E) (hx : x ∈ K.space) :
      ∃ i : L.faces, x ∈ convexHull ℝ (i.val : Set E) := by
    rw [hspace] at hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨R, hR, hRK, _, href⟩ := K.exists_subdivision_refines_finite_cover hK hN
    ((↑) : L.faces → Finset E) (fun i => L.indep i.property) hcover
  refine ⟨R, hR, hRK, hRK.space_eq.trans hspace, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := href s hs
  exact ⟨i.val, i.property, hi⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.FinitePolyhedralRefinement
section
/-!+# Polyhedral neighborhoods retaining affine formulas

Transport Euclidean polyhedral neighborhoods to finite-dimensional
normed spaces, then refine them inside a prescribed complex.
See Hudson 1969, pp. 5, 12--17, Hamilton 1976, p. 69 and M76
derivation 80.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A compact subset of a finite-dimensional real normed space
has a finite polyhedral neighborhood inside every open neighborhood.
See Hamilton p. 69 and M76 derivations 06, 80. -/
theorem exists_finite_neighborhood_subset_normed {S U : Set E}
    (hS : IsCompact S) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ K : SimplicialComplex ℝ E,
      K.faces.Finite ∧ S ⊆ interior K.space ∧ K.space ⊆ U := by
  let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨J, hJ, hSJ, hJU⟩ := exists_finite_neighborhood_subset
    (hS.image e.symm.continuous) (e.symm.toHomeomorph.isOpen_image.mpr hU)
    (image_mono hSU)
  have hf : J.AffineOnFaces e :=
    J.affineOnFaces_affine e.toContinuousLinearMap.toContinuousAffineMap
  refine ⟨hf.embeddedImage e.injective.injOn, hf.embeddedImage_finite _ hJ, ?_, ?_⟩
  · intro x hx
    rw [hf.embeddedImage_space]
    apply e.toHomeomorph.isOpenMap.image_interior_subset
    exact ⟨e.symm x, hSJ (mem_image_of_mem e.symm hx), e.apply_symm_apply x⟩
  · intro x hx
    rw [hf.embeddedImage_space] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := hJU hy
    change e.symm z = y at he
    rwa [← he, e.apply_symm_apply]

/-- A finite polyhedron inside another finite complex has a
finite subdivision whose faces lie in faces of the latter.
See Hudson pp. 12--14 and M76 derivation 80. -/
theorem exists_finite_refinement_of_space_subset (J K : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hK : K.faces.Finite) (hJK : J.space ⊆ K.space) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ R.IsSubdivision J ∧
      ∀ s ∈ R.faces, ∃ t ∈ K.faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  let : Fintype K.faces := hK.fintype
  let N := hJ.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ J.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hJ.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  have hcover (x : E) (hx : x ∈ J.space) :
      ∃ i : K.faces, x ∈ convexHull ℝ (i.val : Set E) := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp (hJK hx)
    exact ⟨⟨s, hs⟩, hxs⟩
  obtain ⟨R, hR, hRJ, _, href⟩ := J.exists_subdivision_refines_finite_cover hJ hN
    ((↑) : K.faces → Finset E) (fun i => K.indep i.property) hcover
  refine ⟨R, hR, hRJ, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := href s hs
  exact ⟨i.val, i.property, hi⟩

/-- A compact subset of the interior of a finite carrier has
arbitrarily small polyhedral neighborhoods preserving any given
face-affine map. See Hamilton p. 69, Hudson pp. 12--17 and
M76 derivation 80. -/
theorem AffineOnFaces.exists_finite_neighborhood {K : SimplicialComplex ℝ E}
    {f : E → F} (hf : K.AffineOnFaces f) (hK : K.faces.Finite)
    {S U : Set E} (hS : IsCompact S) (hU : IsOpen U)
    (hSU : S ⊆ interior K.space ∩ U) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ S ⊆ interior R.space ∧
      R.space ⊆ interior K.space ∩ U ∧ R.AffineOnFaces f := by
  obtain ⟨J, hJ, hSJ, hJU⟩ :=
    exists_finite_neighborhood_subset_normed hS (isOpen_interior.inter hU) hSU
  obtain ⟨R, hR, hRJ, href⟩ := J.exists_finite_refinement_of_space_subset K hJ hK
    (fun _ hx => interior_subset (hJU hx).1)
  refine ⟨R, hR, ?_, ?_, hf.of_face_containment href⟩
  · rwa [hRJ.space_eq]
  · rwa [hRJ.space_eq]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.AffineMapSubdivision
section
/-!
# Subdivisions aligning a face-affine map with target simplices

Pull back target halfspace inequalities by each affine face formula.
A finite hyperplane-adapted subdivision then maps each fine simplex
into one target simplex. See Hudson 1969, Lemmas 1.8--1.9,
pp. 15--16, and M76 derivation 76.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : SimplicialComplex ℝ E} {f : E → F}

/-- A face-affine map admits a finite source subdivision whose
face images lie inside a prescribed finite cover by independent
target simplices. See Hudson pp. 15--16 and M76 derivation 76. -/
theorem AffineOnFaces.exists_subdivision_mapsTo_cover (hf : K.AffineOnFaces f)
    (hfinite : K.faces.Finite) {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1)
    {ι : Type*} [Finite ι] (T : ι → Finset F)
    (hT : ∀ i, AffineIndependent ℝ ((↑) : T i → F))
    (hcover : ∀ x ∈ K.space, ∃ i, f x ∈ convexHull ℝ (T i : Set F)) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.IsSubdivision K ∧
      (∀ s ∈ L.faces, s.card ≤ N + 1) ∧
      ∀ s ∈ L.faces, ∃ i, MapsTo f (convexHull ℝ (s : Set E))
        (convexHull ℝ (T i : Set F)) := by
  classical
  let : Fintype K.faces := hfinite.fintype
  let : Fintype ι := Fintype.ofFinite ι
  choose a ha using fun s : K.faces => hf s.val s.property
  choose H hH using fun i => (T i).exists_affine_halfspaces_convexHull (hT i)
  let Htotal : Finset (E →ᵃ[ℝ] ℝ) := Finset.univ.biUnion fun s : K.faces =>
    Finset.univ.biUnion fun i : ι => (H i).image (fun A => A.comp (a s).toAffineMap)
  obtain ⟨L, hL, hLK, hLN, hLH⟩ :=
    K.exists_subdivision_respectsAffineHyperplanes hfinite hN Htotal
  refine ⟨L, hL, hLK, hLN, fun r hr => ?_⟩
  have hrne := L.nonempty_of_mem_faces hr
  have hcr : r.centroid ℝ id ∈ convexHull ℝ (r : Set E) := r.centroid_mem_convexHull hrne
  have hcK : r.centroid ℝ id ∈ K.space :=
    hLK.space_eq ▸ L.convexHull_subset_space hr hcr
  obtain ⟨i, hi⟩ := hcover _ hcK
  obtain ⟨s, hs, hrs⟩ := hLK.face_subset r hr
  let j : K.faces := ⟨s, hs⟩
  refine ⟨i, fun x hx => ?_⟩
  rw [hH i] at hi ⊢
  intro A hA
  have hAtotal : A.comp (a j).toAffineMap ∈ Htotal := Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ j, Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩⟩
  have hside := (hLH _ hAtotal r hr).imp
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
    (fun h v hv => h v (subset_convexHull ℝ _ hv))
  have hcent : (A.comp (a j).toAffineMap) (r.centroid ℝ id) ≤ 0 := by
    change A (a j (r.centroid ℝ id)) ≤ 0
    rw [← ha j (hrs hcr)]
    exact hi A hA
  have h := r.affine_nonpos_on_hull_of_centroid hrne _ hside hcent x hx
  change A (a j x) ≤ 0 at h
  rwa [← ha j (hrs hx)] at h

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Barycentric.AffineSubdivisionComposition
section
/-!
# Composing face-affine maps after subdivision

A finite source refinement aligns whole simplex images with the
target faces, so affine formulas compose. See Hudson 1969,
pp. 15--17, Hamilton 1976, pp. 64, 68--69 and M76 derivation 76.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {f : E → F} {g : F → G}

/-- Containment of whole simplex images is sufficient to compose
face-affine maps. Image vertices may be interior target points.
See Hudson pp. 15--17 and M76 derivation 76. -/
theorem AffineOnFaces.comp_of_hull_images (hf : K.AffineOnFaces f)
    (hg : L.AffineOnFaces g)
    (hfaces : ∀ s ∈ K.faces, ∃ t ∈ L.faces,
      MapsTo f (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set F))) :
    K.AffineOnFaces (g ∘ f) := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hfaces s hs
  obtain ⟨a, ha⟩ := hf s hs
  obtain ⟨b, hb⟩ := hg t ht
  exact ⟨b.comp a, fun x hx => (hb (hst hx)).trans (congrArg b (ha hx))⟩

/-- Two finite face-affine maps compose on a finite subdivision
of the source, retaining its carrier and dimension bound.
See Hudson pp. 15--17 and M76 derivation 76. -/
theorem AffineOnFaces.exists_subdivision_comp [FiniteDimensional ℝ F]
    (hf : K.AffineOnFaces f) (hg : L.AffineOnFaces g)
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hmap : MapsTo f K.space L.space)
    {N : ℕ} (hN : ∀ s ∈ K.faces, s.card ≤ N + 1) :
    ∃ R : SimplicialComplex ℝ E, R.faces.Finite ∧ R.IsSubdivision K ∧
      (∀ s ∈ R.faces, s.card ≤ N + 1) ∧ R.AffineOnFaces (g ∘ f) := by
  classical
  let : Fintype L.faces := hL.fintype
  have hcover (x : E) (hx : x ∈ K.space) :
      ∃ i : L.faces, f x ∈ convexHull ℝ (i.val : Set F) := by
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp (hmap hx)
    exact ⟨⟨t, ht⟩, hxt⟩
  obtain ⟨R, hR, hRK, hRN, hfaces⟩ := hf.exists_subdivision_mapsTo_cover hK hN
    ((↑) : L.faces → Finset F) (fun i => L.indep i.property) hcover
  refine ⟨R, hR, hRK, hRN, (hRK.affineOnFaces hf).comp_of_hull_images hg ?_⟩
  intro s hs
  obtain ⟨i, hi⟩ := hfaces s hs
  exact ⟨i.val, i.property, hi⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.LocallyPiecewiseAffine
section
/-!+# Locally piecewise-affine coordinate maps

Finite polyhedral neighborhoods define the local PL property
independently of a chosen triangulation. Common refinements and
map-aligned subdivisions prove restriction and composition.
See Hudson 1969, pp. 5, 12--19, Hamilton 1976, pp. 64, 68--69
and M76 derivation 80.
-/

set_option autoImplicit false

open Set Topology

namespace Geometry

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A map is locally piecewise affine on a set if every point has
a finite polyhedral neighborhood inside that set on whose faces
the map is affine. See Hudson pp. 5, 15--19 and M76 derivation 80. -/
def LocallyPiecewiseAffineOn (f : E → F) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ K : SimplicialComplex ℝ E,
    K.faces.Finite ∧ x ∈ interior K.space ∧ K.space ⊆ U ∧ K.AffineOnFaces f

variable {f g : E → F} {U V : Set E}

/-- The local polyhedral neighborhood condition forces an open
source. See Hudson p. 5 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.isOpen (hf : LocallyPiecewiseAffineOn f U) : IsOpen U := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K, _, hxK, hKU, _⟩ := hf x hx
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hxK) hKU

/-- A locally piecewise-affine map is continuous on its source.
See Hudson pp. 15--17 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.continuousOn (hf : LocallyPiecewiseAffineOn f U) :
    ContinuousOn f U := by
  intro x hx
  obtain ⟨K, hK, hxK, _, hfK⟩ := hf x hx
  exact ((hfK.continuousOn hK).continuousAt
    (mem_interior_iff_mem_nhds.mp hxK)).continuousWithinAt

/-- Local piecewise-affineness depends only on values in its
source. See Hudson pp. 15--17 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.congr (hf : LocallyPiecewiseAffineOn f U)
    (hfg : EqOn f g U) : LocallyPiecewiseAffineOn g U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx
  exact ⟨K, hK, hxK, hKU, hfK.congr (hfg.mono hKU)⟩

/-- The local property assembles from a covering of local source
patches. See Hamilton p. 69 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.locality
    (hf : ∀ x ∈ U, ∃ V : Set E, x ∈ V ∧ LocallyPiecewiseAffineOn f (U ∩ V)) :
    LocallyPiecewiseAffineOn f U := by
  intro x hx
  obtain ⟨V, hxV, hV⟩ := hf x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hV x ⟨hx, hxV⟩
  exact ⟨K, hK, hxK, fun _ hy => (hKU hy).1, hfK⟩

variable [FiniteDimensional ℝ E]

/-- Local piecewise-affineness restricts to any open subset of
its source. See Hudson pp. 12--17 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.mono (hf : LocallyPiecewiseAffineOn f U)
    (hV : IsOpen V) (hVU : V ⊆ U) : LocallyPiecewiseAffineOn f V := by
  intro x hx
  obtain ⟨K, hK, hxK, _, hfK⟩ := hf x (hVU hx)
  obtain ⟨R, hR, hxR, hRV, hfR⟩ := hfK.exists_finite_neighborhood hK
    isCompact_singleton hV (singleton_subset_iff.mpr ⟨hxK, hx⟩)
  exact ⟨R, hR, hxR (mem_singleton x), fun _ hy => (hRV hy).2, hfR⟩

/-- Affine maps have local finite simplicial formulas on every
open source. See Hudson p. 15 and M76 derivation 80. -/
theorem locallyPiecewiseAffineOn_affine (a : E →ᴬ[ℝ] F) (hU : IsOpen U) :
    LocallyPiecewiseAffineOn a U := by
  intro x hx
  obtain ⟨K, hK, hxK, hKU⟩ := SimplicialComplex.exists_finite_neighborhood_subset_normed
    isCompact_singleton hU (singleton_subset_iff.mpr hx)
  exact ⟨K, hK, hxK (mem_singleton x), hKU, K.affineOnFaces_affine a⟩

variable [FiniteDimensional ℝ F]

/-- Local piecewise-affine maps compose on the appropriate
source intersection. A local subdivision aligns their affine
formulas. See Hudson pp. 15--17 and M76 derivation 80. -/
theorem LocallyPiecewiseAffineOn.comp {g : F → G} {V : Set F}
    (hg : LocallyPiecewiseAffineOn g V) (hf : LocallyPiecewiseAffineOn f U) :
    LocallyPiecewiseAffineOn (g ∘ f) (U ∩ f ⁻¹' V) := by
  classical
  intro x hx
  obtain ⟨K, hK, hxK, hKU, hfK⟩ := hf x hx.1
  obtain ⟨L, hL, hfxL, hLV, hgL⟩ := hg (f x) hx.2
  have hO : IsOpen (interior K.space ∩ f ⁻¹' interior L.space) :=
    ((hfK.continuousOn hK).mono interior_subset).isOpen_inter_preimage
      isOpen_interior isOpen_interior
  obtain ⟨R, hR, hxR, hRO, hfR⟩ := hfK.exists_finite_neighborhood hK
    isCompact_singleton hO (singleton_subset_iff.mpr ⟨hxK, hxK, hfxL⟩)
  let N := hR.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ R.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hR.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨T, hT, hTR, _, hcomp⟩ := hfR.exists_subdivision_comp hgL hR hL
    (fun _ hy => interior_subset (hRO hy).2.2) hN
  refine ⟨T, hT, ?_, ?_, hcomp⟩
  · rw [hTR.space_eq]
    exact hxR (mem_singleton x)
  · intro y hy
    have hyR : y ∈ R.space := hTR.space_eq ▸ hy
    exact ⟨hKU (interior_subset (hRO hyR).1),
      hLV (interior_subset (hRO hyR).2.2)⟩

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AffineZeroFaceHull
section
/-!
# Supporting affine hyperplanes and zero-face hulls

If an affine function is nonnegative on finitely many vertices,
its zero set in their hull is the hull of the zero vertices.
This identifies the fixed core face during Hamilton's PL
compression, pp. 67--68; see M76 derivation 86.
-/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a finite convex hull on a supporting affine zero
hyperplane lies in the hull of its zero vertices. Independence
is not required. See M76 derivation 86. -/
theorem mem_convexHull_zero_vertices (s : Finset E) (A : E →ᵃ[ℝ] ℝ)
    (hA : ∀ v ∈ s, 0 ≤ A v) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hAx : A x = 0) :
    x ∈ convexHull ℝ ((s : Set E) ∩ {v | A v = 0}) := by
  classical
  obtain ⟨w, hw, hsum, hval⟩ := mem_convexHull'.mp hx
  have hmap := map_affineCombination (s := s) id w hsum A
  simp only [affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply, smul_eq_mul] at hmap
  rw [hval, hAx] at hmap
  have hzero : ∀ v ∈ s, w v * A v = 0 :=
    (sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hw v hv) (hA v hv)).mp hmap.symm
  let t := s.filter (fun v => A v = 0)
  have ht : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
    ext v
    simp only [t, mem_coe, mem_filter, mem_inter_iff, mem_ofPred_eq]
  have hwzero (v : E) (hvs : v ∈ s) (hvt : v ∉ t) : w v = 0 := by
    apply (mul_eq_zero.mp (hzero v hvs)).resolve_right
    intro he
    exact hvt (mem_filter.mpr ⟨hvs, he⟩)
  rw [← ht]
  apply mem_convexHull'.mpr
  refine ⟨w, fun v hv => hw v (filter_subset _ _ hv), ?_, ?_⟩
  · exact (sum_subset (filter_subset _ _) hwzero).trans hsum
  · exact (sum_subset (filter_subset _ _) (fun v hvs hvt => by
      rw [hwzero v hvs hvt, zero_smul])).trans hval

end Finset
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.AlignedHalfspaceFaces
section
/-!
# Faces inside aligned finite halfspace intersections

A simplex respecting a hyperplane meets one of its halfspaces
in the whole simplex or in a zero face. Iteration produces
containing faces inside a prescribed polyhedral cylinder.
See Hamilton 1976, pp. 67--68, Hudson 1969, pp. 12--14 and
M76 derivation 88.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every point satisfying finitely many aligned affine
inequalities lies in a face all of whose vertices satisfy
them. See Hudson pp. 12--14 and M76 derivation 88. -/
theorem exists_face_in_halfspaces (K : SimplicialComplex ℝ E)
    (H : Finset (E →ᵃ[ℝ] ℝ)) (hH : ∀ A ∈ H, K.RespectsAffineHyperplane A)
    {x : E} (hx : x ∈ K.space) (hxH : ∀ A ∈ H, A x ≤ 0) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧ ∀ v ∈ s, ∀ A ∈ H, A v ≤ 0 := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact ⟨s, hs, hxs, by simp⟩
  | @insert A H _ ih =>
    obtain ⟨s, hs, hxs, hverts⟩ := ih
      (fun B hB => hH B (Finset.mem_insert_of_mem hB))
      (fun B hB => hxH B (Finset.mem_insert_of_mem hB))
    rcases hH A (Finset.mem_insert_self A H) s hs with h | h
    · refine ⟨s, hs, hxs, fun v hv B hB => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact h v (subset_convexHull ℝ _ hv)
      · exact hverts v hv B hB
    · have hAx : A x = 0 := le_antisymm (hxH A (Finset.mem_insert_self A H)) (h x hxs)
      let t := s.filter (fun v => A v = 0)
      have hxt : x ∈ convexHull ℝ (t : Set E) := by
        have he : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
          ext v
          simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
        rw [he]
        exact s.mem_convexHull_zero_vertices A
          (fun v hv => h v (subset_convexHull ℝ _ hv)) hxs hAx
      have htne : t.Nonempty :=
        Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
      refine ⟨t, K.down_closed hs (Finset.filter_subset _ _) htne, hxt, fun v hv B hB => ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (Finset.mem_filter.mp hv).2.le
      · exact hverts v (Finset.mem_filter.mp hv).1 B hB

/-- A face-affine map carries an aligned polyhedral region into
a convex target if its vertices do. See Hudson pp. 12--19 and
M76 derivation 88. -/
theorem AffineOnFaces.mapsTo_of_aligned_halfspaces {K : SimplicialComplex ℝ E}
    {f : E → F} (hf : K.AffineOnFaces f) (H : Finset (E →ᵃ[ℝ] ℝ))
    (hH : ∀ A ∈ H, K.RespectsAffineHyperplane A) {T : Set F} (hT : Convex ℝ T)
    (hv : ∀ v ∈ K.vertices, (∀ A ∈ H, A v ≤ 0) → f v ∈ T) :
    ∀ x ∈ K.space, (∀ A ∈ H, A x ≤ 0) → f x ∈ T := by
  intro x hx hxH
  obtain ⟨s, hs, hxs, hverts⟩ := K.exists_face_in_halfspaces H hH hx hxH
  have hsverts : (s : Set E) ⊆ K.vertices := by
    rw [vertices_eq]
    exact subset_biUnion_of_mem hs
  have himage : f '' (s : Set E) ⊆ T := by
    rintro _ ⟨v, hvS, rfl⟩
    exact hv v (hsverts hvS) (hverts v hvS)
  exact convexHull_min himage hT (hf.mapsTo_convexHull hs Subset.rfl hxs)

end Geometry.SimplicialComplex
end
