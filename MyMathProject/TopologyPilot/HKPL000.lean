-- Adapted from frenzymath/PoincareConjecture (62db01af). Apache 2.0.
-- Scope and imports regrouped for local Lean 4.35.0. See NOTICE.
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

-- PoincareLib.Topology.Manifold.ThreeDimensional.Triangulation.Ambient.AmbientSimplicialGrid
section
set_option autoImplicit false

open scoped BigOperators

namespace Poincare.Topology

variable {N : Nat}

noncomputable def ambientGridPoint (h : Real) (z : Fin N → Int) :
    EuclideanSpace Real (Fin N) :=
  (EuclideanSpace.equiv (Fin N) Real).symm (fun i => h * (z i : Real))

noncomputable def ambientGridCorner (h : Real) (z : Fin N → Int)
    (pi : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    EuclideanSpace Real (Fin N) :=
  ambientGridPoint h (fun i => z i + if (pi.symm i).val < k.val then 1 else 0)

noncomputable def ambientGridSimplex (h : Real) (z : Fin N → Int)
    (pi : Equiv.Perm (Fin N)) : Finset (EuclideanSpace Real (Fin N)) :=
  Finset.univ.image (ambientGridCorner h z pi)

def ambientGridFaces (h : Real) (B : Nat) :
    Set (Finset (EuclideanSpace Real (Fin N))) :=
  {s | s.Nonempty ∧ ∃ (z : Fin N → Int) (pi : Equiv.Perm (Fin N)),
    (∀ i, -(B : Int) ≤ z i ∧ z i < (B : Int)) ∧ s ⊆ ambientGridSimplex h z pi}

def ambientGridStarBound (N : Nat) : Nat :=
  2 ^ (2 * N + 2) * (Nat.factorial N + 1)

set_option maxHeartbeats 4000000 in
-- Affine independence and altitude estimates require finite coordinate case analysis.
theorem ambient_grid_simplex_geometry (h : Real) (hh : 0 < h)
    (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
    (s : Finset (EuclideanSpace Real (Fin N))) (hs : s.Nonempty)
    (hsub : s ⊆ ambientGridSimplex h z pi) :
    AffineIndependent Real ((↑) : s → EuclideanSpace Real (Fin N)) ∧
    s.card ≤ N + 1 ∧
    Metric.diam (convexHull Real (s : Set (EuclideanSpace Real (Fin N)))) ≤
      (N + 1 : Real) * h ∧
    (2 ≤ s.card → ∀ v ∈ s,
      h / 2 ≤ Metric.infDist v
        (affineSpan Real ((s.erase v : Finset (EuclideanSpace Real (Fin N))) :
          Set (EuclideanSpace Real (Fin N))) : Set (EuclideanSpace Real (Fin N)))) := by
  classical
  have _ := hs
  let E := EuclideanSpace Real (Fin N)
  let c := ambientGridCorner h z pi
  have hc (k : Fin (N + 1)) (i : Fin N) :
      c k i = h * ((z i : Real) + if (pi.symm i).val < k.val then 1 else 0) := by
    change h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) = _
    split_ifs <;> simp
  let b (i : Fin N) : E →ᵃ[Real] Real :=
    (EuclideanSpace.projₗ (pi i)).toAffineMap - AffineMap.const Real E (h * (z (pi i) : Real))
  let L (k : Fin (N + 1)) : E →ᵃ[Real] Real :=
    (if hk : 0 < k.val then b ⟨k.val - 1, by omega⟩ else AffineMap.const Real E h) -
      (if hk : k.val < N then b ⟨k.val, hk⟩ else 0)
  have hbval (i : Fin N) (j : Fin (N + 1)) :
      b i (c j) = if i.val < j.val then h else 0 := by
    change c j (pi i) - h * (z (pi i) : Real) = _
    rw [hc]
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> ring
  have hcoeff (k j : Fin (N + 1)) :
      (if 0 < k.val then (if k.val - 1 < j.val then h else 0) else h) -
        (if k.val < N then (if k.val < j.val then h else 0) else 0) =
          if k = j then h else 0 := by
    by_cases hkj : k = j
    · subst j
      by_cases hk : 0 < k.val
      · have hpred : k.val - 1 < k.val := by omega
        simp only [if_pos hk, if_pos hpred, lt_self_iff_false, if_false, ite_self,
          if_true, sub_zero]
      · simp only [if_neg hk, lt_self_iff_false, if_false, ite_self,
          if_true, sub_zero]
    · have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      split_ifs <;> simp_all only [sub_zero, sub_self] <;> omega
  have hL (k j : Fin (N + 1)) : L k (c j) = if k = j then h else 0 := by
    by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
    · simpa only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
        hbval, Fin.val_mk, if_pos hp, if_pos hn] using hcoeff k j
    · simpa only [L, dif_pos hp, dif_neg hn, sub_zero, hbval, Fin.val_mk,
        if_pos hp, if_neg hn] using hcoeff k j
    · simpa only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
        AffineMap.const_apply, hbval, Fin.val_mk, if_neg hp, if_pos hn] using hcoeff k j
    · simpa only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
        if_neg hp, if_neg hn] using hcoeff k j
  have hind : AffineIndependent Real c := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w w' hw hw' heq
    funext k
    have he := congrArg (L k) heq
    rw [Finset.univ.map_affineCombination c w hw (L k),
      Finset.univ.map_affineCombination c w' hw' (L k),
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw'] at he
    simp only [Function.comp_apply, hL, smul_eq_mul, mul_ite, mul_zero] at he
    simpa [Finset.sum_ite_eq', hh.ne'] using he
  have hsrange : (s : Set E) ⊆ Set.range c := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hx)
    exact ⟨k, hk⟩
  refine ⟨hind.range.mono hsrange, ?_, ?_, ?_⟩
  · exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by simp))
  · rw [convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    intro x hx y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
    have hsq : ‖c j - c k‖ ^ 2 ≤ (N : Real) * h ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ i, ((c j - c k) i) ^ 2 ≤ ∑ _i : Fin N, h ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          change (c j i - c k i) ^ 2 ≤ h ^ 2
          rw [hc, hc]
          split_ifs <;> nlinarith [sq_nonneg h]
        _ = (N : Real) * h ^ 2 := by simp
    have hn : (0 : Real) ≤ N := Nat.cast_nonneg N
    change ‖c j - c k‖ ≤ (N + 1 : Real) * h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (N + 1 : Real) * h)).1
    calc
      ‖c j - c k‖ ^ 2 ≤ (N : Real) * h ^ 2 := hsq
      _ ≤ (N + 1 : Real) ^ 2 * h ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
      _ = ((N + 1 : Real) * h) ^ 2 := by ring
  · intro hcard v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hv)
    have hdist (x y : E) : |L k x - L k y| ≤ 2 * dist x y := by
      have hb (i : Fin N) : |b i x - b i y| ≤ dist x y := by
        change |(x (pi i) - h * (z (pi i) : Real)) -
          (y (pi i) - h * (z (pi i) : Real))| ≤ dist x y
        simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using
          (PiLp.dist_apply_le x y (pi i))
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simp only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply]
        change |(b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
          (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y)| ≤ _
        rw [show (b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
            (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y) =
            (b ⟨k.val - 1, _⟩ x - b ⟨k.val - 1, _⟩ y) -
              (b ⟨k.val, _⟩ x - b ⟨k.val, _⟩ y) by ring]
        exact (abs_sub _ _).trans (by linarith [hb ⟨k.val - 1, by omega⟩, hb ⟨k.val, hn⟩])
      · simp only [L, dif_pos hp, dif_neg hn, sub_zero]
        exact (hb ⟨k.val - 1, by omega⟩).trans
          (by linarith [show 0 ≤ dist x y from dist_nonneg])
      · simp only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          AffineMap.const_apply]
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (hb ⟨k.val, hn⟩).trans
          (by linarith [show 0 ≤ dist x y from dist_nonneg])
      · simp only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
          sub_self, abs_zero]
        positivity
    have hzero : ∀ x ∈ affineSpan Real ((s.erase v : Finset E) : Set E), L k x = 0 := by
      intro x hx
      refine affineSpan_induction hx ?_ ?_
      · intro x hx
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub (Finset.mem_erase.mp hx).2)
        have hjk : k ≠ j := by
          intro hkj
          apply (Finset.mem_erase.mp hx).1
          rw [← hj, ← hkj, hk]
        rw [← hj, hL, if_neg hjk]
      · intro a x y w hx hy hw
        rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub]
        simp [hx, hy, hw]
    have hne : (s.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    obtain ⟨w, hw⟩ := hne
    apply (Metric.le_infDist ⟨w, subset_affineSpan Real _ hw⟩).2
    intro x hx
    have hd := hdist v x
    have hvL : L k v = h := by rw [← hk, hL, if_pos rfl]
    rw [hvL, hzero x hx, sub_zero, abs_of_pos hh] at hd
    linarith

set_option maxHeartbeats 4000000 in
-- The star count expands nested finite images and their cardinality bounds.
theorem ambient_grid_star_count (h : Real) (hh : 0 < h)
    (v : EuclideanSpace Real (Fin N)) :
    Set.Finite {s : Finset (EuclideanSpace Real (Fin N)) |
      s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ ambientGridSimplex h z pi} ∧
    Set.ncard {s : Finset (EuclideanSpace Real (Fin N)) |
      s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ ambientGridSimplex h z pi} ≤
        ambientGridStarBound N := by
  classical
  let S := {s : Finset (EuclideanSpace Real (Fin N)) |
    s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ ambientGridSimplex h z pi}
  change S.Finite ∧ S.ncard ≤ ambientGridStarBound N
  by_cases hempty : S = ∅
  · simp only [hempty, Set.finite_empty, Set.ncard_empty, Nat.zero_le, and_self]
  obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨z, pi, hsub⟩ := hs.2.2
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hs.2.1)
  let a : Fin N → Int := fun i => z i + if (pi.symm i).val < k.val then 1 else 0
  have hva : v = ambientGridPoint h a := hk.symm
  let Z : Finset (Fin N → Int) := Fintype.piFinset (fun i => {a i - 1, a i})
  let Q : Finset (Finset (EuclideanSpace Real (Fin N))) :=
    Z.biUnion fun z => Finset.univ.biUnion fun pi : Equiv.Perm (Fin N) =>
      (ambientGridSimplex h z pi).powerset
  have hSQ : S ⊆ Q := by
    intro t ht
    obtain ⟨z', pi', hsub'⟩ := ht.2.2
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp (hsub' ht.2.1)
    have hz' : z' ∈ Z := by
      rw [Fintype.mem_piFinset]
      intro i
      have he := congrArg (fun x : EuclideanSpace Real (Fin N) => x i) (hk'.trans hva)
      change h * ((z' i + if (pi'.symm i).val < k'.val then 1 else 0 : Int) : Real) =
        h * (a i : Real) at he
      have hi := mul_left_cancel₀ hh.ne' he
      have hi' : z' i + (if (pi'.symm i).val < k'.val then 1 else 0) = a i := by
        exact_mod_cast hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs at hi' <;> omega
    exact Finset.mem_biUnion.mpr ⟨z', hz',
      Finset.mem_biUnion.mpr ⟨pi', Finset.mem_univ _, Finset.mem_powerset.mpr hsub'⟩⟩
  have hZ : Z.card = 2 ^ N := by
    simp [Z, Fintype.card_piFinset, show ∀ i : Fin N, a i - 1 ≠ a i by intro i; omega]
  have hQ : Q.card ≤ 2 ^ N * Nat.factorial N * 2 ^ (N + 1) := by
    calc
      Q.card ≤ ∑ z' ∈ Z, (Finset.univ.biUnion fun pi' : Equiv.Perm (Fin N) =>
          (ambientGridSimplex h z' pi').powerset).card := Finset.card_biUnion_le
      _ ≤ ∑ _z' ∈ Z, ∑ _pi' : Equiv.Perm (Fin N), 2 ^ (N + 1) := by
        apply Finset.sum_le_sum
        intro z' _
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
        intro pi' _
        rw [Finset.card_powerset]
        apply Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
        exact (Finset.card_image_le).trans (by simp)
      _ = 2 ^ N * Nat.factorial N * 2 ^ (N + 1) := by
        simp [hZ, Fintype.card_perm, Nat.mul_assoc]
  refine ⟨Q.finite_toSet.subset hSQ, (Set.ncard_le_ncard hSQ Q.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine hQ.trans ?_
  have hp : 2 ^ N * 2 ^ (N + 1) = 2 ^ (2 * N + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp' : 2 ^ (2 * N + 2) = 2 ^ (2 * N + 1) * 2 := by
    rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, pow_succ]
  dsimp only [ambientGridStarBound]
  rw [mul_right_comm, hp, hp']
  nlinarith [Nat.zero_le (2 ^ (2 * N + 1))]

set_option maxHeartbeats 4000000 in
-- The finite integer-box bound combines coordinate inequalities with floor and ceiling.
theorem ambient_grid_faces_locally_finite (h : Real) (hh : 0 < h)
    (c : EuclideanSpace Real (Fin N)) (R : Real) :
    Set.Finite {q : (Fin N → Int) × Equiv.Perm (Fin N) |
      (convexHull Real (ambientGridSimplex h q.1 q.2 :
        Set (EuclideanSpace Real (Fin N))) ∩ Metric.closedBall c R).Nonempty} := by
  classical
  let Z : Finset (Fin N → Int) := Fintype.piFinset (fun i =>
    Finset.Icc (⌊(c i - R) / h⌋ - 1) ⌈(c i + R) / h⌉)
  apply (Z.finite_toSet.prod (Set.finite_univ :
    (Set.univ : Set (Equiv.Perm (Fin N))).Finite)).subset
  rintro ⟨z, pi⟩ ⟨x, hx, hball⟩
  refine ⟨?_, Set.mem_univ _⟩
  change z ∈ Fintype.piFinset _
  rw [Fintype.mem_piFinset]
  intro i
  have hbox : h * (z i : Real) ≤ x i ∧ x i ≤ h * ((z i : Real) + 1) := by
    apply convexHull_min (t := (EuclideanSpace.projₗ i) ⁻¹'
      Set.Icc (h * (z i : Real)) (h * ((z i : Real) + 1))) ?_
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ i)) hx
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    change h * (z i : Real) ≤
        h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) ∧
      h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) ≤
        h * ((z i : Real) + 1)
    split_ifs <;> push_cast <;> constructor <;> nlinarith
  have hd : |x i - c i| ≤ R := by
    exact (show |x i - c i| ≤ dist x c by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le x c i).trans hball
  have hl : ((⌊(c i - R) / h⌋ - 1 : Int) : Real) ≤ (z i : Real) := by
    have hf := Int.floor_le ((c i - R) / h)
    have hb : (c i - R) / h ≤ (z i : Real) + 1 :=
      (div_le_iff₀ hh).2 (by nlinarith [(abs_le.mp hd).1])
    push_cast
    linarith
  have hu : (z i : Real) ≤ (⌈(c i + R) / h⌉ : Int) := by
    have hf := Int.le_ceil ((c i + R) / h)
    have hb : (z i : Real) ≤ (c i + R) / h :=
      (le_div_iff₀ hh).2 (by nlinarith [(abs_le.mp hd).2])
    exact hb.trans hf
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

set_option maxHeartbeats 4000000 in
-- Constructing all simplices expands ordered coordinates, finite sums, and face intersections.
theorem exists_ambient_grid_complex (h : Real) (hh : 0 < h)
    (B : Nat) (hB : 0 < B) :
    ∃ K : Geometry.SimplicialComplex Real (EuclideanSpace Real (Fin N)),
      K.faces = ambientGridFaces h B ∧ Set.Finite K.faces ∧
      K.space = {x | ∀ i : Fin N, -(B : Real) * h ≤ x i ∧ x i ≤ (B : Real) * h} := by
  classical
  let E := EuclideanSpace Real (Fin N)
  have hc (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (k : Fin (N + 1)) (i : Fin N) :
      ambientGridCorner h z pi k i =
        h * ((z i : Real) + if (pi.symm i).val < k.val then 1 else 0) := by
    change h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) = _
    split_ifs <;> simp
  have hinj (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) :
      Function.Injective (ambientGridCorner h z pi) := by
    have hlt (k l : Fin (N + 1)) (hkl : k.val < l.val) :
        ambientGridCorner h z pi k ≠ ambientGridCorner h z pi l := by
      intro heq
      let i : Fin N := ⟨k.val, by omega⟩
      have hi := congrArg (fun x : E => x (pi i)) heq
      rw [hc, hc] at hi
      simp only [Equiv.symm_apply_apply, i, lt_self_iff_false, if_false,
        if_pos hkl] at hi
      nlinarith
    intro k l heq
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hkl | hkl | hkl
    · exact False.elim (hlt k l hkl heq)
    · exact hkl
    · exact False.elim (hlt l k hkl heq.symm)
  have hbox (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) (x : E)
      (hx : x ∈ convexHull Real (ambientGridSimplex h z pi : Set E)) (i : Fin N) :
      h * (z i : Real) ≤ x i ∧ x i ≤ h * ((z i : Real) + 1) := by
    apply convexHull_min (t := (EuclideanSpace.projₗ i) ⁻¹'
      Set.Icc (h * (z i : Real)) (h * ((z i : Real) + 1))) ?_
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ i)) hx
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    change h * (z i : Real) ≤ ambientGridCorner h z pi k i ∧
      ambientGridCorner h z pi k i ≤ h * ((z i : Real) + 1)
    rw [hc]
    split_ifs <;> constructor <;> linarith
  have hmean (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (w : Fin (N + 1) → Real) (hw : ∑ k, w k = 1) (i : Fin N) :
      (∑ k, w k • ambientGridCorner h z pi k) i =
        h * ((z i : Real) + ∑ k, if (pi.symm i).val < k.val then w k else 0) := by
    change (EuclideanSpace.projₗ i) (∑ k, w k • ambientGridCorner h z pi k) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    calc
      ∑ k, w k * ambientGridCorner h z pi k i =
          ∑ k, (h * (z i : Real) * w k +
            h * (if (pi.symm i).val < k.val then w k else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hc]
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]; ring
  have hweights (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (s : Finset E) (hsub : s ⊆ ambientGridSimplex h z pi) (x : E)
      (hx : x ∈ convexHull Real (s : Set E)) :
      ∃ w : Fin (N + 1) → Real, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        (∑ k, w k • ambientGridCorner h z pi k) = x ∧
        ∀ k, 0 < w k → ambientGridCorner h z pi k ∈ s := by
    obtain ⟨a, ha, ha1, hax⟩ := Finset.mem_convexHull'.mp hx
    let w k := if ambientGridCorner h z pi k ∈ s then a (ambientGridCorner h z pi k) else 0
    have hf : (ambientGridSimplex h z pi).filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv => ⟨hsub hv, hv⟩⟩
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [w]
      split_ifs with hk
      · exact ha _ hk
      · exact le_rfl
    · change ∑ k, (if ambientGridCorner h z pi k ∈ s then
        a (ambientGridCorner h z pi k) else 0) = 1
      rw [← Finset.sum_image (s := Finset.univ) (g := ambientGridCorner h z pi)
        (f := fun v : E => if v ∈ s then a v else 0) (hinj z pi).injOn,
        ← Finset.sum_filter]
      change ∑ v ∈ (ambientGridSimplex h z pi).filter (fun v => v ∈ s), a v = 1
      rw [hf]
      exact ha1
    · change (∑ k, (if ambientGridCorner h z pi k ∈ s then
        a (ambientGridCorner h z pi k) else 0) • ambientGridCorner h z pi k) = x
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_image (s := Finset.univ) (g := ambientGridCorner h z pi)
        (f := fun v : E => if v ∈ s then a v • v else 0) (hinj z pi).injOn,
        ← Finset.sum_filter]
      change (∑ v ∈ (ambientGridSimplex h z pi).filter (fun v => v ∈ s), a v • v) = x
      rw [hf]
      exact hax
    · intro k hk
      by_contra hn
      simp [w, hn] at hk
  -- A common threshold recovers vertices independently of the chosen cube.
  have hround (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (w : Fin (N + 1) → Real) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
      (x : E) (hwx : ∑ k, w k • ambientGridCorner h z pi k = x)
      (k : Fin (N + 1)) (t : Real) (ht0 : 0 < t) (ht1 : t < 1)
      (ha : (∑ l, if k < l then w l else 0) ≤ t)
      (hb : t < ∑ l, if k ≤ l then w l else 0) :
      ambientGridCorner h z pi k = ambientGridPoint h (fun i => ⌈x i / h - t⌉) := by
    ext i
    let p : Real := ∑ l, if (pi.symm i).val < l.val then w l else 0
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact hw0 l
      · exact le_rfl
    have hp1 : p ≤ 1 := by
      rw [← hw1]
      exact Finset.sum_le_sum fun l _ => by split_ifs <;> simp [hw0]
    have hxp : x i / h = (z i : Real) + p := by
      have hm := hmean z pi w hw1 i
      rw [hwx] at hm
      apply (div_eq_iff hh.ne').2
      dsimp only [p]
      nlinarith [hm]
    by_cases hik : (pi.symm i).val < k.val
    · have hpt : t < p := hb.trans_le (Finset.sum_le_sum fun l _ => by
        split_ifs <;> try exact le_rfl
        · omega
        · exact hw0 l)
      have hz : ⌈x i / h - t⌉ = z i + 1 := by
        apply Int.ceil_eq_iff.mpr
        rw [hxp]
        push_cast
        constructor <;> linarith
      change ambientGridCorner h z pi k i = h * (⌈x i / h - t⌉ : Int)
      rw [hc, if_pos hik, hz]
      push_cast
      rfl
    · have hpt : p ≤ t := (Finset.sum_le_sum fun l _ => by
        split_ifs <;> try exact le_rfl
        · omega
        · exact hw0 l).trans ha
      have hz : ⌈x i / h - t⌉ = z i := by
        apply Int.ceil_eq_iff.mpr
        rw [hxp]
        constructor <;> linarith
      change ambientGridCorner h z pi k i = h * (⌈x i / h - t⌉ : Int)
      rw [hc, if_neg hik, hz, add_zero]
  have hthreshold (w : Fin (N + 1) → Real) (hw0 : ∀ k, 0 ≤ w k)
      (hw1 : ∑ k, w k = 1) (t : Real) (ht0 : 0 < t) (ht1 : t < 1) :
      ∃ k : Fin (N + 1), 0 < w k ∧
        (∑ l, if k < l then w l else 0) ≤ t ∧ t < ∑ l, if k ≤ l then w l else 0 := by
    let Q := Finset.univ.filter (fun k : Fin (N + 1) => t < ∑ l, if k ≤ l then w l else 0)
    have hQ : Q.Nonempty := ⟨0, by simp [Q, hw1, ht1]⟩
    let k := Q.max' hQ
    have hk : k ∈ Q := Finset.max'_mem Q hQ
    have hb : t < ∑ l, if k ≤ l then w l else 0 := (Finset.mem_filter.mp hk).2
    have ha : (∑ l, if k < l then w l else 0) ≤ t := by
      by_cases hkN : k.val < N
      · let k' : Fin (N + 1) := ⟨k.val + 1, by omega⟩
        have hn : k' ∉ Q := by
          intro hq
          have hm := Finset.le_max' Q k' hq
          change k'.val ≤ k.val at hm
          dsimp [k'] at hm
          omega
        have ht : (∑ l, if k' ≤ l then w l else 0) ≤ t := by
          simpa only [Q, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hn
        convert ht using 1
        apply Finset.sum_congr rfl
        intro l _
        have he : k < l ↔ k' ≤ l := by change k.val < l.val ↔ k.val + 1 ≤ l.val; omega
        simp only [he]
      · have he : ∀ l : Fin (N + 1), ¬k < l := by intro l; change ¬k.val < l.val; omega
        simp only [he, if_false, Finset.sum_const_zero]
        exact ht0.le
    have hsplit : (∑ l, if k ≤ l then w l else 0) =
        w k + ∑ l, if k < l then w l else 0 := by
      calc
        _ = ∑ l, ((if l = k then w k else 0) + if k < l then w l else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          split_ifs <;> simp_all <;> omega
        _ = _ := by simp [Finset.sum_add_distrib]
    exact ⟨k, by linarith, ha, hb⟩
  have hinter (s t : Finset E) (hs : s ∈ ambientGridFaces h B)
      (ht : t ∈ ambientGridFaces h B) :
      convexHull Real (s : Set E) ∩ convexHull Real (t : Set E) ⊆
        convexHull Real (s ∩ t : Set E) := by
    obtain ⟨_, z, pi, _, hsub⟩ := hs
    obtain ⟨_, z', pi', _, hsub'⟩ := ht
    rintro x ⟨hxs, hxt⟩
    obtain ⟨w, hw0, hw1, hwx, hws⟩ := hweights z pi s hsub x hxs
    obtain ⟨w', hw0', hw1', hwx', hwt⟩ := hweights z' pi' t hsub' x hxt
    have hcommon (k : Fin (N + 1)) (hk : 0 < w k) :
        ambientGridCorner h z pi k ∈ (s ∩ t : Set E) := by
      let a : Real := ∑ l, if k < l then w l else 0
      let r : Real := a + w k / 2
      have ha0 : 0 ≤ a := Finset.sum_nonneg fun l _ => by
        split_ifs
        · exact hw0 l
        · exact le_rfl
      have hb1 : a + w k ≤ 1 := by
        rw [← hw1]
        calc
          a + w k = ∑ l, ((if k < l then w l else 0) + if l = k then w k else 0) := by
            simp [a, Finset.sum_add_distrib]
          _ ≤ ∑ l, w l := Finset.sum_le_sum fun l _ => by
            split_ifs <;> simp_all
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hra : a ≤ r := by dsimp [r]; linarith
      have hrb : r < ∑ l, if k ≤ l then w l else 0 := by
        have he : (∑ l, if k ≤ l then w l else 0) = a + w k := by
          calc
            _ = ∑ l, ((if k < l then w l else 0) + if l = k then w k else 0) := by
              apply Finset.sum_congr rfl
              intro l _
              split_ifs <;> simp_all <;> omega
            _ = _ := by simp [a, Finset.sum_add_distrib]
        rw [he]
        dsimp [r]
        linarith
      obtain ⟨j, hj, hja, hjb⟩ := hthreshold w' hw0' hw1' r hr0 hr1
      have he := (hround z pi w hw0 hw1 x hwx k r hr0 hr1 hra hrb).trans
        (hround z' pi' w' hw0' hw1' x hwx' j r hr0 hr1 hja hjb).symm
      exact ⟨hws k hk, he.symm ▸ hwt j hj⟩
    let I := Finset.univ.filter (fun k : Fin (N + 1) => 0 < w k)
    have hwzero (k : Fin (N + 1)) (hk : k ∉ I) : w k = 0 := by
      have hn : ¬0 < w k := by simpa [I] using hk
      exact le_antisymm (le_of_not_gt hn) (hw0 k)
    have hsum : ∑ k ∈ I, w k = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ I) fun k _ hk => hwzero k hk
    have hsumx : ∑ k ∈ I, w k • ambientGridCorner h z pi k = x := by
      rw [← hwx]
      exact Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by rw [hwzero k hk, zero_smul]
    apply mem_convexHull_of_exists_fintype (fun k : I => w k)
      (fun k : I => ambientGridCorner h z pi k) (fun k => hw0 k)
    · simpa only [Finset.univ_eq_attach, Finset.sum_attach] using hsum
    · intro k
      exact hcommon k (Finset.mem_filter.mp k.property).2
    · rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach I
        (fun k : Fin (N + 1) => w k • ambientGridCorner h z pi k)).trans hsumx
  let K : Geometry.SimplicialComplex Real E :=
    { faces := ambientGridFaces h B
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts htn
        obtain ⟨_, z, pi, hz, hsub⟩ := hs
        exact ⟨htn, z, pi, hz, hts.trans hsub⟩
      indep := by
        intro s hs
        obtain ⟨hs, z, pi, _, hsub⟩ := hs
        exact (ambient_grid_simplex_geometry h hh z pi s hs hsub).1
      inter_subset_convexHull := fun hs ht => hinter _ _ hs ht }
  refine ⟨K, rfl, ?_, ?_⟩
  · let Z := Fintype.piFinset (fun _ : Fin N => Finset.Ico (-(B : Int)) B)
    let Q : Finset (Finset E) := Z.biUnion fun z =>
      Finset.univ.biUnion fun pi : Equiv.Perm (Fin N) => (ambientGridSimplex h z pi).powerset
    apply Q.finite_toSet.subset
    rintro s ⟨_, z, pi, hz, hsub⟩
    exact Finset.mem_biUnion.mpr ⟨z, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Ico.mpr (hz i), Finset.mem_biUnion.mpr
        ⟨pi, Finset.mem_univ _, Finset.mem_powerset.mpr hsub⟩⟩
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, ⟨_, z, pi, hz, hsub⟩, hx⟩ i
      have hb := hbox z pi x (convexHull_mono hsub hx) i
      have hl : -(B : Real) ≤ (z i : Real) := by exact_mod_cast (hz i).1
      have hu : (z i : Real) + 1 ≤ (B : Real) := by
        exact_mod_cast (show z i + 1 ≤ (B : Int) from Int.add_one_le_iff.mpr (hz i).2)
      constructor <;> nlinarith
    · intro hx
      have hdiv (i : Fin N) : -(B : Real) ≤ x i / h ∧ x i / h ≤ (B : Real) := by
        constructor
        · exact (le_div_iff₀ hh).2 (by nlinarith [(hx i).1])
        · exact (div_le_iff₀ hh).2 (by nlinarith [(hx i).2])
      let z (i : Fin N) : Int := if x i / h = (B : Real) then (B : Int) - 1 else ⌊x i / h⌋
      let t (i : Fin N) : Real := x i / h - (z i : Real)
      have hz (i : Fin N) : -(B : Int) ≤ z i ∧ z i < B := by
        dsimp only [z]
        split_ifs with hi
        · constructor <;> omega
        · exact ⟨Int.le_floor.mpr (by simpa using (hdiv i).1),
            Int.floor_lt.mpr (lt_of_le_of_ne (hdiv i).2 hi)⟩
      have ht (i : Fin N) : 0 ≤ t i ∧ t i ≤ 1 := by
        dsimp only [t, z]
        split_ifs with hi
        · rw [hi]
          push_cast
          constructor <;> linarith
        · constructor
          · exact sub_nonneg.mpr (Int.floor_le _)
          · linarith [Int.lt_floor_add_one (x i / h)]
      let r (i j : Fin N) := t j < t i ∨ (t i = t j ∧ i ≤ j)
      let : IsTrans (Fin N) r := ⟨by
        intro i j k hij hjk
        dsimp only [r] at *
        rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hjk with hjk | ⟨hjk, hjk'⟩
        · exact Or.inl (hjk.trans hij)
        · exact Or.inl (hjk ▸ hij)
        · exact Or.inl (hij.symm ▸ hjk)
        · exact Or.inr ⟨hij.trans hjk, hij'.trans hjk'⟩⟩
      let : Std.Antisymm r := ⟨by
        intro i j hij hji
        dsimp only [r] at *
        rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hji with hji | ⟨hji, hji'⟩
        · linarith
        · linarith
        · linarith
        · exact le_antisymm hij' hji'⟩
      let : Std.Total r := ⟨by
        intro i j
        rcases lt_trichotomy (t i) (t j) with hij | hij | hij
        · exact Or.inr (Or.inl hij)
        · rcases le_total i j with hij' | hji'
          · exact Or.inl (Or.inr ⟨hij, hij'⟩)
          · exact Or.inr (Or.inr ⟨hij.symm, hji'⟩)
        · exact Or.inl (Or.inl hij)⟩
      let l := Finset.univ.sort r
      have hlen : l.length = N := by simp [l]
      let f (k : Fin N) : Fin N := l.get (Fin.cast hlen.symm k)
      have hf : Function.Bijective f := by
        constructor
        · intro i j hij
          have he := (Finset.sort_nodup Finset.univ r).get_inj_iff.mp hij
          exact Fin.ext (congrArg (fun q : Fin l.length => q.val) he)
        · intro i
          have hi : i ∈ l := (Finset.mem_sort r).2 (Finset.mem_univ i)
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
          exact ⟨Fin.cast hlen j, by simpa [f] using hj⟩
      let pi := Equiv.ofBijective f hf
      have hpi (i j : Fin N) (hij : i ≤ j) : t (pi j) ≤ t (pi i) := by
        rcases eq_or_lt_of_le hij with rfl | hij
        · exact le_rfl
        have hr := (Finset.pairwise_sort Finset.univ r).rel_get_of_lt
          (a := Fin.cast hlen.symm i) (b := Fin.cast hlen.symm j) hij
        exact hr.elim le_of_lt (fun h => h.1.ge)
      have htel (m : Nat) (a : Fin (m + 1) → Real) :
          (∑ k : Fin m, (a k.castSucc - a k.succ)) = a 0 - a (Fin.last m) := by
        rw [Finset.sum_sub_distrib]
        have h1 := Fin.sum_univ_succ a
        have h2 := Fin.sum_univ_castSucc a
        linarith
      have htail (m : Nat) (a : Fin (m + 1) → Real) (j : Fin m) :
          (∑ k : Fin m, if j < k then a k.castSucc - a k.succ else 0) =
            a j.succ - a (Fin.last m) := by
        let a' (k : Fin (m + 1)) := if k.val ≤ j.val then a j.succ else a k
        have he (k : Fin m) : a' k.castSucc - a' k.succ =
            if j < k then a k.castSucc - a k.succ else 0 := by
          dsimp only [a']
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases hkj : k < j
          · have hle : k.val ≤ j.val := (show k.val < j.val from hkj).le
            have hle' : k.val + 1 ≤ j.val := by change k.val < j.val at hkj; omega
            simp only [if_pos hle, if_pos hle', if_neg (not_lt_of_ge hkj.le), sub_self]
          · by_cases heq : k = j
            · subst k
              simp
            · have hlt : j < k := lt_of_le_of_ne (le_of_not_gt hkj) (Ne.symm heq)
              have hnot : ¬k.val ≤ j.val := not_le_of_gt hlt
              have hnot' : ¬k.val + 1 ≤ j.val := by change j.val < k.val at hlt; omega
              simp only [if_neg hnot, if_neg hnot', if_pos hlt]
        have hg := htel m a'
        simp only [he] at hg
        simpa [a', show ¬m ≤ j.val by omega] using hg
      let a (k : Fin (N + 2)) : Real :=
        if hk : k.val = 0 then 1 else
          if hk' : k.val ≤ N then t (pi ⟨k.val - 1, by omega⟩) else 0
      let w (k : Fin (N + 1)) : Real := a k.castSucc - a k.succ
      have ha0 : a 0 = 1 := by simp [a]
      have haN : a (Fin.last (N + 1)) = 0 := by simp [a]
      have hw0 (k : Fin (N + 1)) : 0 ≤ w k := by
        by_cases hk0 : k.val = 0
        · have he : k = 0 := Fin.ext hk0
          subst k
          by_cases hn : 0 < N
          · simpa [w, a, hn, show 1 ≤ N by omega] using sub_nonneg.mpr (ht (pi ⟨0, hn⟩)).2
          · have hN : N = 0 := by omega
            subst N
            simp [w, a]
        · by_cases hkN : k.val < N
          · have hp := hpi ⟨k.val - 1, by omega⟩ ⟨k.val, hkN⟩ (by change k.val - 1 ≤ k.val; omega)
            simpa [w, a, hk0, show k ≠ 0 from fun he => hk0 (congrArg Fin.val he),
              hkN, show k.val ≤ N by omega,
              show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ N by omega] using sub_nonneg.mpr hp
          · have he : k.val = N := by omega
            simpa [w, a, hk0, show k ≠ 0 from fun he => hk0 (congrArg Fin.val he),
              he, show N ≠ 0 by omega,
              show ¬N + 1 ≤ N by omega] using (ht (pi ⟨N - 1, by omega⟩)).1
      have hw1 : ∑ k, w k = 1 := by
        simpa only [w, ha0, haN, sub_zero] using htel (N + 1) a
      have hwt (i : Fin N) :
          (∑ k : Fin (N + 1), if (pi.symm i).val < k.val then w k else 0) = t i := by
        have he := htail (N + 1) a (pi.symm i).castSucc
        simpa [w, a, Fin.lt_def, show (pi.symm i).val + 1 ≠ 0 by omega,
          show (pi.symm i).val + 1 ≤ N by omega] using he
      have hwx : ∑ k, w k • ambientGridCorner h z pi k = x := by
        ext i
        rw [hmean z pi w hw1 i, hwt]
        dsimp only [t]
        field_simp
        ring
      refine ⟨ambientGridSimplex h z pi, ⟨?_, z, pi, hz, Finset.Subset.refl _⟩, ?_⟩
      · exact ⟨ambientGridCorner h z pi 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · exact mem_convexHull_of_exists_fintype w (ambientGridCorner h z pi) hw0 hw1
          (fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hwx

end Poincare.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.AmbientSimplicialGrid
section
/-! Source-name compatibility for the unchanged Mapher smoothing proofs. -/

namespace PoincareMT.Proofs.M02.Topology

export Poincare.Topology (ambientGridPoint ambientGridCorner ambientGridSimplex ambientGridFaces ambientGridStarBound ambient_grid_simplex_geometry ambient_grid_star_count ambient_grid_faces_locally_finite exists_ambient_grid_complex)

end PoincareMT.Proofs.M02.Topology
end

-- PoincareLib.Topology.Manifold.Smoothing.Imports.Topology.FinitePolyhedralNeighborhood
section
/-!
# Finite polyhedral neighborhoods of compact Euclidean sets

Retain the faces of a fine ambient grid that meet the compact set, together
with their subfaces. The resulting carrier contains an open neighborhood.
-/

set_option autoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PoincareMT.Proofs.M02.Topology

theorem exists_finite_polyhedral_neighborhood
    {N : Nat} {S : Set (EuclideanSpace Real (Fin N))}
    (hS : IsCompact S) (epsilon : Real) (hepsilon : 0 < epsilon) :
    ∃ K : Geometry.SimplicialComplex Real (EuclideanSpace Real (Fin N)),
      K.faces.Finite ∧ S ⊆ interior K.space ∧
      ∀ x ∈ K.space, Metric.infDist x S < epsilon := by
  classical
  let E := EuclideanSpace Real (Fin N)
  let h : Real := epsilon / (2 * (N + 1 : Real))
  have hh : 0 < h := by dsimp [h]; positivity
  have hmesh : (N + 1 : Real) * h < epsilon := by
    have hL : 0 < (N + 1 : Real) := by positivity
    have heq : (N + 1 : Real) * h = epsilon / 2 := by
      dsimp [h]
      field_simp
    rw [heq]
    linarith
  obtain ⟨R, hR, hbound⟩ := hS.isBounded.exists_pos_norm_le
  obtain ⟨B, hB⟩ := exists_nat_gt (R / h)
  have hB0 : 0 < B := by
    have hpos : (0 : Real) < B := (div_pos hR hh).trans hB
    exact_mod_cast hpos
  have hRB : R < (B : Real) * h := (div_lt_iff₀ hh).mp hB
  obtain ⟨K0, hfaces, hfinite, hspace⟩ := exists_ambient_grid_complex h hh B hB0
  have hball : Metric.ball (0 : E) ((B : Real) * h) ⊆ K0.space := by
    intro x hx
    rw [hspace]
    intro i
    have hcoord : |x i| ≤ ‖x‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have hxnorm : ‖x‖ < (B : Real) * h := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rcases abs_le.mp hcoord with ⟨hlo, hhi⟩
    constructor <;> linarith
  let good : Set (Finset E) := {t | t ∈ K0.faces ∧
    (convexHull Real (t : Set E) ∩ S).Nonempty}
  let selected : Set (Finset E) := {s | s.Nonempty ∧
    ∃ t ∈ good, s ⊆ t}
  have hselected : selected ⊆ K0.faces := by
    rintro s ⟨hs, t, ht, hst⟩
    exact K0.down_closed ht.1 hst hs
  let K : Geometry.SimplicialComplex Real E :=
    { faces := selected
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        obtain ⟨a, ha, hsa⟩ := hs.2
        exact ⟨ht, a, ha, hts.trans hsa⟩
      indep := fun hs => K0.indep (hselected hs)
      inter_subset_convexHull := fun hs ht =>
        K0.inter_subset_convexHull (hselected hs) (hselected ht) }
  have hgood (t : Finset E) (ht : t ∈ good) : t ∈ K.faces :=
    ⟨K0.nonempty_of_mem_faces ht.1, t, ht, Finset.Subset.refl t⟩
  let bad : Set (Finset E) := {t | t ∈ K0.faces ∧
    Disjoint (convexHull Real (t : Set E)) S}
  let A : Set E := ⋃ t ∈ bad, convexHull Real (t : Set E)
  have hbad : bad.Finite := hfinite.subset (fun _ ht => ht.1)
  have hA : IsClosed A := hbad.isClosed_biUnion fun t _ =>
    (t.finite_toSet.isCompact_convexHull Real).isClosed
  let V : Set E := Metric.ball 0 ((B : Real) * h) \ A
  have hV : IsOpen V := Metric.isOpen_ball.inter hA.isOpen_compl
  have hSV : S ⊆ V := by
    intro x hx
    refine ⟨?_, ?_⟩
    · exact Metric.mem_ball.mpr (by
        simpa only [dist_zero_right] using (hbound x hx).trans_lt hRB)
    · intro hxA
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hxA
      exact Set.disjoint_left.mp ht.2 hxt hx
  have hVK : V ⊆ K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp (hball hx.1)
    have htgood : t ∈ good := by
      refine ⟨ht, ?_⟩
      by_contra hn
      have htb : t ∈ bad := ⟨ht, Set.disjoint_left.mpr fun y hy hyS => hn ⟨y, hy, hyS⟩⟩
      exact hx.2 (Set.mem_iUnion₂.mpr ⟨t, htb, hxt⟩)
    exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, hgood t htgood, hxt⟩
  refine ⟨K, hfinite.subset hselected,
    hSV.trans (interior_maximal hVK hV), ?_⟩
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t, ht, hst⟩ := hs.2
  obtain ⟨y, hyt, hyS⟩ := ht.2
  have hxt : x ∈ convexHull Real (t : Set E) := convexHull_mono hst hxs
  have hdiam : Metric.diam (convexHull Real (t : Set E)) ≤ (N + 1 : Real) * h := by
    have htface := ht.1
    rw [hfaces] at htface
    obtain ⟨htnonempty, z, pi, _hz, htgrid⟩ := htface
    exact (ambient_grid_simplex_geometry h hh z pi t htnonempty htgrid).2.2.1
  exact ((Metric.infDist_le_dist_of_mem hyS).trans
    ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull Real).isBounded
      hxt hyt).trans hdiam)).trans_lt hmesh

end PoincareMT.Proofs.M02.Topology
end
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Polyhedra.PolyhedralNeighborhood
section
/-!
# Finite polyhedral neighborhoods inside an open set

Local polyhedral preparation for Hamilton 1976, Theorem 2(1), p. 69.
We use the lower M02 Euclidean grid construction, which has no smoothness
premise. See M76 derivation 06, including the separate empty-set case.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

/-- A compact Euclidean subset has a finite polyhedral neighborhood contained
in any prescribed open neighborhood. See Hamilton p. 69 and M76 derivation 06. -/
theorem exists_finite_neighborhood_subset {N : ℕ}
    {S U : Set (EuclideanSpace ℝ (Fin N))} (hS : IsCompact S)
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)),
      K.faces.Finite ∧ S ⊆ interior K.space ∧ K.space ⊆ U := by
  by_cases hne : S.Nonempty
  · obtain ⟨ε, hε, hεU⟩ := hS.exists_thickening_subset_open hU hSU
    obtain ⟨K, hKf, hSK, hKε⟩ :=
      PoincareMT.Proofs.M02.Topology.exists_finite_polyhedral_neighborhood hS ε hε
    refine ⟨K, hKf, hSK, fun x hx => hεU ?_⟩
    exact (Metric.mem_thickening_iff_infDist_lt hne).mpr (hKε x hx)
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨⊥, Set.finite_empty, ?_, ?_⟩ <;> simp [hS0, space_bot]

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Affine.AffineIndependentLocalMap
section
/-!
# Affine independence under maps injective on the relevant span

Equality of image affine combinations pulls back whenever the map
is injective on their affine span. See Cairns 1940, pp. 804--806
and M76 derivation 70.
-/

set_option autoImplicit false

open Set Affine

namespace AffineIndependent

variable {ι 𝕜 E F P Q : Type*} [Ring 𝕜] [Nontrivial 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AffineSpace E P]
  [AddCommGroup F] [Module 𝕜 F] [AffineSpace F Q]

/-- Injectivity on the span of a family suffices to preserve
affine independence. See Cairns pp. 804--806 and M76 derivation 70. -/
theorem map_of_injOn_affineSpan {p : ι → P} (hp : AffineIndependent 𝕜 p)
    (f : P →ᵃ[𝕜] Q) (hf : InjOn f (affineSpan 𝕜 (range p))) :
    AffineIndependent 𝕜 (f ∘ p) := by
  rw [affineIndependent_iff_indicator_eq_of_affineCombination_eq]
  intro s t w z hw hz he
  apply hp.indicator_eq_of_affineCombination_eq s t w z hw hz
  apply hf (affineCombination_mem_affineSpan hw p) (affineCombination_mem_affineSpan hz p)
  simpa only [Finset.map_affineCombination _ p w hw f,
    Finset.map_affineCombination _ p z hz f] using he

end AffineIndependent
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.SimplicialStar
section
/-!
# Closed stars and links in geometric simplicial complexes

The closed star of a vertex consists of the faces that can be joined to
that vertex; the link removes the vertex. These are the stars used by
Cairns 1940, Sections 4--6, pp. 800--802. See M76 derivation 16.
-/

set_option autoImplicit false

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E]

/-- The closed star contains exactly the faces that can be joined to
the specified vertex. See Cairns pp. 800--802 and M76 derivation 16. -/
def closedStar (K : SimplicialComplex 𝕜 E) (p : E) : SimplicialComplex 𝕜 E where
  faces := {s | s ∈ K.faces ∧ insert p s ∈ K.faces}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht,
      K.down_closed hs.2 (Finset.insert_subset_insert p hts) (Finset.insert_nonempty p t)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- The link contains the closed-star faces omitting its vertex.
See Cairns pp. 800--802 and M76 derivation 16. -/
def link (K : SimplicialComplex 𝕜 E) (p : E) : SimplicialComplex 𝕜 E where
  faces := {s | s ∈ K.faces ∧ p ∉ s ∧ insert p s ∈ K.faces}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun hp => hs.2.1 (hts hp),
      K.down_closed hs.2.2 (Finset.insert_subset_insert p hts) (Finset.insert_nonempty p t)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- Taking a closed star preserves finiteness. See M76 derivation 16. -/
theorem finite_closedStar_faces {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) (p : E) :
    (K.closedStar p).faces.Finite := hK.subset (fun _ hs => hs.1)

/-- Taking a link preserves finiteness. See M76 derivation 16. -/
theorem finite_link_faces {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) (p : E) :
    (K.link p).faces.Finite := hK.subset (fun _ hs => hs.1)

/-- Every link face belongs to the closed star. See M76 derivation 16. -/
theorem link_le_closedStar (K : SimplicialComplex 𝕜 E) (p : E) :
    K.link p ≤ K.closedStar p := fun _ hs => ⟨hs.1, hs.2.2⟩

end Geometry.SimplicialComplex
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.OrthogonalKernelProjection
section
/-!
# Orthogonal projectors onto surjective kernels

The kernel of a surjective operator varies continuously in the actual
orthogonal-projector coordinates of planes. The projector is computed
as `I - Q* (Q Q*)⁻¹ Q`. This is the topology calculation for Cairns
1940, Section 4, p. 800, and Lemma 5.1, p. 801; see M76 derivation 28.
-/

set_option autoImplicit false

open Set

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A surjective operator has invertible adjoint Gram operator on its
target, including when the target is zero-dimensional.
See Cairns p. 801 and M76 derivation 28. -/
theorem isInvertible_self_comp_adjoint_of_surjective (Q : E →L[ℝ] F)
    (hQ : Function.Surjective Q) : (Q.comp (adjoint Q)).IsInvertible := by
  have hker : (Q.comp (adjoint Q)).ker = ⊥ := by
    rw [ker_self_comp_adjoint, ← orthogonal_range,
      LinearMap.range_eq_top.mpr hQ, Submodule.top_orthogonal_eq_bot]
  have hinj : Function.Injective (Q.comp (adjoint Q)) := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective (Q.comp (adjoint Q)) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp (adjoint Q)) hker
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

/-- The totalized formula for a kernel projector. Its interpretation
as the orthogonal projector requires surjectivity.
See Cairns p. 801 and M76 derivation 28. -/
noncomputable def kernelProjectionFormula (Q : E →L[ℝ] F) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ((adjoint Q).comp (Q.comp (adjoint Q)).inverse).comp Q

/-- The Gram formula is the geometric orthogonal projector onto the
kernel. See Cairns pp. 800--801 and M76 derivation 28. -/
theorem starProjection_ker_eq_formula (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    Q.ker.starProjection = Q.kernelProjectionFormula := by
  have hS := Q.isInvertible_self_comp_adjoint_of_surjective hQ
  ext x
  change Q.ker.starProjection x = x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change Q (x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = 0
    have he := hS.self_apply_inverse (Q x)
    change Q ((adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = Q x at he
    rw [map_sub, he, sub_self]
  · intro w hw
    have hw' : Q w = 0 := hw
    rw [sub_sub_cancel, adjoint_inner_left, hw', inner_zero_right]

/-- The projector formula is continuous at every surjective map.
Invertibility of the Gram operator is checked before invoking smooth
operator inversion. See Cairns p. 801 and M76 derivation 28. -/
theorem continuousAt_kernelProjectionFormula (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    ContinuousAt (kernelProjectionFormula : (E →L[ℝ] F) → E →L[ℝ] E) Q := by
  have hadj : ContinuousAt (adjoint : (E →L[ℝ] F) → F →L[ℝ] E) Q :=
    adjoint.continuous.continuousAt
  have hS : ContinuousAt (fun R : E →L[ℝ] F => R.comp (adjoint R)) Q :=
    continuousAt_id.clm_comp hadj
  have hinverse : ContinuousAt (inverse : (F →L[ℝ] F) → F →L[ℝ] F)
      (Q.comp (adjoint Q)) :=
    (Q.isInvertible_self_comp_adjoint_of_surjective hQ).contDiffAt_map_inverse
      (n := 0) |>.continuousAt
  have hi : ContinuousAt (fun R : E →L[ℝ] F => (R.comp (adjoint R)).inverse) Q :=
    hinverse.comp (f := fun R : E →L[ℝ] F => R.comp (adjoint R)) hS
  exact continuousAt_const.sub ((hadj.clm_comp hi).clm_comp continuousAt_id)

/-- Kernels vary continuously on the surjective locus in orthogonal
projector coordinates. No continuity is asserted across a rank drop.
See Cairns p. 800 and M76 derivation 28. -/
theorem continuous_kernel_starProjection :
    Continuous (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) := by
  have he : (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) =
      (fun Q => Q.val.kernelProjectionFormula) :=
    funext (fun Q => Q.val.starProjection_ker_eq_formula Q.property)
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun Q =>
    (Q.val.continuousAt_kernelProjectionFormula Q.property).comp
      continuous_subtype_val.continuousAt)

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.BasisEvaluation
section
/-!
# Operator coordinates given by a finite basis

Evaluation on a finite basis identifies continuous linear maps with
their tuples of vertex values in the actual operator and product
topologies. This is the linear-coordinate calculation in Cairns 1940,
pp. 799, 801; see M76 derivation 25.
-/

set_option autoImplicit false

namespace Module.Basis

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map is continuously determined by its values
on a finite basis. See Cairns pp. 799, 801 and M76 derivation 25. -/
noncomputable def evaluationContinuousLinearEquiv (b : Basis ι 𝕜 E) :
    (E →L[𝕜] F) ≃L[𝕜] (ι → F) :=
  (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans
    (ContinuousLinearEquiv.piRing ι)

/-- The operator coordinate indexed by `i` is evaluation at `b i`.
See Cairns p. 799 and M76 derivation 25. -/
@[simp] theorem evaluationContinuousLinearEquiv_apply (b : Basis ι 𝕜 E)
    (Q : E →L[𝕜] F) (i : ι) : b.evaluationContinuousLinearEquiv Q i = Q (b i) := by
  change Q (b.equivFunL.symm (Pi.single i 1)) = Q (b i)
  congr 1
  apply b.equivFunL.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext j
  simp only [equivFunL_apply, repr_self_apply, Pi.single_apply, eq_comm]

/-- The inverse operator has exactly the prescribed basis values.
See Cairns p. 799 and M76 derivation 25. -/
@[simp] theorem evaluationContinuousLinearEquiv_symm_apply_basis (b : Basis ι 𝕜 E)
    (v : ι → F) (i : ι) : b.evaluationContinuousLinearEquiv.symm v (b i) = v i := by
  rw [← evaluationContinuousLinearEquiv_apply]
  exact congrFun (b.evaluationContinuousLinearEquiv.apply_symm_apply v) i

end Module.Basis
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.EuclideanPlaneTopology
section
/-!
# Euclidean subspaces in orthogonal-projector topology

Subspaces are topologized by their actual orthogonal projectors, the
basis-independent version of direction-cosine coordinates. This is
the plane topology of Cairns 1940, Section 4, p. 800; see M76 derivation
28. No topology is transported from normalized projection operators.
-/

set_option autoImplicit false

namespace Geometry

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear subspace, wrapped to specify its geometric plane
topology without assigning a global topology to all submodules.
See Cairns p. 800 and M76 derivation 28. -/
@[ext] structure EuclideanSubspace where
  /-- The underlying linear subspace; see Cairns p. 800. -/
  subspace : Submodule ℝ E

variable [FiniteDimensional ℝ E]

/-- The topology induced by orthogonal projectors, equivalently by
their matrices in any fixed orthonormal basis.
See Cairns p. 800 and M76 derivation 28. -/
noncomputable instance EuclideanSubspace.instTopologicalSpace :
    TopologicalSpace (EuclideanSubspace E) :=
  TopologicalSpace.induced (fun K : EuclideanSubspace E => K.subspace.starProjection)
    inferInstance

/-- The geometric projector coordinate map is continuous by the
specified plane topology. See Cairns p. 800 and M76 derivation 28. -/
theorem EuclideanSubspace.continuous_projector :
    Continuous (fun K : EuclideanSubspace E => K.subspace.starProjection) :=
  continuous_induced_dom

variable {E}

/-- A plane-valued family is continuous exactly when its orthogonal
projectors are continuous. See Cairns p. 800 and M76 derivation 28. -/
theorem EuclideanSubspace.continuous_iff_projector {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSubspace E} :
    Continuous f ↔ Continuous (fun x => (f x).subspace.starProjection) :=
  continuous_induced_rng

/-- Orthogonal projectors determine their subspaces, so the plane
coordinates are faithful. See Cairns p. 800 and M76 derivation 28. -/
theorem EuclideanSubspace.projector_injective :
    Function.Injective (fun K : EuclideanSubspace E => K.subspace.starProjection) := by
  intro K L he
  apply EuclideanSubspace.ext
  have h := congrArg (fun Q : E →L[ℝ] E => Q.range) he
  simpa only [Submodule.range_starProjection] using h

/-- The geometric plane topology is exactly convergence of all
projector matrix coordinates in any finite basis. In an orthonormal
basis these are direction-cosine coordinates.
See Cairns p. 800 and M76 derivation 28. -/
theorem EuclideanSubspace.continuous_iff_projector_coordinates
    {ι X : Type*} [Finite ι] [TopologicalSpace X] (b : Module.Basis ι ℝ E)
    {f : X → EuclideanSubspace E} :
    Continuous f ↔ ∀ i j, Continuous (fun x => b.repr ((f x).subspace.starProjection (b i)) j) := by
  classical
  let := Fintype.ofFinite ι
  rw [continuous_iff_projector]
  constructor
  · intro h i j
    exact (continuous_apply j).comp (b.equivFunL.continuous.comp (h.clm_apply continuous_const))
  · intro h
    have hvec : ∀ i, Continuous (fun x => (f x).subspace.starProjection (b i)) := by
      intro i
      have hc : Continuous (fun x => b.equivFunL ((f x).subspace.starProjection (b i))) :=
        continuous_pi (fun j => h i j)
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
        b.equivFunL.symm.continuous.comp hc
    have he : Continuous (fun x => b.evaluationContinuousLinearEquiv
        (f x).subspace.starProjection) := by
      apply continuous_pi
      intro i
      simpa only [Module.Basis.evaluationContinuousLinearEquiv_apply] using hvec i
    simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
      b.evaluationContinuousLinearEquiv.symm.continuous.comp he

end Geometry
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Simplicial.RadialSimplex
section
/-!
# Central projection of linearly independent simplices

The convex hull of linearly independent position vectors is disjoint from
the origin. Normalization identifies each finite such simplex with its
spherical image. This is the simplex calculation in Cairns 1940,
Sections 5--6, pp. 801--802. See M76 derivation 16.
-/

set_option autoImplicit false

open Set NormedSpace

section LinearExtension

variable {𝕜 E F ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] {v : ι → E}

/-- Any values on a linearly independent family extend to a linear map.
This supplies the separating functional for central projection;
see Cairns p. 802 and M76 derivation 16. -/
theorem LinearIndependent.exists_linearMap_apply_eq (hv : LinearIndependent 𝕜 v) (f : ι → F) :
    ∃ L : E →ₗ[𝕜] F, ∀ i, L (v i) = f i := by
  classical
  let b := Module.Basis.span hv
  obtain ⟨L, hL⟩ := (b.constr ℤ f).exists_extend
  refine ⟨L, fun i => ?_⟩
  have h := LinearMap.congr_fun hL (b i)
  rw [Module.Basis.constr_basis] at h
  simpa [b] using h

end LinearExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear functional constant on a set is constant on its convex hull.
See the affine-level-set argument in M76 derivation 16. -/
theorem LinearMap.eqOn_const_convexHull (L : E →ₗ[ℝ] ℝ) {s : Set E} {c : ℝ}
    (hs : ∀ x ∈ s, L x = c) : ∀ x ∈ convexHull ℝ s, L x = c :=
  convexHull_min hs ((convex_singleton c).linear_preimage L)

/-- A simplex of linearly independent position vectors lies on a linear
functional's level set at one. See Cairns p. 802 and M76 derivation 16. -/
theorem LinearIndependent.exists_eq_one_on_convexHull {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ s, L x = 1 := by
  obtain ⟨L, hL⟩ := hs.exists_linearMap_apply_eq (fun _ => (1 : ℝ))
  exact ⟨L, L.eqOn_const_convexHull (fun x hx => hL ⟨x, hx⟩)⟩

/-- The origin is outside the convex hull of linearly independent
position vectors. See Cairns p. 802 and M76 derivation 16. -/
theorem LinearIndependent.zero_notMem_convexHull {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) : (0 : E) ∉ convexHull ℝ s := by
  obtain ⟨L, hL⟩ := hs.exists_eq_one_on_convexHull
  intro hzero
  simpa using hL 0 hzero

/-- Normalization is continuous at each nonzero vector.
See the central projection in Cairns p. 802 and M76 derivation 16. -/
theorem continuousAt_normalize_of_ne_zero {x : E} (hx : x ≠ 0) :
    ContinuousAt (normalize : E → E) x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

/-- Central projection is injective on any set contained in a linear
functional's level set at one. See M76 derivation 16. -/
theorem LinearMap.injOn_normalize_of_eq_one (L : E →ₗ[ℝ] ℝ) {s : Set E}
    (hs : ∀ x ∈ s, L x = 1) : InjOn (normalize : E → E) s := by
  intro x hx y hy hxy
  have hnorm : ‖x‖ = ‖y‖ := by
    have h := congrArg L hxy
    simp only [NormedSpace.normalize, map_smul, hs x hx, hs y hy, smul_eq_mul, mul_one] at h
    exact inv_injective h
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y

/-- Central projection is injective on a simplex of linearly independent
position vectors. See Cairns p. 802 and M76 derivation 16. -/
theorem LinearIndependent.injOn_normalize_convexHull {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    InjOn (normalize : E → E) (convexHull ℝ s) := by
  obtain ⟨L, hL⟩ := hs.exists_eq_one_on_convexHull
  exact L.injOn_normalize_of_eq_one hL

/-- All points of the projected simplex lie on the unit sphere.
See Cairns p. 802 and M76 derivation 16. -/
theorem LinearIndependent.normalize_convexHull_subset_sphere {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    NormedSpace.normalize '' convexHull ℝ s ⊆ Metric.sphere (0 : E) 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_sphere, dist_zero_right]
  exact norm_normalize (fun h => hs.zero_notMem_convexHull (h ▸ hx))

/-- A finite simplex of independent position vectors is homeomorphic to
its spherical image under central projection. See Cairns p. 802 and
M76 derivation 16. -/
noncomputable def LinearIndependent.radialSimplexHomeomorph {s : Finset E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    convexHull ℝ (s : Set E) ≃ₜ NormedSpace.normalize '' convexHull ℝ (s : Set E) := by
  letI : CompactSpace (convexHull ℝ (s : Set E)) :=
    isCompact_iff_compactSpace.mp (s.finite_toSet.isCompact_convexHull ℝ)
  apply Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn _ _ hs.injOn_normalize_convexHull)
  have hc : ContinuousOn (NormedSpace.normalize : E → E) (convexHull ℝ (s : Set E)) := by
    intro x hx
    exact (continuousAt_normalize_of_ne_zero
      (fun h => hs.zero_notMem_convexHull (h ▸ hx))).continuousWithinAt
  exact hc.domRestrict.subtype_mk _

/-- The central-projection homeomorphism agrees with normalization.
See M76 derivation 16. -/
theorem LinearIndependent.radialSimplexHomeomorph_apply {s : Finset E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) (x : convexHull ℝ (s : Set E)) :
    (hs.radialSimplexHomeomorph x : E) = normalize x.val := rfl
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.Topology.ClosedConeProjectionBound
section
/-!
# Uniform lower bounds for projections on closed direction sets

On a closed positively homogeneous set in a finite-dimensional space,
avoidance of the projection kernel gives a uniform positive lower
bound. The bound persists under operator perturbation and separates
directions from kernel vectors. See Cairns 1940, pp. 799--800, and
M76 derivation 27.
-/

set_option autoImplicit false

open Set NormedSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A kernel avoiding a closed set of directions has a uniform lower
projection bound. The empty direction set and zero-dimensional source
are allowed. See Cairns p. 800 and M76 derivation 27. -/
theorem exists_pos_norm_lower_bound_on_cone [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] F) {C : Set E} (hclosed : IsClosed C)
    (hsmul : ∀ x ∈ C, ∀ r : ℝ, 0 < r → r • x ∈ C)
    (hker : ∀ x ∈ C, Q x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c * ‖x‖ ≤ ‖Q x‖ := by
  have hcompact : IsCompact (Metric.sphere (0 : E) 1 ∩ C) :=
    (isCompact_sphere (0 : E) 1).inter_right hclosed
  obtain ⟨c, hc, hb⟩ := hcompact.exists_forall_le' Q.continuous.norm.continuousOn
    (a := (0 : ℝ)) (fun x hx => by
      apply norm_pos_iff.mpr
      intro he
      have hx0 := hker x hx.2 he
      simpa [hx0] using hx.1)
  refine ⟨c, hc, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnx : normalize x ∈ Metric.sphere (0 : E) 1 ∩ C :=
    ⟨by simpa [Metric.mem_sphere] using norm_normalize hx0,
      hsmul x hx ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx0))⟩
  calc
    c * ‖x‖ = ‖x‖ * c := mul_comm _ _
    _ ≤ ‖x‖ * ‖Q (normalize x)‖ := mul_le_mul_of_nonneg_left (hb _ hnx) (norm_nonneg x)
    _ = ‖Q (‖x‖ • normalize x)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    _ = ‖Q x‖ := by rw [norm_smul_normalize]

/-- A positive projection lower bound loses at most half its value
under a sufficiently small operator perturbation.
See Cairns pp. 798--800 and M76 derivation 27. -/
theorem norm_lower_bound_of_perturbation (Q R : E →L[ℝ] F) {C : Set E} {c : ℝ}
    (hb : ∀ x ∈ C, c * ‖x‖ ≤ ‖Q x‖) (hR : ‖Q - R‖ ≤ c / 2) :
    ∀ x ∈ C, (c / 2) * ‖x‖ ≤ ‖R x‖ := by
  intro x hx
  have hdiff : ‖Q x‖ - ‖R x‖ ≤ (c / 2) * ‖x‖ :=
    (norm_sub_norm_le (Q x) (R x)).trans
      ((Q - R).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg x)))
  have h := hb x hx
  linarith

/-- The quantitative projection bound separates every direction from
every vector in the kernel. This is the distance form of the secant
angle condition; see Cairns p. 799 and M76 derivation 27. -/
theorem norm_lower_bound_le_kernel_distance (Q : E →L[ℝ] F) {C : Set E} {c : ℝ}
    (hb : ∀ x ∈ C, c * ‖x‖ ≤ ‖Q x‖) {x k : E} (hx : x ∈ C) (hk : Q k = 0) :
    c * ‖x‖ ≤ ‖Q‖ * ‖x - k‖ := by
  have he : Q (x - k) = Q x := by rw [map_sub, hk, sub_zero]
  exact (hb x hx).trans (he ▸ Q.le_opNorm (x - k))

end ContinuousLinearMap
end

-- PoincareLib.Topology.Manifold.Smoothing.Polyhedral.General.SecantTransversality
section
/-!
# Geometric secant transversality

A plane is transverse to a set when all its secants have a uniform
positive relative distance from the plane. This orthogonal-projector
form of Cairns' angle condition is independent of projection coordinates.
See Cairns 1940, pp. 799--800, and M76 derivation 30.
-/

set_option autoImplicit false

open Set

namespace Submodule

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniform positive relative distance of all secants from a plane.
The dimension of the plane is specified separately.
See Cairns pp. 799--800 and M76 derivation 30. -/
def IsSecantTransverse (K : Submodule ℝ E) (S : Set E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, ∀ y ∈ S,
    c * ‖x - y‖ ≤ ‖(x - y) - K.starProjection (x - y)‖

/-- A positive lower projection bound implies the geometric secant
condition for its kernel, including for a zero operator on a singleton.
See Cairns p. 799 and M76 derivation 30. -/
theorem isSecantTransverse_ker_of_lower_bound (Q : E →L[ℝ] F) {S : Set E}
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖Q x - Q y‖) :
    Q.ker.IsSecantTransverse S := by
  have hden : 0 < ‖Q‖ + 1 := by positivity
  refine ⟨c / (‖Q‖ + 1), div_pos hc hden, fun x hx y hy => ?_⟩
  have hk : Q (Q.ker.starProjection (x - y)) = 0 :=
    Q.ker.starProjection_apply_mem (x - y)
  have hop : ‖Q x - Q y‖ ≤ ‖Q‖ * ‖(x - y) - Q.ker.starProjection (x - y)‖ := by
    calc
      ‖Q x - Q y‖ = ‖Q ((x - y) - Q.ker.starProjection (x - y))‖ := by
        rw [map_sub, hk, map_sub, sub_zero]
      _ ≤ _ := Q.le_opNorm ((x - y) - Q.ker.starProjection (x - y))
  calc
    c / (‖Q‖ + 1) * ‖x - y‖ = (c * ‖x - y‖) / (‖Q‖ + 1) := by ring
    _ ≤ ‖(x - y) - Q.ker.starProjection (x - y)‖ := by
      apply (div_le_iff₀ hden).mpr
      have hn := norm_nonneg ((x - y) - Q.ker.starProjection (x - y))
      have hxy := hb x hx y hy
      nlinarith

/-- Geometric transversality implies injectivity of any linear map
with the specified kernel. See Cairns p. 799 and M76 derivation 30. -/
theorem IsSecantTransverse.injOn {K : Submodule ℝ E} {S : Set E}
    (hK : K.IsSecantTransverse S) (Q : E →L[ℝ] F) (hker : Q.ker = K) :
    InjOn Q S := by
  obtain ⟨c, hc, hb⟩ := hK
  intro x hx y hy he
  have hxy : x - y ∈ K := by
    rw [← hker]
    change Q (x - y) = 0
    rw [map_sub, he, sub_self]
  have h := hb x hx y hy
  rw [K.starProjection_eq_self_iff.mpr hxy, sub_self, norm_zero] at h
  have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Restricting a set preserves the uniform secant condition.
See Cairns Section 4(B), p. 800, and M76 derivation 30. -/
theorem IsSecantTransverse.mono {K : Submodule ℝ E} {S T : Set E}
    (hK : K.IsSecantTransverse T) (hST : S ⊆ T) : K.IsSecantTransverse S := by
  obtain ⟨c, hc, hb⟩ := hK
  exact ⟨c, hc, fun x hx y hy => hb x (hST hx) y (hST hy)⟩

/-- The secant condition survives a small change of the geometric
orthogonal projector. See Cairns pp. 798--800 and M76 derivation 30. -/
theorem isSecantTransverse_of_projector_dist_le {K L : Submodule ℝ E} {S : Set E}
    {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ≤ ‖(x - y) - K.starProjection (x - y)‖)
    (hKL : ‖K.starProjection - L.starProjection‖ ≤ c / 2) :
    L.IsSecantTransverse S := by
  refine ⟨c / 2, half_pos hc, fun x hx y hy => ?_⟩
  have hop := (K.starProjection - L.starProjection).le_opNorm (x - y)
  have hd := norm_sub_norm_le ((x - y) - K.starProjection (x - y))
    ((x - y) - L.starProjection (x - y))
  have he : (x - y - K.starProjection (x - y)) -
      (x - y - L.starProjection (x - y)) =
      -(K.starProjection (x - y) - L.starProjection (x - y)) := by abel
  rw [he, norm_neg] at hd
  have hmul := mul_le_mul_of_nonneg_right hKL (norm_nonneg (x - y))
  have hxy := hb x hx y hy
  change ‖K.starProjection (x - y) - L.starProjection (x - y)‖ ≤ _ at hop
  linarith

end Submodule

namespace Geometry.EuclideanSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Planes transverse to a fixed set form an open subset in geometric
projector topology. See Cairns pp. 798--800 and M76 derivation 30. -/
theorem isOpen_isSecantTransverse (S : Set E) :
    IsOpen {K : EuclideanSubspace E | K.subspace.IsSecantTransverse S} := by
  apply isOpen_iff_mem_nhds.mpr
  intro K hK
  obtain ⟨c, hc, hb⟩ := hK
  have hn := (continuous_projector E).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds K.subspace.starProjection (half_pos hc))
  apply Filter.mem_of_superset hn
  intro L hL
  apply Submodule.isSecantTransverse_of_projector_dist_le hc hb
  exact (by simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    using hL : ‖K.subspace.starProjection - L.subspace.starProjection‖ < c / 2).le

end Geometry.EuclideanSubspace
end
