import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Order.Minimal
import Mathlib.Order.WellQuasiOrder

/-!
# Enumerating the minimal nonzero nonnegative solutions of a homogeneous integer system

Rows are imposed one at a time, starting with the coordinate vectors. For the new row,
extend a partial sum by an old generator of opposite sign. If the largest absolute
row value of an old generator is B, all partial sums lie in the integer interval
[-B,B]. A minimal solution cannot repeat a partial sum after its first step.

The row-by-row approach is related to Burton, “Enumerating fundamental normal
surfaces”, §4, https://arxiv.org/abs/1111.7055. The distinct partial sums argument
was informed by the two AFTD entries
https://rainwangphy.github.io/aftd-platform/d/integer_interval_atom_card_le/ and
https://rainwangphy.github.io/aftd-platform/d/integer_zero_free_partial_sums/.
Here the induction tracks partial vectors and unused row values directly.
-/

namespace HKFinite

variable {ι : Type} [Fintype ι]
variable {A : List (ι → ℤ)} {x y : ι → ℕ} {r : ι → ℤ}

/-- The integral value of a matching row on a nonnegative coordinate vector. -/
def row (r : ι → ℤ) (x : ι → ℕ) : ℤ := ∑ i, r i * (x i : ℤ)

/-- Every matching equation holds. -/
def solves (A : List (ι → ℤ)) (x : ι → ℕ) : Prop :=
  ∀ r ∈ A, ∑ i, r i * (x i : ℤ) = 0

instance decidableSolves (A : List (ι → ℤ)) (x : ι → ℕ) : Decidable (solves A x) := by
  unfold solves
  infer_instance

/-- Minimality uses the coordinatewise order. Compatibility is a separate test. -/
def fundamental (A : List (ι → ℤ)) (x : ι → ℕ) : Prop :=
  solves A x ∧ x ≠ 0 ∧ ∀ y, solves A y → y ≤ x → y ≠ 0 → y = x

@[simp] theorem row_zero (r : ι → ℤ) : row r 0 = 0 := by
  simp [row]

theorem row_add (r : ι → ℤ) (x y : ι → ℕ) : row r (x + y) = row r x + row r y := by
  simp [row, mul_add, Finset.sum_add_distrib]

@[simp] theorem solves_zero (A : List (ι → ℤ)) : solves A 0 := fun _ _ => row_zero _

@[simp] theorem solves_cons : solves (r :: A) x ↔ row r x = 0 ∧ solves A x := by
  simp [solves, row]

theorem solves.add (hx : solves A x) (hy : solves A y) : solves A (x + y) := by
  intro r hr
  change row r (x + y) = 0
  rw [row_add, show row r x = 0 from hx r hr, show row r y = 0 from hy r hr, add_zero]

theorem solves.right (hx : solves A x) (hxy : solves A (x + y)) : solves A y := by
  intro r hr
  have h : row r (x + y) = 0 := hxy r hr
  rw [row_add, show row r x = 0 from hx r hr, zero_add] at h
  exact h

theorem exists_fundamental_le (hx : solves A x) (hx0 : x ≠ 0) :
    ∃ y ≤ x, fundamental A y := by
  obtain ⟨y, hyx, hy, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun y => solves A y ∧ y ≠ 0) x ⟨hx, hx0⟩
  exact ⟨y, hyx, hy.1, hy.2, fun _ hs hl hn => le_antisymm hl (hm ⟨hs, hn⟩ hl)⟩

/-- This is Haken's additive characterization of a fundamental solution.
The order formulation above avoids an unbounded search for decompositions. -/
theorem fundamental_iff_indecomposable :
    fundamental A x ↔ solves A x ∧ x ≠ 0 ∧
      ∀ u v, solves A u → solves A v → u + v = x → u = 0 ∨ v = 0 := by
  constructor
  · intro hx
    refine ⟨hx.1, hx.2.1, ?_⟩
    rintro u v hu _ rfl
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    have he := hx.2.2 u hu le_self_add hu0
    exact Or.inr (add_left_cancel (he.symm.trans (add_zero u).symm))
  · rintro ⟨hx, hx0, hind⟩
    refine ⟨hx, hx0, ?_⟩
    intro y hy hyx hy0
    obtain ⟨z, rfl⟩ := exists_add_of_le hyx
    have hz := (hind y z hy (hy.right hx) rfl).resolve_left hy0
    rw [hz, add_zero]

/-- A positive residual must be followed by a negative summand and conversely.
At the initial residual zero any first summand is allowed. -/
private def toward (a b : ℤ) : Prop := (0 < a → b < 0) ∧ (a < 0 → 0 < b)

private instance (a b : ℤ) : Decidable (toward a b) := by
  unfold toward
  infer_instance

/-- Minimize among the summands moving in the required direction. In any
decomposition of such a summand, at least one part has the required sign. -/
private theorem find_step {a : ℤ} (hx : solves A x) (hx0 : x ≠ 0)
    (hd : toward a (row r x)) :
    ∃ z ≤ x, fundamental A z ∧ toward a (row r z) := by
  obtain ⟨z, hzx, ⟨hz, hz0, hdir⟩, hm⟩ := exists_minimal_le_of_wellFoundedLT
    (fun z => solves A z ∧ z ≠ 0 ∧ toward a (row r z)) x ⟨hx, hx0, hd⟩
  refine ⟨z, hzx, ⟨hz, hz0, ?_⟩, hdir⟩
  intro u hu huz hu0
  by_cases h : toward a (row r u)
  · exact le_antisymm huz (hm ⟨hu, hu0, h⟩ huz)
  obtain ⟨v, rfl⟩ := exists_add_of_le huz
  rw [row_add] at hdir
  have hvdir : toward a (row r v) := by
    unfold toward at *
    omega
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, row_zero, add_zero] at hdir
    exact h hdir
  have hle : u + v ≤ v := hm ⟨hu.right hz, hv0, hvdir⟩ le_add_self
  exact False.elim ((pos_of_ne_zero hu0).not_ge (add_le_iff_nonpos_left.mp hle))

/-- Two strictly nested nonempty partial solutions cannot take the same value
on the new row. Their difference would be a proper solution of the full system. -/
private theorem distinct_rows {u v : ι → ℕ} (hx : fundamental (r :: A) x)
    (hu : solves A u) (hv : solves A v) (hu0 : u ≠ 0) (huv : u < v) (hvx : v ≤ x) :
    row r u ≠ row r v := by
  intro he
  obtain ⟨w, rfl⟩ := exists_add_of_le huv.le
  have hw0 : w ≠ 0 := by
    intro hw
    rw [hw, add_zero] at huv
    exact (lt_irrefl _) huv
  rw [row_add] at he
  have hw : solves (r :: A) w := solves_cons.mpr ⟨by omega, hu.right hv⟩
  have hwx := hx.2.2 w hw (le_add_self.trans hvx) hw0
  rw [← hwx] at hvx
  exact (pos_of_ne_zero hu0).not_ge (add_le_iff_nonpos_left.mp hvx)

/-- From each unfinished partial solution try all old generators of the required sign. -/
private def advance (S : Finset (ι → ℕ)) (r : ι → ℤ) (P : Finset (ι → ℕ)) :
    Finset (ι → ℕ) :=
  P.biUnion fun y =>
    let a := row r y
    if a = 0 ∧ y ≠ 0 then ∅
    else (S.filter fun z => toward a (row r z)).image (y + ·)

/-- Breadth-first search, with repeated vectors merged at each depth. -/
private def walk (S : Finset (ι → ℕ)) (r : ι → ℤ) : ℕ → Finset (ι → ℕ) → Finset (ι → ℕ)
  | 0, P => P
  | k + 1, P => if P = ∅ then ∅ else P ∪ walk S r k (advance S r P)

variable {S P : Finset (ι → ℕ)} {B : ℕ}

/-- A proper prefix of a minimal solution always has an allowed extension
inside that solution, with residual still in the prescribed interval. -/
private theorem extend_inside
    (hx : fundamental (r :: A) x)
    (hS : ∀ z, fundamental A z → z ∈ S)
    (hB : ∀ z ∈ S, (row r z).natAbs ≤ B)
    (hy : solves A y) (hp : y ∈ P) (hyx : y < x) (hb : (row r y).natAbs ≤ B) :
    ∃ v ∈ advance S r P, solves A v ∧ y < v ∧ v ≤ x ∧ (row r v).natAbs ≤ B := by
  obtain ⟨hr, hs⟩ := solves_cons.mp hx.1
  have hactive : ¬(row r y = 0 ∧ y ≠ 0) := by
    rintro ⟨h0, hn⟩
    exact hyx.ne (hx.2.2 y (solves_cons.mpr ⟨h0, hy⟩) hyx.le hn)
  obtain ⟨d, hxd⟩ := exists_add_of_le hyx.le
  have hd : solves A d := hy.right (hxd ▸ hs)
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hxd
    exact hyx.ne hxd.symm
  rw [hxd, row_add] at hr
  have hdir : toward (row r y) (row r d) := by
    unfold toward
    omega
  obtain ⟨z, hzd, hz, hgo⟩ := find_step hd hd0 hdir
  have hzS := hS z hz
  refine ⟨y + z, ?_, hy.add hz.1, lt_add_of_pos_right y (pos_of_ne_zero hz.2.1), ?_, ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨y, hp, ?_⟩
    dsimp only
    rw [ite_eq_right hactive]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzS, hgo⟩, rfl⟩
  · rw [hxd]
    exact add_le_add_right hzd y
  · have hzB := hB z hzS
    rw [row_add]
    unfold toward at hgo
    omega

/-- The finite set U contains all row values still attainable by proper
extensions inside x. Each step removes one value that cannot occur again. -/
private theorem walk_complete
    (hx : fundamental (r :: A) x)
    (hS : ∀ z, fundamental A z → z ∈ S)
    (hB : ∀ z ∈ S, (row r z).natAbs ≤ B)
    (k : ℕ) (U : Finset ℤ)
    (hy : solves A y) (hp : y ∈ P) (hyx : y ≤ x) (hb : (row r y).natAbs ≤ B)
    (hu : ∀ v, solves A v → y < v → v ≤ x → (row r v).natAbs ≤ B → row r v ∈ U)
    (hk : U.card ≤ k) : x ∈ walk S r k P := by
  induction k generalizing y P U with
  | zero =>
    rw [walk]
    rcases hyx.eq_or_lt with he | hlt
    · exact he ▸ hp
    obtain ⟨hr, hs⟩ := solves_cons.mp hx.1
    have hm := hu x hs hlt le_rfl (by simp [hr])
    have hpos := Finset.card_pos.mpr ⟨_, hm⟩
    omega
  | succ k ih =>
    have hn : P ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨_, hp⟩
    rw [walk, ite_eq_right hn, Finset.mem_union]
    rcases hyx.eq_or_lt with he | hlt
    · exact Or.inl (he ▸ hp)
    obtain ⟨v, hmem, hv, hyv, hvx, hvB⟩ := extend_inside hx hS hB hy hp hlt hb
    have hv0 := (lt_of_le_of_lt zero_le hyv).ne'
    have hcard := Finset.card_erase_add_one (hu v hv hyv hvx hvB)
    refine Or.inr (ih (U.erase (row r v)) hv hmem hvx hvB ?_ (by omega))
    intro w hw hvw hwx hwB
    exact Finset.mem_erase.mpr ⟨(distinct_rows hx hv hw hv0 hvw hwx).symm,
      hu w hw (hyv.trans hvw) hwx hwB⟩

/-- Finite candidates for the next row, with a computable search depth. -/
private def candidates (S : Finset (ι → ℕ)) (r : ι → ℤ) : Finset (ι → ℕ) :=
  let B := S.sup fun z => (row r z).natAbs
  walk S r (2 * B + 1) {0}

private theorem mem_candidates (hS : ∀ z, fundamental A z → z ∈ S)
    (hx : fundamental (r :: A) x) : x ∈ candidates S r := by
  let B := S.sup fun z => (row r z).natAbs
  have hB : ∀ z ∈ S, (row r z).natAbs ≤ B :=
    fun _ hz => Finset.le_sup (f := fun z => (row r z).natAbs) hz
  refine walk_complete hx hS hB (2 * B + 1) (Finset.Icc (-(B : ℤ)) B)
    (solves_zero A) (Finset.mem_singleton_self _) zero_le (by simp) ?_ ?_
  · intro v _ _ _ hv
    rw [Finset.mem_Icc]
    omega
  · rw [Int.card_Icc]
    omega

/-- Discard zero, unfinished sums and nonminimal solutions. Comparing only with
the other candidates suffices once the complete set of minimal vectors is covered. -/
private def thin (A : List (ι → ℤ)) (C : Finset (ι → ℕ)) : Finset (ι → ℕ) :=
  let D := C.filter fun x => solves A x ∧ x ≠ 0
  D.filter fun x => ∀ y ∈ D, y ≤ x → y = x

private theorem mem_thin {C : Finset (ι → ℕ)} (hc : ∀ y, fundamental A y → y ∈ C) :
    x ∈ thin A C ↔ fundamental A x := by
  unfold thin
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hm, hmin⟩
    obtain ⟨_, hx, hx0⟩ := Finset.mem_filter.mp hm
    refine ⟨hx, hx0, ?_⟩
    intro y hy hyx hy0
    obtain ⟨z, hzy, hz⟩ := exists_fundamental_le hy hy0
    have he := hmin z (Finset.mem_filter.mpr ⟨hc z hz, hz.1, hz.2.1⟩) (hzy.trans hyx)
    exact le_antisymm hyx (he ▸ hzy)
  · intro hx
    refine ⟨Finset.mem_filter.mpr ⟨hc x hx, hx.1, hx.2.1⟩, ?_⟩
    intro y hy hyx
    obtain ⟨_, hs, hn⟩ := Finset.mem_filter.mp hy
    exact hx.2.2 y hs hyx hn

variable [DecidableEq ι]

private def units (ι : Type) [Fintype ι] [DecidableEq ι] : Finset (ι → ℕ) :=
  Finset.univ.image fun i j => if j = i then 1 else 0

private theorem mem_units (hx : fundamental [] x) : x ∈ units ι := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra h
    exact hx.2.1 (funext fun i => by simpa using not_not.mp (not_exists.mp h i))
  obtain ⟨i, hi⟩ := hex
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
  apply hx.2.2
  · simp [solves]
  · intro j
    by_cases hj : j = i
    · subst j
      simpa using Nat.one_le_iff_ne_zero.mpr hi
    · simp [hj]
  · intro he
    have := congrFun he i
    simp at this

/-- Exact executable enumeration of minimal nonzero solutions. No external
bound, rational polyhedral solver or finiteness oracle is required. -/
def basis : List (ι → ℤ) → Finset (ι → ℕ)
  | [] => thin [] (units ι)
  | r :: A => thin (r :: A) (candidates (basis A) r)

@[simp] theorem mem_basis : x ∈ basis A ↔ fundamental A x := by
  induction A generalizing x with
  | nil =>
    rw [basis]
    exact mem_thin (fun _ => mem_units)
  | cons r A ih =>
    rw [basis]
    exact mem_thin (fun _ => mem_candidates (fun _ hz => ih.mpr hz))

/-- The enumerated vectors generate precisely the nonnegative solutions.
A list permits repeated generators and the empty list represents zero. -/
theorem solves_iff_sum_basis :
    solves A x ↔ ∃ L : List (ι → ℕ), (∀ z ∈ L, z ∈ basis A) ∧ L.sum = x := by
  constructor
  · intro hx
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      by_cases hx0 : x = 0
      · exact ⟨[], by simp, by simp [hx0]⟩
      obtain ⟨y, hyx, hy⟩ := exists_fundamental_le hx hx0
      obtain ⟨z, rfl⟩ := exists_add_of_le hyx
      have hlt : z < y + z := lt_of_le_not_ge le_add_self
        (fun h => (pos_of_ne_zero hy.2.1).not_ge (add_le_iff_nonpos_left.mp h))
      obtain ⟨L, hL, he⟩ := ih z hlt (hy.1.right hx)
      refine ⟨y :: L, ?_, by simp [he]⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hm
      · exact mem_basis.mpr hy
      · exact hL u hm
  · rintro ⟨L, hL, rfl⟩
    induction L with
    | nil => exact solves_zero A
    | cons y L ih =>
      have hy := (mem_basis.mp (hL y List.mem_cons_self)).1
      rw [List.sum_cons]
      exact hy.add (ih (fun z hz => hL z (List.mem_cons_of_mem _ hz)))

end HKFinite
