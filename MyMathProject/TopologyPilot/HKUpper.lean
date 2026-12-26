import MyMathProject.TopologyPilot.HKBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int

/-!
# Sufficient certificates of rejection for the unmarked normal search

An upper bound on twice Euler can use a superset of the representative
edges and a subset of free faces. Integer combinations of the matching
rows certify all the coordinate inequalities. The search for multipliers
is external; neither floating-point nor an oracle appears in the proof.
-/
namespace HKUpper
open HKSearch HKTile HKBoundary
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

def less (P : Triangulation t) (e : Edge t) : Prop :=
  ∃ f, SameEdge P e f ∧ edgeNumber f < edgeNumber e

def Walk (P : Triangulation t) (limit : ℕ) (e : Edge t) : List (Edge t) → Bool
  | [] => decide (edgeNumber e < limit)
  | f :: l => decide (adjacent P e f) && Walk P limit f l

theorem walk (limit : ℕ) (e : Edge t) (l : List (Edge t)) (h : Walk P limit e l) :
    ∃ f, SameEdge P e f ∧ edgeNumber f < limit := by
  induction l generalizing e with
  | nil =>
    exact ⟨e,.refl _,of_decide_eq_true h⟩
  | cons f l ih =>
    simp only [Walk,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨z,hz,k⟩ := ih f h.2
    exact ⟨z,.trans _ _ _ (.rel _ _ h.1) hz,k⟩

theorem cover {R : Finset (Edge t)}
    (h : ∀ e, e ∈ R ∨ less P e) : edgeReps P ⊆ R := by
  intro e he
  rcases h e with h | ⟨f,k,l⟩
  · exact h
  · exact (l.not_ge ((Finset.mem_filter.mp he).2 f ((mem_edgeClass_iff P e f).mpr k))).elim

def upper (R : Finset (Edge t)) (D : Finset (Face t)) (c : Coord t) : ℤ :=
  2 * ((∑ e ∈ R, edgeCoeff e c : ℕ) : ℤ) - triangleCoeff t c - 2 * (quadCoeff t c : ℤ) -
    ((∑ f ∈ D, ∑ v, arcCoeff f v c : ℕ) : ℤ)

theorem upper_valid {R : Finset (Edge t)} {D : Finset (Face t)}
    (h : edgeReps P ⊆ R) (k : D ⊆ boundaryFaces P) (c : Coord t) :
    eulerCoeff P c ≤ upper R D c := by
  have h₁ := Finset.sum_le_sum_of_subset h (f:=fun e => edgeCoeff e c)
  have h₂ := Finset.sum_le_sum_of_subset k (f:=fun f => ∑ v, arcCoeff f v c)
  unfold upper eulerCoeff vertexCoeff boundaryCoeff
  omega

abbrev Row (t : ℕ) := Coord t → ℤ

def combine (c : Coord t) : List (Row t) → List ℤ → ℤ
  | f::l, a::b => a * f c + combine c l b
  | _, _ => 0

theorem combine_zero (hm : Matches P x) (l : List (Row t)) (hl : l ⊆ rows P)
    (b : List ℤ) : (∑ c, combine c l b * (x c : ℤ)) = 0 := by
  induction l generalizing b with
  | nil => simp [combine]
  | cons f l ih =>
    cases b with
    | nil => simp [combine]
    | cons a b =>
      simp only [combine,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
      rw [(rows_iff P x).mpr hm f (hl (List.mem_cons_self ..)),mul_zero,zero_add]
      exact ih (fun _ h => hl (List.mem_cons_of_mem _ h)) b

def Verifies (P : Triangulation t) (U : Row t) (j : Coord t)
    (d : ℤ) (w : List ℤ) : Prop :=
  0 < d ∧ ∀ c, c = j ∨ d * U c ≤ combine c (rows P) w

instance (P : Triangulation t) (U : Row t) (j : Coord t) (d : ℤ) (w : List ℤ) :
    Decidable (Verifies P U j d w) := by unfold Verifies; infer_instance

theorem pos_entry (hm : Matches P x) (hpos : 0 < cellEuler P x)
    {U : Row t} (hu : eulerCoeff P ≤ U) {j : Coord t} {d : ℤ} {w : List ℤ}
    (hw : Verifies P U j d w) : 0 < x j := by
  by_contra! hz
  have h : (∑ c, d * (eulerCoeff P c * (x c : ℤ))) ≤
      ∑ c, combine c (rows P) w * (x c : ℤ) := by
    refine Finset.sum_le_sum fun c _ => ?_
    rcases hw.2 c with rfl | h
    · simp [Nat.eq_zero_of_le_zero hz]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hu c) hw.1.le).trans h) (Int.natCast_nonneg _)
  rw [combine_zero hm _ (List.Subset.refl _) w, ← Finset.mul_sum,dot_euler_eq_twice hm] at h
  exact h.not_gt (mul_pos hw.1 (mul_pos (by decide) hpos))

theorem all_triangles {U : Row t} (hu : eulerCoeff P ≤ U)
    (hs : ∀ j : Coord t, j.2.val < 4 → ∃ d w, Verifies P U j d w)
    (hm : Matches P x) (hpos : 0 < cellEuler P x) : triangleCoeff t ≤ x := by
  intro j
  unfold triangleCoeff
  split
  · rename_i h
    obtain ⟨d,w,hv⟩ := hs j h
    exact pos_entry hm hpos hu hv
  · exact Nat.zero_le _

theorem reject {U : Row t} (hu : eulerCoeff P ≤ U)
    (hs : ∀ j : Coord t, j.2.val < 4 → ∃ d w, Verifies P U j d w)
    (hm : Matches P (triangleCoeff t)) (hn : triangleCoeff t ≠ 0)
    (hb : Coboundary P (triangleCoeff t)) : HKBoundary.recognize P = false := by
  rw [HKBoundary.reject_iff]
  rintro x ⟨hx,_,hχ,hnc⟩
  have hle := all_triangles hu hs hx.1.1 (by rw [hχ]; decide)
  have eq := (basic_iff.mp hx).1.2.2 _ ((rows_iff _ _).mpr hm) hle hn
  exact hnc (eq ▸ hb)

end HKUpper