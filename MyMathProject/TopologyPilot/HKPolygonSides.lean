import MyMathProject.TopologyPilot.HKPolygon
import MyMathProject.TopologyPilot.HKPolygonFold

/-!
# Marked sides and their topological quotient

A dart whose Boolean direction is true traverses the edge in the preferred
direction. Occurrences of the same label are identified at equal values of
the preferred edge coordinate, including endpoints.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E F : Type} [DecidableEq E]

def read (b : Bool) (t : unitInterval) : ℝ :=
  if b then (t : ℝ) else 1 - (t : ℝ)

theorem read_bounds (b : Bool) (t : unitInterval) : 0 ≤ read b t ∧ read b t ≤ 1 := by
  cases b <;> simp only [read, Bool.false_eq_true, ↓reduceIte]
  · constructor <;> linarith [t.2.1, t.2.2]
  · exact t.2

omit [DecidableEq E] in
theorem read_flip (d : Dart E) (t : unitInterval) :
    read (flip d).2 t = 1 - read d.2 t := by
  rcases d with ⟨d, b⟩
  cases b <;> simp [read, flip]

/-- All occurrences of one labelled side at one fixed coordinate. The
parameter k records the offset when processing part of a longer word. -/
def points (n : ℝ) (e : E) (t : unitInterval) : ℝ → List (Dart E) → Set Disk
  | _, [] => ∅
  | k, d :: w =>
    (if d.1 = e then {mark n (k + read d.2 t)} else ∅) ∪ points n e t (k + 1) w

def sides (w : List (Dart E)) (e : E) (t : unitInterval) : Set Disk :=
  points w.length e t 0 w

/-- Single-disk gluing, with no extra identifications between vertices. -/
def Glue (w : List (Dart E)) (x y : Disk) : Prop :=
  ∃ e t, x ∈ sides w e t ∧ y ∈ sides w e t

abbrev Space (w : List (Dart E)) := Quot (Glue w)

/-- The same construction for a family indexed by faces. The face set is
discrete when the topology of the quotient is used. -/
def Gluing (W : F → List (Dart E)) (x y : F × Disk) : Prop :=
  ∃ e t, x.2 ∈ sides (W x.1) e t ∧ y.2 ∈ sides (W y.1) e t

abbrev Realization (W : F → List (Dart E)) := Quot (Gluing W)

variable {w p q : List (Dart E)} {e : E} {t : unitInterval} {x : Disk} {n k : ℝ}

theorem mem_points :
    x ∈ points n e t k w ↔ ∃ j : ℕ, ∃ hj : j < w.length, w[j].1 = e ∧
      x = mark n (k + (j : ℝ) + read w[j].2 t) := by
  induction w generalizing k with
  | nil => simp [points]
  | cons d w ih =>
    rw [points, Set.mem_union, ih]
    constructor
    · rintro (hd | ⟨j, hj, hm, hx⟩)
      · split at hd
        next he =>
          exact ⟨0, by simp, he, by simpa using hd⟩
        next => exact False.elim hd
      · refine ⟨j + 1, by simpa using hj, hm, ?_⟩
        simp only [List.getElem_cons_succ, Nat.cast_add, Nat.cast_one, hx]
        congr 1
        ring
    · rintro ⟨j, hj, hm, hx⟩
      cases j with
      | zero =>
        left
        have hde : d.1 = e := hm
        simpa [hde] using hx
      | succ j =>
        right
        refine ⟨j, by simpa using hj, hm, ?_⟩
        simp only [List.getElem_cons_succ, Nat.cast_succ] at hx
        rw [hx]
        congr 1
        ring

theorem mem_sides :
    x ∈ sides w e t ↔ ∃ j : ℕ, ∃ hj : j < w.length, w[j].1 = e ∧
      x = mark w.length (j + read w[j].2 t) := by
  simp only [sides, mem_points, zero_add]

theorem points_append (n : ℝ) (e : E) (t : unitInterval) (k : ℝ)
    (p q : List (Dart E)) :
    points n e t k (p ++ q) = points n e t k p ∪ points n e t (k + p.length) q := by
  induction p generalizing k with
  | nil => simp [points]
  | cons d p ih =>
    simp only [List.cons_append, points, ih, List.length_cons, Nat.cast_succ, Set.union_assoc]
    rw [show k + 1 + (p.length : ℝ) = k + (p.length + 1 : ℝ) by ring]

theorem points_empty (h : e ∉ labels w) (n k : ℝ) (t : unitInterval) :
    points n e t k w = ∅ := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih =>
    rw [labels_cons, List.mem_cons, not_or] at h
    simp [points, Ne.symm h.1, ih h.2]

theorem points_subsingleton (h : (labels w).Nodup) (n k : ℝ) (e : E) (t : unitInterval) :
    (points n e t k w).Subsingleton := by
  induction w generalizing k with
  | nil => exact Set.subsingleton_empty
  | cons d w ih =>
    rw [labels_cons, List.nodup_cons] at h
    by_cases he : d.1 = e
    · subst e
      simp [points, points_empty h.1]
    · simpa [points, he] using ih h.2 (k + 1)

/-- It suffices to specify the geometric map on the marked boundary interval. -/
theorem image_points {m j : ℝ} {G : Disk → Disk}
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ w.length → G (mark n (k + b)) = mark m (j + b))
    (e : E) (t : unitInterval) :
    G '' points n e t k w = points m e t j w := by
  induction w generalizing k j with
  | nil => simp [points]
  | cons d w ih =>
    rw [List.length_cons, Nat.cast_succ] at h
    have hs : ∀ b : ℝ, 0 ≤ b → b ≤ w.length →
        G (mark n (k + 1 + b)) = mark m (j + 1 + b) := by
      intro b hb hb'
      rw [add_assoc, h (1 + b) (by linarith) (by linarith), add_assoc]
    obtain ⟨hu, hv⟩ := read_bounds d.2 t
    have hh := h (read d.2 t) hu (by linarith [Nat.cast_nonneg (α := ℝ) w.length])
    rw [points, points, Set.image_union, ih hs]
    by_cases he : d.1 = e <;> simp [he, hh]

end HKPolygon
