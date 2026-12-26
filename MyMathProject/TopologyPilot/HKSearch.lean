import MyMathProject.TopologyPilot.HKFinite
import MyMathProject.TopologyPilot.HKTile

/-!
# Haken's finite search on a compact triangulated exterior

Input: a face pairing and a marked meridional walk, specified by local
edge occurrences. The code is total for *every* such finite input.
Topology, including whether the marking is correct, is addressed separately.

See Hass–Lagarias–Pippenger, §8 (https://arxiv.org/abs/math/9807016).
We compute a Hilbert basis instead of searching a box. The Euler test counts
boundary arcs once, not half, as in Luo–Tillmann, §2.6.
-/

namespace HKSearch
open HKTile HKFinite

abbrev Vec (t : ℕ) := Coord t → ℕ
variable {t : ℕ} {P : Triangulation t} {x y z : Vec t}

/-- Nonempty admissible normal coordinates. -/
def Admissible (P : Triangulation t) (x : Vec t) : Prop :=
  Matches P x ∧ compatible x ∧ x ≠ 0

/-- A compatible, nonzero solution that cannot be split as two such solutions. -/
def Basic (P : Triangulation t) (x : Vec t) : Prop :=
  Admissible P x ∧ ¬ ∃ u v, Admissible P u ∧ Admissible P v ∧ u + v = x

theorem compat_mono (hc : compatible x) (h : y ≤ x) : compatible y := by
  intro i j k hj hk hy hz
  apply hc i j k hj hk
  · exact fun a => hy (Nat.eq_zero_of_le_zero ((h (i,j)).trans a.le))
  · exact fun a => hz (Nat.eq_zero_of_le_zero ((h (i,k)).trans a.le))

theorem basic_iff :
    Basic P x ↔ fundamental (rows P) x ∧ compatible x := by
  rw [fundamental_iff_indecomposable]
  constructor
  · rintro ⟨⟨hm,hc,hn⟩,hi⟩
    refine ⟨⟨(rows_iff P x).mpr hm,hn,?_⟩,hc⟩
    intro u v hu hv h
    subst x
    by_cases h0 : u = 0
    · exact Or.inl h0
    by_cases h1 : v = 0
    · exact Or.inr h1
    exact (hi ⟨u, v, ⟨(rows_iff P u).mp hu, compat_mono hc le_self_add, h0⟩,
      ⟨(rows_iff P v).mp hv, compat_mono hc le_add_self, h1⟩, rfl⟩).elim
  · rintro ⟨⟨hm,hn,hi⟩,hc⟩
    refine ⟨⟨(rows_iff P x).mp hm,hc,hn⟩, ?_⟩
    rintro ⟨u,v,hu,hv,h⟩
    exact (hi u v ((rows_iff P u).mpr hu.1) ((rows_iff P v).mpr hv.1) h).elim
      hu.2.2 hv.2.2

/-- All basic vectors, including ones with empty boundary. -/
def basics (P : Triangulation t) : Finset (Vec t) :=
  (basis (rows P)).filter compatible

@[simp] theorem mem_basics : x ∈ basics P ↔ Basic P x := by
  rw [basics, Finset.mem_filter, mem_basis, basic_iff]

theorem Admissible.hasBasic (h : Admissible P x) :
    ∃ y ≤ x, Basic P y := by
  obtain ⟨v, hv, hf⟩ := exists_fundamental_le ((rows_iff P x).mpr h.1) h.2.2
  exact ⟨v,hv,basic_iff.mpr ⟨hf,compat_mono h.2.1 hv⟩⟩

theorem Admissible.euler_add (hu : Admissible P y) (hv : Admissible P z)
    (hx : Admissible P (y + z)) :
    cellEuler P (y + z) = cellEuler P y + cellEuler P z := by
  have ha := dot_euler_eq_twice hu.1
  have hb := dot_euler_eq_twice hv.1
  have hc := dot_euler_eq_twice hx.1
  have he := row_add (eulerCoeff P) y z
  unfold row at he
  omega

/-- Boundary edge count, and geometric intersection number with the
edge walk, counted with multiplicity. -/
def boundary (P : Triangulation t) (x : Vec t) : ℕ :=
  eval (boundaryCoeff P) x

def hits (m : List (Edge t)) (x : Vec t) : ℕ :=
  (m.map fun e => eval (edgeCoeff e) x).sum

def passes (P : Triangulation t) (m : List (Edge t)) (x : Vec t) : Prop :=
  0 < boundary P x ∧ row (eulerCoeff P) x = 2 ∧ eval (meridianCoeff m) x % 2 = 1

instance (P : Triangulation t) (m : List (Edge t)) (x : Vec t) :
    Decidable (passes P m x) := by unfold passes; infer_instance

/-- Every candidate retained by the executable recognition test.
Keeping the vectors gives independently inspectable positive certificates. -/
def certificates (P : Triangulation t) (m : List (Edge t)) : Finset (Vec t) :=
  (basics P).filter (passes P m)

def recognize (P : Triangulation t) (m : List (Edge t)) : Bool :=
  decide (certificates P m).Nonempty

def Certificate (P : Triangulation t) (m : List (Edge t)) (x : Vec t) : Prop :=
  Basic P x ∧ 0 < boundary P x ∧ cellEuler P x = 1 ∧ hits m x % 2 = 1

variable {m : List (Edge t)}

theorem passes_iff (h : Matches P x) :
    passes P m x ↔ 0 < boundary P x ∧ cellEuler P x = 1 ∧ hits m x % 2 = 1 := by
  unfold passes row hits
  rw [dot_euler_eq_twice h, eval_meridian]
  omega

@[simp] theorem mem_certificates : x ∈ certificates P m ↔ Certificate P m x := by
  simp only [certificates, Finset.mem_filter, mem_basics, Certificate]
  exact and_congr_right fun h => passes_iff h.1.1

theorem recognize_iff :
    recognize P m = true ↔ ∃ v, Certificate P m v := by
  rw [recognize, decide_eq_true_eq]
  simp only [Finset.Nonempty, mem_certificates]

theorem reject_iff :
    recognize P m = false ↔ ∀ v, ¬ Certificate P m v := by
  simp only [← Bool.not_eq_true, recognize_iff, not_exists]

end HKSearch
