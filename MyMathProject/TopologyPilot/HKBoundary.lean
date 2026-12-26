import MyMathProject.TopologyPilot.HKParity
import MyMathProject.TopologyPilot.HKSearch

/-!
# Meridian-free boundary computation on the actual face pairing

Each boundary triangle is cut by three families of arcs. The endpoints of
the side uv receive colours differing by the parity of the number of arcs
cutting off u or v. Gluing moves identify vertex copies, with sign zero.
Thus an odd loop can be detected without guessing the meridian. The
topological passage from an odd loop to essentiality is a separate step.
-/
namespace HKBoundary
open HKTile HKSearch HKFinite

abbrev V (t : ℕ) := Fin t × Vertex
abbrev Test (t : ℕ) := HKParity.Edge (V t)
variable {t : ℕ} (P : Triangulation t) (x : Vec t)

/-- Local copies representing one vertex must have identical colours. -/
def seams : List (Test t) :=
  P.pairs.flatMap fun g => ((List.finRange 4).filter fun v => v != g.src.2).map
    (fun v => ⟨(g.src.1,v), (g.dst.1,g.perm v), false⟩)

/-- All local boundary faces in a deterministic order. -/
def outside : List (Face t) :=
  ((List.finRange t).flatMap fun i => (List.finRange 4).map fun j => (i,j)).filter
    (fun f => decide (f ∈ boundaryFaces P))

@[simp] theorem mem_outside (f : Face t) : f ∈ outside P ↔ f ∈ boundaryFaces P := by
  rcases f with ⟨i,j⟩
  simp [outside]

def tip (f : Face t) (v : Vertex) : Bool := decide (eval (arcCoeff f v) x % 2 = 1)

def across (f : Face t) (u v : Vertex) : Test t :=
  ⟨(f.1,u), (f.1,v), tip x f u ^^ tip x f v⟩

def sides (f : Face t) : List (Test t) :=
  (List.finRange 4).flatMap fun u =>
    ((List.finRange 4).filter (fun v => decide (u < v ∧ u ≠ f.2 ∧ v ≠ f.2))).map
      (across x f u)

def equations : List (Test t) := seams P ++ (outside P).flatMap (sides x)

theorem actual_side (f : Face t) (u v : Vertex) (h : u < v)
    (hu : u ≠ f.2) (hv : v ≠ f.2) :
    (across x f u v).sign =
      decide (eval (edgeCoeff (f.1,⟨(u,v),h⟩)) x % 2 = 1) := by
  rw [edge_eval _ f rfl hu hv]
  simp only [across,tip]
  generalize eval (arcCoeff f u) x = a
  generalize eval (arcCoeff f v) x = b
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;>
    simp [ha, hb] <;> omega

/-- Every triangular face has even total parity. -/
theorem cocycle (f : Face t) (u v w : Vertex) :
    ((across x f u v).sign ^^ (across x f v w).sign ^^ (across x f w u).sign) = false := by
  simp only [across]
  cases tip x f u <;> cases tip x f v <;> cases tip x f w <;> rfl

/-- The mod-two edge counts are a coboundary on the boundary complex.
Colours live on local representatives and agree across face identifications. -/
def Coboundary : Prop :=
  ∃ c : V t → Bool,
    (∀ g ∈ P.pairs, ∀ v : Vertex, v ≠ g.src.2 → c (g.src.1,v) = c (g.dst.1,g.perm v)) ∧
    (∀ f ∈ boundaryFaces P, ∀ u v : Vertex, ∀ h : u < v, u ≠ f.2 → v ≠ f.2 →
      (c (f.1,u) ^^ c (f.1,v)) = decide (eval (edgeCoeff (f.1,⟨(u,v),h⟩)) x % 2 = 1))

theorem equations_exact :
    HKParity.Exact (equations P x) ↔ Coboundary P x := by
  unfold HKParity.Exact Coboundary
  apply exists_congr
  intro c
  simp only [equations, List.forall_mem_append, seams, sides, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_filter, List.mem_finRange, true_and,
    bne_iff_ne, decide_eq_true_eq, mem_outside]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro g hg i hi
      have he := a g hg i hi
      simpa [HKParity.Fits] using he
    · intro f hf u v h hu hv
      rw [← actual_side x f u v h hu hv]
      exact b f hf u (by simp) v ⟨h,hu,hv⟩
  · rintro ⟨a,b⟩
    constructor
    · intro g hg i hi
      simp [HKParity.Fits, a g hg i hi]
    · intro f hf u _ v hv
      have hh := b f hf u v hv.1 hv.2.1 hv.2.2
      rw [← actual_side x f u v hv.1 hv.2.1 hv.2.2] at hh
      exact hh

def odd : Bool := !(HKParity.balanced (equations P x))

theorem odd_iff : odd P x = true ↔ HKParity.OddLoop (equations P x) := by
  simp [odd, HKParity.unbalanced_iff]

theorem odd_iff_not_coboundary : odd P x = true ↔ ¬ Coboundary P x := by
  rw [← equations_exact, ← HKParity.balanced_iff]
  simp [odd]

def accept (P : Triangulation t) (x : Vec t) : Bool :=
  decide (0 < boundary P x) && decide (row (eulerCoeff P) x = 2) && odd P x

def certificates : Finset (Vec t) := (basics P).filter (fun z => accept P z = true)

def recognize : Bool := decide (certificates P).Nonempty

def Certificate : Prop :=
  Basic P x ∧ 0 < boundary P x ∧ cellEuler P x = 1 ∧ ¬ Coboundary P x

@[simp] theorem mem_certificates : x ∈ certificates P ↔ Certificate P x := by
  simp only [certificates, Finset.mem_filter, mem_basics, Certificate]
  apply and_congr_right
  intro h
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, odd_iff_not_coboundary,
    row, dot_euler_eq_twice h.1.1, and_assoc]
  have he : (2 * cellEuler P x = 2) ↔ cellEuler P x = 1 := by omega
  rw [he]

theorem recognize_iff : recognize P = true ↔ ∃ v, Certificate P v := by
  rw [recognize, decide_eq_true_eq]
  simp only [Finset.Nonempty, mem_certificates]

theorem reject_iff : recognize P = false ↔ ∀ v, ¬ Certificate P v := by
  simp only [← Bool.not_eq_true, recognize_iff, not_exists]

end HKBoundary
