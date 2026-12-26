import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Cast.Basic

/-!
# Normal discs in paired tetrahedra

The first four coordinates of a tetrahedron count triangles about its vertices.
The last three count quadrilaterals separating 01|23, 02|13 and 03|12 in that order.
A face is named by its missing vertex. All maps below are finite computations.
A face pairing does not by itself certify that the quotient is a manifold.
-/

namespace HKTile

abbrev Vertex := Fin 4
abbrev Coord (t : ℕ) := Fin t × Fin 7
abbrev Face (t : ℕ) := Fin t × Vertex
abbrev Edge (t : ℕ) := Fin t × {p : Vertex × Vertex // p.1 < p.2}

variable {t : ℕ}

/-- A permutation of all vertices induces a bijection of the two marked faces. -/
structure Gluing (t : ℕ) where
  src : Face t
  dst : Face t
  perm : Equiv.Perm Vertex
  opposite : perm src.2 = dst.2

/-- Faces not in a pair are boundary faces. Distinct faces of one tetrahedron
may be paired. No face occurs twice. -/
structure Triangulation (t : ℕ) where
  pairs : List (Gluing t)
  disjoint : (pairs.flatMap fun g => [g.src, g.dst]).Nodup

def compatible (x : Coord t → ℕ) : Prop :=
  ∀ i : Fin t, ∀ j k : Fin 7, 4 ≤ j.val → 4 ≤ k.val →
    x (i,j) ≠ 0 → x (i,k) ≠ 0 → j = k

instance (x : Coord t → ℕ) : Decidable (compatible x) := by
  unfold compatible
  infer_instance

def eval (a x : Coord t → ℕ) : ℕ := ∑ c, a c * x c

/-- The designated side of the local disc. For a quadrilateral it contains 0. -/
def side (k : Fin 7) (v : Vertex) : Bool :=
  if k.val < 4 then decide (v.val = k.val)
  else decide (v.val = 0 ∨ v.val + 3 = k.val)

/-- Presence of the arc cutting off v in the face opposite f. -/
def arcPiece (k : Fin 7) (f v : Vertex) : ℕ :=
  if v = f then 0
  else if k.val < 4 then (if v.val = k.val then 1 else 0)
  else if side k v = side k f then 1 else 0

def edgePiece (k : Fin 7) (u v : Vertex) : ℕ :=
  if side k u = side k v then 0 else 1

def arcCoeff (f : Face t) (v : Vertex) (c : Coord t) : ℕ :=
  if c.1 = f.1 then arcPiece c.2 f.2 v else 0

def edgeCoeff (e : Edge t) (c : Coord t) : ℕ :=
  if c.1 = e.1 then edgePiece c.2 e.2.val.1 e.2.val.2 else 0

def triangleCoeff (t : ℕ) (c : Coord t) : ℕ := if c.2.val < 4 then 1 else 0

def quadCoeff (t : ℕ) (c : Coord t) : ℕ := if c.2.val < 4 then 0 else 1

def matchingRow (g : Gluing t) (v : Vertex) (c : Coord t) : ℤ :=
  (arcCoeff g.src v c : ℤ) - arcCoeff g.dst (g.perm v) c

/-- Three matching equations per paired face. -/
def rows (P : Triangulation t) : List (Coord t → ℤ) :=
  P.pairs.flatMap fun g =>
    ((List.finRange 4).filter fun v => v != g.src.2).map (matchingRow g)

def boundaryFaces (P : Triangulation t) : Finset (Face t) :=
  Finset.univ.filter fun f => f ∉ P.pairs.flatMap fun g => [g.src, g.dst]

def boundaryCoeff (P : Triangulation t) (c : Coord t) : ℕ :=
  ∑ f ∈ boundaryFaces P, ∑ v : Vertex, arcCoeff f v c

/-- The permutation carries the unoriented edge e of the source face to e'. -/
def carries (g : Gluing t) (e e' : Edge t) : Prop :=
  e.1 = g.src.1 ∧ e'.1 = g.dst.1 ∧
  e.2.val.1 ≠ g.src.2 ∧ e.2.val.2 ≠ g.src.2 ∧
  ((g.perm e.2.val.1 = e'.2.val.1 ∧ g.perm e.2.val.2 = e'.2.val.2) ∨
   (g.perm e.2.val.1 = e'.2.val.2 ∧ g.perm e.2.val.2 = e'.2.val.1))

instance (g : Gluing t) (e e' : Edge t) : Decidable (carries g e e') := by
  unfold carries
  infer_instance

def adjacent (P : Triangulation t) (e e' : Edge t) : Prop :=
  ∃ g ∈ P.pairs, carries g e e' ∨ carries g e' e

instance (P : Triangulation t) (e e' : Edge t) : Decidable (adjacent P e e') := by
  unfold adjacent
  infer_instance

def expand (P : Triangulation t) (s : Finset (Edge t)) : Finset (Edge t) :=
  s ∪ Finset.univ.filter fun f => ∃ e ∈ s, adjacent P e f

def flood (P : Triangulation t) (e : Edge t) : ℕ → Finset (Edge t)
  | 0 => {e}
  | n+1 => expand P (flood P e n)

def edgeClass (P : Triangulation t) (e : Edge t) : Finset (Edge t) :=
  flood P e (Fintype.card (Edge t))

def edgeNumber (e : Edge t) : ℕ :=
  e.1.val * 16 + e.2.val.1.val * 4 + e.2.val.2.val

def edgeReps (P : Triangulation t) : Finset (Edge t) :=
  Finset.univ.filter fun e => ∀ f ∈ edgeClass P e, edgeNumber e ≤ edgeNumber f

def vertexCoeff (P : Triangulation t) (c : Coord t) : ℕ :=
  ∑ e ∈ edgeReps P, edgeCoeff e c

/-- Intersection counts along a supplied edge walk, with multiplicity.
That the walk represents a meridian is a separate topological condition. -/
def meridianCoeff (m : List (Edge t)) (c : Coord t) : ℕ :=
  (m.map fun e => edgeCoeff e c).sum

def eulerCoeff (P : Triangulation t) (c : Coord t) : ℤ :=
  2 * (vertexCoeff P c : ℤ) - triangleCoeff t c - 2 * (quadCoeff t c : ℤ) -
    boundaryCoeff P c

end HKTile
