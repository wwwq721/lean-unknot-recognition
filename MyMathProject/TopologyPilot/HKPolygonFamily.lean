import MyMathProject.TopologyPilot.HKPolygonSides
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Incidence data for a finite family of marked disks. All counts refer to
actual occurrences. In particular, parallel edges and loops are allowed. -/

namespace HKPolygon

variable {E F V : Type} [DecidableEq E]

/-- Connectivity through shared sides, stated as the impossibility of a
nonconstant colouring which agrees along all shared sides. -/
def FaceConnected (W : F → List (Dart E)) : Prop :=
  ∀ c : F → Bool, (∀ i j e, e ∈ labels (W i) → e ∈ labels (W j) → c i = c j) →
    ∀ i j, c i = c j

variable [Fintype F]

/-- Multiplicity including repeated appearances within the same face. -/
def uses (W : F → List (Dart E)) (e : E) : ℕ :=
  ∑ i, (labels (W i)).count e

def allEdges (W : F → List (Dart E)) : Finset E :=
  Finset.univ.biUnion fun i => edges (W i)

def allVertices [DecidableEq V] (f : Dart E → V) (W : F → List (Dart E)) : Finset V :=
  Finset.univ.biUnion fun i => ((W i).map f).toFinset

@[simp] theorem mem_allEdges {W : F → List (Dart E)} {e : E} :
    e ∈ allEdges W ↔ ∃ i, e ∈ labels (W i) := by
  simp [allEdges, edges]

omit [DecidableEq E] in
@[simp] theorem mem_allVertices [DecidableEq V] {W : F → List (Dart E)}
    {f : Dart E → V} {v : V} :
    v ∈ allVertices f W ↔ ∃ i, ∃ d ∈ W i, f d = v := by
  simp [allVertices]

end HKPolygon
