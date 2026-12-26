import MyMathProject.TopologyPilot.HKUpper

/-!
# The B5 finite face pairing

The 15 gluings are the data of Regina, Example<3>::b5(). The assertion
that this data describes the compact trefoil exterior belongs to the
reference, not to the conclusion of the computation below.

https://github.com/regina-normal/regina/blob/main/engine/triangulation/example3.cpp
-/
namespace HKB5
open HKTile HKUpper

private def p0132 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 3 else 2
  invFun := fun v => if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 3 else 2
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def p2031 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 2 else if v = 1 then 0 else if v = 2 then 3 else 1
  invFun := fun v => if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 0 else 2
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def p1023 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 2 else 3
  invFun := fun v => if v = 0 then 1 else if v = 1 then 0 else if v = 2 then 2 else 3
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def p2103 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 2 else if v = 1 then 1 else if v = 2 then 0 else 3
  invFun := fun v => if v = 0 then 2 else if v = 1 then 1 else if v = 2 then 0 else 3
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def p3012 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 3 else if v = 1 then 0 else if v = 2 then 1 else 2
  invFun := fun v => if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 3 else 0
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

private def p0321 : Equiv.Perm Vertex where
  toFun := fun v => if v = 0 then 0 else if v = 1 then 3 else if v = 2 then 2 else 1
  invFun := fun v => if v = 0 then 0 else if v = 1 then 3 else if v = 2 then 2 else 1
  left_inv := by unfold Function.LeftInverse; decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide

def P : Triangulation 8 where
  pairs := [
    ⟨(0,0), (1,0), p0132, rfl⟩,
    ⟨(0,1), (2,1), p0132, rfl⟩,
    ⟨(0,3), (3,2), p0132, rfl⟩,
    ⟨(1,1), (4,1), p0132, rfl⟩,
    ⟨(1,2), (2,3), p2031, rfl⟩,
    ⟨(2,0), (5,0), p0132, rfl⟩,
    ⟨(2,2), (6,3), p0132, rfl⟩,
    ⟨(3,0), (6,2), p2031, rfl⟩,
    ⟨(3,1), (7,1), p0132, rfl⟩,
    ⟨(3,3), (5,3), p1023, rfl⟩,
    ⟨(4,0), (5,1), p1023, rfl⟩,
    ⟨(4,2), (6,0), p2103, rfl⟩,
    ⟨(4,3), (7,2), p3012, rfl⟩,
    ⟨(5,2), (7,0), p2103, rfl⟩,
    ⟨(6,1), (7,3), p0321, rfl⟩]
  disjoint := by decide +kernel

def R : Finset (Edge 8) :=
  {(0,⟨(0,1),by decide⟩),
   (0,⟨(0,2),by decide⟩),
   (0,⟨(0,3),by decide⟩),
   (0,⟨(1,2),by decide⟩),
   (0,⟨(1,3),by decide⟩),
   (0,⟨(2,3),by decide⟩),
   (1,⟨(0,3),by decide⟩),
   (2,⟨(1,3),by decide⟩),
   (3,⟨(1,2),by decide⟩),
   (3,⟨(2,3),by decide⟩)}

def D : Finset (Face 8) := {(0,2), (1,3)}

def route (e : Edge 8) : List (Edge 8) :=
  match edgeNumber e with
  | 17 => [(2,⟨(0,2),by decide⟩),(0,⟨(0,3),by decide⟩)]
  | 18 => [(4,⟨(0,3),by decide⟩),(6,⟨(2,3),by decide⟩),(7,⟨(1,2),by decide⟩),(5,⟨(0,1),by decide⟩),(3,⟨(0,1),by decide⟩),(0,⟨(0,1),by decide⟩)]
  | 22 => [(0,⟨(1,3),by decide⟩)]
  | 23 => [(0,⟨(1,2),by decide⟩)]
  | 27 => [(0,⟨(2,3),by decide⟩)]
  | 33 => [(1,⟨(1,3),by decide⟩)]
  | 34 => [(0,⟨(0,3),by decide⟩)]
  | 35 => [(0,⟨(0,2),by decide⟩)]
  | 38 => [(1,⟨(0,3),by decide⟩)]
  | 43 => [(0,⟨(2,3),by decide⟩)]
  | 49 => [(0,⟨(0,1),by decide⟩)]
  | 50 => [(5,⟨(1,2),by decide⟩),(2,⟨(1,3),by decide⟩)]
  | 51 => [(0,⟨(0,2),by decide⟩)]
  | 55 => [(0,⟨(1,2),by decide⟩)]
  | 65 => [(6,⟨(1,2),by decide⟩),(2,⟨(1,3),by decide⟩)]
  | 66 => [(1,⟨(0,3),by decide⟩)]
  | 67 => [(1,⟨(0,2),by decide⟩)]
  | 70 => [(5,⟨(0,2),by decide⟩),(3,⟨(1,2),by decide⟩)]
  | 71 => [(6,⟨(1,3),by decide⟩),(3,⟨(2,3),by decide⟩)]
  | 75 => [(1,⟨(2,3),by decide⟩)]
  | 81 => [(3,⟨(0,1),by decide⟩)]
  | 82 => [(3,⟨(1,2),by decide⟩)]
  | 83 => [(4,⟨(1,3),by decide⟩)]
  | 86 => [(2,⟨(1,3),by decide⟩)]
  | 87 => [(2,⟨(1,2),by decide⟩)]
  | 91 => [(2,⟨(2,3),by decide⟩)]
  | 97 => [(2,⟨(0,1),by decide⟩)]
  | 98 => [(2,⟨(0,3),by decide⟩)]
  | 99 => [(3,⟨(1,2),by decide⟩)]
  | 102 => [(2,⟨(1,3),by decide⟩)]
  | 103 => [(3,⟨(2,3),by decide⟩)]
  | 107 => [(4,⟨(0,3),by decide⟩)]
  | 113 => [(4,⟨(1,2),by decide⟩)]
  | 114 => [(3,⟨(0,3),by decide⟩)]
  | 115 => [(3,⟨(0,2),by decide⟩)]
  | 118 => [(5,⟨(0,1),by decide⟩)]
  | 119 => [(4,⟨(0,2),by decide⟩)]
  | 123 => [(3,⟨(2,3),by decide⟩)]
  | _ => []

set_option maxHeartbeats 5000000 in
theorem coverR : edgeReps P ⊆ R := by
  have check : ∀ e : Edge 8, e ∈ R ∨ Walk P (edgeNumber e) e (route e) = true := by
    decide +kernel
  exact cover fun e => (check e).imp_right (walk (edgeNumber e) e _)

theorem coverD : D ⊆ boundaryFaces P := by
  have h : (0,2) ∈ boundaryFaces P ∧ (1,3) ∈ boundaryFaces P := by decide +kernel
  intro f hf
  simp only [D,Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · exact h.1
  · exact h.2

def U := upper R D

theorem U_valid : eulerCoeff P ≤ U := upper_valid coverR coverD

end HKB5