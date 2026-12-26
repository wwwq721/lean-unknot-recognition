import MyMathProject.TopologyPilot.HKBoundary
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Equiv.Basic

namespace HKExamples
open HKTile HKFinite HKSearch
def gluing : Gluing 1 where
  src := (0,3)
  dst := (0,0)
  perm := Equiv.addRight (1 : Fin 4)
  opposite := by decide

def solid : Triangulation 1 where
  pairs := [gluing]
  disjoint := by decide

def a : Edge 1 := (0,⟨(0,1), by decide⟩)
def b : Edge 1 := (0,⟨(0,2), by decide⟩)
def c : Edge 1 := (0,⟨(0,3), by decide⟩)

def disk : Vec 1 := fun (_,j) => if j.val = 0 ∨ j.val = 3 ∨ j.val = 4 then 1 else 0

def info (v : Vec 1) := ((List.finRange 7).map (fun j => v (0,j)),
    boundary solid v, row (eulerCoeff solid) v,
    [a,b,c].map fun e => hits [e] v)
/- One tetrahedron with face 012 glued to 123. It has three boundary
edge classes with intersection numbers 1,2,3 (cf. arXiv:2609.14200, §3).
These checks use kernel reduction; there is no native decision oracle. -/
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 7000 in
theorem solid_test :
    (basics solid).card = 4 ∧
    HKBoundary.certificates solid = {disk} ∧
    HKBoundary.recognize solid = true ∧
    recognize solid [a] = true ∧ recognize solid [b] = false ∧
    info disk = ([1,0,0,1,1,0,0], 6, 2, [1,2,3]) := by
  decide +kernel

/-- Even the single free triangle has Euler characteristic 1, not
5/2. All its boundary intersections are a coboundary on the sphere. -/
def ball : Triangulation 1 := ⟨[], by decide⟩
def corner : Vec 1 := fun (_,j) => if j = 0 then 1 else 0

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 7000 in
theorem ball_test :
    (basics ball).card = 7 ∧
    row (eulerCoeff ball) corner = 2 ∧
    boundary ball corner = 3 ∧
    HKBoundary.odd ball corner = false ∧
    HKBoundary.recognize ball = false := by
  decide +kernel

end HKExamples
