import MyMathProject.TopologyPilot.HKLayer
import MyMathProject.TopologyPilot.HKB5Check

/-!
# The B5 certificate also excludes nonbasic connected witnesses

This uses the order of actual arcs, rather than an arbitrary abstract
permutation of the copies.
-/
namespace HKB5
open HKTile HKSearch HKBoundary HKConnect HKUpper HKLayer

theorem nonpositive {x : Vec 8} (hc : compatible x) (hm : Matches P x)
    (hp : Connected (P:=P) (x:=x) (orderedPair hc hm))
    (hb : ¬ Coboundary P x) : cellEuler P x ≤ 0 :=
  HKLayer.nonpositive U_valid (fun j hj => ⟨_,_,checked j hj⟩) hc hm hp hb

theorem rejection :
    HKBoundary.recognize P = false ∧
    ∀ x : Vec 8, ∀ hc : compatible x, ∀ hm : Matches P x,
      Connected (P:=P) (x:=x) (orderedPair hc hm) →
        HKParity.OddLoop (equations P x) → cellEuler P x ≤ 0 := by
  refine ⟨reject,fun x hc hm hp ho => nonpositive hc hm hp ?_⟩
  exact (odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr ho)

end HKB5