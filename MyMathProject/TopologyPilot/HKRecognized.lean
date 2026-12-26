import MyMathProject.TopologyPilot.HKTileWords
import MyMathProject.TopologyPilot.HKPolygonFamilyDisk
import MyMathProject.TopologyPilot.HKEuler
import MyMathProject.TopologyPilot.HKLayer

/-!
# From numerical acceptance to a genuine quotient disk

The result invokes the polygon-gluing classification for this specific
Euler characteristic. The surface has its quotient topology; the
conclusion is a homeomorphism, not only a face count.
-/
namespace HKRecognized
noncomputable section
open scoped Classical
open HKTile HKTile.Word HKPolygon HKConnect HKSearch HKBoundary HKDescent
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

abbrev Surface (hc : compatible x) (hm : Matches P x) := Realization (words hc hm)

def Joined (hc : compatible x) (hm : Matches P x) :=
  Connected (P:=P) (x:=x) (orderedPair hc hm)

theorem disk (O : Orientation P) (hc : compatible x) (hm : Matches P x)
    (hp : Joined hc hm) (hb : 0 < boundary P x) (he : cellEuler P x = 1) :
    Nonempty (Surface hc hm ≃ₜ Disk) :=
  family_disk (closed hc hm O) (three_le hc hm) (uses_le hc hm)
    (exists_free hc hm hb) (connected hc hm hp) (count_eq hc hm O he)

theorem accepted (O : Orientation P) :
    HKBoundary.recognize P = true ↔
      ∃ x : Vec t, ∃ h : Basic P x, Joined h.1.2.1 h.1.1 ∧
        0 < boundary P x ∧ cellEuler P x = 1 ∧
        HKParity.OddLoop (equations P x) ∧
        Nonempty (Surface h.1.2.1 h.1.1 ≃ₜ Disk) := by
  rw [HKBoundary.recognize_iff]
  constructor
  · rintro ⟨x,h,b,d,c⟩
    have k : Joined h.1.2.1 h.1.1 := basic_connected h _
    exact ⟨x,h,k,b,d,(odd_iff P x).mp ((odd_iff_not_coboundary P x).mpr c),
      disk O _ _ k b d⟩
  · rintro ⟨x,h,_,b,d,c,_⟩
    exact ⟨x,h,b,d,(odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr c)⟩

end
end HKRecognized