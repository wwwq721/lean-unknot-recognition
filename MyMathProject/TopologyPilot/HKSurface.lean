import MyMathProject.TopologyPilot.HKPlaneDisc
import MyMathProject.TopologyPilot.HKPolygonFamilyBoundary
import MyMathProject.TopologyPilot.HKEfficient

/-!
# Unmarked recognition, retaining the actual boundary of the disk

A positive result yields a homeomorphism onto the *horizontal* disk in
Euclidean 3-space. It identifies the image of all unpaired sides exactly
with the circle, including every endpoint.
-/
noncomputable section
namespace HKSurface
open HKTile HKTile.Word HKConnect HKSearch HKBoundary HKRecognized HKPolygon HKDescent
open scoped Classical
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

def Parametrized (hc : compatible x) (hm : Matches P x) : Prop :=
  ∃ f : HKDisk.disk ≃ₜ Surface hc hm, f '' HKDisk.rim = rim (words hc hm)

theorem parametrized (O : Orientation P) (hc : compatible x) (hm : Matches P x)
    (hp : Joined hc hm) (hb : 0 < HKSearch.boundary P x) (he : cellEuler P x = 1) :
    Parametrized hc hm := by
  obtain ⟨f,hf⟩ := family_disk_boundary (closed hc hm O) (three_le hc hm) (uses_le hc hm)
    (exists_free hc hm hb) (connected hc hm hp) (count_eq hc hm O he)
  refine ⟨HKPlaneDisc.homeo.symm.trans f.symm,?_⟩
  change (f.symm ∘ HKPlaneDisc.homeo.symm) '' HKDisk.rim = _
  rw [Set.image_comp,HKPlaneDisc.symm_image_rim,← hf,Set.image_image]
  simp

def Found (P : Triangulation t) : Prop :=
  ∃ x : Vec t, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
    0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
    HKParity.OddLoop (equations P x) ∧ Parametrized h.2.1 h.1

theorem found (O : Orientation P) (h : HKBoundary.recognize P = true) : Found P := by
  obtain ⟨x,b,c,hb,he,ho,_⟩ := (accepted O).mp h
  exact ⟨x,b.1,c,hb,he,ho,parametrized O _ _ c hb he⟩

theorem complete (O : Orientation P) (hp : HKEfficient.check P = true) :
    HKBoundary.recognize P = true ↔ Found P := by
  refine ⟨found O,?_⟩
  rintro ⟨x,h,c,_,he,ho,_⟩
  exact (HKEfficient.correct O hp).mpr ⟨x,h,c,by rw [he]; decide,ho⟩

theorem clean (O : Orientation P) :
    HKBoundary.recognize P = true ↔
      ∃ x : Vec t, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
        0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
        HKParity.OddLoop (equations P x) ∧ Parametrized h.2.1 h.1 ∧ Clean P x := by
  constructor
  · intro h
    obtain ⟨x,b,c,hb,he,ho,_⟩ := (accepted O).mp h
    refine ⟨x,b.1,c,hb,he,ho,parametrized O _ _ c hb he,?_⟩
    intro y lt by' _ _
    exact lt.ne ((basic_iff.mp b).1.2.2 _ ((rows_iff _ _).mpr by'.1.1) lt.le by'.1.2.2)
  · rintro ⟨x,h,_,hb,he,ho,_,cl⟩
    exact (HKEuler.recognize_clean O).mpr
      ⟨x,h,⟨hb,he,(odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr ho)⟩,cl⟩

end HKSurface