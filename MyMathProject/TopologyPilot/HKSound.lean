import MyMathProject.TopologyPilot.HKShear
import MyMathProject.TopologyPilot.HKMarkedHaken

/-!
# Soundness without the classification of simple curves on the torus

Use the three-dimensional isotopy of the curve. The normal certificate
still needs genuine ambient disk coordinates, made explicit by Flat or
RegularDiscs. Only the marked version uses local meridian crossings.
-/
noncomputable section
namespace HKDirect
open HKSpace HKDisk HKDisk.Tube HKTile HKSearch HKConnect HKRecognized HKPresentation
open HKCriterion HKMeridian HKExterior HKHaken HKMarkedHaken Set HKMarked
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {e : OpenPartialHomeomorph X S3}
    {r : ℝ} {C : Chart P e r} {m : List (Edge t)}

theorem unknot_of_disc {hc : compatible x} {hm : Matches P x}
    (d : Disc C hc hm) {γ : C(Circle,T)}
    (simple : Function.Injective γ) (ess : Essential γ)
    (bd : d.f '' rim = e '' (atRadius r '' range γ))
    (reg : Coordinates (range d.f) (d.f '' rim)) : Unknot (e '' core) := by
  have move := HKShear.sphere_core_to_boundary C.positive C.source simple ess
    d.emb bd (disc_avoids d)
  obtain ⟨a,z,sd,hz,patch,_,fb⟩ := reg
  rw [← bd,← fb] at move
  exact sphere_trans move (sphere_patch_unknot sd hz patch)

theorem sound (C : Chart P e r) (m : HKPeriods.Marking P) (periods : PeriodLaw C m)
    (flat : Flat C) (result : HKBoundary.recognize P = true) : Unknot (e '' core) := by
  obtain ⟨x,h⟩ := (HKBoundary.recognize_iff P).mp result
  have odd := (HKBoundary.odd_iff P x).mp ((HKBoundary.odd_iff_not_coboundary P x).mpr h.2.2.2)
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,bd,p,k,w⟩ := curve C d
  exact unknot_of_disc d hs ((periods d γ _ _ hs bd w).essential w odd) bd (flat d h)

theorem marked_sound (mark : Marked C m) (tr : Crosses C)
    (flat : RegularDiscs C m) (result : HKSearch.recognize P m = true) : Unknot (e '' core) := by
  obtain ⟨x,h⟩ := HKSearch.recognize_iff.mp result
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,ess,bd⟩ := boundary_essential mark tr d h.2.2.2
  exact unknot_of_disc d hs ess bd (flat d h)

theorem marked_complete (mark : Marked C m) (tr : Crosses C)
    (reduce : Exclude C m ∨ HKMarked.check P m = true)
    (h : ∃ x, Candidate C x) : HKSearch.recognize P m = true := by
  obtain ⟨x,hx,least⟩ := HKHaken.minimal h
  have ha := hx
  obtain ⟨k,a,j,b,s,γ,hi,he,w⟩ := hx
  have hp := HKMeridian.parity mark tr hi he w
  have ho : hits m x % 2 = 1 := by omega
  refine HKMarked.extract C.orient a b s ho ?_
  rcases reduce with red|check
  · exact red x ha least
  · exact HKMarked.checked check a j ho
end HKDirect
end