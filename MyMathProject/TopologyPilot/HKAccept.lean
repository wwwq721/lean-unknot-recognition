import MyMathProject.TopologyPilot.HKRefill
import MyMathProject.TopologyPilot.HKSound

/-!
# A normal disk gives a topological compression, before any smoothing

The two tests require different geometric information to recognize an
essential curve. Neither needs a chart extending over the disk here.
-/
noncomputable section
namespace HKDirect
open HKSpace HKDisk HKDisk.Tube HKTile HKSearch HKConnect HKRecognized HKPresentation
open HKCriterion HKMeridian HKExterior HKHaken HKMarkedHaken Set HKMarked
open HKPeriods HKRim Topology
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {e : OpenPartialHomeomorph X S3}
    {r : ℝ} {C : Chart P e r} {m : List (HKTile.Edge t)}

theorem embedded {hc : compatible x} {hm : Matches P x}
    (d : Disc C hc hm) {γ : C(Circle,T)}
    (boundary : d.f '' rim = e '' (atRadius r '' range γ)) :
    Embedded e r γ := by
  refine ⟨d.f ∘ HKPlaneDisc.homeo,d.emb.comp HKPlaneDisc.homeo.isEmbedding,
    fun z => d.outside _,?_,?_⟩
  · intro z hz
    by_contra hn
    have hf : d.f (HKPlaneDisc.homeo z) ∈ frontier (exterior e r) :=
      ⟨subset_closure (d.outside _),hn⟩
    rw [front C.positive C.source] at hf
    exact hz ((HKPlaneDisc.mem_rim_iff z).mp ((d.proper _).mp hf))
  · rw [image_comp,HKPlaneDisc.image_outer,boundary]

theorem accepted (C : Chart P e r) (m : Marking P) (periods : PeriodLaw C m)
    (result : HKBoundary.recognize P = true) : Compression e r := by
  obtain ⟨x,h⟩ := (HKBoundary.recognize_iff P).mp result
  have odd := (HKBoundary.odd_iff P x).mp ((HKBoundary.odd_iff_not_coboundary P x).mpr h.2.2.2)
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,bd,p,k,w⟩ := curve C d
  exact ⟨γ,hs,(periods d γ _ _ hs bd w).essential w odd,embedded d bd⟩

theorem marked_accepted (mark : Marked C m) (tr : Crosses C)
    (result : HKSearch.recognize P m = true) : Compression e r := by
  obtain ⟨x,h⟩ := HKSearch.recognize_iff.mp result
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,ess,bd⟩ := boundary_essential mark tr d h.2.2.2
  exact ⟨γ,hs,ess,embedded d bd⟩

end HKDirect
end