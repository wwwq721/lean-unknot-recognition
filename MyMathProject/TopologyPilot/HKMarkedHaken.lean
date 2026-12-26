import MyMathProject.TopologyPilot.HKMeridian

/-!
# Haken's test using an actual meridian

This branch does not require an independent pair of markings, a
precomputed mod-two period, or a global intersection-number law.
The assumptions specify the edge path and local transversality.

The displayed geometric hypotheses are genuine outstanding obligations.
In particular this file does not formalise Dehn's lemma or the
normalisation theorem.
-/
noncomputable section
namespace HKMarkedHaken
open HKSpace HKDisk HKDisk.Tube HKTile HKSearch HKConnect HKRecognized HKPresentation
open HKCriterion HKMeridian HKExterior HKHaken Set HKMarked
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {e : OpenPartialHomeomorph X S3}
    {r : ℝ} {C : Chart P e r} {m : List (Edge t)}

def RegularDiscs (C : Chart P e r) (m : List (Edge t)) : Prop :=
  ∀ {x : Vec t} {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm),
    HKSearch.Certificate P m x → Coordinates (range d.f) (d.f '' rim)

theorem traced {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm) :
    piece C hc hm ∩ e '' wall r = d.f '' rim := by
  rw [← d.image]
  ext y
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    exact ⟨z,(d.proper z).mp hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨mem_range_self _,(d.proper z).mpr hz⟩

theorem boundary_essential (mark : Marked C m) (tr : Crosses C)
    {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm)
    (ho : hits m x % 2 = 1) :
    ∃ γ : C(Circle,T), Function.Injective γ ∧ Essential γ ∧
      d.f '' rim = e '' (atRadius r '' range γ) := by
  obtain ⟨γ,hs,bd,p,k,w⟩ := curve C d
  have parity := HKMeridian.parity mark tr hs ((traced d).trans bd) w
  have hn : p ≠ 0 := by omega
  exact ⟨γ,hs,(HKPeriods.essential_iff w).mpr (Or.inl hn),bd⟩

theorem sound (mark : Marked C m) (tr : Crosses C)
    (flat : RegularDiscs C m) (classify : TorusClassification)
    (result : HKSearch.recognize P m = true) : Unknot (e '' core) := by
  obtain ⟨x,h⟩ := HKSearch.recognize_iff.mp result
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,ess,bd⟩ := boundary_essential mark tr d h.2.2.2
  obtain ⟨a,z,sd,hz,patch,fa,fb⟩ := flat d h
  have hdis : Disjoint (a '' disk) (e '' core) := fa.symm ▸ disc_avoids d
  exact sphere_compression classify C.positive C.source hs ess sd hz patch (fb.trans bd) hdis

def Exclude (C : Chart P e r) (m : List (Edge t)) : Prop :=
  ∀ x, Candidate C x →
    (∀ y, Candidate C y → HKDescent.weight P x ≤ HKDescent.weight P y) → CleanAlong P m x

theorem complete (mark : Marked C m) (tr : Crosses C)
    (dehn : Dehn e r) (reg : Normalize C)
    (reduce : Exclude C m ∨ HKMarked.check P m = true)
    (h : Unknot (e '' core)) : HKSearch.recognize P m = true := by
  obtain ⟨x,hx,least⟩ := HKHaken.minimal (candidate_of_unknot C dehn reg h)
  have ha := hx
  obtain ⟨k,a,j,b,s,γ,hi,he,w⟩ := hx
  have hp := HKMeridian.parity mark tr hi he w
  have ho : hits m x % 2 = 1 := by omega
  refine HKMarked.extract C.orient a b s ho ?_
  rcases reduce with red|check
  · exact red x ha least
  · exact checked check a j ho

theorem conditional (C : Chart P e r) (m : List (Edge t))
    (mark : Marked C m) (tr : Crosses C) (flat : RegularDiscs C m)
    (classify : TorusClassification) (dehn : Dehn e r) (reg : Normalize C)
    (reduce : Exclude C m ∨ HKMarked.check P m = true) :
    HKSearch.recognize P m = true ↔ Unknot (e '' core) :=
  ⟨sound mark tr flat classify, complete mark tr dehn reg reduce⟩

end HKMarkedHaken