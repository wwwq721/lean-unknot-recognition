import MyMathProject.TopologyPilot.HKPresentation
import MyMathProject.TopologyPilot.HKPeriods
import MyMathProject.TopologyPilot.HKCollarDisc

/-!
# Boundary data and soundness in the ambient sphere

The geometric assumptions below are explicit propositions. In particular,
the shape of a normal disk is not silently upgraded to an ambient chart.
The two alternatives for moving its boundary are the torus classification
or the directly checkable one-point-per-meridian property.
-/
noncomputable section
namespace HKCriterion
open HKSpace HKDisk HKDisk.Tube HKExterior HKLongitude HKPresentation
open HKTile HKSearch HKEmbedded HKPeriods Set Topology
variable {t : ℕ} {P : Triangulation t} {e : OpenPartialHomeomorph X S3} {r : ℝ}

def Coordinates (K L : Set S3) : Prop :=
  ∃ (a : OpenPartialHomeomorph E S3) (p : plane),
    disk ⊆ a.source ∧ ‖p‖ < 1 ∧ SpherePlanePatch a p ∧ a '' disk = K ∧ a '' standard = L

/-- A collared normal disk with a regular patch in some parametrisation.
Nothing about the result of the finite search is assumed. -/
def Flat (C : Chart P e r) : Prop :=
  ∀ {x : Vec t} {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm),
    HKBoundary.Certificate P x → Coordinates (range d.f) (d.f '' rim)

/-- Geometric intersection identity to establish for a chosen boundary marking.
It applies to a whole disk and the actual traced embedded boundary. -/
def PeriodLaw (C : Chart P e r) (m : Marking P) : Prop :=
  ∀ {x : Vec t} {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm)
    (γ : C(Circle,T)) (p q : ℤ), Function.Injective γ →
    d.f '' rim = e '' (atRadius r '' range γ) →
    ContinuousMap.Homotopic γ (model p q) → Fit m x p q

theorem disc_avoids {C : Chart P e r} {x : Vec t} {hc : compatible x}
    {hm : Matches P x} (d : Disc C hc hm) : Disjoint (range d.f) (e '' core) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z,rfl⟩
  exact outside_avoids C.positive (d.outside z)

/-- Soundness after supplying the geometric results indicated by the binders. -/
theorem sound (C : Chart P e r) (m : Marking P) (periods : PeriodLaw C m)
    (flat : Flat C) (classify : TorusClassification)
    (result : HKBoundary.recognize P = true) : Unknot (e '' core) := by
  obtain ⟨x,h⟩ := (HKBoundary.recognize_iff P).mp result
  have odd := (HKBoundary.odd_iff P x).mp ((HKBoundary.odd_iff_not_coboundary P x).mpr h.2.2.2)
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (HKConnect.basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,bd,p,k,w⟩ := curve C d
  have essential := (periods d γ _ _ hs bd w).essential w odd
  obtain ⟨a,z,sd,hz,patch,fa,fb⟩ := flat d h
  have hdis : Disjoint (a '' disk) (e '' core) := fa.symm ▸ disc_avoids d
  exact sphere_compression classify C.positive C.source hs essential sd hz patch (fb.trans bd) hdis

/-- Direct criterion with no torus classification and no marking.
Applicable when every meridian meets this particular trace exactly once. -/
theorem section_sound {C : Chart P e r} {x : Vec t} {hc : compatible x} {hm : Matches P x}
    (d : Disc C hc hm) (coords : Coordinates (range d.f) (d.f '' rim))
    {S : Set T} (compact : IsCompact S)
    (single : Function.Bijective (fun z : S => z.val.1))
    (bd : d.f '' rim = e '' (atRadius r '' S)) : Unknot (e '' core) := by
  obtain ⟨a,z,sd,hz,patch,_,fb⟩ := coords
  exact sphere_section_compression C.positive C.source compact single sd hz patch (fb.trans bd)

/-- A proper geometric disk with specified boundary. -/
def Embedded (e : OpenPartialHomeomorph X S3) (r : ℝ) (g : C(Circle,T)) : Prop :=
  ∃ f : HKPolygon.Disk → S3, IsEmbedding f ∧
    (∀ z, f z ∈ exterior e r) ∧ (∀ z, z ∉ HKPolygon.outer → f z ∈ interior (exterior e r)) ∧
    f '' HKPolygon.outer = e '' (atRadius r '' range g)

/-- Dehn's lemma with fixed embedded boundary, only for the given exterior.
The collar is in the hypotheses. Compare Hatcher, 3-manifolds, Corollary 3.2. -/
def Dehn (e : OpenPartialHomeomorph X S3) (r : ℝ) : Prop :=
  ∀ k : ℤ, HKCollarDisc.Filling (sectionCurve k) e r → Embedded e r (sectionCurve k)

theorem longitude_embedded (hr : 0 < r) (he : solid r ⊆ e.source)
    (dehn : Dehn e r) (h : Unknot (e '' core)) : ∃ k : ℤ, Embedded e r (sectionCurve k) := by
  obtain ⟨k,_,_,⟨f⟩⟩ := HKCollarDisc.existence_same hr he h
  exact ⟨k,dehn k f⟩

end HKCriterion