import MyMathProject.TopologyPilot.HKLoopOutput
import MyMathProject.TopologyPilot.HKPrimitiveGeneral
import MyMathProject.TopologyPilot.HKMultiParity

/-!
# From compression to an oriented longitude

Simplicity forces a primitive class. The filling forces q = p*k,
so the longitude coefficient is ±1. Reverse the orientation of the
parametrisation in the negative case, leaving the actual disk unchanged.
-/
noncomputable section
namespace HKRim
open HKSpace HKDisk HKDisk.Tube HKExterior HKLongitude HKCriterion HKTile HKPresentation
open HKSearch HKHaken HKPeriods HKRecognized Set Topology
variable {e : OpenPartialHomeomorph X S3} {r : ℝ}
variable {t : ℕ} {P : Triangulation t}

theorem slope (hr : 0 < r) (he : solid r ⊆ e.source)
    {γ : C(Circle,T)} (hi : Function.Injective γ)
    (ess : Essential γ) (d : Embedded e r γ) :
    ∃ p k : ℤ, (p = 1 ∨ p = -1) ∧ γ.Homotopic (model p (p * k)) := by
  obtain ⟨f,emb,sub,_,bd⟩ := d
  have h := emb.comp HKPlaneDisc.homeo.symm.isEmbedding
  have hb : (f ∘ HKPlaneDisc.homeo.symm) '' rim = e '' (atRadius r '' range γ) := by
    rw [image_comp,HKPlaneDisc.symm_image_rim,bd]
  have hd : Disjoint (range (f ∘ HKPlaneDisc.homeo.symm)) (e '' core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,rfl⟩
    exact outside_avoids hr (sub _)
  obtain ⟨p,k,w⟩ := sphere_disk_winding hr he h hb hd
  exact ⟨p,k,HKPrimitive.longitudinal hi (ess.nonzero w) w,w⟩

theorem orient_image {γ : C(Circle,T)} {p k : ℤ} (hi : Function.Injective γ)
    (hp : p = 1 ∨ p = -1) (w : γ.Homotopic (model p (p*k))) :
    ∃ η : C(Circle,T), Function.Injective η ∧ range η = range γ ∧ η.Homotopic (model 1 k) := by
  rcases hp with rfl|rfl
  · exact ⟨γ,hi,rfl,by simpa only [one_mul] using w⟩
  let rev : C(Circle,Circle) := ⟨fun z => z⁻¹,by fun_prop⟩
  have eq : (model (-1) ((-1)*k)).comp rev = model 1 k := by
    ext z <;> simp [model,rev]
  refine ⟨γ.comp rev,hi.comp inv_injective,?_,?_⟩
  · change range (γ ∘ rev) = _
    rw [range_comp,show range rev = univ from range_eq_univ.mpr inv_surjective, image_univ]
  · rw [← eq]
    exact w.comp (.refl rev)

theorem orient (hr : 0 < r) (he : solid r ⊆ e.source) (h : Compression e r) :
    ∃ (γ : C(Circle,T)) (k : ℤ), Function.Injective γ ∧ Embedded e r γ ∧
      γ.Homotopic (model 1 k) := by
  obtain ⟨γ,hi,ess,d⟩ := h
  obtain ⟨p,k,hp,w⟩ := slope hr he hi ess d
  obtain ⟨η,hη,same,h⟩ := orient_image hi hp w
  refine ⟨η,k,hη,?_,h⟩
  unfold Embedded
  rw [same]
  exact d

/-- An essential normal disk with no slope, marking, or chosen orientation. -/
def EssentialDisk (C : Chart P e r) (x : Vec t) : Prop :=
  ∃ a : Admissible P x, Joined a.2.1 a.1 ∧
    0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
    ∃ γ : C(Circle,T), Function.Injective γ ∧
      piece C a.2.1 a.1 ∩ e '' wall r = e '' (atRadius r '' range γ) ∧ Essential γ

theorem essential_disk_iff (C : Chart P e r) (x : Vec t) :
    EssentialDisk C x ↔ Candidate C x := by
  constructor
  · rintro ⟨a,c,b,s,γ,hi,he,ess⟩
    obtain ⟨R⟩ := HKEmbedded.realize C.orient _ _ c b s
    obtain ⟨d⟩ := push_disk C R
    have hb : d.f '' rim = e '' (atRadius r '' range γ) := by
      rw [← he,← d.image]
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨mem_range_self _,(d.proper z).mpr hz⟩
      · rintro ⟨⟨z,rfl⟩,hz⟩
        exact ⟨z,(d.proper z).mp hz,rfl⟩
    obtain ⟨p,k,w⟩ := sphere_disk_winding C.positive C.source d.emb hb (disc_avoids d)
    obtain ⟨η,hη,same,h⟩ := orient_image hi (HKPrimitive.longitudinal hi (ess.nonzero w) w) w
    exact ⟨k,a,c,b,s,η,hη,by rw [same,he],h⟩
  · rintro ⟨k,a,c,b,s,γ,hi,hb,w⟩
    exact ⟨a,c,b,s,γ,hi,hb,(HKPeriods.essential_iff w).mpr (.inl one_ne_zero)⟩

/-- A normalisation obligation about an embedded disk in a triangulated
exterior. No unknot or decision predicate occurs. A free homotopy on the
torus suffices. The boundary need not remain pointwise fixed. -/
def NormalForm (C : Chart P e r) : Prop :=
  ∀ γ : C(Circle,T), Function.Injective γ → Essential γ → Embedded e r γ →
    ∃ (x : Vec t) (h : Admissible P x), Joined h.2.1 h.1 ∧
      0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
      ∃ η : C(Circle,T), Function.Injective η ∧
        piece C h.2.1 h.1 ∩ e '' wall r = e '' (atRadius r '' range η) ∧ η.Homotopic γ

theorem candidate (C : Chart P e r) (reg : NormalForm C) (h : Compression e r) :
    ∃ x, Candidate C x := by
  obtain ⟨γ,k,hi,d,w⟩ := orient C.positive C.source h
  have ess := (HKPeriods.essential_iff w).mpr (.inl one_ne_zero)
  obtain ⟨x,a,c,b,s,η,hη,hb,u⟩ := reg γ hi ess d
  exact ⟨x,k,a,c,b,s,η,hη,hb,u.trans w⟩

end HKRim
end