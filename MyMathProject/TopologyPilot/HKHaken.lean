import MyMathProject.TopologyPilot.HKCriterion

/-!
# Conditional Haken theorem for an exterior given by a face pairing

The geometric inputs are separate propositions with definitions, never
axioms. In particular a proof of the universal normalisation theorem is
*not* present here. See Lackenby, Algorithms in 3-manifold theory,
Theorems 5.5, 6.6 and 6.8. The alternative finite check can discharge
the summand condition on individual triangulations.
-/
noncomputable section
namespace HKHaken
open HKSpace HKDisk HKDisk.Tube HKExterior HKLongitude HKPresentation HKCriterion
open HKTile HKSearch HKRecognized HKPeriods HKDescent Set Topology
variable {t : ℕ} {P : Triangulation t} {e : OpenPartialHomeomorph X S3} {r : ℝ}

/-- Only two combinations need to be nontrivial for the reverse direction. -/
def Detects (m : Marking P) : Prop :=
  ∀ b : Bool, ¬ Paintable P (m.combo true b)

theorem detects_of_independent {m : Marking P} (h : Independent m) : Detects m :=
  fun b => h true b (.inl rfl)

/-- The boundary class is measured geometrically, before any parity test. -/
def Longitude (C : Chart P e r) (k : ℤ) (x : Vec t) : Prop :=
  ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
    0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
    ∃ γ : C(Circle,T),
      Function.Injective γ ∧ piece C h.2.1 h.1 ∩ e '' wall r = e '' (atRadius r '' range γ) ∧
      ContinuousMap.Homotopic γ (model 1 k)

/-- Relative normal form for an embedded disk. No basic-vector assumption,
parity assumption or reference to the Boolean answer occurs in this property. -/
def Normalize (C : Chart P e r) : Prop :=
  ∀ k, Embedded e r (sectionCurve k) → ∃ x, Longitude C k x

def Candidate (C : Chart P e r) (x : Vec t) : Prop := ∃ k, Longitude C k x

/-- The only exceptional summands to be ruled out at minimum weight. -/
def Exclusion (C : Chart P e r) : Prop :=
  ∀ x, Candidate C x → (∀ y, Candidate C y → weight P x ≤ weight P y) → Clean P x

theorem candidate_data {C : Chart P e r} {m : Marking P} (ind : Detects m)
    (periods : PeriodLaw C m) {x : Vec t} (h : Candidate C x) :
    Admissible P x ∧ DiscData P x ∧
      ∃ a : Admissible P x, Joined a.2.1 a.1 ∧
        HKParity.OddLoop (HKBoundary.equations P x) := by
  obtain ⟨k,a,c,b,s,γ,hi,he,w⟩ := h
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
  have ho := (periods d γ 1 k hi hb w).odd_iff_unpaintable.mpr (ind (bit k))
  have z := (HKBoundary.odd_iff_not_coboundary P x).mp ((HKBoundary.odd_iff P x).mpr ho)
  exact ⟨a,⟨b,s,z⟩,a,c,ho⟩

theorem candidate_of_unknot (C : Chart P e r)
    (dehn : Dehn e r) (reg : Normalize C) (h : Unknot (e '' core)) :
    ∃ x, Candidate C x := by
  obtain ⟨k,hk⟩ := longitude_embedded C.positive C.source dehn h
  obtain ⟨x,hx⟩ := reg k hk
  exact ⟨x,k,hx⟩

theorem minimal {C : Chart P e r} (h : ∃ x, Candidate C x) :
    ∃ x, Candidate C x ∧ ∀ y, Candidate C y → weight P x ≤ weight P y := by
  classical
  have hex : ∃ n, ∃ x, Candidate C x ∧ weight P x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,hw⟩ := Nat.find_spec hex
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [hw]
  exact Nat.find_min' hex ⟨y,hy,rfl⟩

theorem search_complete (C : Chart P e r) {m : Marking P} (ind : Detects m)
    (periods : PeriodLaw C m) (reduce : Exclusion C ∨ HKEfficient.check P = true)
    (h : ∃ x, Candidate C x) : HKBoundary.recognize P = true := by
  obtain ⟨x,hx,least⟩ := minimal h
  obtain ⟨a,data,a',joined,odd⟩ := candidate_data ind periods hx
  rcases reduce with red | check
  · exact (HKEuler.recognize_clean C.orient).mpr ⟨x,a,data,red x hx least⟩
  · apply (HKEfficient.correct C.orient check).mpr
    exact ⟨x,a',joined,by rw [data.2.1]; decide,odd⟩

/-- Inputs include explicit mathematical obligations, not just a knot.
The judgment `Unknot` means an ambient isotopy of the entire three-sphere. -/
theorem conditional (C : Chart P e r)
    (m : Marking P) (ind : Detects m) (periods : PeriodLaw C m)
    (flat : Flat C) (classify : TorusClassification)
    (dehn : Dehn e r) (reg : Normalize C)
    (reduce : Exclusion C ∨ HKEfficient.check P = true) :
    HKBoundary.recognize P = true ↔ Unknot (e '' core) :=
  ⟨HKCriterion.sound C m periods flat classify, fun h =>
    search_complete C ind periods reduce (candidate_of_unknot C dehn reg h)⟩

/-- In the negative branch the additional chart regularity and torus
classification are not needed. -/
theorem negative (C : Chart P e r)
    (m : Marking P) (ind : Detects m) (periods : PeriodLaw C m)
    (dehn : Dehn e r) (reg : Normalize C)
    (reduce : Exclusion C ∨ HKEfficient.check P = true)
    (result : HKBoundary.recognize P = false) : ¬ Unknot (e '' core) := by
  intro h
  have ht := search_complete C ind periods reduce (candidate_of_unknot C dehn reg h)
  simp [result] at ht

end HKHaken