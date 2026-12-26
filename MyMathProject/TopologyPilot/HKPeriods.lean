import MyMathProject.TopologyPilot.HKBoundary
import MyMathProject.TopologyPilot.HKDegree
import MyMathProject.TopologyPilot.HKDiskClassify
import MyMathProject.TopologyPilot.HKDiskEssential

/-!
# Mod-two slopes and boundary intersection certificates

Two edge markings represent the two coordinate directions. A certificate
compares the actual normal intersection numbers to a slope combination,
up to a vertex colouring. Only the reverse implication requires that the
two markings be independent modulo such colourings.

This file checks the algebra and winding implications of a supplied
certificate. It does not assume that any particular marking or a slope
calculated from an unrelated curve gives a certificate.
-/

namespace HKPeriods
open HKTile HKSearch HKBoundary HKDisk.Tube

variable {t : ℕ} {P : Triangulation t} {x : Vec t} {p q : ℤ}

/-- Local edge representatives carry two bits. Only representatives
lying in boundary triangles are used. -/
structure Marking (P : Triangulation t) where
  A : Edge t → Bool
  B : Edge t → Bool

/-- Vertex colourings agree at each identification of a vertex of a face. -/
def Compatible (P : Triangulation t) (c : V t → Bool) : Prop :=
  ∀ g ∈ P.pairs, ∀ v : Vertex, v ≠ g.src.2 → c (g.src.1,v) = c (g.dst.1,g.perm v)

/-- A boundary edge function is a difference of compatible vertex colours. -/
def Paintable (P : Triangulation t) (a : Edge t → Bool) : Prop :=
  ∃ c : V t → Bool, Compatible P c ∧
    ∀ f ∈ boundaryFaces P, ∀ u v : Vertex, ∀ h : u < v, u ≠ f.2 → v ≠ f.2 →
      (c (f.1,u) ^^ c (f.1,v)) = a (f.1,⟨(u,v),h⟩)

/-- Coefficient in the two-element field, including for negative slopes. -/
def bit (p : ℤ) : Bool := decide (p % 2 = 1)

/-- Actual normal edge intersection count reduced modulo two. -/
def actual (x : Vec t) (e : Edge t) : Bool := decide (eval (edgeCoeff e) x % 2 = 1)

def Marking.combo (m : Marking P) (a b : Bool) (e : Edge t) : Bool :=
  (a && m.A e) ^^ (b && m.B e)

/-- Exact agreement of the measured edge data and the mod-two slope
combination after adding the difference of one compatible colouring. -/
def Fit (m : Marking P) (x : Vec t) (p q : ℤ) : Prop :=
  Paintable P (fun e => actual x e ^^ m.combo (bit p) (bit q) e)

/-- None of the three nonzero combinations is a vertex difference. -/
def Independent (m : Marking P) : Prop :=
  ∀ a b : Bool, a = true ∨ b = true → ¬ Paintable P (m.combo a b)

variable {m : Marking P}

theorem fit_iff : Fit m x p q ↔
    ∃ c : V t → Bool, Compatible P c ∧
      ∀ f ∈ boundaryFaces P, ∀ u v : Vertex, ∀ h : u < v, u ≠ f.2 → v ≠ f.2 →
        actual x (f.1,⟨(u,v),h⟩) =
          (m.combo (bit p) (bit q) (f.1,⟨(u,v),h⟩) ^^ (c (f.1,u) ^^ c (f.1,v))) := by
  have step : ∀ a b d : Bool, d = (a ^^ b) ↔ a = (b ^^ d) := by decide
  constructor
  · rintro ⟨c,hc,he⟩
    exact ⟨c,hc,fun f hf u v h hu hv => (step _ _ _).mp (he f hf u v h hu hv)⟩
  · rintro ⟨c,hc,he⟩
    exact ⟨c,hc,fun f hf u v h hu hv => (step _ _ _).mpr (he f hf u v h hu hv)⟩

theorem Paintable.zero (P : Triangulation t) : Paintable P (fun _ => false) :=
  ⟨fun _ => false, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

theorem Paintable.xor {a b : Edge t → Bool} (ha : Paintable P a) (hb : Paintable P b) :
    Paintable P (fun e => a e ^^ b e) := by
  obtain ⟨c,hc,h₁⟩ := ha
  obtain ⟨d,hd,h₂⟩ := hb
  refine ⟨fun v => c v ^^ d v, ?_, ?_⟩
  · intro g hg i hi
    exact congrArg₂ Bool.xor (hc g hg i hi) (hd g hg i hi)
  · intro f hf u v h hu hv
    dsimp only
    rw [← h₁ f hf u v h hu hv, ← h₂ f hf u v h hu hv]
    rw [Bool.xor_assoc, Bool.xor_assoc, Bool.xor_left_comm (d _)]

theorem Fit.paintable_iff (fit : Fit m x p q) :
    Coboundary P x ↔ Paintable P (m.combo (bit p) (bit q)) := by
  let b := m.combo (bit p) (bit q)
  change Paintable P (actual x) ↔ Paintable P b
  change Paintable P (fun e => actual x e ^^ b e) at fit
  have l : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide
  have r : ∀ u v : Bool, ((u ^^ v) ^^ v) = u := by decide
  exact ⟨fun h => by simpa only [l] using h.xor fit,
         fun h => by simpa only [r] using fit.xor h⟩

theorem Fit.odd_iff_unpaintable (fit : Fit m x p q) :
    HKParity.OddLoop (equations P x) ↔ ¬ Paintable P (m.combo (bit p) (bit q)) := by
  rw [← HKBoundary.odd_iff, odd_iff_not_coboundary, fit.paintable_iff]

theorem Fit.nonzero_mod_two (fit : Fit m x p q) (o : HKParity.OddLoop (equations P x)) :
    bit p = true ∨ bit q = true := by
  by_contra! he
  apply fit.odd_iff_unpaintable.mp o
  rw [Bool.eq_false_iff.mpr he.1, Bool.eq_false_iff.mpr he.2]
  exact Paintable.zero P

theorem Fit.odd_iff (fit : Fit m x p q) (ind : Independent m) :
    HKParity.OddLoop (equations P x) ↔ bit p = true ∨ bit q = true :=
  ⟨fit.nonzero_mod_two,fun h => fit.odd_iff_unpaintable.mpr (ind _ _ h)⟩

theorem Fit.nonzero (fit : Fit m x p q) (o : HKParity.OddLoop (equations P x)) :
    p ≠ 0 ∨ q ≠ 0 := by
  have hh := fit.nonzero_mod_two o
  simp only [bit,decide_eq_true_eq] at hh
  omega

theorem Fit.odd_of_primitive (fit : Fit m x p q) (ind : Independent m)
    (prim : IsCoprime p q) : HKParity.OddLoop (equations P x) := by
  apply (fit.odd_iff ind).mpr
  simp only [bit, decide_eq_true_eq]
  by_contra! h
  have hu : IsUnit (2:ℤ) := prim.isUnit_of_dvd' (by omega) (by omega)
  have : (2:ℤ) ∣ 1 := hu.dvd
  omega

theorem Fit.odd_of_one (fit : Fit m x 1 q) (ind : Independent m) :
    HKParity.OddLoop (equations P x) :=
  (fit.odd_iff ind).mpr (Or.inl rfl)

noncomputable section

variable {γ : C(Circle,T)}

/-- The two exponents of a torus model are uniquely determined by
the homotopy class. Apply degree uniqueness to the two projections. -/
theorem model_unique {a b : ℤ} (w : ContinuousMap.Homotopic (model p q) (model a b)) :
    p = a ∧ q = b := by
  refine ⟨HKDegree.unique ?_,HKDegree.unique ?_⟩
  · exact (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(T,Circle))).comp w
  · exact (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(T,Circle))).comp w

theorem essential_iff (w : ContinuousMap.Homotopic γ (model p q)) :
    Essential γ ↔ p ≠ 0 ∨ q ≠ 0 := by
  constructor
  · intro h
    by_contra! hz
    exact h (by rwa [hz.1,hz.2] at w)
  · intro hn h
    obtain ⟨hp,hq⟩ := model_unique (w.symm.trans h)
    exact hn.elim (fun h' => h' hp) (fun h' => h' hq)

/-- Soundness uses the measured parity certificate alone. The curve need
not be simple, and the markings need not be independent. -/
theorem Fit.essential (fit : Fit m x p q) (w : ContinuousMap.Homotopic γ (model p q))
    (o : HKParity.OddLoop (equations P x)) : Essential γ :=
  (essential_iff w).mpr (fit.nonzero o)

/-- For a simple curve the classification input is used solely to supply
primitivity in the reverse direction. -/
theorem Fit.odd_iff_essential (fit : Fit m x p q) (ind : Independent m)
    (classification : TorusClassification) (simple : Function.Injective γ)
    (w : ContinuousMap.Homotopic γ (model p q)) :
    HKParity.OddLoop (equations P x) ↔ Essential γ :=
  ⟨fit.essential w,fun he => fit.odd_of_primitive ind
    (classification γ p q simple ((essential_iff w).mp he) w).1⟩

end
end HKPeriods
