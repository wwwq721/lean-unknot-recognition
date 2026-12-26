import MyMathProject.TopologyPilot.HKCrossings
import MyMathProject.TopologyPilot.HKPresentation

/-!
# Intersection cardinality on the actual boundary torus

The simple curve is parametrised once. Count actual *points* of
intersection with the distinguished meridian, in the ambient 3-sphere.
Only local transverse angle data, not a global parity law, is requested.
-/
noncomputable section
namespace HKTorusCount
open HKCrossings HKDisk.Tube HKSpace HKExterior Set Real
variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {γ : C(Circle,T)}

def first (γ : C(Circle,T)) : C(Circle,Circle) := ⟨fun z => (γ z).1,γ.continuous.fst⟩

def Regular (γ : C(Circle,T)) : Prop := ∃ a n, Trace (first γ) a (a+τ) n

def level (e : OpenPartialHomeomorph X S3) (r : ℝ) (z : T) : S3 := e (atRadius r z)

def meridian (e : OpenPartialHomeomorph X S3) (r : ℝ) : Set S3 :=
  level e r '' {z : T | z.1 = 1}

theorem exp_covers (a : ℝ) (z : Circle) :
    ∃ t ∈ Ico a (a+τ), Circle.exp t = z := by
  obtain ⟨b,rfl⟩ := Circle.exp_surjective z
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico tau_pos b a
  refine ⟨_,hm,?_⟩
  rw [Circle.exp_sub,zsmul_eq_mul,Circle.exp_int_mul_two_pi,div_one]

theorem inject (hr : 0 < r) (he : solid r ⊆ e.source) :
    Function.Injective (level e r) := by
  intro z w h
  have eq := e.injOn (he (level_mem hr.le z)) (he (level_mem hr.le w)) h
  refine Prod.ext (congrArg (fun v : X => v.1) eq) (Subtype.ext ?_)
  have v : r • (z.2 : ℂ) = r • (w.2 : ℂ) := congrArg Prod.snd eq
  exact smul_right_injective ℂ hr.ne' v

theorem image_contacts (hr : 0 < r) (he : solid r ⊆ e.source) (a : ℝ) :
    (level e r ∘ γ ∘ Circle.exp) '' contacts (first γ) a (a+τ) =
    (e '' (atRadius r '' range γ)) ∩ meridian e r := by
  ext y
  constructor
  · rintro ⟨t,⟨_,ht⟩,rfl⟩
    exact ⟨⟨_,⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,⟨_,ht,rfl⟩⟩
  · rintro ⟨⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩,⟨w,hw,eq⟩⟩
    have h := inject hr he (show level e r w = level e r (γ z) from eq)
    obtain ⟨t,ht,rfl⟩ := exp_covers a z
    exact ⟨t,⟨ht,by rw [h] at hw; exact hw⟩,rfl⟩

theorem count (hr : 0 < r) (he : solid r ⊆ e.source)
    (inj : Function.Injective γ) {n : ℕ} {a : ℝ}
    (trace : Trace (first γ) a (a+τ) n) :
    ((e '' (atRadius r '' range γ)) ∩ meridian e r).Finite ∧
    ((e '' (atRadius r '' range γ)) ∩ meridian e r).ncard = n := by
  rw [← image_contacts hr he a]
  have expi : InjOn Circle.exp (Ico a (a+τ)) :=
    Circle.exp_injOn_Ico (by unfold τ; linarith)
  have hi : InjOn (level e r ∘ γ ∘ Circle.exp) (contacts (first γ) a (a+τ)) :=
    fun _ ha _ hb eq => expi ha.1 hb.1 (inj (inject hr he eq))
  exact ⟨trace.count.1.image _,hi.ncard_image.trans trace.count.2⟩

theorem parity_of_intersections (hr : 0 < r) (he : solid r ⊆ e.source)
    (inj : Function.Injective γ) (reg : Regular γ)
    {p q : ℤ} (w : ContinuousMap.Homotopic γ (model p q)) :
    p % 2 = (((e '' (atRadius r '' range γ)) ∩ meridian e r).ncard : ℤ) % 2 := by
  obtain ⟨a,n,tr⟩ := reg
  rw [(count hr he inj tr).2]
  exact parity (fst_winding w) tr

end HKTorusCount