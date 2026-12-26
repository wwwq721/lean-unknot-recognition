import MyMathProject.TopologyPilot.HKPeripheral
import MyMathProject.TopologyPilot.HKDiskSphereTube

/-!
# The standard longitude of a tubular neighbourhood of an ambient unknot

Fix an arbitrary framing of the knot. For an ambient unknot some integer k
gives the *specific simple curve* (z,z^k) on the boundary. The curve
bounds a continuous disk in the exterior. No appeal to Dehn's lemma, a
classification of torus curves, or a regular-position assertion is made.
-/
noncomputable section
namespace HKLongitude
open HKSpace HKDisk HKDisk.Tube HKExterior Set Topology
variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M} {r : ℝ}

theorem outside_avoids (hr : 0 < r) {y : M} (h : y ∈ exterior e r) :
    y ∉ e '' core :=
  fun a => h (image_mono (core_inside hr) a)

theorem wall_outside (hr : 0 < r) (he : solid r ⊆ e.source) (z : T) :
    e (atRadius r z) ∈ exterior e r := by
  rintro ⟨a,h,ha⟩
  have eqa := e.injOn (he ⟨trivial,Metric.ball_subset_closedBall h.2⟩)
    (he (level_mem hr.le z)) ha
  rw [eqa,inside_iff] at h
  simp [atRadius,abs_of_pos hr] at h

def shellMap (hr : 0 < r) (he : solid r ⊆ e.source) :
    C(T,exterior e r) :=
  ⟨fun z => ⟨_,wall_outside hr he z⟩,
    Continuous.subtype_mk
      (e.continuousOn.comp_continuous (show Continuous (atRadius r) by
        unfold atRadius; fun_prop) (fun z => he (level_mem hr.le z))) _⟩

def Bounds (g : C(Circle,T)) (e : OpenPartialHomeomorph X M) (r : ℝ) : Prop :=
  ∃ D : C(unitInterval × Circle,M), (∀ z, D (0,z) = D (0,1)) ∧
    (∀ p, D p ∈ exterior e r) ∧ ∀ z, D (1,z) = e (atRadius r (g z))

theorem bounds_homotopy (hr : 0 < r) (he : solid r ⊆ e.source)
    {g h : C(Circle,T)} (b : Bounds g e r) (hom : ContinuousMap.Homotopic g h) :
    Bounds h e r := by
  obtain ⟨D,h0,hd,h1⟩ := b
  let S := shellMap hr he
  let v : exterior e r := ⟨D (0,1),hd _⟩
  have hb : ContinuousMap.Homotopic (ContinuousMap.const Circle v) (S.comp g) := by
    refine ⟨⟨⟨fun x => ⟨D x,hd x⟩,D.continuous.subtype_mk _⟩,?_,?_⟩⟩
    · exact fun z => Subtype.ext (h0 z)
    · exact fun z => Subtype.ext (h1 z)
  obtain ⟨F⟩ := hom
  have hf : ContinuousMap.Homotopic (S.comp g) (S.comp h) := by
    exact ⟨⟨⟨fun x => S (F x),S.continuous.comp F.continuous⟩,
      fun z => congrArg S (F.apply_zero z),fun z => congrArg S (F.apply_one z)⟩⟩
  obtain ⟨D'⟩ := hb.trans hf
  refine ⟨⟨fun x => (D' x).val,continuous_subtype_val.comp D'.continuous⟩,?_,
    fun p => (D' p).property,fun z => congrArg Subtype.val (D'.apply_one z)⟩
  exact fun z => congrArg Subtype.val ((D'.apply_zero z).trans (D'.apply_zero 1).symm)

def sectionCurve (k : ℤ) : C(Circle,T) := ⟨fun z => (z,z^k),by fun_prop⟩

theorem simple (k : ℤ) : Function.Injective (sectionCurve k) :=
  fun _ _ h => congrArg Prod.fst h

theorem essential (k : ℤ) : Essential (sectionCurve k) := by
  intro h
  have hh := fst_winding h
  have he : (⟨fun z => (sectionCurve k z).1,(sectionCurve k).continuous.fst⟩ :
      C(Circle,Circle)) = power 1 := by ext z; simp [sectionCurve,power]
  rw [he] at hh
  exact one_ne_zero (HKDegree.unique hh)

theorem existence {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ k : ℤ, Function.Injective (sectionCurve k) ∧ Essential (sectionCurve k) ∧
      Bounds (sectionCurve k) e r := by
  obtain ⟨g,_,deg,D,h0,hd,h1⟩ := unknot_peripheral hr he h
  obtain ⟨p,k,hom⟩ := sphere_winding hr he h0 (fun a => outside_avoids hr (hd a)) h1
  obtain rfl : p = 1 := deg p _ hom
  have hm : model 1 (1 * k) = sectionCurve k := by ext z <;> simp [model,sectionCurve]
  rw [hm] at hom
  exact ⟨k,simple k,essential k,bounds_homotopy hr he ⟨D,h0,hd,h1⟩ hom⟩

end HKLongitude