import MyMathProject.TopologyPilot.HKSpace
import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The ambient-isotopy target of the recognition problem

The knot is not oriented or parametrised. Ambient isotopies on S³ need
not fix infinity. An isotopy of Euclidean space extends across infinity
by HKSpace.extend_continuous, with the full time parameter.
-/

noncomputable section
namespace HKSpace
open HKDisk Set OnePoint Topology

abbrev S3 := OnePoint E

/-- Transport to the unit sphere in Euclidean four-space if desired. -/
def toSphere : S3 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [E])

def inSphere (K : Set E) : Set S3 := OnePoint.some '' K

def Ambient3 (K L : Set S3) : Prop :=
  ∃ F : unitInterval → S3 ≃ₜ S3,
    Continuous (fun p : unitInterval × S3 => F p.1 p.2) ∧
    Continuous (fun p : unitInterval × S3 => (F p.1).symm p.2) ∧
    F 0 = Homeomorph.refl S3 ∧ F 1 '' K = L

def Unknot (K : Set S3) : Prop := Ambient3 K (inSphere standard)

def Spans (K : Set S3) : Prop :=
  ∃ f : disk → S3, IsEmbedding f ∧ f '' rim = K

theorem extend_ambient {K L : Set E} (h : Ambient K L) :
    Ambient3 (inSphere K) (inSphere L) := by
  obtain ⟨F,c,d,h0,h1⟩ := h
  refine ⟨fun t => (F t).onePointCongr, extend_continuous F c d,
    extend_continuous (fun t => (F t).symm) d c, ?_, ?_⟩
  · change (F 0).onePointCongr = _
    rw [h0]
    ext x
    induction x using OnePoint.rec <;> rfl
  · unfold inSphere
    rw [← h1,image_image,image_image]
    rfl

theorem Unknot.spans {K : Set S3} (h : Unknot K) : Spans K := by
  obtain ⟨F,_,_,_,h1⟩ := h
  refine ⟨(F 1).symm ∘ OnePoint.some ∘ (Subtype.val : disk → E),
    (F 1).symm.isEmbedding.comp (isOpenEmbedding_coe.isEmbedding.comp
      IsEmbedding.subtypeVal), ?_⟩
  rw [Set.image_comp, Set.image_comp, val_image_rim]
  change (F 1).symm '' inSphere standard = K
  rw [← h1, Set.image_image]
  simp

theorem ambient_restrict {K L : Set S3} (h : Ambient3 K L) :
    ∃ f : unitInterval → K → S3, Continuous (fun p : unitInterval × K => f p.1 p.2) ∧
      (∀ t, IsEmbedding (f t)) ∧ (∀ x, f 0 x = x.val) ∧ Set.range (f 1) = L := by
  obtain ⟨F,c,_,a,b⟩ := h
  refine ⟨fun t x => F t x, c.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)),
    fun t => (F t).isEmbedding.comp IsEmbedding.subtypeVal, fun x => ?_, ?_⟩
  · change F 0 x = _
    rw [a]; rfl
  · rw [← b]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_, y.property, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩

end HKSpace
