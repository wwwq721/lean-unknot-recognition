import MyMathProject.TopologyPilot.HKTileEmbedding
import MyMathProject.TopologyPilot.HKSurface
import MyMathProject.TopologyPilot.HKTests

/-!
# An accepted coordinate vector really embeds as a proper disk

The conclusion is in the actual *three-dimensional quotient* of the
tetrahedra. A parameter belongs to the disk rim exactly when its image
is on a free face. The definition does not presuppose a manifold, a
torus, the knot type or the list of basic solutions.
-/
noncomputable section
namespace HKEmbedded
open HKTile HKTile.Straight HKTile.Word HKConnect HKRecognized
open HKSearch HKDescent Set Topology
open scoped Classical

variable {t : ℕ} {P : Triangulation t} {x : Vec t}

structure Realization (hc : compatible x) (hm : Matches P x) where
  map : HKDisk.disk → Ambient P
  embeds : IsEmbedding map
  proper : ∀ z, map z ∈ HKTile.Straight.boundary P ↔ z ∈ HKDisk.rim
  exact_image : range map = range (embed hc hm)

theorem realize (O : Orientation P) (hc : compatible x) (hm : Matches P x)
    (hp : Joined hc hm) (hb : 0 < HKSearch.boundary P x) (he : cellEuler P x = 1) :
    Nonempty (Realization hc hm) := by
  obtain ⟨f,hf⟩ := HKSurface.parametrized O hc hm hp hb he
  refine ⟨⟨embed hc hm ∘ f,(embed_closedEmbedding hc hm).isEmbedding.comp
    f.isEmbedding,fun z => ?_,?_⟩⟩
  · rw [Function.comp_apply,embed_boundary_iff,←hf]
    exact f.injective.mem_set_image
  · rw [range_comp,f.surjective.range_eq,image_univ]

/-- Quantifies over all compatible matching vectors, not just a list. -/
def ProperNormalDisk (P : Triangulation t) : Prop :=
  ∃ x : Vec t, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
    0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
    HKParity.OddLoop (HKBoundary.equations P x) ∧ Nonempty (Realization h.2.1 h.1)

theorem sound (O : Orientation P) (hp : HKBoundary.recognize P = true) :
    ProperNormalDisk P := by
  obtain ⟨x,h,c,b,k,o,_⟩ := HKSurface.found O hp
  exact ⟨x,h,c,b,k,o,realize O _ _ c b k⟩

theorem normal (h : ProperNormalDisk P) : HKEfficient.Normal P := by
  obtain ⟨x,a,c,_,k,o,_⟩ := h
  exact ⟨x,a,c,by rw [k]; decide,o⟩

theorem correct (O : Orientation P) (ht : HKEfficient.check P = true) :
    HKBoundary.recognize P = true ↔ ProperNormalDisk P :=
  ⟨sound O,fun h => (HKEfficient.correct O ht).mpr (normal h)⟩

theorem general (O : Orientation P) :
    HKBoundary.recognize P = true ↔
      ∃ x : Vec t, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
        0 < HKSearch.boundary P x ∧ cellEuler P x = 1 ∧
        HKParity.OddLoop (HKBoundary.equations P x) ∧
        Nonempty (Realization h.2.1 h.1) ∧ Clean P x := by
  rw [HKSurface.clean O]
  constructor
  · rintro ⟨x,h,c,b,k,o,_,s⟩
    exact ⟨x,h,c,b,k,o,realize O _ _ c b k,s⟩
  · rintro ⟨x,h,c,b,k,o,_,s⟩
    exact ⟨x,h,c,b,k,o,HKSurface.parametrized O _ _ c b k,s⟩

theorem examples :
    ProperNormalDisk HKExamples.solid ∧ ¬ ProperNormalDisk HKB5.P :=
  ⟨sound HKTests.solidOrientation HKTests.positive.1,
    fun h => HKTests.negative.2 (normal h)⟩

end HKEmbedded