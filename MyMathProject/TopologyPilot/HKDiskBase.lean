import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-! Three-dimensional ambient isotopy and the necessary spanning disk.
    Knots are compared as subsets, without a choice of parametrization. -/

noncomputable section
namespace HKDisk

open Set Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The round unit circle in the horizontal plane. -/
def standard : Set E := {x | ‖x‖ = 1 ∧ x 2 = 0}

/-- The closed Euclidean unit disk in the same plane. -/
def disk : Set E := {x | ‖x‖ ≤ 1 ∧ x 2 = 0}

theorem standard_subset_disk : standard ⊆ disk := fun _ hx => ⟨hx.1.le, hx.2⟩

/-- The boundary is taken in the plane of the disk. -/
def rim : Set disk := Subtype.val ⁻¹' standard

theorem val_image_rim : (Subtype.val : disk → E) '' rim = standard := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy,
    fun hx => ⟨⟨x, standard_subset_disk hx⟩, hx, rfl⟩⟩

/-- A topologically embedded disk with prescribed boundary. -/
def BoundsDisk (K : Set E) : Prop :=
  ∃ f : disk → E, IsEmbedding f ∧ f '' rim = K

/-- A path from the identity through homeomorphisms of all of three-space,
    with both evaluation and inverse evaluation jointly continuous. -/
def Ambient (K L : Set E) : Prop :=
  ∃ F : unitInterval → E ≃ₜ E,
    Continuous (fun p : unitInterval × E => F p.1 p.2) ∧
    Continuous (fun p : unitInterval × E => (F p.1).symm p.2) ∧
    F 0 = Homeomorph.refl E ∧ F 1 '' K = L

namespace Ambient

variable {K L M : Set E}

@[refl] theorem refl (K : Set E) : Ambient K K := by
  exact ⟨fun _ => Homeomorph.refl E, continuous_snd, continuous_snd, rfl, image_id _⟩

@[symm] theorem symm (h : Ambient K L) : Ambient L K := by
  obtain ⟨F, c, d, a, rfl⟩ := h
  refine ⟨fun t => (F t).symm, d, c, ?_, ?_⟩
  · change (F 0).symm = Homeomorph.refl E
    rw [a]; rfl
  · rw [image_image]
    simp

@[trans] theorem trans (h : Ambient K L) (g : Ambient L M) : Ambient K M := by
  obtain ⟨F, c, d, a, b⟩ := h
  obtain ⟨G, u, v, s, t⟩ := g
  refine ⟨fun r => (F r).trans (G r), u.comp (continuous_fst.prodMk c),
    d.comp (continuous_fst.prodMk v), ?_, ?_⟩
  · change (F 0).trans (G 0) = Homeomorph.refl E
    rw [a, s]; rfl
  · change (G 1 ∘ F 1) '' K = M
    rw [← t, ← b, image_image]
    rfl

theorem homeomorph (h : Ambient K L) : ∃ e : E ≃ₜ E, e '' K = L := by
  obtain ⟨F, _, _, _, b⟩ := h
  exact ⟨F 1, b⟩

theorem map_disk (h : Ambient K L) (b : BoundsDisk K) : BoundsDisk L := by
  obtain ⟨e, he⟩ := h.homeomorph
  obtain ⟨f, hf, eq⟩ := b
  exact ⟨e ∘ f, e.isEmbedding.comp hf, by rw [← he, ← eq, image_image]; rfl⟩

theorem boundsDisk (h : Ambient K standard) : BoundsDisk K :=
  h.symm.map_disk ⟨Subtype.val, IsEmbedding.subtypeVal, val_image_rim⟩

end Ambient
end HKDisk

