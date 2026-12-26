import MyMathProject.TopologyPilot.HKPolygonBoundaryCancel
import MyMathProject.TopologyPilot.HKPolygonFamilyDisk

/-! # The disk criterion with the entire boundary identified

The comparison is an equality of sets in the closed disk. This identifies
all points of all free sides, including the vertices, and excludes any
additional boundary points.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {F E V : Type} [DecidableEq E] [Fintype F]
  {f : Dart E → V} {W : F → List (Dart E)}

theorem rim_eq_freeImages : rim W = freeImages (region W) (uses W) := by
  ext x
  constructor
  · rintro ⟨e,t,i,z,he,hz,rfl⟩
    exact ⟨e,t,(i,z),he,hz,rfl⟩
  · rintro ⟨e,t,⟨i,z⟩,he,hz,rfl⟩
    exact ⟨e,t,i,z,he,hz,rfl⟩

variable [TopologicalSpace F] [DecidableEq V]

private theorem single_boundary [Subsingleton F] (hw : ∀ i, Closed f (W i))
    (hp : ∀ e, uses W e ≤ 2) (hf : ∃ e, uses W e = 1)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    Carries (rim W) outer := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨i,_⟩ := mem_allEdges.mp (mem_allEdges_iff_uses.mpr (show 0 < uses W a by omega))
  let : Unique F := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  let H : F × Disk ≃ₜ Disk :=
    ⟨⟨Prod.snd,fun x => (i,x),fun x => Prod.ext (Subsingleton.elim _ _) rfl,fun _ => rfl⟩,
      continuous_snd,continuous_const.prodMk continuous_id⟩
  have hs : ∀ e, uses W e = (labels (W i)).count e := by
    intro e
    simp [uses, Finset.univ_unique, show (default:F) = i from rfl]
  have hc : Carries (rim W) (wordRim (W i)) := by
    rw [rim_eq_freeImages]
    apply homeo_free H
    · intro e t
      ext z
      constructor
      · rintro ⟨⟨k,x⟩,hx,rfl⟩
        rw [Subsingleton.elim i k]
        exact hx
      · intro hz
        exact ⟨(i,z),hz,rfl⟩
    · intro e
      rw [hs e]
  have ha' : Paired (W i) := fun e => (hs e) ▸ hp e
  have hf' : ∃ e, (labels (W i)).count e = 1 := ⟨a,(hs a).symm.trans ha⟩
  have he' : ChiOne f (W i) := by
    simpa [ChiOne, allVertices, allEdges, Finset.univ_unique,
      show (default:F) = i from rfl] using he
  exact hc.trans (polygon_disk_boundary (hw i) ha' hf' he')

variable [DecidableEq F] [DiscreteTopology F]

theorem Merged.boundary {i : F} {j : {k : F // k ≠ i}} {u : List (Dart E)} {e : E}
    (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2) :
    Carries (rim W) (rim (combine W i j u)) := by
  obtain ⟨A,B,hg⟩ := h.joint
  rw [rim_eq_freeImages,rim_eq_freeImages]
  apply transport_free hg.project_quotient hg.project_fibres
  · intro a t
    by_cases ha : a = e
    · subst a
      have hn := h.no_use hp
      exact Or.inr ⟨hg.project_removed hn t,region_empty hn t⟩
    exact Or.inl (hg.project_kept a ha t)
  · intro a
    rw [h.uses_eq]
    by_cases ha : a = e
    · subst a
      simp [h.no_use hp]
    · simp [ha]
  · intro a ha t
    have hne : a ≠ e := by
      intro he
      subst a
      rw [h.uses_eq, ite_eq_left rfl] at ha
      omega
    exact hg.project_kept a hne t

/-- Exactly the images of the sides used once form the circle under the
constructed disk homeomorphism. The assumptions are those of family_disk. -/
theorem family_disk_boundary (hw : ∀ i, Closed f (W i))
    (hl : ∀ i, 3 ≤ (W i).length) (hp : ∀ e, uses W e ≤ 2)
    (hf : ∃ e, uses W e = 1) (hc : FaceConnected W)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    ∃ H : Realization W ≃ₜ Disk, H '' rim W = outer := by
  change Carries (rim W) outer
  generalize hn : Fintype.card F = n
  induction n using Nat.strongRecOn generalizing F with
  | ind n ih =>
    rcases subsingleton_or_nontrivial F with hs | hs
    · exact single_boundary hw hp hf he
    obtain ⟨a,b,hab⟩ := exists_pair_ne F
    obtain ⟨i,j,e,hi,hj⟩ := hc.shared a b hab
    obtain ⟨u,h⟩ := merge_faces (hw i) (hw j.val) (hl i) (hl j.val) hi hj
      ((uses_pair W i j e).trans (hp e))
    have hlt : Fintype.card {k : F // k ≠ i} < n := by
      have := card_without i
      omega
    exact (h.boundary (hp e)).trans (ih _ hlt (h.all_closed hw) (h.long hl) (h.paired hp)
      (h.free hf) (h.connected (hp e) hc) (h.euler (hp e) he) rfl)

/-- Pointwise form of the boundary correspondence, convenient for maps
out of the quotient. -/
theorem family_disk_boundary_iff (hw : ∀ i, Closed f (W i))
    (hl : ∀ i, 3 ≤ (W i).length) (hp : ∀ e, uses W e ≤ 2)
    (hf : ∃ e, uses W e = 1) (hc : FaceConnected W)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    ∃ H : Realization W ≃ₜ Disk, ∀ x, ‖(H x : ℂ)‖ = 1 ↔ x ∈ rim W :=
  Carries.pointwise (family_disk_boundary hw hl hp hf hc he)

end HKPolygon
