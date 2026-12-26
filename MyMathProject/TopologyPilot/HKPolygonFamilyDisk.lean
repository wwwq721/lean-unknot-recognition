import MyMathProject.TopologyPilot.HKPolygonCancel
import MyMathProject.TopologyPilot.HKPolygonProject

/-! # Disk criterion for a finite family of polygons

Repeatedly join two distinct faces across one common side. Once only one
face remains, cut its boundary word at a free side and cancel backtracks.
The proof produces homeomorphisms of the actual side-pairing quotients.
No surface classification or orientability assumption is required.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {F E V : Type} [TopologicalSpace F] [DiscreteTopology F] [DecidableEq E]
  {f : Dart E → V} {W : F → List (Dart E)}

omit [DiscreteTopology F] in
private theorem one_face [Subsingleton F] (W : F → List (Dart E)) (i : F) :
    Nonempty (Realization W ≃ₜ Space (W i)) := by
  let H : F × Disk ≃ₜ Disk :=
    ⟨⟨Prod.snd,fun x => (i,x),fun x => Prod.ext (Subsingleton.elim _ _) rfl,fun _ => rfl⟩,
      continuous_snd,continuous_const.prodMk continuous_id⟩
  apply transport_homeo (C := region W) (D := sides (W i)) H
  intro e t
  ext z
  constructor
  · rintro ⟨⟨k,x⟩,hx,rfl⟩
    rw [Subsingleton.elim i k]
    exact hx
  · intro hz
    exact ⟨(i,z),hz,rfl⟩

variable [Fintype F] [DecidableEq V]

omit [DiscreteTopology F] in
private theorem one_face_disk [Subsingleton F] (hw : ∀ i, Closed f (W i))
    (hp : ∀ e, uses W e ≤ 2) (hf : ∃ e, uses W e = 1)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    Nonempty (Realization W ≃ₜ Disk) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨i,_⟩ := mem_allEdges.mp (mem_allEdges_iff_uses.mpr (show 0 < uses W a by omega))
  let : Unique F := ⟨⟨i⟩,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨H⟩ := one_face W i
  have hs : ∀ e, uses W e = (labels (W i)).count e := by
    intro e
    simp [uses, Finset.univ_unique, show (default:F) = i from rfl]
  have ha' : Paired (W i) := fun e => (hs e) ▸ hp e
  have hf' : ∃ e, (labels (W i)).count e = 1 := ⟨a,(hs a).symm.trans ha⟩
  have he' : ChiOne f (W i) := by
    simpa [ChiOne, allVertices, allEdges, Finset.univ_unique,
      show (default:F) = i from rfl] using he
  obtain ⟨K⟩ := polygon_disk (hw i) ha' hf' he'
  exact ⟨H.trans K⟩

/-- Finite polygonal disk criterion. There is no prior hypothesis that the
quotient is a surface, or even that its vertex labels are all distinct in
the quotient. -/
theorem family_disk [DecidableEq F] (hw : ∀ i, Closed f (W i))
    (hl : ∀ i, 3 ≤ (W i).length) (hp : ∀ e, uses W e ≤ 2)
    (hf : ∃ e, uses W e = 1) (hc : FaceConnected W)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    Nonempty (Realization W ≃ₜ Disk) := by
  generalize hn : Fintype.card F = n
  induction n using Nat.strongRecOn generalizing F with
  | ind n ih =>
    rcases subsingleton_or_nontrivial F with hs | hs
    · exact one_face_disk hw hp hf he
    obtain ⟨a,b,hab⟩ := exists_pair_ne F
    obtain ⟨i,j,e,hi,hj⟩ := hc.shared a b hab
    obtain ⟨u,h⟩ := merge_faces (hw i) (hw j.val) (hl i) (hl j.val) hi hj
      ((uses_pair W i j e).trans (hp e))
    obtain ⟨H⟩ := h.homeo (hp e)
    have hlt : Fintype.card {k : F // k ≠ i} < n := by
      have := card_without i
      omega
    obtain ⟨K⟩ := ih _ hlt (h.all_closed hw) (h.long hl) (h.paired hp)
      (h.free hf) (h.connected (hp e) hc) (h.euler (hp e) he) rfl
    exact ⟨H.trans K⟩

end HKPolygon
