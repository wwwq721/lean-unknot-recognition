import MyMathProject.TopologyPilot.HKPolygonFamily
import MyMathProject.TopologyPilot.HKPolygonMerge
import Mathlib.Data.Fintype.BigOperators

/-! # Contracting one edge in the dual graph

Face i is deleted and face j is replaced by the polygon obtained from both.
The incidence functions count repeated labels on the same face separately.
-/

namespace HKPolygon

variable {F E V : Type} [DecidableEq F]
  {i : F} {j : {k : F // k ≠ i}} {W : F → List (Dart E)}
  {u : List (Dart E)} {e : E} {f : Dart E → V}

/-- Identify the two face indices, retaining j. -/
def projectFace (i : F) (j : {k : F // k ≠ i}) (a : F) : {k : F // k ≠ i} :=
  if h : a ≠ i then ⟨a,h⟩ else j

@[simp] theorem projectFace_left : projectFace i j i = j := by simp [projectFace]

@[simp] theorem projectFace_keep (k : {k : F // k ≠ i}) : projectFace i j k.val = k := by
  simp [projectFace, k.property]

/-- Replace faces i and j by the single word u. -/
def combine (W : F → List (Dart E)) (i : F) (j : {k : F // k ≠ i}) (u : List (Dart E))
    (k : {k : F // k ≠ i}) := if k = j then u else W k.val

@[simp] theorem combine_self : combine W i j u j = u := ite_eq_left rfl

theorem combine_other {k : {k : F // k ≠ i}} (hk : k ≠ j) :
    combine W i j u k = W k.val := ite_eq_right hk

/-- In a connected family with distinct faces, a shared side exists. -/
theorem FaceConnected.shared (hc : FaceConnected W) (a b : F) (hab : a ≠ b) :
    ∃ (i : F) (j : {k : F // k ≠ i}) (e : E), e ∈ labels (W i) ∧ e ∈ labels (W j.val) := by
  by_contra h
  have he : ∀ i j e, e ∈ labels (W i) → e ∈ labels (W j) → i = j := by
    intro i j e hi hj
    by_contra hn
    exact h ⟨i,⟨j,Ne.symm hn⟩,e,hi,hj⟩
  have hh := hc (fun k => decide (a = k)) (fun i j e hi hj => by rw [he i j e hi hj]) a b
  simp [hab] at hh

variable [DecidableEq E] [Fintype F]

omit [DecidableEq E] in
theorem card_without (i : F) : Fintype.card F = 1 + Fintype.card {k : F // k ≠ i} := by
  simpa using Fintype.sum_eq_add_sum_subtype_ne (fun _ : F => (1:ℕ)) i

omit [DecidableEq F] in
theorem mem_allEdges_iff_uses : e ∈ allEdges W ↔ 0 < uses W e := by
  rw [mem_allEdges]
  constructor
  · rintro ⟨k,hk⟩
    exact (List.count_pos_iff.mpr hk).trans_le (Finset.single_le_sum
      (f := fun i => (labels (W i)).count e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  · intro h
    by_contra hn
    have hz : uses W e = 0 := Finset.sum_eq_zero (fun k _ =>
      List.count_eq_zero.mpr (fun h' => hn ⟨k,h'⟩))
    omega

omit [DecidableEq F] in
theorem no_use (h : uses W e = 0) (k : F) : e ∉ labels (W k) := by
  intro hk
  have hh := mem_allEdges_iff_uses.mp (mem_allEdges.mpr ⟨k,hk⟩)
  omega

theorem uses_pair (W : F → List (Dart E)) (i : F) (j : {k : F // k ≠ i}) (e : E) :
    (labels (W i)).count e + (labels (W j.val)).count e ≤ uses W e := by
  unfold uses
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ j]
  exact Nat.add_le_add_left (Nat.le_add_right _ _) _

variable [DecidableEq V]

theorem Merged.uses_eq (h : Merged f (W i) (W j.val) u e) (a : E) :
    uses W a = uses (combine W i j u) a + if a = e then 2 else 0 := by
  unfold uses
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Fintype.sum_eq_add_sum_subtype_ne _ j,
    Fintype.sum_eq_add_sum_subtype_ne (fun k => (labels (combine W i j u k)).count a) j,
    combine_self]
  have hs : (∑ k : {k : {k : F // k ≠ i} // k ≠ j}, (labels (W k.val.val)).count a) =
      ∑ k : {k : {k : F // k ≠ i} // k ≠ j}, (labels (combine W i j u k.val)).count a := by
    apply Finset.sum_congr rfl
    intro k _
    rw [combine_other k.property]
  rw [hs, ← Nat.add_assoc, h.counts]
  omega

theorem Merged.no_use (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2) :
    uses (combine W i j u) e = 0 := by
  rw [h.uses_eq, ite_eq_left rfl] at hp
  omega

theorem Merged.edges_eq (h : Merged f (W i) (W j.val) u e) :
    allEdges W = insert e (allEdges (combine W i j u)) := by
  ext a
  rw [Finset.mem_insert, mem_allEdges_iff_uses, mem_allEdges_iff_uses, h.uses_eq]
  by_cases ha : a = e <;> simp [ha]

theorem Merged.edge_card (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2) :
    (allEdges W).card = (allEdges (combine W i j u)).card + 1 := by
  rw [h.edges_eq, Finset.card_insert_of_notMem]
  rw [mem_allEdges_iff_uses, h.no_use hp]
  simp

omit [DecidableEq E] [DecidableEq F] in
theorem vertex_iff {x : V} :
    x ∈ allVertices f W ↔ ∃ k, x ∈ ((W k).map f).toFinset := by
  simp

theorem Merged.vertices_eq (h : Merged f (W i) (W j.val) u e) :
    allVertices f W = allVertices f (combine W i j u) := by
  ext x
  rw [vertex_iff, vertex_iff]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hki : k = i
    · subst k
      exact ⟨j, by rw [combine_self, ← h.vertices]; exact Finset.mem_union_left _ hk⟩
    let k' : {k : F // k ≠ i} := ⟨k,hki⟩
    by_cases hkj : k' = j
    · have he : k = j.val := congrArg Subtype.val hkj
      rw [he] at hk
      exact ⟨j, by rw [combine_self, ← h.vertices]; exact Finset.mem_union_right _ hk⟩
    exact ⟨k', by rw [combine_other hkj]; exact hk⟩
  · rintro ⟨k,hk⟩
    by_cases hkj : k = j
    · subst k
      rw [combine_self, ← h.vertices, Finset.mem_union] at hk
      exact hk.elim (fun hi => ⟨i,hi⟩) (fun hj => ⟨j.val,hj⟩)
    rw [combine_other hkj] at hk
    exact ⟨k.val,hk⟩

theorem Merged.euler (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2)
    (he : (allVertices f W).card + Fintype.card F = (allEdges W).card + 1) :
    (allVertices f (combine W i j u)).card + Fintype.card {k : F // k ≠ i} =
      (allEdges (combine W i j u)).card + 1 := by
  rw [h.vertices_eq, h.edge_card hp, card_without i] at he
  omega

end HKPolygon
