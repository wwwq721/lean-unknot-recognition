import MyMathProject.TopologyPilot.HKPolygonReduce

/-! Merging two faces preserves connectivity through shared edges and
the existence of a free edge. -/

namespace HKPolygon

variable {F E V : Type} [DecidableEq F]
  {i : F} {j : {k : F // k ≠ i}} {W : F → List (Dart E)}
  {u : List (Dart E)} {e : E} {f : Dart E → V}

theorem face_cases (i : F) (j : {k : F // k ≠ i}) (a : F) :
    a = i ∨ a = j.val ∨ ∃ k : {k : F // k ≠ i}, k ≠ j ∧ a = k.val := by
  by_cases h : a = i
  · exact Or.inl h
  by_cases h' : a = j.val
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨⟨a,h⟩,fun he => h' (congrArg Subtype.val he),rfl⟩)

variable [DecidableEq E] [DecidableEq V]

theorem Merged.keeps (h : Merged f (W i) (W j.val) u e) {a : E} (ha : a ≠ e) (k : F)
    (hk : a ∈ labels (W k)) : a ∈ labels (combine W i j u (projectFace i j k)) := by
  have hc := h.counts a
  rw [ite_eq_right ha] at hc
  rcases face_cases i j k with rfl | rfl | ⟨l,hl,rfl⟩
  · rw [projectFace_left, combine_self, ← List.count_pos_iff]
    have := List.count_pos_iff.mpr hk
    omega
  · rw [projectFace_keep, combine_self, ← List.count_pos_iff]
    have := List.count_pos_iff.mpr hk
    omega
  · rw [projectFace_keep, combine_other hl]
    exact hk

variable [Fintype F]

theorem Merged.only (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2) (k : F)
    (hk : e ∈ labels (W k)) : projectFace i j k = j := by
  rcases face_cases i j k with rfl | rfl | ⟨l,hl,rfl⟩
  · exact projectFace_left
  · exact projectFace_keep _
  · have hn := HKPolygon.no_use (h.no_use hp) l
    rw [combine_other hl] at hn
    exact False.elim (hn hk)

theorem Merged.connected (h : Merged f (W i) (W j.val) u e) (hp : uses W e ≤ 2)
    (hc : FaceConnected W) : FaceConnected (combine W i j u) := by
  intro c hadj a b
  have hh := hc (c ∘ projectFace i j) (by
    intro l k d hl hk
    change c (projectFace i j l) = c (projectFace i j k)
    by_cases he : d = e
    · subst d
      rw [h.only hp l hl, h.only hp k hk]
    exact hadj _ _ d (h.keeps he _ hl) (h.keeps he _ hk)) a.val b.val
  simpa using hh

theorem Merged.paired (h : Merged f (W i) (W j.val) u e) (hp : ∀ a, uses W a ≤ 2) :
    ∀ a, uses (combine W i j u) a ≤ 2 := by
  intro a
  have hh := hp a
  rw [h.uses_eq] at hh
  omega

theorem Merged.free (h : Merged f (W i) (W j.val) u e) (hf : ∃ a, uses W a = 1) :
    ∃ a, uses (combine W i j u) a = 1 := by
  obtain ⟨a,ha⟩ := hf
  rw [h.uses_eq] at ha
  exact ⟨a, by split at ha <;> omega⟩

omit [Fintype F] in
theorem Merged.all_closed (h : Merged f (W i) (W j.val) u e) (hw : ∀ k, Closed f (W k)) :
    ∀ k, Closed f (combine W i j u k) := by
  intro k
  unfold combine
  split
  · exact h.closed
  · exact hw _

omit [Fintype F] in
theorem Merged.long (h : Merged f (W i) (W j.val) u e) (hl : ∀ k, 3 ≤ (W k).length) :
    ∀ k, 3 ≤ (combine W i j u k).length := by
  intro k
  unfold combine
  split
  · exact h.length
  · exact hl _

end HKPolygon
