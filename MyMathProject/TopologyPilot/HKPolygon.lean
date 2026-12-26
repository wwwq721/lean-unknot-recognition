import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count

/-!
# Cancelling paired sides of a polygon with a free side

In a one-face polygonal presentation, V − E + 1 = 1 says V = E. Removing
one free side from its boundary word leaves a walk with one more distinct
vertex than distinct edges. A repeated edge in such a walk forces an adjacent
backtrack. Because each edge occurs at most twice, this backtrack is a complete
pairing, so the adjacent sides may be cancelled. We construct a reduction to a
nonempty polygon with no paired sides.

For the geometric move see Gallier and Xu, *A Guide to the Classification
Theorem for Compact Surfaces*, Fig. 1.17, https://www.cis.upenn.edu/~jean/surfclassif-root.pdf.
The argument below concerns the finite boundary word and makes no orientability
assumption on the initial gluing.
-/

namespace HKPolygon

/-- A side label and the direction in which it is read. -/
abbrev Dart (E : Type) := E × Bool

variable {E V : Type}

/-- Reverse the orientation of a side. -/
def flip (d : Dart E) : Dart E := (d.1, !d.2)

@[simp] theorem flip_label (d : Dart E) : (flip d).1 = d.1 := rfl

@[simp] theorem flip_flip (d : Dart E) : flip (flip d) = d := by
  simp [flip]

theorem same_label {a b : Dart E} (h : a.1 = b.1) : a = b ∨ a = flip b := by
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  change a = b at h
  subst b
  cases s <;> cases t <;> simp [flip]

/-- The vertex at which a directed side starts is f d. It ends at f (flip d).
Distinct labels may have the same endpoints, and loops are allowed. -/
def Walk (f : Dart E → V) : V → List (Dart E) → V → Prop
  | s, [], t => s = t
  | s, d :: w, t => s = f d ∧ Walk f (f (flip d)) w t

def labels (w : List (Dart E)) : List E := w.map Prod.fst

@[simp] theorem labels_nil : labels ([] : List (Dart E)) = [] := rfl

@[simp] theorem labels_cons (d : Dart E) (w : List (Dart E)) :
    labels (d :: w) = d.1 :: labels w := rfl

@[simp] theorem labels_append (p q : List (Dart E)) :
    labels (p ++ q) = labels p ++ labels q := List.map_append

variable [DecidableEq E] [DecidableEq V]

def edges (w : List (Dart E)) : Finset E := (labels w).toFinset

/-- Include the last vertex, even for a walk of length zero. -/
def vertices (f : Dart E → V) (t : V) (w : List (Dart E)) : Finset V :=
  insert t (w.map f).toFinset

variable {f : Dart E → V} {s t : V} {w : List (Dart E)} {d : Dart E}

@[simp] theorem edges_cons : edges (d :: w) = insert d.1 (edges w) := by
  simp [edges]

omit [DecidableEq E] in
@[simp] theorem vertices_cons :
    vertices f t (d :: w) = insert (f d) (vertices f t w) := by
  simp [vertices, Finset.insert_comm]

omit [DecidableEq E] in
theorem Walk.start_mem (h : Walk f s w t) : s ∈ vertices f t w := by
  cases w with
  | nil => simp [vertices, show s = t from h]
  | cons d w =>
    rw [vertices_cons, h.1]
    exact Finset.mem_insert_self _ _

/-- Either orientation of a visited edge has its start vertex on the walk. -/
theorem Walk.endpoint_mem (h : Walk f s w t) (hd : d.1 ∈ edges w) :
    f d ∈ vertices f t w := by
  induction w generalizing s with
  | nil => simp [edges] at hd
  | cons b w ih =>
    rw [edges_cons, Finset.mem_insert] at hd
    rw [vertices_cons, Finset.mem_insert]
    rcases hd with he | hm
    · rcases same_label he with rfl | hflip
      · exact Or.inl rfl
      · rw [hflip]
        exact Or.inr h.2.start_mem
    · exact Or.inr (ih h.2 hm)

/-- Adding a side can add a vertex only when it also adds an edge. -/
private theorem card_step (h : Walk f (f (flip d)) w t) :
    (vertices f t (d :: w)).card + (edges w).card ≤
      (vertices f t w).card + (edges (d :: w)).card := by
  rw [vertices_cons, edges_cons]
  by_cases hm : d.1 ∈ edges w
  · rw [Finset.insert_eq_of_mem hm, Finset.insert_eq_of_mem (h.endpoint_mem hm)]
  · rw [Finset.card_insert_of_notMem hm]
    have := Finset.card_insert_le (f d) (vertices f t w)
    omega

theorem Walk.card_vertices_le (h : Walk f s w t) :
    (vertices f t w).card ≤ (edges w).card + 1 := by
  induction w generalizing s with
  | nil => simp [vertices, edges]
  | cons d w ih =>
    have := card_step (d := d) h.2
    have := ih h.2
    omega

/-- Equality characterizes walks whose visited edges form a tree. -/
def TreeCount (f : Dart E → V) (t : V) (w : List (Dart E)) : Prop :=
  (vertices f t w).card = (edges w).card + 1

theorem TreeCount.tail (he : TreeCount f t (d :: w)) (h : Walk f s (d :: w) t) :
    TreeCount f t w := by
  have := card_step (d := d) h.2
  have := h.2.card_vertices_le
  unfold TreeCount at *
  omega

theorem TreeCount.fresh (he : TreeCount f t (d :: w)) (h : Walk f s (d :: w) t)
    (hd : d.1 ∉ edges w) : f d ∉ vertices f t w := by
  intro hm
  unfold TreeCount at he
  rw [vertices_cons, edges_cons, Finset.insert_eq_of_mem hm, Finset.card_insert_of_notMem hd] at he
  have := h.2.card_vertices_le
  omega

theorem TreeCount.distinct_vertices (he : TreeCount f t w) (h : Walk f s w t)
    (hn : (labels w).Nodup) : (w.map f ++ [t]).Nodup := by
  induction w generalizing s with
  | nil => simp
  | cons d w ih =>
    have hd : d.1 ∉ edges w := mt List.mem_toFinset.mp (List.nodup_cons.mp hn).1
    have hf := he.fresh h hd
    rw [List.map_cons, List.cons_append, List.nodup_cons]
    refine ⟨?_, ih (he.tail h) h.2 (List.nodup_cons.mp hn).2⟩
    simpa [vertices, or_comm] using hf

/-- A repeated edge in a tree walk forces an immediate reversal. Read from
the right until the first repetition. At that point the next vertex has not
occurred farther to the right, so both copies of the edge must be adjacent. -/
theorem TreeCount.backtrack (he : TreeCount f t w) (h : Walk f s w t)
    (hr : ¬ (labels w).Nodup) :
    ∃ p d q, w = p ++ d :: flip d :: q := by
  induction w generalizing s with
  | nil => exact False.elim (hr List.nodup_nil)
  | cons a w ih =>
    have ht := he.tail h
    by_cases hn : (labels w).Nodup
    · have ham : a.1 ∈ edges w := by
        by_contra hnot
        exact hr (List.nodup_cons.mpr ⟨mt List.mem_toFinset.mpr hnot, hn⟩)
      cases w with
      | nil => simp [edges] at ham
      | cons b q =>
        have hnew : f b ∉ vertices f t q :=
          ht.fresh h.2 (mt List.mem_toFinset.mp (List.nodup_cons.mp hn).1)
        have hab : f (flip a) = f b := h.2.1
        have hno : a.1 ∉ edges q := by
          intro hq
          exact hnew (hab ▸ h.2.2.endpoint_mem (d := flip a) hq)
        rw [edges_cons, Finset.mem_insert] at ham
        have hlabel := ham.resolve_right hno
        rcases same_label hlabel.symm with heq | heq
        · subst b
          exact False.elim (hnew (hab ▸ h.2.2.start_mem))
        · exact ⟨[], a, q, by simp [heq]⟩
    · obtain ⟨p, d, q, hp⟩ := ih ht h.2 hn
      exact ⟨a :: p, d, q, by simp [hp]⟩

variable {p q : List (Dart E)}

/-- An edge is either free or part of exactly one pair. -/
def Paired (w : List (Dart E)) : Prop := ∀ e, (labels w).count e ≤ 2

theorem Paired.erase (ha : Paired (p ++ d :: flip d :: q)) : Paired (p ++ q) := by
  intro e
  have := ha e
  simp only [labels_append, labels_cons, flip_label, List.count_append, List.count_cons] at *
  omega

theorem Paired.fresh (ha : Paired (p ++ d :: flip d :: q)) :
    d.1 ∉ edges (p ++ q) := by
  have h := ha d.1
  simp only [edges, List.mem_toFinset, ← List.count_eq_zero, labels_append, List.count_append]
  simp only [labels_append, labels_cons, flip_label, List.count_append, List.count_cons_self] at h
  omega

omit [DecidableEq E] [DecidableEq V] in
theorem Walk.erase (h : Walk f s (p ++ d :: flip d :: q) t) : Walk f s (p ++ q) t := by
  induction p generalizing s with
  | nil =>
    have he : s = f d := h.1
    simpa [he] using h.2.2
  | cons a p ih => exact ⟨h.1, ih h.2⟩

theorem edges_erase :
    edges (p ++ d :: flip d :: q) = insert d.1 (edges (p ++ q)) := by
  ext e
  simp [edges]

omit [DecidableEq E] in
theorem Walk.vertices_erase (h : Walk f s (p ++ d :: flip d :: q) t) :
    vertices f t (p ++ d :: flip d :: q) = insert (f (flip d)) (vertices f t (p ++ q)) := by
  induction p generalizing s with
  | nil =>
    have hm : f d ∈ vertices f t q := by simpa using h.2.2.start_mem
    simp only [List.nil_append, vertices_cons]
    rw [Finset.insert_comm, Finset.insert_eq_of_mem hm]
  | cons a p ih =>
    simp only [List.cons_append, vertices_cons, ih h.2]
    rw [Finset.insert_comm]

theorem TreeCount.erase (he : TreeCount f t (p ++ d :: flip d :: q))
    (h : Walk f s (p ++ d :: flip d :: q) t) (ha : Paired (p ++ d :: flip d :: q)) :
    TreeCount f t (p ++ q) := by
  unfold TreeCount at *
  rw [h.vertices_erase, edges_erase, Finset.card_insert_of_notMem ha.fresh] at he
  have := h.erase.card_vertices_le
  have := Finset.card_insert_le (f (flip d)) (vertices f t (p ++ q))
  omega

/-- A sequence of cancellations of complete, adjacent, oppositely directed
pairs. Each step records where the two occurrences were deleted. -/
inductive Cancels : List (Dart E) → List (Dart E) → Prop
  | refl (word : List (Dart E)) : Cancels word word
  | step {left : List (Dart E)} {a : Dart E} {right u : List (Dart E)}
      (fresh : a.1 ∉ labels (left ++ right)) (rest : Cancels (left ++ right) u) :
      Cancels (left ++ a :: flip a :: right) u

theorem TreeCount.reduce (he : TreeCount f t w) (h : Walk f s w t) (ha : Paired w) :
    ∃ u, Cancels w u ∧ Walk f s u t ∧ (labels u).Nodup ∧ (u.map f ++ [t]).Nodup := by
  generalize hk : w.length = k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    by_cases hn : (labels w).Nodup
    · exact ⟨w, .refl _, h, hn, he.distinct_vertices h hn⟩
    obtain ⟨p, d, q, rfl⟩ := he.backtrack h hn
    have hlt : (p ++ q).length < k := by simp at hk ⊢; omega
    obtain ⟨u, hu, hr⟩ := ih _ hlt (he.erase h ha) h.erase ha.erase rfl
    exact ⟨u, .step (mt List.mem_toFinset.mpr ha.fresh) hu, hr⟩

omit [DecidableEq E] in
theorem Cancels.cons {u : List (Dart E)} (hc : Cancels w u) (hr : d.1 ∉ labels w) :
    Cancels (d :: w) (d :: u) ∧ d.1 ∉ labels u := by
  induction hc with
  | refl => exact ⟨.refl _, hr⟩
  | @step l a r v hf _ ih =>
    have hne : d.1 ≠ a.1 := by
      intro he
      apply hr
      simp [he]
    have hrest : d.1 ∉ labels (l ++ r) := by
      simpa [hne] using hr
    obtain ⟨hs, hv⟩ := ih hrest
    have hf' : a.1 ∉ labels ((d :: l) ++ r) := by
      rw [List.cons_append, labels_cons, List.mem_cons, not_or]
      exact ⟨hne.symm, hf⟩
    exact ⟨.step (left := d :: l) (a := a) (right := r) hf' hs, hv⟩

/-- A boundary word can be read once around from some vertex. -/
def Closed (f : Dart E → V) (w : List (Dart E)) : Prop := ∃ s, Walk f s w s

/-- Euler characteristic one for a one-face presentation. -/
def ChiOne (f : Dart E → V) (w : List (Dart E)) : Prop :=
  (w.map f).toFinset.card = (edges w).card

omit [DecidableEq E] [DecidableEq V] in
theorem walk_append : Walk f s (p ++ q) t ↔ ∃ v, Walk f s p v ∧ Walk f v q t := by
  induction p generalizing s with
  | nil => simp [Walk]
  | cons a p ih =>
    simp only [List.cons_append, Walk, ih]
    exact ⟨fun ⟨hs, v, hv, ht⟩ => ⟨v, ⟨hs, hv⟩, ht⟩,
      fun ⟨v, ⟨hs, hv⟩, ht⟩ => ⟨hs, v, hv, ht⟩⟩

omit [DecidableEq E] [DecidableEq V] in
theorem Closed.rotate (h : Closed f (p ++ q)) : Closed f (q ++ p) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨v, hp, hq⟩ := walk_append.mp hs
  exact ⟨v, walk_append.mpr ⟨s, hq, hp⟩⟩

theorem Paired.rotate (ha : Paired (p ++ q)) : Paired (q ++ p) := by
  intro e
  simpa only [labels_append, List.count_append, Nat.add_comm] using ha e

theorem ChiOne.rotate (he : ChiOne f (p ++ q)) : ChiOne f (q ++ p) := by
  simpa [ChiOne, edges, Finset.union_comm] using he

/-- With the first side free, the rest of the boundary word is a walk in a
tree. All pairings can be removed without deleting the chosen side. -/
theorem cancel_rooted (h : Closed f (d :: w)) (ha : Paired (d :: w))
    (hf : d.1 ∉ labels w) (he : ChiOne f (d :: w)) :
    ∃ u, Cancels (d :: w) (d :: u) ∧ Closed f (d :: u) ∧
      (labels (d :: u)).Nodup ∧ ((d :: u).map f).Nodup := by
  obtain ⟨s, hs⟩ := h
  have hw : Walk f (f (flip d)) w (f d) := hs.1 ▸ hs.2
  have ht : TreeCount f (f d) w := by
    unfold ChiOne at he
    have hne : d.1 ∉ edges w := mt List.mem_toFinset.mp hf
    rw [edges_cons, Finset.card_insert_of_notMem hne,
      List.map_cons, List.toFinset_cons] at he
    exact he
  have hp : Paired w := by
    intro e
    exact (List.Sublist.count_le e (List.sublist_cons_self d.1 (labels w))).trans (ha e)
  obtain ⟨u, hc, hu, hn, hv⟩ := ht.reduce hw hp
  obtain ⟨hcu, hfu⟩ := hc.cons hf
  refine ⟨u, hcu, ⟨f d, rfl, hu⟩, List.nodup_cons.mpr ⟨hfu, hn⟩, ?_⟩
  exact List.nodup_append_comm.mp hv

/-- A polygon with at least one free side and Euler characteristic one reduces
to an unpaired polygon. Both the root rotation and every cancellation are recorded. -/
theorem cancel_polygon (h : Closed f w) (ha : Paired w)
    (hf : ∃ e, (labels w).count e = 1) (he : ChiOne f w) :
    ∃ p d q u, w = p ++ d :: q ∧ d.1 ∉ labels (q ++ p) ∧
      Cancels (d :: (q ++ p)) (d :: u) ∧ Closed f (d :: u) ∧
      (labels (d :: u)).Nodup ∧ ((d :: u).map f).Nodup := by
  obtain ⟨e, he1⟩ := hf
  have hm : e ∈ labels w := List.count_pos_iff.mp (by omega)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hd
  have hf' : d.1 ∉ labels (q ++ p) := by
    simp only [labels_append, labels_cons, List.count_append, List.count_cons_self] at he1
    rw [← List.count_eq_zero, labels_append, List.count_append]
    omega
  obtain ⟨u, hu⟩ := cancel_rooted h.rotate ha.rotate hf' he.rotate
  exact ⟨p, d, q, u, rfl, hf', hu⟩

end HKPolygon
