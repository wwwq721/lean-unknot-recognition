import MyMathProject.TopologyPilot.HKPolygonQuotient

/-! # Changing the reading of a face

A rotation and, if necessary, a reflection put a designated edge last
in either chosen direction. The induced map retains every preferred
edge coordinate, including those on repeated edge labels.
-/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E V : Type} {f : Dart E → V} {s t : V} {w p : List (Dart E)} {d : Dart E}

def backwards (w : List (Dart E)) := w.reverse.map flip

@[simp] theorem backwards_cons : backwards (d :: w) = backwards w ++ [flip d] := by
  simp [backwards]

@[simp] theorem backwards_length : (backwards w).length = w.length := by
  simp [backwards]

@[simp] theorem backwards_labels : labels (backwards w) = (labels w).reverse := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [ih]

theorem Walk.backwards (h : Walk f s w t) : Walk f t (HKPolygon.backwards w) s := by
  induction w generalizing s with
  | nil => exact Eq.symm h
  | cons d w ih =>
    rw [backwards_cons, walk_append]
    exact ⟨_, ih h.2, rfl, by rw [Walk, flip_flip, h.1]⟩

theorem Closed.backwards (h : Closed f w) : Closed f (HKPolygon.backwards w) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, hs.backwards⟩

private theorem seam_mirror (u v : unitInterval) :
    Seam u v ↔ Seam (unitInterval.symm u) (unitInterval.symm v) := by
  simp only [Seam, unitInterval.symm_inj]
  simp [or_comm]

theorem exists_mirror {n : ℝ} (hn : 0 < n) :
    ∃ H : Disk ≃ₜ Disk, ∀ b, 0 ≤ b → b ≤ n → H (mark n b) = mark n (n - b) := by
  let R := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl unitInterval)
  obtain ⟨H,h⟩ := same_fibres (cone_quotient 0) ((cone_quotient 0).comp R.isQuotientMap)
    (fun p q => by
      rw [comp_apply,comp_apply,cone_eq_iff,cone_eq_iff]
      exact and_congr_right fun _ => or_congr_right (seam_mirror p.1 q.1))
  refine ⟨H, ?_⟩
  intro b hb hbn
  let u : unitInterval := ⟨b / n, div_nonneg hb hn.le, (div_le_one hn).mpr hbn⟩
  have he : mark n b = cone 0 (u,1) := by simp [cone, mark, u]
  rw [he, h]
  change radial (0 + (1 - b / n)) 1 = radial ((n - b) / n) 1
  rw [zero_add, sub_div, div_self hn.ne']

variable [DecidableEq E]

private theorem image_points_mirror {n k j : ℝ} {G : Disk → Disk}
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ w.length →
      G (mark n (k + b)) = mark n (j + (w.length - b)))
    (e : E) (r : unitInterval) :
    G '' points n e r k w = points n e r j (backwards w) := by
  induction w generalizing k with
  | nil => simp [points, backwards]
  | cons d w ih =>
    rw [List.length_cons, Nat.cast_succ] at h
    have hs : ∀ b : ℝ, 0 ≤ b → b ≤ w.length →
        G (mark n (k + 1 + b)) = mark n (j + (w.length - b)) := by
      intro b hb hb'
      rw [add_assoc, h (1 + b) (by linarith) (by linarith)]
      congr 1
      ring
    obtain ⟨hu,hv⟩ := read_bounds d.2 r
    have hh := h (read d.2 r) hu (by linarith [Nat.cast_nonneg (α := ℝ) w.length])
    rw [show j + (w.length + 1 - read d.2 r) =
      j + w.length + (1 - read d.2 r) by ring] at hh
    rw [points, Set.image_union, ih hs, backwards_cons, points_append,
      backwards_length, points, points, read_flip, flip_label, union_comm]
    by_cases he : d.1 = e <;> simp [he, hh]

theorem mirror_sides (h : 0 < w.length) :
    ∃ H : Disk ≃ₜ Disk, ∀ e t, H '' sides w e t = sides (backwards w) e t := by
  obtain ⟨H,hH⟩ := exists_mirror (by exact_mod_cast h : (0:ℝ) < w.length)
  refine ⟨H, fun e t => ?_⟩
  unfold sides
  rw [backwards_length]
  apply image_points_mirror
  simpa using hH

variable [DecidableEq V]

/-- A closed walk sees both endpoints of every edge at the starts of some
darts, even if the label occurs only once. -/
theorem Closed.endpoint (h : Closed f w) (hd : d.1 ∈ labels w) :
    f d ∈ (w.map f).toFinset := by
  obtain ⟨s,hs⟩ := h
  have hm := hs.endpoint_mem (d := d) (List.mem_toFinset.mpr hd)
  have hv : s ∈ (w.map f).toFinset := by
    cases w with
    | nil => simp at hd
    | cons a w => simp [hs.1]
  simpa [vertices, Finset.insert_eq_of_mem hv] using hm

theorem Closed.same_vertices (h : Closed f w) (h' : Closed f p)
    (he : ∀ e, e ∈ labels w ↔ e ∈ labels p) :
    (w.map f).toFinset = (p.map f).toFinset := by
  ext v
  constructor
  · intro hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact h'.endpoint ((he _).mp (List.mem_map_of_mem ha))
  · intro hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    exact h.endpoint ((he _).mpr (List.mem_map_of_mem ha))

/-- A normalized reading is a path followed by the designated last side. -/
structure LastSide (f : Dart E → V) (w p : List (Dart E)) (d : Dart E) : Prop where
  path : Walk f (f (flip d)) p (f d)
  len : w.length = p.length + 1
  counts : ∀ a, (labels w).count a = (labels p).count a + if a = d.1 then 1 else 0
  verts : (w.map f).toFinset = insert (f d) (p.map f).toFinset
  chart : ∃ H : Disk ≃ₜ Disk, ∀ a t, H '' sides w a t = sides (p ++ [d]) a t

private theorem last_side_of_mem (h : Closed f w) (hd : d ∈ w) : ∃ p, LastSide f w p d := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hd
  have hh : Closed f ((l ++ [d]) ++ r) := by simpa using h
  obtain ⟨H,hH⟩ := rotate_sides (l ++ [d]) r (by simp)
  obtain ⟨s,hs⟩ : Closed f (d :: (r ++ l)) := h.rotate
  refine ⟨r ++ l, hs.1 ▸ hs.2, ?_, ?_, ?_, H, ?_⟩
  · simp [Nat.add_comm, Nat.add_assoc]
  · intro a
    by_cases ha : a = d.1
    · subst a
      simp [Nat.add_comm, Nat.add_assoc]
    · simp [ha, Ne.symm ha, Nat.add_comm]
  · simp [Finset.union_comm]
  · intro a t
    simpa using hH a t

theorem last_side (h : Closed f w) (hd : d.1 ∈ labels w) : ∃ p, LastSide f w p d := by
  obtain ⟨b,hb,he⟩ := List.mem_map.mp hd
  rcases same_label he with rfl | rfl'
  · exact last_side_of_mem h hb
  have hbd : d ∈ backwards w := List.mem_map.mpr
    ⟨b, List.mem_reverse.mpr hb, by rw [rfl', flip_flip]⟩
  obtain ⟨p,hp⟩ := last_side_of_mem h.backwards hbd
  obtain ⟨H,hH⟩ := mirror_sides (List.length_pos_of_mem hb)
  obtain ⟨G,hG⟩ := hp.chart
  refine ⟨p, hp.path, by simpa using hp.len, ?_, ?_, H.trans G, ?_⟩
  · intro a
    simpa using hp.counts a
  · rw [h.same_vertices h.backwards (by simp), hp.verts]
  · intro a t
    change (G ∘ H) '' sides w a t = _
    rw [Set.image_comp, hH, hG]

end HKPolygon
