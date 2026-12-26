import MyMathProject.TopologyPilot.HKPolygonQuotient

/-! A cancellation of an adjacent inverse pair gives an actual homeomorphism
of the side-pairing quotients. The last theorem is the one-face disk criterion. -/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E V : Type} [DecidableEq E] {p q w u : List (Dart E)} {d : Dart E}

omit [DecidableEq E] in
private theorem size_pair (p q : List (Dart E)) (d : Dart E) :
    ((p ++ d :: flip d :: q).length : ℝ) = (p ++ q).length + (2 : ℝ) := by
  simp
  ring

private theorem pair_sides (hf : d.1 ∉ labels (p ++ q)) (t : unitInterval) :
    sides (p ++ d :: flip d :: q) d.1 t =
      {mark ((p ++ q).length + 2) ((p.length : ℝ) + read d.2 t),
       mark ((p ++ q).length + 2) ((p.length : ℝ) + 1 + read (flip d).2 t)} := by
  rw [labels_append, List.mem_append, not_or] at hf
  rw [sides, size_pair, points_append, points_empty hf.1, Set.empty_union, points,
    points, points_empty hf.2]
  ext x
  simp [or_comm]

private theorem rest_sides {e : E} (hne : d.1 ≠ e) (t : unitInterval) :
    sides (p ++ d :: flip d :: q) e t =
      points ((p ++ q).length + 2) e t 0 p ∪
      points ((p ++ q).length + 2) e t ((p.length : ℝ) + 2) q := by
  rw [sides, size_pair, points_append, points, points]
  simp [hne, show ∀ a : ℝ, a + 1 + 1 = a + 2 from by intro a; ring]

private theorem pair_related (hf : d.1 ∉ labels (p ++ q)) {x y : Disk}
    (h : PairedPoints ((p ++ q).length + 2) p.length x y) :
    Glue (p ++ d :: flip d :: q) x y := by
  obtain ⟨r, hr⟩ := h
  let t := if d.2 then unitInterval.symm r else r
  have he : read d.2 t = 1 - r := by cases hd : d.2 <;> simp [t, read, hd]
  have he' : read (flip d).2 t = (r : ℝ) := by rw [read_flip, he]; ring
  refine ⟨d.1, t, ?_⟩
  rw [pair_sides hf, he, he']
  rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

private theorem image_rest {G : Disk → Disk}
    (hg : Fold (p ++ q).length p.length G)
    (hn : 0 < ((p ++ q).length : ℝ)) {e : E} (hne : d.1 ≠ e) (t : unitInterval) :
    G '' sides (p ++ d :: flip d :: q) e t = sides (p ++ q) e t := by
  let m : ℝ := (p ++ q).length
  have hsize : m = (p.length : ℝ) + q.length := by simp [m]
  have hm : 0 < m := hn
  have h₁ : G '' points (m + 2) e t 0 p = points m e t 0 p := by
    apply image_points
    intro b hb hb'
    have h := hg.marked (q.length + b) (by positivity) (by change _ ≤ m; linarith)
    change G (mark (m + 2) (p.length + 2 + (q.length + b))) = mark m (p.length + (q.length + b)) at h
    rw [show (p.length : ℝ) + 2 + (q.length + b) = b + (m + 2) by linarith,
      show (p.length : ℝ) + (q.length + b) = b + m by linarith,
      mark_period (by linarith : m + 2 ≠ 0), mark_period hm.ne'] at h
    simpa using h
  have h₂ : G '' points (m + 2) e t (p.length + 2) q = points m e t p.length q := by
    apply image_points
    intro b hb hb'
    exact hg.marked b hb (by change b ≤ m; linarith [Nat.cast_nonneg (α := ℝ) p.length])
  rw [rest_sides hne, sides, points_append, zero_add, image_union, h₁, h₂]

private theorem cancellation_transports {G : Disk → Disk}
    (hg : Fold (p ++ q).length p.length G)
    (hn : 0 < ((p ++ q).length : ℝ)) (hf : d.1 ∉ labels (p ++ q)) :
    Transports (sides (p ++ d :: flip d :: q)) (sides (p ++ q)) G := by
  intro e t
  by_cases hd : d.1 = e
  · subst e
    refine Or.inr ⟨?_, points_empty hf _ _ _⟩
    let r : unitInterval := ⟨read (flip d).2 t, read_bounds _ _⟩
    have he : read d.2 t = 1 - r := by
      change _ = 1 - read (flip d).2 t
      rw [read_flip]
      ring
    rw [pair_sides hf, he, image_insert_eq, image_singleton, hg.pair r]
    simp [r]
  · exact Or.inl (image_rest hg hn hd t)

/-- The input pair is the whole equivalence class for its edge label. At
least one other side remains, excluding the closed two-sided sphere case. -/
theorem cancel_space (hf : d.1 ∉ labels (p ++ q)) (hn : p ++ q ≠ []) :
    Nonempty (Space (p ++ d :: flip d :: q) ≃ₜ Space (p ++ q)) := by
  have hp : 0 < ((p ++ q).length : ℝ) := by
    exact_mod_cast List.length_pos_iff.mpr hn
  obtain ⟨G,hg⟩ := exists_fold hp p.length
  exact transport_quotient hg.quotient
    (fun x y h => (hg.only x y h).imp_right (pair_related hf)) (cancellation_transports hg hp hf)

omit [DecidableEq E] in
theorem Cancels.nonempty (h : Cancels w u) (hu : u ≠ []) : w ≠ [] := by
  cases h with
  | refl => exact hu
  | step => simp

theorem Cancels.homeomorphic (h : Cancels w u) (hu : u ≠ []) :
    Nonempty (Space w ≃ₜ Space u) := by
  induction h with
  | refl => exact ⟨Homeomorph.refl _⟩
  | step hf hr ih =>
    obtain ⟨H⟩ := cancel_space hf (hr.nonempty hu)
    obtain ⟨K⟩ := ih hu
    exact ⟨H.trans K⟩

/-- A one-face presentation with a free side and Euler characteristic one
realizes a closed disk. No classification theorem is assumed. -/
theorem polygon_disk [DecidableEq V] {f : Dart E → V}
    (h : Closed f w) (ha : Paired w) (hf : ∃ e, (labels w).count e = 1)
    (he : ChiOne f w) : Nonempty (Space w ≃ₜ Disk) := by
  obtain ⟨p, d, q, u, rfl, _, hc, _, hn, _⟩ := cancel_polygon h ha hf he
  obtain ⟨H⟩ := rotate_space p (d :: q) (by simp)
  obtain ⟨K⟩ := hc.homeomorphic (by simp)
  obtain ⟨L⟩ := unpaired_disk hn
  exact ⟨(H.trans K).trans L⟩

end HKPolygon
