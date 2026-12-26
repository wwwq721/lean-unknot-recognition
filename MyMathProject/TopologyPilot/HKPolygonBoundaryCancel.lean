import MyMathProject.TopologyPilot.HKPolygonBoundaryTransport
import MyMathProject.TopologyPilot.HKPolygonCancel

/-! The elementary fold is applied after rotating its two sides to the
front. This leaves a single interval of surviving, marked sides. -/

noncomputable section
namespace HKPolygon
open Set Function Topology

variable {E V : Type} [DecidableEq E]
  {p q w u : List (Dart E)} {d : Dart E}

private theorem first_pair (hf : d.1 ∉ labels w) (t : unitInterval) :
    sides (d :: flip d :: w) d.1 t =
      {mark (w.length + 2) (0 + read d.2 t),
       mark (w.length + 2) (0 + 1 + read (flip d).2 t)} := by
  ext z
  simp [sides,points,points_empty hf,or_comm]
  ring_nf

private theorem first_rest {G : Disk → Disk} (hg : Fold w.length 0 G)
    {a : E} (ha : a ≠ d.1) (t : unitInterval) :
    G '' sides (d :: flip d :: w) a t = sides w a t := by
  have h : G '' points (w.length + 2) a t (0 + 2) w = points w.length a t 0 w :=
    image_points hg.marked a t
  simpa [sides,points,Ne.symm ha,show (1:ℝ)+1 = 2 by norm_num,
    show (w.length : ℝ)+1+1 = w.length+2 by ring] using h

omit [DecidableEq E] in
private theorem first_pair_read (r : unitInterval) (d : Dart E) :
    ∃ t : unitInterval, read d.2 t = 1 - r ∧ read (flip d).2 t = (r : ℝ) := by
  let t := if d.2 then unitInterval.symm r else r
  have h : read d.2 t = 1 - r := by cases hd : d.2 <;> simp [t,read,hd]
  exact ⟨t,h,by rw [read_flip,h]; ring⟩

private theorem fold_boundary (hf : d.1 ∉ labels w) (hn : 0 < w.length) :
    Carries (wordRim (d :: flip d :: w)) (wordRim w) := by
  obtain ⟨G,hg⟩ := exists_fold (by exact_mod_cast hn : (0:ℝ) < w.length) 0
  have hk : ∀ x y, G x = G y → x = y ∨ Rel (sides (d :: flip d :: w)) x y := by
    intro x y he
    rcases hg.only x y he with h | ⟨r,hr⟩
    · exact Or.inl h
    obtain ⟨t,h₁,h₂⟩ := first_pair_read r d
    refine Or.inr ⟨d.1,t,?_⟩
    rw [first_pair hf, h₁, h₂]
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have ht : Transports (sides (d :: flip d :: w)) (sides w) G := by
    intro a t
    by_cases ha : a = d.1
    · subst a
      refine Or.inr ⟨?_,points_empty hf _ _ _⟩
      let r : unitInterval := ⟨read (flip d).2 t, read_bounds _ _⟩
      have he : read d.2 t = 1 - r := by
        change read d.2 t = 1 - read (flip d).2 t
        rw [read_flip]
        ring
      rw [first_pair hf, he, image_insert_eq, image_singleton, hg.pair r]
      simp [r]
    exact Or.inl (first_rest hg ha t)
  apply transport_free hg.quotient hk ht
  · intro a
    by_cases ha : a = d.1
    · subst a
      simp [List.count_eq_zero.mpr hf]
    · simp [Ne.symm ha]
  · intro a ha t
    have hne : a ≠ d.1 := by
      intro he
      subst a
      simp at ha
    exact first_rest hg hne t

theorem cancel_boundary (hf : d.1 ∉ labels (p ++ q)) (hn : p ++ q ≠ []) :
    Carries (wordRim (p ++ d :: flip d :: q)) (wordRim (p ++ q)) := by
  have hf' : d.1 ∉ labels (q ++ p) := by simpa [or_comm] using hf
  have hn' : 0 < (q ++ p).length := by
    simpa [Nat.add_comm] using List.length_pos_iff.mpr hn
  exact (rotate_boundary p (d :: flip d :: q) (by simp)).trans
    ((fold_boundary hf' hn').trans (rotate_boundary q p hn'))

theorem Cancels.boundary (h : Cancels w u) (hu : u ≠ []) :
    Carries (wordRim w) (wordRim u) := by
  induction h with
  | refl => exact Carries.refl _
  | step hf hr ih => exact (cancel_boundary hf (hr.nonempty hu)).trans (ih hu)

/-- The one-face disk criterion with its boundary circle specified. -/
theorem polygon_disk_boundary [DecidableEq V] {f : Dart E → V}
    (h : Closed f w) (ha : Paired w) (hf : ∃ e, (labels w).count e = 1)
    (he : ChiOne f w) : Carries (wordRim w) outer := by
  obtain ⟨p,d,q,u,rfl,_,hc,_,hn,_⟩ := cancel_polygon h ha hf he
  exact (rotate_boundary p (d :: q) (by simp)).trans
    ((hc.boundary (by simp)).trans (unpaired_boundary (by simp) hn))

end HKPolygon
