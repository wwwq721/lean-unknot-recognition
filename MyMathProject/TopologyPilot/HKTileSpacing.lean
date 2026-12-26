import MyMathProject.TopologyPilot.HKTileChart
import MyMathProject.TopologyPilot.HKTileCorner

/-!
# Coordinates on the edges of affine tetrahedra

Retain the strict order of crossings provided by the disjoint plane sections.
Move each crossing to the corresponding equally spaced interior point. The
construction is independent of the orientation of an edge. Affine face maps
now agree at both ends of each matched normal arc.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

def positions (x : Coord t → ℕ) (i : Fin t) (u v : Vertex) : Finset ℝ :=
  ((Finset.univ : Finset (Discs x)).filter
    (fun d => d.1.1 = i ∧ edgePiece d.1.2 u v = 1)).image (fun d => depth d u)

theorem mem_positions (x : Coord t → ℕ) (i : Fin t) (u v : Vertex) (s : ℝ) :
    s ∈ positions x i u v ↔ ∃ d : Discs x, d.1.1 = i ∧ edgeAt u v s ∈ sheet d := by
  simp only [positions,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
    edgeAt_mem_iff,and_assoc]
  simp [eq_comm]

def before (d : Discs x) (u v : Vertex) : ℕ :=
  ((positions x d.1.1 u v).filter (· < depth d u)).card

theorem before_lt {d e : Discs x} (hi : d.1.1 = e.1.1) {u v : Vertex}
    (hd : edgePiece d.1.2 u v = 1) (lt : depth d u < depth e u) :
    before d u v < before e u v := by
  unfold before
  rw [← hi]
  apply Finset.card_lt_card
  constructor
  · intro s hs
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨ha,hb.trans lt⟩
  · intro h
    have hm : depth d u ∈ positions x d.1.1 u v := by
      exact (mem_positions _ _ _ _ _).mpr ⟨d,rfl,(edgeAt_mem_iff _ _ _ _).mpr ⟨hd,rfl⟩⟩
    exact (lt_irrefl _) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hm,lt⟩))).2

def offset (d : Discs x) (u v : Vertex) : ℝ :=
  ((before d u v : ℝ)+1) / (before d u v + (before d v u : ℝ)+2)

theorem offset_bounds (d : Discs x) (u v : Vertex) : 0 < offset d u v ∧ offset d u v < 1 := by
  unfold offset
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
  linarith [Nat.cast_nonneg (α := ℝ) (before d v u)]

theorem offset_swap (d : Discs x) (u v : Vertex) : offset d v u = 1 - offset d u v := by
  unfold offset
  rw [add_comm (before d v u : ℝ) (before d u v : ℝ)]
  field_simp
  ring

theorem offset_lt {d e : Discs x} (hi : d.1.1 = e.1.1) {u v : Vertex}
    (hd : edgePiece d.1.2 u v = 1) (he : edgePiece e.1.2 u v = 1)
    (lt : depth d u < depth e u) : offset d u v < offset e u v := by
  have lt' : depth e v < depth d v := by rw [depth_opposite he, depth_opposite hd]; linarith
  have h₁ : (before d u v : ℝ) < before e u v := by exact_mod_cast before_lt hi hd lt
  have h₂ : (before e v u : ℝ) < before d v u := by
    exact_mod_cast before_lt hi.symm ((edgePiece_swap _ _ _).trans he) lt'
  unfold offset
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_lt_mul_of_pos_right (add_lt_add_left h₁ (1 : ℝ))
    (show 0 < (before e v u : ℝ) + 1 by positivity)
  have k := mul_lt_mul_of_pos_left (add_lt_add_left h₂ (1 : ℝ))
    (show 0 < (before e u v : ℝ) + 1 by positivity)
  linarith

theorem positions_hits {f : Face t} {u v : Vertex} (hu : u ≠ f.2) (hv : v ≠ f.2)
    (huv : u ≠ v) :
    positions x f.1 u v = (Finset.univ : Finset (Hits x f u v)).image hitPos := by
  ext r
  simp only [mem_positions,← hit_iff_sheet huv hu hv,Finset.mem_image,
    Finset.mem_univ,true_and]

theorem before_hit (hc : compatible x) {f : Face t} {u v : Vertex}
    (hu : u ≠ f.2) (hv : v ≠ f.2) (huv : u ≠ v)
    (d : Discs x) (hd : d.1.1 = f.1) (z : Hits x f u v) (hz : hitPos z = depth d u) :
    before d u v = ((Finset.univ : Finset (Hits x f u v)).filter
      (fun w => hitPos w < hitPos z)).card := by
  rw [before,hd,positions_hits hu hv huv,Finset.filter_image,
    Finset.card_image_of_injective _ (hitPos_injective hc huv),hz]

theorem matched_before (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) {u v : Vertex}
    (hu : u ≠ g.src.2) (hv : v ≠ g.src.2) (huv : u ≠ v)
    (d e : Discs x) (hd : d.1.1 = g.src.1) (he : e.1.1 = g.dst.1)
    (z : Hits x g.src u v) (hz : hitPos z = depth d u)
    (hw : hitPos (pairHits hc hm g hg u v z) = depth e (g.perm u)) :
    before d u v = before e (g.perm u) (g.perm v) := by
  rw [before_hit hc hu hv huv d hd z hz, before_hit hc (gluing_ne g hu)
    (gluing_ne g hv) (g.perm.injective.ne huv) e he _ hw]
  refine Finset.card_bij (fun w _ => pairHits hc hm g hg u v w) ?_ ?_ ?_
  · intro w h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,pairHits_lt hc hm g hg huv] at h ⊢
    exact h
  · exact fun _ _ _ _ heq => (pairHits hc hm g hg u v).injective heq
  · intro w h
    obtain ⟨a,rfl⟩ := (pairHits hc hm g hg u v).surjective w
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,pairHits_lt hc hm g hg huv] at h
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem matched_offset (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) {u v : Vertex} (hv : v ≠ g.src.2) (huv : u ≠ v)
    (a : Arcs x g.src u) :
    offset (host a) u v = offset (host (orderedPair hc hm g hg u a)) (g.perm u) (g.perm v) := by
  let b := orderedPair hc hm g hg u a
  have hu := arc_ne (arc_spec a).2
  have h₁ := matched_before hc hm g hg hu hv huv (host a) (host b)
    (arc_spec a).1 (arc_spec b).1 (.inl a) rfl rfl
  have h₂ := matched_before hc hm g hg hv hu huv.symm (host a) (host b)
    (arc_spec a).1 (arc_spec b).1 (.inr a)
      (depth_opposite (arc_edge a _ hv huv)).symm
      (depth_opposite (arc_edge b _ (gluing_ne g hv) (g.perm.injective.ne huv))).symm
  rw [offset,offset,h₁,h₂]

end
end HKTile.Straight
