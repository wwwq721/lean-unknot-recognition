import MyMathProject.TopologyPilot.HKTilePlacement

/-!
# Disjoint triangulated quadrilaterals

For each of the four crossed edges, a barycentric weight w at parameter s
contributes w(1-s) at its first vertex and ws at its second. If the
parameter increases while the weight changes, strict increase of the first
contribution forces strict increase of the second. Following inequalities
around the four vertices would give two positive weights off the chosen
diagonal. This proves both injectivity and separation of successive disks.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}

structure Channel where
  l : ℝ
  r : ℝ

def channel (w s : ℝ) : Channel := ⟨w*(1-s),w*s⟩

structure Order (a b : Channel) : Prop where
  l : a.l < b.l → a.r < b.r
  r : b.r < a.r → b.l < a.l
  pos : 0 ≤ b.r ∧ 0 ≤ a.l

theorem channel_order {u v s t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : 0 < s ∧ s < 1) (ht : 0 < t ∧ t < 1) (hle : s ≤ t) :
    Order (channel u s) (channel v t) := by
  constructor
  · intro h
    have huv : u < v := by
      by_contra! he
      exact (not_le.mpr h) (mul_le_mul he (by linarith) (by linarith [ht.2]) hu)
    exact (mul_lt_mul_of_pos_right huv hs.1).trans_le (mul_le_mul_of_nonneg_left hle hv)
  · intro h
    have hvu : v < u := by
      by_contra! he
      exact (not_le.mpr h) (mul_le_mul he hle hs.1.le hv)
    exact (mul_lt_mul_of_pos_right hvu (sub_pos.mpr ht.2)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hu)
  · exact ⟨mul_nonneg hv ht.1.le,mul_nonneg hu (sub_nonneg.mpr hs.2.le)⟩

theorem off_bound {a b c d A B C D : Channel}
    (ha : Order a A) (hb : Order b B) (hc : Order c C) (hd : Order d D)
    (h₁ : a.l+b.l = A.l+B.l) (h₂ : c.l+d.l = C.l+D.l)
    (h₃ : a.r+c.r = A.r+C.r) (h₄ : b.r+d.r = B.r+D.r)
    (hp : b.r = 0 ∨ c.r = 0) (hq : B.l = 0 ∨ C.l = 0) :
    b.r ≤ B.r ∧ B.l ≤ b.l := by
  constructor
  · by_contra! h
    have e := hb.r h
    have f := ha.l (by linarith only [h₁,e])
    rcases hp with hb'|hc'
    · linarith only [h,hb',hb.pos.1]
    · linarith only [f,h₃,hc',hc.pos.1]
  · by_contra! h
    have e := hb.l h
    have f := hd.r (by linarith only [h₄,e])
    rcases hq with hb'|hc'
    · linarith only [h,hb',hb.pos.2]
    · linarith only [f,h₂,hc',hc.pos.2]

theorem channels_eq {a b c d A B C D : Channel}
    (ha : Order a A) (hb : Order b B) (hc : Order c C) (hd : Order d D)
    (h₁ : a.l+b.l = A.l+B.l) (h₂ : c.l+d.l = C.l+D.l)
    (h₃ : a.r+c.r = A.r+C.r) (h₄ : b.r+d.r = B.r+D.r)
    (hp : b.r = 0 ∨ c.r = 0) (hq : B.l = 0 ∨ C.l = 0) :
    a = A ∧ b = B ∧ c = C ∧ d = D := by
  obtain ⟨br,bl⟩ := off_bound ha hb hc hd h₁ h₂ h₃ h₄ hp hq
  obtain ⟨cr,cl⟩ := off_bound hd hc hb ha
    (by linarith only [h₂]) (by linarith only [h₁])
    (by linarith only [h₄]) (by linarith only [h₃]) hp.symm hq.symm
  have ar : a.r ≤ A.r := le_of_not_gt (fun h => by linarith only [ha.r h,h₁,bl])
  have dr : d.r ≤ D.r := le_of_not_gt (fun h => by linarith only [hd.r h,h₂,cl])
  have al : A.l ≤ a.l := le_of_not_gt (fun h => by linarith only [ha.l h,h₃,cr])
  have dl : D.l ≤ d.l := le_of_not_gt (fun h => by linarith only [hd.l h,h₄,br])
  have aux {x y : Channel} (h : x.l = y.l) (k : x.r = y.r) : x = y := by
    cases x; cases y; exact Channel.mk.injEq _ _ _ _ |>.mpr ⟨h,k⟩
  refine ⟨aux ?_ ?_,aux ?_ ?_,aux ?_ ?_,aux ?_ ?_⟩ <;> linarith

theorem channel_eq {u v s t : ℝ} (h : channel u s = channel v t) :
    u = v ∧ (u = 0 ∨ s = t) := by
  obtain ⟨h₁,h₂⟩ := Channel.mk.inj h
  have h' : u = v := by linarith
  subst v
  exact ⟨rfl,(mul_eq_mul_left_iff.mp h₂).symm⟩

def quadMix (q : Quartet) (s : Corners) (w : Weights) : Point :=
  mix w (s q.a q.c) (s q.a q.d) (s q.b q.c) (s q.b q.d)

theorem quad_values (q : Quartet) (hq : q.Valid) (d : Discs x) (w : Weights) :
    let p := quadMix q (shifted d) w
    let a := channel w.ac (offset d q.a q.c)
    let b := channel w.ad (offset d q.a q.d)
    let c := channel w.bc (offset d q.b q.c)
    let e := channel w.bd (offset d q.b q.d)
    p q.a = a.l + b.l ∧ p q.b = c.l + e.l ∧ p q.c = a.r + c.r ∧ p q.d = b.r + e.r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hq
  simp [quadMix,shifted,edgeAt,mix,channel,h₁,h₂,h₃,h₄,h₅,h₆,
    h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]

theorem quad_compare (q : Quartet) (hq : q.Valid) {d e : Discs x} {w z : Weights}
    (hw : w.Good) (hz : z.Good) (hw' : w.ad = 0 ∨ w.bc = 0) (hz' : z.ad = 0 ∨ z.bc = 0)
    (ha : offset d q.a q.c ≤ offset e q.a q.c) (hb : offset d q.a q.d ≤ offset e q.a q.d)
    (hc : offset d q.b q.c ≤ offset e q.b q.c) (hd : offset d q.b q.d ≤ offset e q.b q.d)
    (he : quadMix q (shifted d) w = quadMix q (shifted e) z) :
    w = z ∧ (offset d q.a q.c = offset e q.a q.c ∨ offset d q.a q.d = offset e q.a q.d ∨
      offset d q.b q.c = offset e q.b q.c ∨ offset d q.b q.d = offset e q.b q.d) := by
  obtain ⟨a,b,c,f⟩ := quad_values q hq d w
  obtain ⟨a',b',c',f'⟩ := quad_values q hq e z
  rw [he] at a b c f
  obtain ⟨A,B,C,D⟩ := channels_eq
    (channel_order hw.a hz.a (offset_bounds _ _ _) (offset_bounds _ _ _) ha)
    (channel_order hw.b hz.b (offset_bounds _ _ _) (offset_bounds _ _ _) hb)
    (channel_order hw.c hz.c (offset_bounds _ _ _) (offset_bounds _ _ _) hc)
    (channel_order hw.d hz.d (offset_bounds _ _ _) (offset_bounds _ _ _) hd)
    (a.symm.trans a') (b.symm.trans b') (c.symm.trans c') (f.symm.trans f')
    (by rcases hw' with h|h <;> simp [channel,h])
    (by rcases hz' with h|h <;> simp [channel,h])
  obtain ⟨e₁,r₁⟩ := channel_eq A
  obtain ⟨e₂,r₂⟩ := channel_eq B
  obtain ⟨e₃,r₃⟩ := channel_eq C
  obtain ⟨e₄,r₄⟩ := channel_eq D
  constructor
  · cases w; cases z
    exact (Weights.mk.injEq _ _ _ _ _ _ _ _).mpr ⟨e₁,e₂,e₃,e₄⟩
  · by_contra! hn
    have s := hw.sum
    rw [r₁.resolve_right hn.1,r₂.resolve_right hn.2.1,r₃.resolve_right hn.2.2.1,
      r₄.resolve_right hn.2.2.2] at s
    norm_num at s

theorem quad_repr (d : Discs x) (p : Tile d) (hk : 4 ≤ d.1.2.val) :
    ∃ w : Weights, w.Good ∧ (w.ad = 0 ∨ w.bc = 0) ∧
      draw d (shifted d) p = quadMix (template d.1.2) (shifted d) w ∧
      p.val = quadMix (template d.1.2) (initial d) w := by
  obtain ⟨z,rfl⟩ := (squareToTile d hk).surjective p
  refine ⟨quadWeights z,quadWeights_good z,quadWeights_diag z,draw_quad d _ hk z,?_⟩
  rw [← draw_initial,draw_quad]
  rfl

theorem quad_injective (d : Discs x) (hk : 4 ≤ d.1.2.val) :
    Function.Injective (draw d (shifted d)) := by
  intro p q h
  obtain ⟨w,hw,h₁,h₂,h₃⟩ := quad_repr d p hk
  obtain ⟨z,hz,k₁,k₂,k₃⟩ := quad_repr d q hk
  rw [h₂,k₂] at h
  have eq := (quad_compare _ (template_valid _) hw hz h₁ k₁
    (le_refl _) (le_refl _) (le_refl _) (le_refl _) h).1
  apply Subtype.ext
  rw [h₃,k₃,eq]

theorem quad_gap {d e : Discs x} (hi : d.1.1 = e.1.1) (hk : d.1.2 = e.1.2)
    (hl : level e < level d) {u v : Vertex}
    (hu : side d.1.2 u = true) (hv : side d.1.2 v = false) :
    offset d u v < offset e u v := by
  apply offset_lt hi
  · simp [edgePiece,hu,hv]
  · simp [edgePiece,← hk,hu,hv]
  · simp [depth,← hk,hu,hl]

theorem quads_apart {d e : Discs x} (hi : d.1.1 = e.1.1) (hk : d.1.2 = e.1.2)
    (hd : 4 ≤ d.1.2.val) (hl : level e < level d) (p : Tile d) (q : Tile e) :
    draw d (shifted d) p ≠ draw e (shifted e) q := by
  intro h
  obtain ⟨w,hw,h₁,h₂,_⟩ := quad_repr d p hd
  obtain ⟨z,hz,k₁,k₂,_⟩ := quad_repr e q (by rwa [← hk])
  rw [h₂,k₂,← hk] at h
  obtain ⟨ha,hb,hc,hf⟩ := template_sides d.1.2
  rw [decide_eq_true hd] at hb
  have a := quad_gap hi hk hl ha hc
  have b := quad_gap hi hk hl ha hf
  have c := quad_gap hi hk hl hb hc
  have f := quad_gap hi hk hl hb hf
  rcases (quad_compare _ (template_valid _) hw hz h₁ k₁ a.le b.le c.le f.le h).2 with e|e|e|e
  · exact a.ne e
  · exact b.ne e
  · exact c.ne e
  · exact f.ne e

theorem quad_unique (hc : compatible x) {d e : Discs x} (hi : d.1.1 = e.1.1)
    (hd : 4 ≤ d.1.2.val) (he : 4 ≤ e.1.2.val) (p : Tile d) (q : Tile e)
    (h : draw d (shifted d) p = draw e (shifted e) q) : d = e := by
  have hk : d.1.2 = e.1.2 := by
    refine hc d.1.1 _ _ hd he (Nat.ne_of_gt (Nat.zero_lt_of_lt d.2.isLt)) ?_
    rw [hi]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt e.2.isLt)
  rcases lt_trichotomy (level d) (level e) with hl|hl|hl
  · exact (quads_apart hi.symm hk.symm he hl q p h.symm).elim
  · exact disc_eq_of_level (Prod.ext hi hk) hl
  · exact (quads_apart hi hk hd hl p q h).elim

end
end HKTile.Straight
