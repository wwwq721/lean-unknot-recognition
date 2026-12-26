import MyMathProject.TopologyPilot.HKTileQuadrilateral

/-!
# Separation inside one tetrahedron

After spacing, a triangular disk still lies in a plane. The affine
functional vanishing on it is strictly positive at all crossing points of
the disks farther from its vertex. This covers the triangle--triangle and
triangle--quadrilateral cases without a general position hypothesis.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}
open HKPolygon

def coeff (d : Discs x) (v : Vertex) : ℝ :=
  let a := (template d.1.2).a
  if v = a then -1 else (offset d a v)⁻¹ - 1

def height (d : Discs x) (p : Point) : ℝ := ∑ v, p v * coeff d v

theorem coeff_pos (d : Discs x) (v : Vertex) (hv : v ≠ (template d.1.2).a) :
    0 < coeff d v := by
  obtain ⟨h₀,h₁⟩ := offset_bounds d (template d.1.2).a v
  simp only [coeff,hv,↓reduceIte]
  exact sub_pos.mpr (one_lt_inv₀ h₀ |>.mpr h₁)

theorem height_edge (d e : Discs x) (u v : Vertex) :
    height d (shifted e u v) =
      (1-offset e u v)*coeff d u + offset e u v*coeff d v := by
  simp [height,shifted,edgeAt,add_mul,Finset.sum_add_distrib,ite_mul]

theorem height_ray (d e : Discs x) (v : Vertex) (hv : v ≠ (template d.1.2).a) :
    let a := (template d.1.2).a
    height d (shifted e a v) = offset e a v / offset d a v - 1 := by
  simp only [height_edge,coeff,hv,↓reduceIte,div_eq_mul_inv]
  ring

theorem height_mix (d : Discs x) (w : Weights) (a b c f : Point) :
    height d (mix w a b c f) =
      w.ac * height d a + w.ad * height d b + w.bc * height d c + w.bd * height d f := by
  simp only [height,mix,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]

theorem height_triangle (d : Discs x) (hd : d.1.2.val < 4) (p : Tile d) :
    height d (draw d (shifted d) p) = 0 := by
  obtain ⟨ha,hb,hc,_⟩ := template_valid d.1.2
  obtain ⟨z,rfl⟩ := (triangleToTile d hd).surjective p
  rw [draw_triangle,triAt,height_mix,height_ray d d _ ha.symm,
    height_ray d d _ hb.symm,height_ray d d _ hc.symm]
  simp [div_self (offset_bounds _ _ _).1.ne']

theorem deep_corner {d e : Discs x} (hd : d.1.2.val < 4)
    (h : d.1.2 ≠ e.1.2 ∨ level e < level d) :
    depth d (template d.1.2).a < depth e (template d.1.2).a := by
  have ht := (triangle_level hd).1
  rw [depth,depth,(template_sides _).1,ite_eq_left rfl]
  split
  next he =>
    rcases lt_or_ge e.1.2.val 4 with hk|hk
    · have hu : ∀ (k l : Fin 7), k.val < 4 → l.val < 4 →
          side l (template k).a = true → k = l := by decide
      linarith [h.resolve_left (not_not.mpr (hu _ _ hd hk he))]
    · linarith [(quad_level hk).2]
  · rcases lt_or_ge e.1.2.val 4 with hk|hk
    · linarith [(triangle_level hk).1]
    · linarith [(quad_level hk).1]

theorem radial_hit (k : Fin 7) (hk : k.val < 4) (u : Vertex)
    (hu : u ≠ (template k).a) : edgePiece k (template k).a u = 1 := by
  have h : ∀ (k : Fin 7), k.val < 4 → ∀ u : Vertex,
      u ≠ (template k).a → edgePiece k (template k).a u = 1 := by decide
  exact h k hk u hu

theorem ray_positive {d e : Discs x} (hi : d.1.1 = e.1.1) (hd : d.1.2.val < 4)
    (h : d.1.2 ≠ e.1.2 ∨ level e < level d) (v : Vertex)
    (hv : edgePiece e.1.2 (template d.1.2).a v = 1) :
    0 < height d (shifted e (template d.1.2).a v) := by
  have hn := (edge_ne hv).symm
  rw [height_ray d e v hn]
  exact sub_pos.mpr ((one_lt_div (offset_bounds _ _ _).1).mpr
    (offset_lt hi (radial_hit _ hd _ hn) hv (deep_corner hd h)))

theorem crossing_positive {d e : Discs x} (hi : d.1.1 = e.1.1) (hd : d.1.2.val < 4)
    (h : d.1.2 ≠ e.1.2 ∨ level e < level d) (u v : Vertex) (hv : edgePiece e.1.2 u v = 1) :
    0 < height d (shifted e u v) := by
  by_cases hu : u = (template d.1.2).a
  · subst u
    exact ray_positive hi hd h _ hv
  by_cases hf : v = (template d.1.2).a
  · subst v
    rw [shifted_swap]
    exact ray_positive hi hd h _ ((edgePiece_swap _ _ _).trans hv)
  rw [height_edge]
  have ht := offset_bounds e u v
  exact add_pos (mul_pos (sub_pos.mpr ht.2) (coeff_pos d _ hu))
    (mul_pos ht.1 (coeff_pos d _ hf))

theorem mix_positive {a b c f : Point} {d : Discs x} {w : Weights} (h : w.Good)
    (ha : 0 < height d a) (hb : 0 < height d b) (hc : 0 < height d c)
    (hf : 0 < height d f) : 0 < height d (mix w a b c f) := by
  rw [height_mix]
  have h₁ := mul_nonneg h.a ha.le
  have h₂ := mul_nonneg h.b hb.le
  have h₃ := mul_nonneg h.c hc.le
  have h₄ := mul_nonneg h.d hf.le
  rcases h.a.eq_or_lt with e₁|e₁
  · rcases h.b.eq_or_lt with e₂|e₂
    · rcases h.c.eq_or_lt with e₃|e₃
      · have e₄ : 0 < w.bd := by linarith [h.sum]
        linarith [mul_pos e₄ hf]
      · linarith [mul_pos e₃ hc]
    · linarith [mul_pos e₂ hb]
  · linarith [mul_pos e₁ ha]

theorem height_positive {d e : Discs x} (hi : d.1.1 = e.1.1) (hd : d.1.2.val < 4)
    (h : d.1.2 ≠ e.1.2 ∨ level e < level d) (p : Tile e) :
    0 < height d (draw e (shifted e) p) := by
  have hq : ∀ k : Fin 7, let q := template k
      edgePiece k q.a q.c = 1 ∧ edgePiece k q.a q.d = 1 ∧
      (k.val < 4 → edgePiece k q.a q.b = 1) ∧
      (4 ≤ k.val → edgePiece k q.b q.c = 1 ∧ edgePiece k q.b q.d = 1) := by decide
  obtain ⟨a,b,c,f⟩ := hq e.1.2
  have hp := crossing_positive hi hd h
  unfold draw
  split
  next he =>
    exact mix_positive (triWeights_good _) (hp _ _ (c he)) (hp _ _ a) (hp _ _ b) (hp _ _ b)
  next he =>
    exact mix_positive (quadWeights_good _) (hp _ _ a) (hp _ _ b)
      (hp _ _ (f (not_lt.mp he)).1) (hp _ _ (f (not_lt.mp he)).2)

theorem triangle_injective (d : Discs x) (hd : d.1.2.val < 4) :
    Function.Injective (draw d (shifted d)) := by
  intro p q h
  obtain ⟨a,rfl⟩ := (triangleToTile d hd).surjective p
  obtain ⟨b,rfl⟩ := (triangleToTile d hd).surjective q
  rw [draw_triangle,draw_triangle] at h
  have hc := congrFun h (template d.1.2).c
  have hf := congrFun h (template d.1.2).d
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := template_valid d.1.2
  simp [triAt,mix,triWeights,shifted,edgeAt,h₂.symm,h₃.symm,h₄.symm,h₅.symm,
    h₆,h₆.symm] at hc hf
  apply congrArg (triangleToTile d hd)
  exact Subtype.ext (Prod.ext (hc.resolve_right (offset_bounds _ _ _).1.ne')
    (hf.resolve_right (offset_bounds _ _ _).1.ne'))

theorem draw_injective (d : Discs x) : Function.Injective (draw d (shifted d)) := by
  rcases lt_or_ge d.1.2.val 4 with h|h
  · exact triangle_injective d h
  · exact quad_injective d h

theorem near_unique {d e : Discs x} (hi : d.1.1 = e.1.1)
    (hd : d.1.2.val < 4) (p : Tile d) (q : Tile e)
    (h : draw d (shifted d) p = draw e (shifted e) q) : d = e := by
  have ne : ¬(d.1.2 ≠ e.1.2 ∨ level e < level d) := fun ht =>
    (height_positive hi hd ht q).ne' (by rw [← h,height_triangle d hd])
  push Not at ne
  have he : e.1.2.val < 4 := by rwa [← ne.1]
  rcases ne.2.eq_or_lt with hg|hg
  · exact disc_eq_of_level (Prod.ext hi ne.1) hg
  · exact ((height_positive hi.symm he (Or.inr hg) p).ne' (by rw [h,height_triangle e he])).elim

theorem draw_unique (hc : compatible x) {d e : Discs x} (hi : d.1.1 = e.1.1)
    (p : Tile d) (q : Tile e) (h : draw d (shifted d) p = draw e (shifted e) q) : d = e := by
  rcases lt_or_ge d.1.2.val 4 with hd|hd
  · exact near_unique hi hd p q h
  rcases lt_or_ge e.1.2.val 4 with he|he
  · exact (near_unique hi.symm he q p h.symm).symm
  exact quad_unique hc hi hd he p q h

abbrev Tetra := {p : Point // Simplex p}

def put (x : Coord t → ℕ) (p : Discs x × Disk) : Fin t × Tetra :=
  (p.1.1.1,⟨place p.1 p.2,draw_simplex _ _⟩)

theorem put_injective (hc : compatible x) : Function.Injective (put x) := by
  rintro ⟨a,z⟩ ⟨b,w⟩ h
  have hi : a.1.1 = b.1.1 := congrArg (fun p : Fin t × Tetra => p.1) h
  have hp : place a z = place b w := congrArg (fun p : Fin t × Tetra => p.2.val) h
  have he := draw_unique hc hi (chart a z) (chart b w) hp
  subst b
  exact Prod.ext rfl ((chart a).injective (draw_injective a hp))

theorem put_closedEmbedding (hc : compatible x) : Topology.IsClosedEmbedding (put x) := by
  apply Continuous.isClosedEmbedding _ (put_injective hc)
  apply continuous_prod_of_discrete_left.mpr
  intro d
  change Continuous (fun z : Disk => (d.1.1, (⟨place d z, draw_simplex _ _⟩ : Tetra)))
  exact continuous_const.prodMk ((place_continuous d).subtype_mk _)

end
end HKTile.Straight
