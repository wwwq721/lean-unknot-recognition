import MyMathProject.TopologyPilot.HKTileSpacing

/-!
# Marked normal disks with equally spaced corners

A quadrilateral is triangulated along the diagonal from ac to bd. This
choice is shared by all quadrilaterals of a given type. The barycentric
weights below work both before and after moving the corners.
-/

namespace HKTile.Straight
noncomputable section
open unitInterval
variable {t : ℕ} {P : Triangulation t} {x : Coord t → ℕ}
open HKPolygon

structure Weights where
  ac : ℝ
  ad : ℝ
  bc : ℝ
  bd : ℝ

structure Weights.Good (w : Weights) : Prop where
  a : 0 ≤ w.ac
  b : 0 ≤ w.ad
  c : 0 ≤ w.bc
  d : 0 ≤ w.bd
  sum : w.ac + w.ad + w.bc + w.bd = 1

def triWeights (p : Triangle) : Weights :=
  ⟨p.val.2 - p.val.1,p.val.1,1-p.val.2,0⟩

theorem triWeights_good (p : Triangle) : (triWeights p).Good := by
  obtain ⟨ha,hb,hc⟩ := p.property
  exact ⟨sub_nonneg.mpr hb,ha,sub_nonneg.mpr hc,le_rfl,by simp [triWeights]⟩

def quadWeights (p : I × I) : Weights :=
  let r : ℝ := p.1
  let s : ℝ := p.2
  ⟨1 - max r s, max (r-s) 0,max (s-r) 0,min r s⟩

theorem quadWeights_good (p : I × I) : (quadWeights p).Good := by
  have ha := p.1.property
  have hb := p.2.property
  refine ⟨sub_nonneg.mpr (max_le ha.2 hb.2),le_max_right _ _,le_max_right _ _,
    le_min ha.1 hb.1,?_⟩
  · simp only [quadWeights,max_def,min_def]
    split_ifs <;> linarith

theorem quadWeights_diag (p : I × I) : (quadWeights p).ad = 0 ∨ (quadWeights p).bc = 0 := by
  · rcases le_total p.1.val p.2.val with h|h
    · exact Or.inl (max_eq_right (sub_nonpos.mpr h))
    · exact Or.inr (max_eq_right (sub_nonpos.mpr h))

def mix (w : Weights) (a b c d : Point) : Point := fun v =>
  w.ac * a v + w.ad * b v + w.bc * c v + w.bd * d v

theorem mix_simplex {w : Weights} (h : w.Good) {a b c d : Point}
    (ha : Simplex a) (hb : Simplex b) (hc : Simplex c) (hd : Simplex d) :
    Simplex (mix w a b c d) := by
  constructor
  · intro v
    exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg h.a (ha.1 v))
      (mul_nonneg h.b (hb.1 v))) (mul_nonneg h.c (hc.1 v))) (mul_nonneg h.d (hd.1 v))
  · simp only [mix,Finset.sum_add_distrib,← Finset.mul_sum,ha.2,hb.2,hc.2,hd.2,mul_one,h.sum]

theorem mix_zero {w : Weights} (h : w.Good) {a b c d : Point}
    (ha : Simplex a) (hb : Simplex b) (hc : Simplex c) (hd : Simplex d) (v : Vertex) :
    mix w a b c d v = 0 ↔ (w.ac = 0 ∨ a v = 0) ∧ (w.ad = 0 ∨ b v = 0) ∧
      (w.bc = 0 ∨ c v = 0) ∧ (w.bd = 0 ∨ d v = 0) := by
  have h₁ := mul_nonneg h.a (ha.1 v)
  have h₂ := mul_nonneg h.b (hb.1 v)
  have h₃ := mul_nonneg h.c (hc.1 v)
  have h₄ := mul_nonneg h.d (hd.1 v)
  rw [mix,add_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄,
    add_eq_zero_iff_of_nonneg (add_nonneg h₁ h₂) h₃,add_eq_zero_iff_of_nonneg h₁ h₂]
  simp only [mul_eq_zero,and_assoc]

abbrev Corners := Vertex → Vertex → Point

def initial (d : Discs x) : Corners := fun u v => edgeAt u v (depth d u)
def shifted (d : Discs x) : Corners := fun u v => edgeAt u v (offset d u v)

theorem shifted_swap (d : Discs x) (u v : Vertex) : shifted d v u = shifted d u v := by
  rw [shifted,offset_swap,edgeAt_flip]
  rfl

theorem shifted_simplex (d : Discs x) (u v : Vertex) : Simplex (shifted d u v) :=
  simplex_edgeAt _ _ (offset_bounds d u v).1.le (offset_bounds d u v).2.le

theorem initial_simplex (d : Discs x) (u v : Vertex) : Simplex (initial d u v) :=
  simplex_edgeAt _ _ (depth_bounds d u).1.le (depth_bounds d u).2.le

theorem edge_zero (u v f : Vertex) {r : ℝ} (h : 0 < r ∧ r < 1) :
    edgeAt u v r f = 0 ↔ f ≠ u ∧ f ≠ v := by
  unfold edgeAt
  split_ifs <;> simp_all <;> linarith

theorem shifted_zero (d : Discs x) (u v f : Vertex) :
    shifted d u v f = 0 ↔ initial d u v f = 0 :=
  (edge_zero _ _ _ (offset_bounds d u v)).trans (edge_zero _ _ _ (depth_bounds d u)).symm

def triAt (q : Quartet) (s : Corners) (p : Triangle) : Point :=
  mix (triWeights p) (s q.a q.b) (s q.a q.c) (s q.a q.d) (s q.a q.d)

def quadAt (q : Quartet) (s : Corners) (p : I × I) : Point :=
  mix (quadWeights p) (s q.a q.c) (s q.a q.d) (s q.b q.c) (s q.b q.d)

def draw (d : Discs x) (s : Corners) (p : Tile d) : Point :=
  if h : d.1.2.val < 4 then triAt (template d.1.2) s ((triangleToTile d h).symm p)
  else quadAt (template d.1.2) s ((squareToTile d (not_lt.mp h)).symm p)

theorem draw_triangle (d : Discs x) (s : Corners) (h : d.1.2.val < 4) (p : Triangle) :
    draw d s (triangleToTile d h p) = triAt (template d.1.2) s p := by
  simp [draw,h]

theorem draw_quad (d : Discs x) (s : Corners) (h : 4 ≤ d.1.2.val) (p : I × I) :
    draw d s (squareToTile d h p) = quadAt (template d.1.2) s p := by
  simp [draw,not_lt.mpr h]

theorem draw_continuous (d : Discs x) (s : Corners) : Continuous (draw d s) := by
  apply continuous_pi
  intro v
  by_cases h : d.1.2.val < 4
  · simp only [draw,h,↓reduceDIte,triAt,mix,triWeights]
    fun_prop
  · simp only [draw,h,↓reduceDIte,quadAt,mix,quadWeights]
    fun_prop

theorem draw_initial (d : Discs x) (p : Tile d) : draw d (initial d) p = p.val := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := template_valid d.1.2
  obtain ⟨ha,hb,hc,hd⟩ := template_sides d.1.2
  rcases lt_or_ge d.1.2.val 4 with hk|hk
  · obtain ⟨q,rfl⟩ := (triangleToTile d hk).surjective p
    rw [draw_triangle]
    change _ = triCoordinates d q
    symm
    rw [triCoordinates,Quartet.eq_iff (template_valid _)]
    simp [triAt,mix,triWeights,initial,edgeAt,depth,ha,h₁,h₂,h₃,h₄,h₅,h₆,
      h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]
    (repeat' apply And.intro) <;> ring
  · obtain ⟨q,rfl⟩ := (squareToTile d hk).surjective p
    rw [draw_quad]
    change _ = quadCoordinates d q
    symm
    rw [quadCoordinates,Quartet.eq_iff (template_valid _)]
    simp [quadAt,mix,quadWeights,initial,edgeAt,depth,ha,hb,hk,h₁,h₂,h₃,h₄,h₅,h₆,
      h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]
    rcases le_total q.1.val q.2.val with h|h
    · simp only [max_eq_right h,min_eq_left h,max_eq_right (sub_nonpos.mpr h),
        max_eq_left (sub_nonneg.mpr h)]
      (repeat' apply And.intro) <;> ring
    · simp only [max_eq_left h,min_eq_right h,max_eq_left (sub_nonneg.mpr h),
        max_eq_right (sub_nonpos.mpr h)]
      (repeat' apply And.intro) <;> ring

theorem draw_simplex (d : Discs x) (p : Tile d) : Simplex (draw d (shifted d) p) := by
  unfold draw
  split
  · exact mix_simplex (triWeights_good _) (shifted_simplex _ _ _) (shifted_simplex _ _ _)
      (shifted_simplex _ _ _) (shifted_simplex _ _ _)
  · exact mix_simplex (quadWeights_good _) (shifted_simplex _ _ _) (shifted_simplex _ _ _)
      (shifted_simplex _ _ _) (shifted_simplex _ _ _)

theorem draw_zero (d : Discs x) (p : Tile d) (v : Vertex) :
    draw d (shifted d) p v = 0 ↔ p.val v = 0 := by
  conv_rhs => rw [← draw_initial d p]
  unfold draw
  split
  · rw [triAt,triAt,
      mix_zero (triWeights_good _) (shifted_simplex _ _ _) (shifted_simplex _ _ _)
        (shifted_simplex _ _ _) (shifted_simplex _ _ _),
      mix_zero (triWeights_good _) (initial_simplex _ _ _) (initial_simplex _ _ _)
        (initial_simplex _ _ _) (initial_simplex _ _ _)]
    simp only [shifted_zero]
  · rw [quadAt,quadAt,
      mix_zero (quadWeights_good _) (shifted_simplex _ _ _) (shifted_simplex _ _ _)
        (shifted_simplex _ _ _) (shifted_simplex _ _ _),
      mix_zero (quadWeights_good _) (initial_simplex _ _ _) (initial_simplex _ _ _)
        (initial_simplex _ _ _) (initial_simplex _ _ _)]
    simp only [shifted_zero]

def segment (d : Discs x) (u v w : Vertex) (r : ℝ) : Point :=
  fun z => (1-r)*shifted d u v z + r*shifted d u w z

theorem segment_flip (d : Discs x) (u v w : Vertex) (r : ℝ) :
    segment d u w v (1-r) = segment d u v w r := by
  funext z
  simp [segment,add_comm]

def place (d : Discs x) (z : Disk) : Point := draw d (shifted d) (chart d z)

theorem place_continuous (d : Discs x) : Continuous (place d) :=
  (draw_continuous d _).comp (chart d).continuous

theorem place_zero (d : Discs x) (z : Disk) (v : Vertex) :
    place d z v = 0 ↔ (chart d z).val v = 0 := draw_zero _ _ _

theorem quad_boundary_weights (p : I × I) (j : ℕ) (hj : j < 4) (r : I)
    (hp : ((p.1.val,p.2.val) : ℝ × ℝ) = quadXY j r) :
    quadWeights p =
      if j = 0 then ⟨1-r,r,0,0⟩ else if j = 1 then ⟨0,1-r,0,r⟩ else
      if j = 2 then ⟨0,0,r,1-r⟩ else ⟨r,0,1-r,0⟩ := by
  have hx := congrArg Prod.fst hp
  have hy := congrArg Prod.snd hp
  change p.1.val = (quadXY j r).1 at hx
  change p.2.val = (quadXY j r).2 at hy
  dsimp only [quadWeights]
  rw [hx,hy]
  obtain ⟨hr,hr'⟩ := r.property
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [quadXY] <;> (repeat' apply And.intro) <;> first
      | linarith
      | (simp only [max_def]; split_ifs <;> linarith)

theorem place_side (d : Discs x) (j : ℕ) (hj : j < sideCount d.1.2) (r : I) :
    let a := boundaryFrame d.1.2 j
    place d (HKPolygon.mark (sideCount d.1.2) (j+r)) = segment d a.u a.v a.w r := by
  rcases lt_or_ge d.1.2.val 4 with hk|hk
  · have hj' : j < 3 := by simpa only [sideCount,hk,↓reduceIte] using hj
    obtain ⟨H,hH⟩ := triangle_marked
    let p := H (HKPolygon.mark 3 (j+r))
    have hp : p.val = triXY j r := hH j hj' r
    have he : chart d (HKPolygon.mark (sideCount d.1.2) (j+r)) = triangleToTile d hk p := by
      apply Subtype.ext
      rw [chart_side d j hj r]
      exact (tri_side d hk hj' hp).symm
    rw [place,he,draw_triangle]
    funext z
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
      simp [triAt,mix,triWeights,boundaryFrame,hk,segment,hp,triXY]
    ring
  · have hj' : j < 4 := by simpa only [sideCount,not_lt.mpr hk,↓reduceIte] using hj
    obtain ⟨H,hH⟩ := square_marked
    let p := H (HKPolygon.mark 4 (j+r))
    have hp : ((p.1.val,p.2.val) : ℝ × ℝ) = quadXY j r := hH j hj' r
    have he : chart d (HKPolygon.mark (sideCount d.1.2) (j+r)) = squareToTile d hk p := by
      apply Subtype.ext
      rw [chart_side d j hj r]
      exact (quad_side d hk hj' hp).symm
    rw [place,he,draw_quad,quadAt,quad_boundary_weights p j hj' r hp]
    funext z
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
      simp [mix,boundaryFrame,not_lt.mpr hk,segment,shifted_swap] <;> ring

end
end HKTile.Straight
