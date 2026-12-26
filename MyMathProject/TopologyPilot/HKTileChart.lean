import MyMathProject.TopologyPilot.HKTileGluing
import MyMathProject.TopologyPilot.HKPolygonFold

/-!
# Marked round disks realizing the seven kinds of normal pieces

The round disk is mapped onto the actual plane section in barycentric
coordinates. The cyclic list of three or four marked boundary intervals goes
to the straight arcs with their affine parameters, including the endpoints.
-/

namespace HKTile
noncomputable section
open HKPolygon unitInterval
variable {t : ℕ} {x : Coord t → ℕ}

/-- For a triangle, a is the enclosed vertex. For a quadrilateral, the
positively marked edge is ab and the other edge is cd. -/
structure Quartet where
  a : Vertex
  b : Vertex
  c : Vertex
  d : Vertex

def template (k : Fin 7) : Quartet :=
  if k = 1 then ⟨1,0,2,3⟩ else
  if k = 2 then ⟨2,0,1,3⟩ else
  if k = 3 then ⟨3,0,1,2⟩ else
  if k = 5 then ⟨0,2,1,3⟩ else
  if k = 6 then ⟨0,3,1,2⟩ else ⟨0,1,2,3⟩

def Quartet.Valid (q : Quartet) := Frame q.a q.b q.c q.d
instance (q : Quartet) : Decidable q.Valid := by unfold Quartet.Valid; infer_instance

theorem template_valid : ∀ k, (template k).Valid := by decide

theorem template_sides : ∀ k : Fin 7,
    side k (template k).a = true ∧ side k (template k).b = decide (4 ≤ k.val) ∧
    side k (template k).c = false ∧ side k (template k).d = false := by decide

structure ArcFrame where
  f : Vertex
  u : Vertex
  v : Vertex
  w : Vertex

def sideCount (k : Fin 7) : ℕ := if k.val < 4 then 3 else 4

def boundaryFrame (k : Fin 7) (j : ℕ) : ArcFrame :=
  let q := template k
  if k.val < 4 then
    if j = 0 then ⟨q.d,q.a,q.b,q.c⟩ else
    if j = 1 then ⟨q.b,q.a,q.c,q.d⟩ else ⟨q.c,q.a,q.d,q.b⟩
  else
    if j = 0 then ⟨q.b,q.a,q.c,q.d⟩ else
    if j = 1 then ⟨q.c,q.d,q.a,q.b⟩ else
    if j = 2 then ⟨q.a,q.b,q.d,q.c⟩ else ⟨q.d,q.c,q.b,q.a⟩

theorem boundaryFrame_valid (k : Fin 7) (j : ℕ) (hj : j < sideCount k) :
    let A := boundaryFrame k j
    Frame A.f A.u A.v A.w ∧ arcPiece k A.f A.u = 1 := by
  have h : ∀ (k : Fin 7) (j : Fin (sideCount k)), let A := boundaryFrame k j
      Frame A.f A.u A.v A.w ∧ arcPiece k A.f A.u = 1 := by decide
  exact h k ⟨j,hj⟩

theorem boundaryFrame_all :
    ∀ (k : Fin 7) (f u : Vertex), arcPiece k f u = 1 →
      ∃ j : Fin (sideCount k), (boundaryFrame k j).f = f ∧ (boundaryFrame k j).u = u := by
  decide

theorem boundaryFrame_inj :
    ∀ (k : Fin 7) (j l : Fin (sideCount k)),
      (boundaryFrame k j).f = (boundaryFrame k l).f → j = l := by decide

def Quartet.atFour (q : Quartet) (a b c d : ℝ) : Point :=
  fun v => if v = q.a then a else if v = q.b then b else if v = q.c then c else d

namespace Quartet
variable {q : Quartet} (h : q.Valid)

theorem values (h : q.Valid) (a b c d : ℝ) :
    q.atFour a b c d q.a = a ∧ q.atFour a b c d q.b = b ∧
    q.atFour a b c d q.c = c ∧ q.atFour a b c d q.d = d := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  simp [atFour,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm]

theorem eq_iff (h : q.Valid) (a b c d : ℝ) (p : Point) :
    q.atFour a b c d = p ↔ p q.a = a ∧ p q.b = b ∧ p q.c = c ∧ p q.d = d := by
  constructor
  · rintro rfl
    exact values h _ _ _ _
  · rintro ⟨ha,hb,hc,hd⟩
    obtain ⟨ha',hb',hc',hd'⟩ := values h a b c d
    funext v
    rcases frame_cases _ _ _ _ h v with rfl|rfl|rfl|rfl <;> simp_all

theorem sum_four (h : q.Valid) (p : Point) :
    (∑ v, p v) = p q.a + (p q.b + (p q.c + p q.d)) := by
  have he : (Finset.univ : Finset Vertex) = {q.a,q.b,q.c,q.d} := by
    ext v
    simpa using (frame_cases _ _ _ _ h v)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  rw [he]
  simp [h₁,h₂,h₃,h₄,h₅,h₆]

theorem simplex (h : q.Valid) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : a + b + c + d = 1) :
    Simplex (q.atFour a b c d) := by
  constructor
  · intro v
    unfold atFour
    split
    · exact ha
    split
    · exact hb
    split
    · exact hc
    · exact hd
  · obtain ⟨e₁,e₂,e₃,e₄⟩ := values h a b c d
    rw [sum_four h, e₁,e₂,e₃,e₄]
    linarith

theorem continuous_atFour (q : Quartet) {X : Type} [TopologicalSpace X]
    {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun z => q.atFour (a z) (b z) (c z) (d z)) := by
  apply continuous_pi
  intro v
  by_cases h₁ : v = q.a
  · simpa [atFour,h₁] using ha
  by_cases h₂ : v = q.b
  · simpa only [atFour,ite_eq_right h₁,ite_eq_left h₂] using hb
  by_cases h₃ : v = q.c
  · simpa only [atFour,ite_eq_right h₁,ite_eq_right h₂,ite_eq_left h₃] using hc
  simpa [atFour,h₁,h₂,h₃] using hd
end Quartet

theorem mass_formula (k : Fin 7) (p : Point) :
    mass k p = p (template k).a + if 4 ≤ k.val then p (template k).b else 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := template_sides k
  rw [mass,Quartet.sum_four (template_valid k)]
  simp [h₁,h₂,h₃,h₄]

abbrev Tile (d : Discs x) := ↥(sheet d)

def triCoordinates (d : Discs x) (p : Triangle) : Point :=
  (template d.1.2).atFour (level d) ((1-level d)*(p.val.2-p.val.1))
    ((1-level d)*p.val.1) ((1-level d)*(1-p.val.2))

def quadCoordinates (d : Discs x) (p : I × I) : Point :=
  (template d.1.2).atFour (level d*(1-p.2)) (level d*p.2)
    ((1-level d)*(1-p.1)) ((1-level d)*p.1)

theorem triCoordinates_mem (d : Discs x) (hk : d.1.2.val < 4) (p : Triangle) :
    triCoordinates d p ∈ sheet d := by
  obtain ⟨h₀,h₁⟩ := level_bounds d
  have hl := (sub_pos.mpr h₁).le
  obtain ⟨hx,hxy,hy⟩ := p.property
  refine ⟨Quartet.simplex (template_valid _) h₀.le (mul_nonneg hl (sub_nonneg.mpr hxy))
    (mul_nonneg hl hx) (mul_nonneg hl (sub_nonneg.mpr hy)) (by ring),?_⟩
  rw [mass_formula, ite_eq_right (not_le.mpr hk), add_zero]
  exact (Quartet.values (template_valid _) _ _ _ _).1

theorem quadCoordinates_mem (d : Discs x) (hk : 4 ≤ d.1.2.val) (p : I × I) :
    quadCoordinates d p ∈ sheet d := by
  obtain ⟨h₀,h₁⟩ := level_bounds d
  have hl := (sub_pos.mpr h₁).le
  refine ⟨Quartet.simplex (template_valid _) (mul_nonneg h₀.le (sub_nonneg.mpr p.2.2.2))
    (mul_nonneg h₀.le p.2.2.1) (mul_nonneg hl (sub_nonneg.mpr p.1.2.2))
    (mul_nonneg hl p.1.2.1) (by ring),?_⟩
  rw [mass_formula, ite_eq_left hk, quadCoordinates, (Quartet.values (template_valid _) _ _ _ _).1,
    (Quartet.values (template_valid _) _ _ _ _).2.1]
  ring

def triMap (d : Discs x) (hk : d.1.2.val < 4) (p : Triangle) : Tile d :=
  ⟨triCoordinates d p,triCoordinates_mem d hk p⟩

def quadMap (d : Discs x) (hk : 4 ≤ d.1.2.val) (p : I × I) : Tile d :=
  ⟨quadCoordinates d p,quadCoordinates_mem d hk p⟩

theorem triMap_bijective (d : Discs x) (hk : d.1.2.val < 4) :
    Function.Bijective (triMap d hk) := by
  have hl := sub_pos.mpr (level_bounds d).2
  constructor
  · intro p q h
    have he : triCoordinates d p = triCoordinates d q := congrArg Subtype.val h
    unfold triCoordinates at he
    rw [Quartet.eq_iff (template_valid _)] at he
    obtain ⟨_,_,hx,hy⟩ := he
    rw [(Quartet.values (template_valid _) _ _ _ _).2.2.1] at hx
    rw [(Quartet.values (template_valid _) _ _ _ _).2.2.2] at hy
    exact Subtype.ext (Prod.ext (mul_left_cancel₀ hl.ne' hx.symm)
      (sub_right_injective (mul_left_cancel₀ hl.ne' hy.symm)))
  · rintro ⟨p,hp⟩
    let q := template d.1.2
    have h₁ : p q.a = level d := by
      have h := hp.2
      rw [mass_formula,ite_eq_right (not_le.mpr hk),add_zero] at h
      exact h
    have ht : p q.a + (p q.b + (p q.c + p q.d)) = 1 :=
      (Quartet.sum_four (template_valid _) p).symm.trans hp.1.2
    have hb := hp.1.1 q.b
    have hc := hp.1.1 q.c
    have hd := hp.1.1 q.d
    refine ⟨⟨(p q.c / (1-level d), (p q.b + p q.c) / (1-level d)),
      div_nonneg hc hl.le, div_le_div_of_nonneg_right (by linarith) hl.le,
      (div_le_one hl).mpr (by linarith)⟩, Subtype.ext ?_⟩
    unfold triMap triCoordinates
    dsimp only
    rw [Quartet.eq_iff (template_valid _)]
    change p q.a = _ ∧ p q.b = _ ∧ p q.c = _ ∧ p q.d = _
    simp only [mul_sub,mul_div_cancel₀ _ hl.ne',mul_one]
    exact ⟨h₁,by ring,trivial,by linarith⟩

theorem quadMap_bijective (d : Discs x) (hk : 4 ≤ d.1.2.val) :
    Function.Bijective (quadMap d hk) := by
  obtain ⟨hm,h₁⟩ := level_bounds d
  have hl := sub_pos.mpr h₁
  constructor
  · intro p q h
    have he : quadCoordinates d p = quadCoordinates d q := congrArg Subtype.val h
    unfold quadCoordinates at he
    rw [Quartet.eq_iff (template_valid _)] at he
    obtain ⟨_,hy,_,hx⟩ := he
    rw [(Quartet.values (template_valid _) _ _ _ _).2.1] at hy
    rw [(Quartet.values (template_valid _) _ _ _ _).2.2.2] at hx
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hl.ne' hx.symm))
      (Subtype.ext (mul_left_cancel₀ hm.ne' hy.symm))
  · rintro ⟨p,hp⟩
    let q := template d.1.2
    have h₂ : p q.a + p q.b = level d := by
      have h := hp.2
      rw [mass_formula,ite_eq_left hk] at h
      exact h
    have ht : p q.a + (p q.b + (p q.c + p q.d)) = 1 :=
      (Quartet.sum_four (template_valid _) p).symm.trans hp.1.2
    have ha := hp.1.1 q.a
    have hb := hp.1.1 q.b
    have hc := hp.1.1 q.c
    have hd := hp.1.1 q.d
    refine ⟨(⟨p q.d / (1-level d),div_nonneg hd hl.le,(div_le_one hl).mpr (by linarith)⟩,
      ⟨p q.b / level d,div_nonneg hb hm.le,(div_le_one hm).mpr (by linarith)⟩),Subtype.ext ?_⟩
    unfold quadMap quadCoordinates
    dsimp only
    rw [Quartet.eq_iff (template_valid _)]
    change p q.a = _ ∧ p q.b = _ ∧ p q.c = _ ∧ p q.d = _
    simp only [mul_sub,mul_div_cancel₀ _ hl.ne',mul_div_cancel₀ _ hm.ne',mul_one]
    exact ⟨by linarith,trivial,by linarith,trivial⟩

/-! ## Bending the subdivided base into two consecutive sides of a square -/

def squareMap (p : Triangle) : I × I :=
  let x := p.val.1
  let y := p.val.2
  (⟨min (2*x) y,le_min (by linarith [p.2.1]) (p.2.1.trans p.2.2.1),
      (min_le_right _ _).trans p.2.2.2⟩,
   ⟨1 - min y (2*(y-x)),sub_nonneg.mpr ((min_le_left _ _).trans p.2.2.2),
      sub_le_self _ (le_min (p.2.1.trans p.2.2.1) (by linarith [p.2.2.1]))⟩)

def squareInv (p : I × I) : Triangle :=
  let s : ℝ := p.1
  let t : ℝ := p.2
  let y := max s (1-t)
  ⟨((s+y+t-1)/2,y), by
    have h₁ : s ≤ y := le_max_left _ _
    have h₂ : 1 - t ≤ y := le_max_right _ _
    exact ⟨by linarith [p.1.2.1],by linarith [p.2.2.2],max_le p.1.2.2 (sub_le_self _ p.2.2.1)⟩⟩

def squareHomeo : Triangle ≃ₜ I × I where
  toFun := squareMap
  invFun := squareInv
  left_inv p := by
    rcases p with ⟨⟨x,y⟩,hx,hxy,hy⟩
    apply Subtype.ext
    dsimp only [squareMap,squareInv]
    rcases le_total (2*x) y with h|h
    · rw [min_eq_left h,min_eq_left (by linarith : y ≤ 2*(y-x)),sub_sub_cancel,max_eq_right h]
      exact Prod.ext (by dsimp; linarith) rfl
    · rw [min_eq_right h,min_eq_right (by linarith : 2*(y-x) ≤ y),sub_sub_cancel,
        max_eq_left (by linarith : 2*(y-x) ≤ y)]
      exact Prod.ext (by dsimp; linarith) rfl
  right_inv p := by
    rcases p with ⟨⟨s,_⟩,⟨t,_⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> dsimp only [squareMap,squareInv] <;>
      rcases le_total s (1-t) with h|h <;>
      first | rw [max_eq_right h] | rw [max_eq_left h]
    all_goals rw [min_def]; split <;> linarith
  continuous_toFun := by
    unfold squareMap
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop
  continuous_invFun := by
    unfold squareInv
    apply Continuous.subtype_mk
    fun_prop

def triangleToTile (d : Discs x) (hk : d.1.2.val < 4) : Triangle ≃ₜ Tile d := by
  have hcomp : CompactSpace Triangle := by
    obtain ⟨H,_⟩ := Triangle.chart (show (0:ℝ) < 1 by norm_num) 0
    exact H.surjective.compactSpace H.continuous
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (triMap_bijective d hk)) ?_
  change Continuous (triMap d hk)
  unfold triMap triCoordinates
  apply Continuous.subtype_mk
  apply Quartet.continuous_atFour <;> fun_prop

def squareToTile (d : Discs x) (hk : 4 ≤ d.1.2.val) : (I × I) ≃ₜ Tile d := by
  refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (quadMap_bijective d hk)) ?_
  change Continuous (quadMap d hk)
  unfold quadMap quadCoordinates
  apply Continuous.subtype_mk
  apply Quartet.continuous_atFour <;> fun_prop

def triXY (j : ℕ) (r : ℝ) : ℝ × ℝ :=
  if j = 0 then (r,1) else if j = 1 then (1-r,1-r) else (0,r)

def quadXY (j : ℕ) (r : ℝ) : ℝ × ℝ :=
  if j = 0 then (r,0) else if j = 1 then (1,r)
  else if j = 2 then (1-r,1) else (0,1-r)

theorem triangle_marked :
    ∃ H : Disk ≃ₜ Triangle, ∀ j : ℕ, j < 3 → ∀ r : I,
      (H (HKPolygon.mark 3 (j+r))).val = triXY j r := by
  obtain ⟨H,he⟩ := Triangle.marked_chart (show (0:ℝ) < 1 by norm_num) 0
  norm_num at he
  refine ⟨H,?_⟩
  intro j hj r
  have hr := r.property.1
  have ht := r.property.2
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast (show j ≤ 2 by omega)
  rw [he _ (add_nonneg (Nat.cast_nonneg j) hr) (by linarith)]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl
  · have hx := Triangle.base (show (0:ℝ)<1 by norm_num) hr ht
    simp [triXY,hx]
  · have hx := Triangle.diagonal (show (0:ℝ)<1 by norm_num)
      (show (1:ℝ) ≤ 1+r by linarith) (by linarith)
    simp [triXY,hx]
  · have hx := Triangle.vertical (m := 1) (b := 2+r) (by linarith) (by linarith)
    simp [triXY,hx]
    ring

theorem square_marked :
    ∃ H : Disk ≃ₜ (I × I), ∀ j : ℕ, j < 4 → ∀ r : I,
      let q := H (HKPolygon.mark 4 (j+r))
      ((q.1.val,q.2.val) : ℝ × ℝ) = quadXY j r := by
  obtain ⟨H,he⟩ := Triangle.marked_chart (show (0:ℝ) < 2 by norm_num) 0
  norm_num at he
  refine ⟨H.trans squareHomeo,?_⟩
  intro j hj r
  have hr := r.property.1
  have ht := r.property.2
  have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  change ((squareMap (H (HKPolygon.mark 4 (j+r)))).1.val,
    (squareMap (H (HKPolygon.mark 4 (j+r)))).2.val) = quadXY j r
  dsimp only [squareMap]
  rw [he _ (add_nonneg (Nat.cast_nonneg j) hr) (by linarith)]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl
  · have hx := Triangle.base (show (0:ℝ)<2 by norm_num) hr (by linarith)
    simp [quadXY,hx]
    all_goals try constructor
    all_goals rw [min_def]; split <;> linarith
  · have hx := Triangle.base (show (0:ℝ)<2 by norm_num)
      (show (0:ℝ) ≤ 1+r by linarith) (by linarith)
    simp [quadXY,hx]
    all_goals try constructor
    all_goals first | linarith | (rw [min_def]; split <;> linarith)
  · have hx := Triangle.diagonal (show (0:ℝ)<2 by norm_num)
      (show (2:ℝ) ≤ 2+r by linarith) (by linarith)
    simp [quadXY,hx]
    all_goals try constructor
    all_goals linarith
  · have hx := Triangle.vertical (m := 2) (b := 3+r) (by linarith) (by linarith)
    simp [quadXY,hx]
    all_goals try constructor
    all_goals first | linarith | (rw [min_def]; split <;> linarith)

def sidePoint (d : Discs x) (j : ℕ) (r : ℝ) : Point :=
  let A := boundaryFrame d.1.2 j
  arcAt A.u A.v A.w (depth d A.u) r

theorem tri_side (d : Discs x) (hk : d.1.2.val < 4) {j : ℕ} (hj : j < 3)
    {r : ℝ} {p : Triangle} (hp : p.val = triXY j r) :
    triCoordinates d p = sidePoint d j r := by
  rw [triCoordinates, Quartet.eq_iff (template_valid _)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := template_valid d.1.2
  have ha := (template_sides d.1.2).1
  rw [hp]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;>
    simp [sidePoint,boundaryFrame,hk,triXY,depth,ha,arcAt,edgeAt,
      h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm] <;>
    (repeat' apply And.intro) <;> ring

theorem quad_side (d : Discs x) (hk : 4 ≤ d.1.2.val) {j : ℕ} (hj : j < 4)
    {r : ℝ} {p : I × I} (hp : ((p.1.val,p.2.val) : ℝ × ℝ) = quadXY j r) :
    quadCoordinates d p = sidePoint d j r := by
  rw [quadCoordinates, Quartet.eq_iff (template_valid _)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := template_valid d.1.2
  obtain ⟨ha,hb,hc,hd⟩ := template_sides d.1.2
  have hx : p.1.val = (quadXY j r).1 := congrArg Prod.fst hp
  have hy : p.2.val = (quadXY j r).2 := congrArg Prod.snd hp
  rw [hx,hy]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [sidePoint,boundaryFrame,not_lt.mpr hk,quadXY,depth,ha,hb,hc,hd,hk,arcAt,edgeAt,
      h₁,h₂,h₃,h₄,h₅,h₆,h₁.symm,h₂.symm,h₃.symm,h₄.symm,h₅.symm,h₆.symm] <;>
    (repeat' apply And.intro) <;> ring

theorem sheet_chart (d : Discs x) :
    ∃ H : Disk ≃ₜ Tile d, ∀ j : ℕ, j < sideCount d.1.2 → ∀ r : I,
      (H (HKPolygon.mark (sideCount d.1.2) (j+r))).val = sidePoint d j r := by
  rcases lt_or_ge d.1.2.val 4 with hk|hk
  · obtain ⟨H,he⟩ := triangle_marked
    refine ⟨H.trans (triangleToTile d hk),?_⟩
    intro j hj r
    simp only [sideCount,hk,↓reduceIte,Nat.cast_ofNat] at hj ⊢
    exact tri_side d hk hj (he j hj r)
  · obtain ⟨H,he⟩ := square_marked
    refine ⟨H.trans (squareToTile d hk),?_⟩
    intro j hj r
    simp only [sideCount,not_lt.mpr hk,↓reduceIte,Nat.cast_ofNat] at hj ⊢
    exact quad_side d hk hj (he j hj r)

def follows (a b : ArcFrame) : Prop :=
  (a.u = b.u ∧ a.w = b.v) ∨ (a.u = b.v ∧ a.w = b.u)

instance (a b : ArcFrame) : Decidable (follows a b) := by unfold follows; infer_instance

theorem boundaryFrame_cycle :
    ∀ (k : Fin 7) (j : Fin (sideCount k)),
      follows (boundaryFrame k j) (boundaryFrame k ((j.val + 1) % sideCount k)) := by decide

theorem boundaryFrame_covers :
    ∀ (k : Fin 7) (u v : Vertex), edgePiece k u v = 1 →
      ∃ j : Fin (sideCount k), let a := boundaryFrame k j
        (u = a.u ∧ v = a.v) ∨ (u = a.v ∧ v = a.u) := by decide

def chart (d : Discs x) : Disk ≃ₜ Tile d := Classical.choose (sheet_chart d)

theorem chart_side (d : Discs x) (j : ℕ) (hj : j < sideCount d.1.2) (r : I) :
    (chart d (HKPolygon.mark (sideCount d.1.2) (j+r))).val = sidePoint d j r :=
  Classical.choose_spec (sheet_chart d) j hj r

/-- The disjoint union before making any face identifications. -/
def lay (x : Coord t → ℕ) (p : Discs x × Disk) : Fin t × Point :=
  (p.1.1.1, (chart p.1 p.2).val)

theorem lay_injective (hc : compatible x) : Function.Injective (lay x) := by
  rintro ⟨a,z⟩ ⟨b,w⟩ h
  obtain ⟨hi,hp⟩ := Prod.mk.inj h
  have ha := (chart a z).property
  have hb := (chart b w).property
  change (chart a z).val = (chart b w).val at hp
  rw [← hp] at hb
  have he : a = b := sheet_unique hc hi ha hb
  subst b
  exact Prod.ext rfl ((chart a).injective (Subtype.ext hp))

theorem lay_range (x : Coord t → ℕ) (i : Fin t) (p : Point) :
    (i,p) ∈ Set.range (lay x) ↔ ∃ d : Discs x, d.1.1 = i ∧ p ∈ sheet d := by
  constructor
  · rintro ⟨⟨d,z⟩,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨d,rfl,(chart d z).property⟩
  · rintro ⟨d,rfl,hp⟩
    obtain ⟨z,hz⟩ := (chart d).surjective ⟨p,hp⟩
    exact ⟨(d,z),Prod.ext rfl (congrArg Subtype.val hz)⟩

theorem lay_closedEmbedding (hc : compatible x) : Topology.IsClosedEmbedding (lay x) := by
  apply Continuous.isClosedEmbedding _ (lay_injective hc)
  apply continuous_prod_of_discrete_left.mpr
  intro d
  change Continuous (fun z : Disk => (d.1.1, (chart d z).val))
  exact continuous_const.prodMk ((chart d).continuous.subtype_val)

end
end HKTile
