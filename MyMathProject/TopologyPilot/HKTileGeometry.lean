import MyMathProject.TopologyPilot.HKTile
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Realizing normal coordinates inside a tetrahedron

We work in barycentric coordinates. A triangle lies near its designated
vertex. A quadrilateral lies between the two pairs of opposite edges.
All coordinates here are explicit real numbers.
-/

namespace HKTile
noncomputable section

variable {t : ℕ} {x : Coord t → ℕ}

abbrev Point := Vertex → ℝ

def Simplex (p : Point) : Prop := (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1

def mass (k : Fin 7) (p : Point) : ℝ :=
  ∑ v : Vertex, if side k v then p v else 0

def fraction {n : ℕ} (j : Fin n) : ℝ := (j.val + 1 : ℝ) / (n + 1 : ℝ)

theorem fraction_bounds {n : ℕ} (j : Fin n) :
    0 < fraction j ∧ fraction j < 1 := by
  unfold fraction
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem fraction_injective {n : ℕ} : Function.Injective (@fraction n) := by
  intro j k h
  unfold fraction at h
  have h₁ := (div_left_inj' (by positivity : (n + 1 : ℝ) ≠ 0)).mp h
  apply Fin.ext
  exact_mod_cast (add_right_cancel h₁ : (j.val : ℝ) = k.val)

/-- The two possible level intervals, (3/4, 1) and (1/3, 2/3), are separated. -/
def level (d : Discs x) : ℝ :=
  if d.1.2.val < 4 then 1 - fraction d.2 / 4 else (1 + fraction d.2) / 3

def depth (d : Discs x) (u : Vertex) : ℝ :=
  if side d.1.2 u then 1 - level d else level d

def sheet (d : Discs x) : Set Point := {p | Simplex p ∧ mass d.1.2 p = level d}

theorem triangle_level {d : Discs x} (hk : d.1.2.val < 4) :
    3/4 < level d ∧ level d < 1 := by
  rw [level, ite_eq_left hk]
  obtain ⟨h₀,h₁⟩ := fraction_bounds d.2
  constructor <;> linarith

theorem quad_level {d : Discs x} (hk : 4 ≤ d.1.2.val) :
    1/3 < level d ∧ level d < 2/3 := by
  rw [level, ite_eq_right (not_lt.mpr hk)]
  obtain ⟨h₀,h₁⟩ := fraction_bounds d.2
  constructor <;> linarith

theorem level_bounds (d : Discs x) : 0 < level d ∧ level d < 1 := by
  rcases lt_or_ge d.1.2.val 4 with h|h
  · obtain ⟨h₀,h₁⟩ := triangle_level h
    exact ⟨by linarith,h₁⟩
  · obtain ⟨h₀,h₁⟩ := quad_level h
    constructor <;> linarith

theorem depth_bounds (d : Discs x) (u : Vertex) :
    0 < depth d u ∧ depth d u < 1 := by
  obtain ⟨h₀,h₁⟩ := level_bounds d
  unfold depth
  split <;> constructor <;> linarith

theorem disc_eq_of_level {d e : Discs x} (hc : d.1 = e.1) (hl : level d = level e) :
    d = e := by
  rcases d with ⟨c,j⟩
  rcases e with ⟨c',j'⟩
  change c = c' at hc
  subst c'
  simp only [level] at hl
  have he : fraction j = fraction j' := by split at hl <;> linarith
  rw [fraction_injective he]

theorem triangle_mass {k : Fin 7} {u : Vertex} (hk : k.val < 4)
    (hu : u.val = k.val) (p : Point) : mass k p = p u := by
  rw [mass, Finset.sum_eq_single u]
  · simp [side, hk, hu]
  · intro v _ hv
    have hne : v.val ≠ k.val := fun he => hv (Fin.ext (he.trans hu.symm))
    simp [side, hk, hne]
  · simp

theorem at_most_mass {p : Point} (hs : Simplex p) {k : Fin 7} {u : Vertex}
    (hu : side k u = true) : p u ≤ mass k p := by
  have h := Finset.single_le_sum
    (f := fun v => if side k v then p v else 0)
    (fun v _ => by split; exact hs.1 v; exact le_rfl) (Finset.mem_univ u)
  simpa [mass, hu] using h

theorem at_most_complement {p : Point} (hs : Simplex p) {k : Fin 7} {u : Vertex}
    (hu : side k u = false) : p u + mass k p ≤ 1 := by
  let r (v : Vertex) := if side k v then 0 else p v
  have h : p u ≤ ∑ v, r v := by
    have h' := Finset.single_le_sum (f := r)
      (fun v _ => by unfold r; split; exact le_rfl; exact hs.1 v) (Finset.mem_univ u)
    simpa [r, hu] using h'
  have htot : (∑ v, r v) + mass k p = 1 := by
    rw [mass, ← Finset.sum_add_distrib, ← hs.2]
    exact Finset.sum_congr rfl fun v _ => by unfold r; split <;> simp
  exact (add_le_add_left h _).trans_eq htot

theorem triangle_unique {p : Point} {d e : Discs x} (hd : p ∈ sheet d)
    (he : p ∈ sheet e) (hk : d.1.2.val < 4) : d.1.2 = e.1.2 := by
  let u : Vertex := ⟨d.1.2.val, hk⟩
  have hp : 3/4 < p u := by
    rw [← triangle_mass hk (show u.val = d.1.2.val from rfl) p, hd.2]
    exact (triangle_level hk).1
  rcases lt_or_ge e.1.2.val 4 with h|h
  · by_contra hne
    have hf : side e.1.2 u = false := by
      simp [side, h, u, show d.1.2.val ≠ e.1.2.val from fun h' => hne (Fin.ext h')]
    have h' := at_most_complement he.1 hf
    rw [he.2] at h'
    linarith [(triangle_level h).1]
  · obtain ⟨h₁,h₂⟩ := quad_level h
    cases hs : side e.1.2 u with
    | true =>
      have h' := at_most_mass he.1 hs
      rw [he.2] at h'
      linarith
    | false =>
      have h' := at_most_complement he.1 hs
      rw [he.2] at h'
      linarith

/-- Every point of a tetrahedron is on at most one of the supplied discs. -/
theorem sheet_unique (hc : compatible x) {d e : Discs x} (hi : d.1.1 = e.1.1)
    {p : Point} (hd : p ∈ sheet d) (he : p ∈ sheet e) : d = e := by
  have hk : d.1.2 = e.1.2 := by
    rcases lt_or_ge d.1.2.val 4 with h|h
    · exact triangle_unique hd he h
    rcases lt_or_ge e.1.2.val 4 with h'|h'
    · exact (triangle_unique he hd h').symm
    refine hc d.1.1 _ _ h h' (Nat.ne_of_gt (Nat.zero_lt_of_lt d.2.isLt)) ?_
    rw [hi]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt e.2.isLt)
  apply disc_eq_of_level (Prod.ext hi hk)
  rw [← hd.2, ← he.2, hk]

theorem sheets_disjoint (hc : compatible x) {d e : Discs x} (hi : d.1.1 = e.1.1)
    (hne : d ≠ e) : Disjoint (sheet d) (sheet e) :=
  Set.disjoint_left.mpr fun _ hd he => hne (sheet_unique hc hi hd he)

def edgeAt (u v : Vertex) (s : ℝ) : Point :=
  fun w => (if w = u then 1 - s else 0) + (if w = v then s else 0)

theorem simplex_edgeAt (u v : Vertex) {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    Simplex (edgeAt u v s) := by
  constructor
  · intro w
    unfold edgeAt
    split <;> split <;> linarith
  · simp [edgeAt, Finset.sum_add_distrib]

theorem mass_edgeAt (k : Fin 7) (u v : Vertex) (s : ℝ) :
    mass k (edgeAt u v s) =
      (if side k u then 1 - s else 0) + (if side k v then s else 0) := by
  have h : ∀ w : Vertex, (if side k w then edgeAt u v s w else 0) =
      (if w = u then (if side k u then 1 - s else 0) else 0) +
      (if w = v then (if side k v then s else 0) else 0) := by
    intro w
    unfold edgeAt
    by_cases hu : w = u <;> by_cases hv : w = v <;> simp_all
    split <;> simp
  simp only [mass, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Intersection with an open or closed edge is either empty or the
single point at the depth measured from u. -/
theorem edgeAt_mem_iff (d : Discs x) (u v : Vertex) (s : ℝ) :
    edgeAt u v s ∈ sheet d ↔ edgePiece d.1.2 u v = 1 ∧ s = depth d u := by
  obtain ⟨h₀,h₁⟩ := level_bounds d
  constructor
  · intro hp
    have he := hp.2
    rw [mass_edgeAt] at he
    cases hu : side d.1.2 u <;> cases hv : side d.1.2 v <;>
      simp [edgePiece, depth, hu, hv] at he ⊢ <;> linarith
  · rintro ⟨hp,rfl⟩
    have hs := depth_bounds d u
    refine ⟨simplex_edgeAt _ _ hs.1.le hs.2.le, ?_⟩
    rw [mass_edgeAt]
    cases hu : side d.1.2 u <;> cases hv : side d.1.2 v <;>
      simp [edgePiece, depth, hu, hv] at hp ⊢

/-! ## The trace on each face is precisely a straight normal arc. -/

set_option maxHeartbeats 1200000 in
theorem arc_side :
    ∀ (k : Fin 7) (f u v : Vertex), arcPiece k f u = 1 → v ≠ f →
      (side k v = side k u ↔ v = u) := by
  decide

theorem arc_ne {k : Fin 7} {f u : Vertex} (h : arcPiece k f u = 1) : u ≠ f := by
  rintro rfl
  simp [arcPiece] at h

theorem arc_unique :
    ∀ (k : Fin 7) (f u v : Vertex), arcPiece k f u = 1 → arcPiece k f v = 1 → u = v := by
  decide

theorem arc_or_missing :
    ∀ (k : Fin 7) (f : Vertex), (∃ u, arcPiece k f u = 1) ∨
      (∀ u, u ≠ f → side k u = false) := by
  decide

theorem same_side_mass (k : Fin 7) (u : Vertex) {p : Point} (hs : Simplex p) :
    (∑ v : Vertex, if side k v = side k u then p v else 0) =
      if side k u then mass k p else 1 - mass k p := by
  cases hu : side k u with
  | true => simp [mass]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply eq_sub_iff_add_eq.mpr
    rw [mass, ← Finset.sum_add_distrib, ← hs.2]
    apply Finset.sum_congr rfl
    intro v _
    cases side k v <;> simp

theorem corner_mass {k : Fin 7} {f u : Vertex} (ha : arcPiece k f u = 1)
    {p : Point} (hs : Simplex p) (hp : p f = 0) :
    (if side k u then mass k p else 1 - mass k p) = p u := by
  rw [← same_side_mass k u hs, Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    by_cases hf : v = f
    · simp [hf, hp]
    · simp [arc_side k f u v ha hf, hv]
  · simp

theorem face_trace_iff {d : Discs x} {f u : Vertex} (ha : arcPiece d.1.2 f u = 1)
    {p : Point} (hs : Simplex p) (hp : p f = 0) :
    p ∈ sheet d ↔ p u = 1 - depth d u := by
  have hm := corner_mass ha hs hp
  simp only [sheet, Set.mem_ofPred_eq, hs, true_and, depth]
  split at hm <;> rename_i h <;> simp [h] <;> constructor <;> intro <;> linarith

theorem arc_of_face {d : Discs x} {p : Point} {f : Vertex} (h : p ∈ sheet d)
    (hf : p f = 0) : ∃! u, arcPiece d.1.2 f u = 1 := by
  rcases arc_or_missing d.1.2 f with ⟨u, hu⟩ | hnone
  · exact ⟨u, hu, fun v hv => arc_unique _ _ _ _ hv hu⟩
  · have hm : mass d.1.2 p = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      by_cases hv : v = f
      · simp [hv, hf]
      · simp [hnone v hv]
    exact ((level_bounds d).1.ne (hm.symm.trans h.2)).elim

def Frame (f u v w : Vertex) : Prop :=
  f ≠ u ∧ f ≠ v ∧ f ≠ w ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w

instance (f u v w : Vertex) : Decidable (Frame f u v w) := by unfold Frame; infer_instance

theorem frame_exists :
    ∀ f u : Vertex, u ≠ f → ∃ v w, Frame f u v w := by
  decide

theorem frame_cases :
    ∀ f u v w : Vertex, Frame f u v w → ∀ z : Vertex, z=f ∨ z=u ∨ z=v ∨ z=w := by
  decide

theorem frame_sum {f u v w : Vertex} (fr : Frame f u v w) {p : Point}
    (hs : Simplex p) : p f + (p u + (p v + p w)) = 1 := by
  have h : (Finset.univ : Finset Vertex) = {f,u,v,w} := by
    ext z
    simpa using (frame_cases _ _ _ _ fr z)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := fr
  have hp := hs.2
  rw [h] at hp
  simpa [h₁,h₂,h₃,h₄,h₅,h₆] using hp

/-- The straight segment from the point on uv to the point on uw. -/
def arcAt (u v w : Vertex) (s r : ℝ) : Point :=
  fun z => (1-r) * edgeAt u v s z + r * edgeAt u w s z

@[simp] theorem arcAt_zero (u v w : Vertex) (s : ℝ) :
    arcAt u v w s 0 = edgeAt u v s := by
  funext z
  simp [arcAt]

@[simp] theorem arcAt_one (u v w : Vertex) (s : ℝ) :
    arcAt u v w s 1 = edgeAt u w s := by
  funext z
  simp [arcAt]

theorem simplex_arcAt (u v w : Vertex) {s r : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1)
    (hr : 0 ≤ r) (hq : r ≤ 1) : Simplex (arcAt u v w s r) := by
  have hv := simplex_edgeAt u v hs ht
  have hw := simplex_edgeAt u w hs ht
  constructor
  · intro z
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (hv.1 z)) (mul_nonneg hr (hw.1 z))
  · simp only [arcAt, Finset.sum_add_distrib, ← Finset.mul_sum, hv.2, hw.2]
    ring

theorem arcAt_injective {f u v w : Vertex} (fr : Frame f u v w)
    {s : ℝ} (hs : 0 < s) : Function.Injective (arcAt u v w s) := by
  intro r q h
  have hw := congrFun h w
  obtain ⟨_,_,_,_,hu,hv⟩ := fr
  simp [arcAt, edgeAt, hu.symm, hv.symm] at hw
  exact hw.resolve_right hs.ne'

theorem face_segment {d : Discs x} {f u v w : Vertex} (fr : Frame f u v w)
    (ha : arcPiece d.1.2 f u = 1) (p : Point) :
    (p ∈ sheet d ∧ p f = 0) ↔
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ arcAt u v w (depth d u) r = p := by
  obtain ⟨hs, ht⟩ := depth_bounds d u
  obtain ⟨hfu,hfv,hfw,huv,huw,hvw⟩ := show Frame f u v w from fr
  constructor
  · rintro ⟨hd,hf⟩
    have hu := (face_trace_iff ha hd.1 hf).mp hd
    have hsum := frame_sum fr hd.1
    have h₁ := hd.1.1 v
    have h₂ := hd.1.1 w
    refine ⟨p w / depth d u, div_nonneg h₂ hs.le, (div_le_one hs).mpr (by linarith), ?_⟩
    funext z
    rcases frame_cases _ _ _ _ fr z with rfl | rfl | rfl | rfl
    · simp [arcAt, edgeAt, hfu,hfv,hfw,hf]
    · simp [arcAt, edgeAt, huv,huw,hu]
      ring
    · simp [arcAt, edgeAt, huv.symm,hvw]
      rw [sub_mul, div_mul_cancel₀ _ hs.ne']
      linarith
    · simp [arcAt, edgeAt, huw.symm,hvw.symm, div_mul_cancel₀ _ hs.ne']
  · rintro ⟨r,hr,hq,rfl⟩
    have hf : arcAt u v w (depth d u) r f = 0 := by simp [arcAt,edgeAt,hfu,hfv,hfw]
    refine ⟨(face_trace_iff ha (simplex_arcAt u v w hs.le ht.le hr hq) hf).mpr ?_, hf⟩
    simp [arcAt, edgeAt, huv,huw]
    ring

/-! ## The geometric order on each family of arcs -/

def host {a : Coord t → ℕ} (o : Occurrences a x) : Discs x := ⟨o.1,o.2.2⟩

theorem host_injective {a : Coord t → ℕ} (ha : ∀ c, a c ≤ 1) :
    Function.Injective (host (x := x) (a := a)) := by
  rintro ⟨c,i,j⟩ ⟨c',i',j'⟩ h
  change (Sigma.mk c j : Discs x) = ⟨c',j'⟩ at h
  cases h
  have hi : i = i' := Fin.ext (by have := ha c; omega)
  rw [hi]

theorem arcPiece_le : ∀ (k : Fin 7) (f u : Vertex), arcPiece k f u ≤ 1 := by
  decide

theorem arc_spec {f : Face t} {u : Vertex} (a : Arcs x f u) :
    (host a).1.1 = f.1 ∧ arcPiece (host a).1.2 f.2 u = 1 := by
  have hi := a.2.1.isLt
  change a.1.1 = f.1 ∧ arcPiece a.1.2 f.2 u = 1
  unfold arcCoeff at hi
  split at hi <;> have := arcPiece_le a.1.2 f.2 u <;> omega

theorem arc_host_injective {f : Face t} {u : Vertex} :
    Function.Injective (host (x := x) (a := arcCoeff f u)) := by
  apply host_injective
  intro c
  unfold arcCoeff
  split
  · exact arcPiece_le _ _ _
  · decide

def mark {f : Face t} {u : Vertex} (a : Arcs x f u) : ℝ := depth (host a) u

theorem mark_bounds {f : Face t} {u : Vertex} (a : Arcs x f u) :
    0 < mark a ∧ mark a < 1 := depth_bounds _ _

theorem mark_injective (hc : compatible x) {f : Face t} {u : Vertex} :
    Function.Injective (mark (x := x) (f := f) (u := u)) := by
  intro a b h
  obtain ⟨ia,ha⟩ := arc_spec a
  obtain ⟨ib,hb⟩ := arc_spec b
  obtain ⟨v,w,fr⟩ := frame_exists _ _ (arc_ne ha)
  apply arc_host_injective
  apply sheet_unique hc (ia.trans ib.symm) (p := arcAt u v w (mark a) 0)
  · exact ((face_segment fr ha _).mpr ⟨0, le_rfl, zero_le_one, rfl⟩).1
  · rw [h]
    exact ((face_segment fr hb _).mpr ⟨0, le_rfl, zero_le_one, rfl⟩).1

def marks (x : Coord t → ℕ) (f : Face t) (u : Vertex) : Finset ℝ :=
  Finset.univ.image (mark (x := x) (f := f) (u := u))

theorem mem_marks (x : Coord t → ℕ) (f : Face t) (u : Vertex) (r : ℝ) :
    r ∈ marks x f u ↔ ∃ a : Arcs x f u, mark a = r := by
  simp [marks]

theorem marks_card (hc : compatible x) (f : Face t) (u : Vertex) :
    (marks x f u).card = eval (arcCoeff f u) x := by
  rw [marks, Finset.card_image_of_injective _ (mark_injective hc), Finset.card_univ]
  exact card_occurrences _ _

def markEquiv (hc : compatible x) (f : Face t) (u : Vertex) :
    Arcs x f u ≃ ↥(marks x f u) :=
  Equiv.ofBijective (fun a => ⟨mark a, (mem_marks _ _ _ _).mpr ⟨a,rfl⟩⟩) (by
    constructor
    · exact fun _ _ h => mark_injective hc (congrArg Subtype.val h)
    · rintro ⟨s,hs⟩
      obtain ⟨a,rfl⟩ := (mem_marks _ _ _ _).mp hs
      exact ⟨a,rfl⟩)

/-- Rank by distance from the corner, derived from the actual heights. -/
def arcRank (hc : compatible x) (f : Face t) (u : Vertex) :
    Arcs x f u ≃ Fin (eval (arcCoeff f u) x) :=
  (markEquiv hc f u).trans ((marks x f u).orderIsoOfFin (marks_card hc f u)).symm.toEquiv

theorem arcRank_lt (hc : compatible x) {f : Face t} {u : Vertex} (a b : Arcs x f u) :
    arcRank hc f u a < arcRank hc f u b ↔ mark a < mark b :=
  ((marks x f u).orderIsoOfFin (marks_card hc f u)).symm.lt_iff_lt

variable {P : Triangulation t}

/-- The two actual collections of normal arcs are paired in their geometric order. -/
def orderedPair (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) (u : Vertex) :
    Arcs x g.src u ≃ Arcs x g.dst (g.perm u) :=
  (arcRank hc g.src u).trans
    ((pairIndex hm g hg u).trans (arcRank hc g.dst (g.perm u)).symm)

theorem orderedPair_rank (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) (u : Vertex) (a : Arcs x g.src u) :
    arcRank hc g.dst (g.perm u) (orderedPair hc hm g hg u a) =
      pairIndex hm g hg u (arcRank hc g.src u a) := by
  simp [orderedPair]

theorem orderedPair_lt (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) (u : Vertex) (a b : Arcs x g.src u) :
    mark (orderedPair hc hm g hg u a) < mark (orderedPair hc hm g hg u b) ↔
      mark a < mark b := by
  rw [← arcRank_lt hc, orderedPair_rank, orderedPair_rank, ← arcRank_lt hc a b]
  rfl

/-! ## All intersection points on a marked edge -/

theorem triangle_arc_side :
    ∀ (k : Fin 7) (f u : Vertex), k.val < 4 → arcPiece k f u = 1 → side k u = true := by
  decide

theorem mark_triangle {f : Face t} {u : Vertex} {a : Arcs x f u}
    (h : (host a).1.2.val < 4) : mark a < 1/4 := by
  have hu := triangle_arc_side _ _ _ h (arc_spec a).2
  rw [mark, depth, ite_eq_left hu]
  linarith [(triangle_level h).1]

theorem mark_small {f : Face t} {u : Vertex} (a : Arcs x f u) : mark a < 2/3 := by
  rcases lt_or_ge (host a).1.2.val 4 with h|h
  · linarith [mark_triangle h]
  · obtain ⟨h₁,h₂⟩ := quad_level h
    unfold mark depth
    split <;> linarith

/-- Arcs near opposite ends of the same edge occur in strictly separate blocks. -/
theorem mark_separated (hc : compatible x) {f : Face t} {u v : Vertex}
    (huv : u ≠ v) (a : Arcs x f u) (b : Arcs x f v) : mark a < 1 - mark b := by
  rcases lt_or_ge (host a).1.2.val 4 with h|h
  · linarith [mark_triangle h, mark_small b]
  rcases lt_or_ge (host b).1.2.val 4 with h'|h'
  · linarith [mark_triangle h', mark_small a]
  obtain ⟨ia, ha⟩ := arc_spec a
  obtain ⟨ib, hb⟩ := arc_spec b
  have he : (host a).1.2 = (host b).1.2 := by
    apply hc f.1 _ _ h h'
    · rw [← ia]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt (host a).2.isLt)
    · rw [← ib]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt (host b).2.isLt)
  rw [he] at ha
  exact (huv (arc_unique _ _ _ _ ha hb)).elim

abbrev Hits (x : Coord t → ℕ) (f : Face t) (u v : Vertex) :=
  Arcs x f u ⊕ Arcs x f v

def hitPos {f : Face t} {u v : Vertex} : Hits x f u v → ℝ
  | .inl a => mark a
  | .inr b => 1 - mark b

theorem hitPos_bounds {f : Face t} {u v : Vertex} (z : Hits x f u v) :
    0 < hitPos z ∧ hitPos z < 1 := by
  cases z with
  | inl a => exact mark_bounds a
  | inr b =>
    obtain ⟨h₀,h₁⟩ := mark_bounds b
    rw [hitPos]
    constructor <;> linarith

theorem hitPos_injective (hc : compatible x) {f : Face t} {u v : Vertex} (huv : u ≠ v) :
    Function.Injective (hitPos (x := x) (f := f) (u := u) (v := v)) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (mark_injective hc h)
  · exact ((mark_separated hc huv a b).ne h).elim
  · exact ((mark_separated hc huv b a).ne h.symm).elim
  · exact congrArg Sum.inr (mark_injective hc (sub_right_injective h))

theorem hit_count (x : Coord t → ℕ) (e : Edge t) (f : Face t) (hi : e.1 = f.1)
    (hu : e.2.val.1 ≠ f.2) (hv : e.2.val.2 ≠ f.2) :
    Fintype.card (Hits x f e.2.val.1 e.2.val.2) = eval (edgeCoeff e) x := by
  rw [Fintype.card_sum, card_occurrences, card_occurrences, edge_eval e f hi hu hv]

theorem edgeAt_flip (u v : Vertex) (r : ℝ) : edgeAt v u (1-r) = edgeAt u v r := by
  funext z
  simp [edgeAt, add_comm]

def arcOf (d : Discs x) (f : Face t) (u : Vertex)
    (hi : d.1.1 = f.1) (h : arcPiece d.1.2 f.2 u = 1) : Arcs x f u :=
  ⟨d.1,⟨0, by simp [arcCoeff, hi, h]⟩,d.2⟩

theorem hits_sheet {f : Face t} {u v : Vertex} (huv : u ≠ v) (hv : v ≠ f.2)
    (a : Arcs x f u) : edgeAt u v (mark a) ∈ sheet (host a) := by
  have ha := (arc_spec a).2
  have h' := edgePiece_eq (host a).1.2 f.2 u v huv (arc_ne ha) hv
  have hz : arcPiece (host a).1.2 f.2 v = 0 := by
    have := arcPiece_le (host a).1.2 f.2 v
    have hn : arcPiece (host a).1.2 f.2 v ≠ 1 :=
      fun he => huv (arc_unique _ _ _ _ ha he)
    omega
  rw [ha,hz] at h'
  exact (edgeAt_mem_iff _ _ _ _).mpr ⟨h',rfl⟩

/-- The two blocks exhaust the actual edge intersections and contain no
duplicates by `hitPos_injective`. No geometric realization is an input. -/
theorem hit_iff_sheet {f : Face t} {u v : Vertex} (huv : u ≠ v)
    (hu : u ≠ f.2) (hv : v ≠ f.2) (r : ℝ) :
    (∃ z : Hits x f u v, hitPos z = r) ↔
      ∃ d : Discs x, d.1.1 = f.1 ∧ edgeAt u v r ∈ sheet d := by
  constructor
  · rintro ⟨a|b,rfl⟩
    · exact ⟨host a,(arc_spec a).1,hits_sheet huv hv a⟩
    · refine ⟨host b,(arc_spec b).1,?_⟩
      rw [hitPos, ← edgeAt_flip, sub_sub_cancel]
      exact hits_sheet huv.symm hu b
  · rintro ⟨d,hi,hd⟩
    have h := (edgeAt_mem_iff _ _ _ _).mp hd
    have hsum := (edgePiece_eq _ _ _ _ huv hu hv).symm.trans h.1
    by_cases h₁ : arcPiece d.1.2 f.2 u = 1
    · exact ⟨.inl (arcOf d f u hi h₁),h.2.symm⟩
    · have h₂ : arcPiece d.1.2 f.2 v = 1 := by omega
      rw [← edgeAt_flip] at hd
      have hr := ((edgeAt_mem_iff _ _ _ _).mp hd).2
      refine ⟨.inr (arcOf d f v hi h₂), ?_⟩
      change 1 - depth d v = r
      linarith

def pairHits (hc : compatible x) (hm : Matches P x) (g : Gluing t)
    (hg : g ∈ P.pairs) (u v : Vertex) :
    Hits x g.src u v ≃ Hits x g.dst (g.perm u) (g.perm v) :=
  Equiv.sumCongr (orderedPair hc hm g hg u) (orderedPair hc hm g hg v)

theorem pairHits_lt (hc : compatible x) (hm : Matches P x)
    (g : Gluing t) (hg : g ∈ P.pairs) {u v : Vertex} (huv : u ≠ v)
    (a b : Hits x g.src u v) :
    hitPos (pairHits hc hm g hg u v a) < hitPos (pairHits hc hm g hg u v b) ↔
      hitPos a < hitPos b := by
  have huv' := g.perm.injective.ne huv
  rcases a with a|a <;> rcases b with b|b
  · exact orderedPair_lt hc hm g hg u a b
  · exact iff_of_true (mark_separated hc huv' (orderedPair hc hm g hg u a)
      (orderedPair hc hm g hg v b)) (mark_separated hc huv a b)
  · exact iff_of_false (mark_separated hc huv' (orderedPair hc hm g hg u b)
      (orderedPair hc hm g hg v a)).not_gt (mark_separated hc huv b a).not_gt
  · change (1 - mark (orderedPair hc hm g hg v a) < 1 - mark (orderedPair hc hm g hg v b)) ↔
      1 - mark a < 1 - mark b
    rw [sub_lt_sub_iff_left, sub_lt_sub_iff_left, orderedPair_lt]

end
end HKTile
