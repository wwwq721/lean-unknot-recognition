import MyMathProject.TopologyPilot.HKSearch

/-!
# Connectedness of a fundamental normal surface

Work with the actual copies of triangles and quadrilaterals. Every assignment
of mates to matching arcs defines a graph on those copies. A union of graph
components has matching coordinates. Thus *any* such gluing of an
indecomposable vector is connected, without a separate connectivity oracle.
Compare Hass–Lagarias–Pippenger, Lemma 5.3.
-/
namespace HKConnect
open HKTile HKSearch

variable {t : ℕ} {P : Triangulation t} {x : Vec t}

/-- One bijection for each type of arc across every paired face. -/
abbrev Pairing (P : Triangulation t) (x : Vec t) :=
  ∀ g ∈ P.pairs, ∀ v : Vertex, Arcs x g.src v ≃ Arcs x g.dst (g.perm v)

theorem pairing_nonempty : Nonempty (Pairing P x) ↔ Matches P x := by
  rw [← rows_iff, rows_iff_arc_pairings]
  exact ⟨fun ⟨p⟩ g hg v => ⟨p g hg v⟩, fun h =>
    ⟨fun g hg v => Classical.choice (h g hg v)⟩⟩

/-- The disc in which a particular occurrence lives. -/
def owner {a : Coord t → ℕ} (o : Occurrences a x) : Discs x := ⟨o.1,o.2.2⟩

def Step (p : Pairing P x) (u v : Discs x) : Prop :=
  ∃ (g : Gluing t) (hg : g ∈ P.pairs) (i : Vertex) (a : Arcs x g.src i),
    owner a = u ∧ owner (p g hg i a) = v

def Connected (p : Pairing P x) : Prop :=
  Nonempty (Discs x) ∧ ∀ u v, Relation.EqvGen (Step p) u v

/-- A weight is constant across each seam. -/
def ConstantAcross (p : Pairing P x) (w : Discs x → ℕ) : Prop :=
  ∀ u v, Step p u v → w u = w v

def counts (w : Discs x → ℕ) : Vec t := fun c => ∑ j : Fin (x c), w ⟨c,j⟩

theorem count_occurrences (w : Discs x → ℕ) (a : Coord t → ℕ) :
    eval a (counts w) = ∑ o : Occurrences a x, w (owner o) := by
  unfold Occurrences
  rw [Fintype.sum_sigma]
  unfold eval counts
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]
  simp [owner]

theorem matches_counts {p : Pairing P x} {w : Discs x → ℕ} (hw : ConstantAcross p w) :
    Matches P (counts w) := by
  intro g hg i
  rw [count_occurrences,count_occurrences]
  refine (Finset.sum_congr rfl ?_).trans
    ((p g hg i).sum_comp (fun a => w (owner a)))
  intro a _
  exact hw _ _ ⟨g,hg,i,a,rfl,rfl⟩

theorem counts_ne_zero {w : Discs x → ℕ} (a : Discs x) (h : w a ≠ 0) :
    counts w ≠ 0 := by
  intro eq
  obtain ⟨c,j⟩ := a
  have z : ∑ k : Fin (x c), w ⟨c,k⟩ = 0 := congrFun eq c
  exact h (Finset.sum_eq_zero_iff.mp z j (Finset.mem_univ _))

theorem basic_connected (hx : Basic P x) (p : Pairing P x) : Connected p := by
  classical
  refine ⟨?_, ?_⟩
  · by_contra h
    apply hx.1.2.2
    funext c
    by_contra he
    exact h ⟨⟨c,⟨0,Nat.pos_of_ne_zero he⟩⟩⟩
  intro u v
  let R := Relation.EqvGen (Step p)
  let red : Discs x → ℕ := fun a => if R u a then 1 else 0
  let blue : Discs x → ℕ := fun a => if R u a then 0 else 1
  have cp : ∀ a b, Step p a b → (R u a ↔ R u b) := by
    intro a b hab
    have e : R a b := .rel _ _ hab
    exact ⟨fun q => .trans _ _ _ q e,fun q => .trans _ _ _ q (.symm _ _ e)⟩
  have cr : ConstantAcross p red := by
    intro a b h
    simp only [red, cp a b h]
  have cb : ConstantAcross p blue := by
    intro a b h
    simp only [blue, cp a b h]
  have total : counts red + counts blue = x := by
    funext c
    simp only [Pi.add_apply, counts, ← Finset.sum_add_distrib]
    have ones (i : Fin (x c)) : red ⟨c,i⟩ + blue ⟨c,i⟩ = 1 := by
      unfold red blue
      split <;> rfl
    simp [ones]
  by_contra hn
  apply hx.2
  have tr : counts red ≤ x := le_self_add.trans total.le
  have tb : counts blue ≤ x := le_add_self.trans total.le
  have ru : R u u := .refl _
  have bv : ¬ R u v := hn
  exact ⟨counts red, counts blue, ⟨matches_counts cr, compat_mono hx.1.2.1 tr,
    counts_ne_zero u (by simp [red,ru])⟩, ⟨matches_counts cb, compat_mono hx.1.2.1 tb,
    counts_ne_zero v (by simp [blue,bv])⟩, total⟩

end HKConnect
