import Mathlib.Data.List.Basic

/-!
# A finite parity test with no choice of a meridian

A constraint on two vertices records their required mod-two colour difference.
An odd closed walk is the exact obstruction to satisfying the constraints.
Loops and repeated edges are allowed. Elimination shortens the list by one,
so this is independent of an enumeration of all vertex colourings.
Compare Harary's balance criterion (1954).
-/
namespace HKParity

structure Edge (V : Type) where
  a : V
  b : V
  sign : Bool

variable {V : Type}

def Fits (c : V → Bool) (e : Edge V) : Prop := (c e.a ^^ c e.b) = e.sign

def Exact (G : List (Edge V)) : Prop := ∃ c, ∀ e ∈ G, Fits c e

/-- Walks use either orientation of an edge. The last index is intersection
parity, not length parity. -/
inductive Walk (G : List (Edge V)) : V → V → Bool → Prop where
  | refl (u : V) : Walk G u u false
  | edge (e : Edge V) (he : e ∈ G) : Walk G e.a e.b e.sign
  | symm {u v b} : Walk G u v b → Walk G v u b
  | join {u v w b d} : Walk G u v b → Walk G v w d → Walk G u w (b ^^ d)

def OddLoop (G : List (Edge V)) : Prop := ∃ u, Walk G u u true

variable {G : List (Edge V)}

theorem Walk.eq {u v : V} {b : Bool} (p : Walk G u v b)
    {c : V → Bool} (h : ∀ e ∈ G, Fits c e) :
    (c u ^^ c v) = b := by
  induction p with
  | refl => simp
  | edge e hg => exact h e hg
  | symm _ ih => rw [Bool.xor_comm, ih]
  | @join u v w b d _ _ ih ik =>
    rw [← ih, ← ik]
    cases c u <;> cases c v <;> cases c w <;> rfl

theorem Exact.no_odd (h : Exact G) : ¬ OddLoop G := by
  obtain ⟨c,hc⟩ := h
  rintro ⟨u,p⟩
  simpa using p.eq hc

variable [DecidableEq V]

/-- Substitute the second endpoint for the first. -/
def pivot (e : Edge V) (u : V) := if u = e.a then e.b else u
def bias (e : Edge V) (u : V) := if u = e.a then e.sign else false

def contract (e d : Edge V) : Edge V :=
  ⟨pivot e d.a, pivot e d.b, (bias e d.a ^^ d.sign) ^^ bias e d.b⟩

def pull (e : Edge V) (c : V → Bool) : V → Bool :=
  fun u => c (pivot e u) ^^ bias e u

theorem fits_pull (c : V → Bool) (e d : Edge V) (h : Fits c (contract e d)) :
    Fits (pull e c) d := by
  change (c (pivot e d.a) ^^ c (pivot e d.b)) =
    ((bias e d.a ^^ d.sign) ^^ bias e d.b) at h
  unfold Fits pull
  revert h
  generalize c (pivot e d.a) = a
  generalize c (pivot e d.b) = b
  generalize bias e d.a = u
  generalize bias e d.b = v
  generalize d.sign = s
  decide +revert

theorem fits_pivot (c : V → Bool) (e : Edge V) (he : e.a = e.b → e.sign = false) :
    Fits (pull e c) e := by
  by_cases h : e.b = e.a
  · simp [Fits, pull, h, he h.symm]
  · simp [Fits, pull, pivot, bias, h, Bool.xor_comm, Bool.xor_left_comm]

theorem Walk.restore (e : Edge V) {u v : V} {b : Bool}
    (p : Walk (G.map (contract e)) u v b) : Walk (e :: G) u v b := by
  have hop (x : V) : Walk (e :: G) x (pivot e x) (bias e x) := by
    unfold pivot bias
    split
    · subst x; exact .edge e List.mem_cons_self
    · exact .refl x
  induction p with
  | refl => exact .refl _
  | edge d hd =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    exact ((hop r.a).symm.join (.edge r (List.mem_cons_of_mem _ hr))).join (hop r.b)
  | symm _ ih => exact ih.symm
  | join _ _ ih ik => exact ih.join ik

def balanced : List (Edge V) → Bool
  | [] => true
  | e :: L =>
    if e.a = e.b ∧ e.sign = true then false
    else balanced (L.map (contract e))
termination_by G => G.length
decreasing_by simp

theorem test_spec (G : List (Edge V)) :
    (balanced G = true ∧ Exact G) ∨ (balanced G = false ∧ OddLoop G) := by
  match G with
  | [] => exact .inl ⟨by simp [balanced],fun _ => false,by simp⟩
  | e :: L =>
    rw [balanced]
    split
    · next h =>
        right
        refine ⟨rfl,e.a,?_⟩
        have p : Walk (e :: L) e.a e.b e.sign := .edge e List.mem_cons_self
        rw [← h.1, h.2] at p
        exact p
    · next h =>
        rcases test_spec (L.map (contract e)) with ⟨t,c,hc⟩ | ⟨t,u,p⟩
        · left
          refine ⟨t,pull e c,?_⟩
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hm
          · exact fits_pivot _ _ (fun he => Bool.eq_false_iff.mpr fun ht => h ⟨he,ht⟩)
          · exact fits_pull _ _ _ (hc _ (List.mem_map.mpr ⟨d,hm,rfl⟩))
        · exact .inr ⟨t,u,p.restore e⟩
termination_by G.length
decreasing_by simp

theorem balanced_iff : balanced G = true ↔ Exact G := by
  rcases test_spec G with ⟨t,h⟩ | ⟨t,h⟩
  · exact iff_of_true t h
  · exact iff_of_false (by simp [t]) fun he => he.no_odd h

theorem unbalanced_iff : balanced G = false ↔ OddLoop G := by
  rcases test_spec G with ⟨t,h⟩ | ⟨t,h⟩
  · exact iff_of_false (by simp [t]) h.no_odd
  · exact iff_of_true t h

end HKParity
