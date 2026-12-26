import MyMathProject.TopologyPilot.HKShearHorizontal

/-!
# A simple longitude becomes a section in a thickened torus

This is a variant of the graph construction in Klee's trick (see Ferry,
*Geometric Topology Notes*, Theorem 3.2). We store only a real angular
correction in the extra dimension. All three motions fix the exterior of
the same closed collar. We use the ambient space, without assuming an
isotopy of the two-dimensional torus itself.
-/

noncomputable section
namespace HKShear
open HKDisk HKDisk.Tube Set Metric

variable {b d : ℝ} {f : OpenPartialHomeomorph (T × ℝ) E}

private theorem move (support : univ ×ˢ closedBall b d ⊆ f.source)
    (m : Motion (T × ℝ)) (fixed : ∀ t p, d ≤ dist p.2 b → m.run t p = p)
    (k l : Circle → T × ℝ) (hk : ∀ z, dist (k z).2 b ≤ d)
    (endpoint : ∀ z, m.run 1 (k z) = l z) :
    Ambient (f '' range k) (f '' range l) := by
  have fix (t : unitInterval) (x : T × ℝ) (hx : x ∉ univ ×ˢ closedBall b d) :
      m.run t x = x := by
    have h : d < dist x.2 b := by simpa [mem_closedBall] using hx
    exact fixed t x h.le
  have sub : range k ⊆ f.source := by
    rintro _ ⟨z,rfl⟩
    exact support ⟨mem_univ _,mem_closedBall.mpr (hk z)⟩
  have result := m.ambient f (isCompact_univ.prod (isCompact_closedBall b d)) support fix sub
  have images : m.run 1 '' range k = range l := by
    rw [← range_comp,show m.run 1 ∘ k = l from funext endpoint]
  rwa [images] at result

theorem twice {p : ℤ} (unit : p = 1 ∨ p = -1) (z : Circle) : (z ^ p) ^ p = z := by
  rcases unit with rfl | rfl <;> simp

/-- The corrected curve has first coordinate exactly z or exactly z⁻¹.
The original torus level is restored after the shear. -/
theorem correct_first (level : ∀ x : T, (x,b) ∈ f.source)
    {γ : C(Circle,T)} {p : ℤ} (unit : p = 1 ∨ p = -1)
    (a : C(T,ℝ)) (ha : ∀ z : Circle, (γ z).1 = z ^ p * Circle.exp (a (γ z))) :
    Ambient (f '' range (fun z => (γ z,b)))
      (f '' range (fun z : Circle => ((z ^ p,(γ z).2),b))) := by
  have sub : univ ×ˢ ({b} : Set ℝ) ⊆ f.source := by
    rintro ⟨x,s⟩ ⟨_,hs⟩
    change s = b at hs
    subst s
    exact level x
  obtain ⟨U,V,_,op,hU,hV,box⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton f.open_source sub
  obtain ⟨d,hd,inc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (hV (mem_singleton b)))
  have support : univ ×ˢ closedBall b d ⊆ f.source := (prod_mono hU inc).trans box
  obtain ⟨u,v,hu,hv,decode⟩ := encode b hd a
  let G (z : Circle) : T := (z ^ p,(γ z).2)
  -- Once the coordinate is corrected, the new longitude recovers z.
  let w : C(T,ℝ) := ⟨fun x => u (γ (x.1 ^ p)),by fun_prop⟩
  have restore (z : Circle) : w (G z) = u (γ z) := by
    change u (γ ((z ^ p) ^ p)) = _
    rw [twice unit]
  obtain ⟨m,fix₁,up⟩ := vertical b hd u hu
  obtain ⟨n,fix₂,turn⟩ := horizontal b v hv
  obtain ⟨o,fix₃,back⟩ := vertical b hd w (fun x => hu (γ (x.1 ^ p)))
  let A (z : Circle) := (γ z,b)
  let B (z : Circle) := (γ z,b + u (γ z))
  let C (z : Circle) := (G z,b + u (γ z))
  let D (z : Circle) := (G z,b)
  have first : Ambient (f '' range A) (f '' range B) :=
    move support m fix₁ A B (fun _ => by simpa [A] using hd.le) (fun z => up (γ z))
  have mid : Ambient (f '' range B) (f '' range C) := by
    refine move support n fix₂ B C ?_ ?_
    · intro z
      change dist (b + u (γ z)) b ≤ d
      rw [Real.dist_eq,add_sub_cancel_left]
      exact (hu _).trans (half_le_self hd.le)
    · intro z
      change n.run 1 (γ z,b + u (γ z)) = ((z ^ p,(γ z).2),b + u (γ z))
      rw [turn,decode,ha,mul_div_cancel_right]
  have last : Ambient (f '' range D) (f '' range C) := by
    refine move support o fix₃ D C (fun _ => by simpa [D] using hd.le) ?_
    intro z
    change o.run 1 (G z,b) = (G z,b + u (γ z))
    rw [back,restore]
  exact (first.trans mid).trans last.symm

end HKShear
