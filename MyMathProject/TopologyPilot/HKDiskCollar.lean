import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! Transport a motion in an arbitrary coordinate space, for example a
    product of circles with an interval, into three-space. The chart
    contains a compact set outside which every time slice is the identity. -/

noncomputable section
namespace HKDisk

open Set Topology

/-- An ambient motion of the coordinate manifold. -/
structure Motion (X : Type) [TopologicalSpace X] where
  run : unitInterval → X ≃ₜ X
  cont : Continuous (fun p : unitInterval × X => run p.1 p.2)
  rev : Continuous (fun p : unitInterval × X => (run p.1).symm p.2)
  start : run 0 = Homeomorph.refl X

namespace Motion

variable {X : Type} [TopologicalSpace X] (m : Motion X)

def inverse : Motion X where
  run t := (m.run t).symm
  cont := m.rev
  rev := m.cont
  start := by rw [m.start]; rfl

variable (e : OpenPartialHomeomorph X E) {C : Set X}

/-- Move only the points in the compact support, leaving all others fixed. -/
def push (C : Set X) (p : unitInterval × E) : E := by
  classical
  exact if p.2 ∈ e '' C then e (m.run p.1 (e.symm p.2)) else p.2

theorem push_eq (fixed : ∀ t x, x ∉ C → m.run t x = x)
    (t : unitInterval) {x : X} (hx : x ∈ e.source) :
    m.push e C (t, e x) = e (m.run t x) := by
  by_cases h : e x ∈ e '' C
  · simp [push, h, e.left_inv hx]
  · have hn : x ∉ C := fun u => h ⟨x, u, rfl⟩
    simp [push, h, fixed t x hn]

theorem continuous_push (compact : IsCompact C) (sub : C ⊆ e.source)
    (fixed : ∀ t x, x ∉ C → m.run t x = x) :
    Continuous (m.push e C) := by
  have closed : IsClosed (e '' C) :=
    (compact.image_of_continuousOn (e.continuousOn.mono sub)).isClosed
  let U := (Prod.snd : unitInterval × E → E) ⁻¹' e.target
  let V := (Prod.snd : unitInterval × E → E) ⁻¹' (e '' C)ᶜ
  have cover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases h : p.2 ∈ e '' C
    · exact .inl (e.mapsTo.image_subset (image_mono sub h))
    · exact .inr h
  rw [← continuousOn_univ, ← cover]
  refine ContinuousOn.union_of_isOpen ?_ ?_ (e.open_target.preimage continuous_snd)
    (closed.isOpen_compl.preimage continuous_snd)
  · have c : ContinuousOn (fun p : unitInterval × E => m.run p.1 (e.symm p.2)) U :=
      m.cont.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (e.continuousOn_symm.comp continuous_snd.continuousOn (fun _ h => h)))
    refine (e.continuousOn.comp c ?_).congr ?_
    · intro p hp
      change m.run p.1 (e.symm p.2) ∈ e.source
      by_contra hn
      have ht := fixed p.1 _ (fun h => hn (sub h))
      exact hn (((m.run p.1).injective ht).symm ▸ e.map_target hp)
    · intro p hp
      exact (congrArg (fun y => m.push e C (p.1, y)) (e.right_inv hp)).symm.trans
        (m.push_eq e fixed p.1 (e.map_target hp))
  · exact continuous_snd.continuousOn.congr fun p hp => by
      simp [push, show p.2 ∉ e '' C from hp]

theorem left_push (sub : C ⊆ e.source) (fixed : ∀ t x, x ∉ C → m.run t x = x)
    (back : ∀ t x, x ∉ C → m.inverse.run t x = x) (t : unitInterval) (y : E) :
    m.inverse.push e C (t, m.push e C (t, y)) = y := by
  by_cases h : y ∈ e '' C
  · obtain ⟨x, hx, rfl⟩ := h
    have h' : m.run t x ∈ C := by
      by_contra hn
      have he : m.run t x = x := (m.run t).injective (fixed _ _ hn)
      exact hn (he.symm ▸ hx)
    rw [m.push_eq e fixed t (sub hx), m.inverse.push_eq e back t (sub h')]
    exact congrArg e ((m.run t).symm_apply_apply x)
  · simp [push, h]

/-- For any compactly supported motion, realize its endpoint on the
    prescribed set inside the chart. -/
theorem ambient (compact : IsCompact C) (sub : C ⊆ e.source)
    (fixed : ∀ t x, x ∉ C → m.run t x = x) {K : Set X} (s : K ⊆ e.source) :
    Ambient (e '' K) (e '' (m.run 1 '' K)) := by
  have back (t x) (hx : x ∉ C) : m.inverse.run t x = x :=
    (m.run t).symm_apply_eq.mpr (fixed t x hx).symm
  have c := m.continuous_push e compact sub fixed
  have d := m.inverse.continuous_push e compact sub back
  let H (t : unitInterval) : E ≃ₜ E :=
    { toFun y := m.push e C (t, y)
      invFun y := m.inverse.push e C (t, y)
      left_inv := m.left_push e sub fixed back t
      right_inv := m.inverse.left_push e sub back fixed t
      continuous_toFun := c.comp ((continuous_const (y := t)).prodMk continuous_id)
      continuous_invFun := d.comp ((continuous_const (y := t)).prodMk continuous_id) }
  refine ⟨H, c, d, ?_, ?_⟩
  · apply Homeomorph.ext
    intro y
    change m.push e C (0, y) = y
    by_cases h : y ∈ e '' C
    · obtain ⟨x, hx, rfl⟩ := h
      rw [m.push_eq e fixed _ (sub hx), m.start]; rfl
    · simp [push, h]
  · rw [image_image, image_image]
    exact image_congr fun _ hx => m.push_eq e fixed _ (s hx)

end Motion
end HKDisk

