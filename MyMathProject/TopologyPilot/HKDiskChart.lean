import MyMathProject.TopologyPilot.HKDiskBase
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! Extend an isotopy supported in a compact part of a coordinate chart by
    the identity. No global extension of the chart itself is assumed. -/

noncomputable section
namespace HKDisk.Chart

open Set Topology

variable (e : OpenPartialHomeomorph E E)

/-- Conjugate inside the chart and leave the exterior unchanged. -/
def transport (f : E ≃ₜ E) (y : E) : E := by
  classical
  exact if y ∈ e.target then e (f (e.symm y)) else y

theorem transport_map (f : E ≃ₜ E) {x : E} (hx : x ∈ e.source) :
    transport e f (e x) = e (f x) := by
  simp only [transport, ite_eq_left (e.map_source hx), e.left_inv hx]

variable {e} {C : Set E}

theorem source_preserved (sub : C ⊆ e.source) {f : E ≃ₜ E}
    (fixed : ∀ x, x ∉ C → f x = x) {x : E} (hx : x ∈ e.source) :
    f x ∈ e.source := by
  by_contra hn
  have eq : f x = x := f.injective (fixed _ (fun h => hn (sub h)))
  exact hn (eq.symm ▸ hx)

theorem transport_inverse (sub : C ⊆ e.source) {f : E ≃ₜ E}
    (fixed : ∀ x, x ∉ C → f x = x) :
    Function.LeftInverse (transport e f.symm) (transport e f) := by
  intro y
  by_cases hy : y ∈ e.target
  · have hx := e.map_target hy
    rw [show transport e f y = e (f (e.symm y)) from by simp [transport, hy],
      transport_map e _ (source_preserved sub fixed hx), f.symm_apply_apply, e.right_inv hy]
  · simp [transport, hy]

theorem transport_continuous (compact : IsCompact C) (sub : C ⊆ e.source)
    (F : unitInterval → E ≃ₜ E)
    (cont : Continuous (fun p : unitInterval × E => F p.1 p.2))
    (fixed : ∀ t x, x ∉ C → F t x = x) :
    Continuous (fun p : unitInterval × E => transport e (F p.1) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hy : p.2 ∈ e.target
  · have ca : ContinuousAt (fun q : unitInterval × E => (q.1, e.symm q.2)) p :=
      continuousAt_fst.prodMk ((e.continuousAt_symm hy).comp continuousAt_snd)
    have cb : ContinuousAt (fun q : unitInterval × E => F q.1 (e.symm q.2)) p :=
      cont.continuousAt.comp ca
    have cc : ContinuousAt (fun q : unitInterval × E => e (F q.1 (e.symm q.2))) p :=
      (e.continuousAt (source_preserved sub (fixed p.1) (e.map_target hy))).comp_of_eq cb rfl
    refine cc.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (p := p) (e.open_target.mem_nhds hy)] with q hq
    simp only [transport, ite_eq_left (show q.2 ∈ e.target from hq)]
  · have closed : IsClosed (e '' C) :=
      (compact.image_of_continuousOn (e.continuousOn.mono sub)).isClosed
    have outside : p.2 ∈ (e '' C)ᶜ := by
      rintro ⟨x, hx, eq⟩
      exact hy (eq ▸ e.map_source (sub hx))
    refine (continuousAt_snd (p := p)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd (p := p) (closed.isOpen_compl.mem_nhds outside)] with q hq
    change q.2 ∉ e '' C at hq
    by_cases ht : q.2 ∈ e.target
    · have hn : e.symm q.2 ∉ C := fun h => hq ⟨_, h, e.right_inv ht⟩
      simp [transport, ht, fixed _ _ hn, e.right_inv ht]
    · simp [transport, ht]

/-- A compactly supported coordinate isotopy acts on any subset of the
    chart source, even when the chart is defined only locally. -/
theorem lift (compact : IsCompact C) (sub : C ⊆ e.source)
    (F : unitInterval → E ≃ₜ E)
    (cont : Continuous (fun p : unitInterval × E => F p.1 p.2))
    (rev : Continuous (fun p : unitInterval × E => (F p.1).symm p.2))
    (start : F 0 = Homeomorph.refl E)
    (fixed : ∀ t x, x ∉ C → F t x = x)
    {K : Set E} (hK : K ⊆ e.source) :
    Ambient (e '' K) (e '' (F 1 '' K)) := by
  have back (t) (x) (hx : x ∉ C) : (F t).symm x = x :=
    (F t).symm_apply_eq.mpr (fixed t x hx).symm
  have c := transport_continuous compact sub F cont fixed
  have d := transport_continuous compact sub (fun t => (F t).symm) rev back
  let G (t : unitInterval) : E ≃ₜ E :=
    { toFun := transport e (F t)
      invFun := transport e (F t).symm
      left_inv := transport_inverse sub (fixed t)
      right_inv := transport_inverse sub (back t)
      continuous_toFun := c.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := d.comp (continuous_const.prodMk continuous_id) }
  refine ⟨G, c, d, ?_, ?_⟩
  · apply Homeomorph.ext
    intro y
    change transport e (F 0) y = y
    rw [start]
    by_cases hy : y ∈ e.target
    · simp [transport, hy, e.right_inv hy]
    · simp [transport, hy]
  · rw [image_image, image_image]
    exact image_congr fun x hx => transport_map e _ (hK hx)

end HKDisk.Chart

