import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.UnitInterval

/-!
# Joint continuity at infinity

A compact family of homeomorphisms and their inverses extends to the
one-point compactification, jointly in the parameter. No common bound
on the supports is needed. The compact inverse track controls infinity.
-/
noncomputable section
namespace HKSpace
open Set OnePoint Topology

theorem extend_continuous {T X : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (F : T → X ≃ₜ X)
    (hf : Continuous (fun z : T × X => F z.1 z.2))
    (hg : Continuous (fun z : T × X => (F z.1).symm z.2)) :
    Continuous (fun z : T × OnePoint X => (F z.1).onePointCongr z.2) := by
  refine continuous_def.mpr ?_
  intro s hs
  by_cases hi : ∞ ∈ s
  · have hc := ((OnePoint.isOpen_iff_of_mem hi).mp hs).2
    let g : T × X → T × OnePoint X := fun p => (p.1, ↑((F p.1).symm p.2))
    have cg : Continuous g := continuous_fst.prodMk (continuous_coe.comp hg)
    rw [← isClosed_compl_iff]
    convert ((isCompact_univ.prod hc).image cg).isClosed using 1
    ext ⟨t,x⟩
    induction x using OnePoint.rec with
    | infty => simp [g, hi]
    | coe x =>
      constructor
      · intro hx
        exact ⟨(t, F t x), ⟨mem_univ _, hx⟩, by simp [g]⟩
      · rintro ⟨⟨u,y⟩, ⟨_,hy⟩, he⟩
        change (u, (↑((F u).symm y) : OnePoint X)) = (t, ↑x) at he
        simp only [Prod.mk.injEq, OnePoint.coe_eq_coe] at he
        obtain ⟨rfl,rfl⟩ := he
        change (↑(F u ((F u).symm y)) : OnePoint X) ∉ s
        rw [Homeomorph.apply_symm_apply]
        exact hy
  · have op : IsOpenMap (@id T) := fun a ha => by simpa using ha
    convert (op.prodMap OnePoint.isOpenMap_coe) _ (hs.preimage (continuous_coe.comp hf)) using 1
    ext ⟨t,x⟩
    induction x using OnePoint.rec with
    | infty => simp [hi]
    | coe x =>
      constructor
      · intro hx
        exact ⟨(t,x), hx, rfl⟩
      · rintro ⟨⟨u,y⟩, hy, he⟩
        change (u, (↑y : OnePoint X)) = (t, ↑x) at he
        simp only [Prod.mk.injEq, OnePoint.coe_eq_coe] at he
        obtain ⟨rfl,rfl⟩ := he
        exact hy

end HKSpace
