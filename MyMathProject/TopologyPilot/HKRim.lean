import MyMathProject.TopologyPilot.HKMarkedHaken
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Comparing the boundary pairs used by the two disk theorems

The marked loop theorem uses the sup norm on Fin 2 → ℝ, not the
Euclidean norm. Transport the *pair* by the convex-body theorem.
-/
noncomputable section
namespace HKRim
open Set Metric Topology HKSpace HKDisk.Tube HKExterior HKPolygon HKCollarDisc
abbrev V := Fin 2 → ℝ
abbrev Square := ↥(closedBall (0 : V) 1)
abbrev Edge := ↥(sphere (0 : V) 1)
def inc (p : Edge) : Square := ⟨p.val,sphere_subset_closedBall p.property⟩

structure Pair where
  box : Square ≃ₜ Disk
  loop : Edge ≃ₜ Circle
  rim : ∀ z, box (inc z) = rimPoint (loop z)

theorem pair_exists : Nonempty Pair := by
  let L := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm
  let A := closedBall (0 : V) 1
  let S : Set ℂ := L '' A
  have cv : Convex ℝ S := (convex_closedBall _ _).linear_image L.toLinearEquiv.toLinearMap
  have cp : IsCompact S := (isCompact_closedBall _ _).image L.continuous
  have ne : (interior S).Nonempty := by
    change (interior (L.toHomeomorph '' A)).Nonempty
    rw [← L.toHomeomorph.image_interior, show interior A = ball 0 1 from
      interior_closedBall _ one_ne_zero]
    exact (show (ball (0 : V) 1).Nonempty from ⟨0,mem_ball_self one_pos⟩).image _
  obtain ⟨u,_,hd,hb⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall cv ne cp.isBounded
  rw [cp.isClosed.closure_eq] at hd
  let H := L.toHomeomorph.trans u
  have hd' : H '' A = closedBall (0 : ℂ) 1 := by
    change (u ∘ L.toHomeomorph) '' A = _
    rw [image_comp]; exact hd
  have hb' : H '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : V) one_ne_zero, H.image_frontier,hd',
      frontier_closedBall _ one_ne_zero]
  exact ⟨⟨(H.image A).trans (Homeomorph.setCongr hd'),
    (H.image (sphere 0 1)).trans (Homeomorph.setCongr hb'),fun z => rfl⟩⟩

def pair : Pair := Classical.choice pair_exists

theorem rim_iff (a : Pair) (x : Square) :
    a.box x ∈ outer ↔ x.val ∈ sphere 0 1 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (range_rimPoint.symm ▸ h : a.box x ∈ range rimPoint)
    obtain ⟨u,rfl⟩ := a.loop.surjective z
    rw [← a.rim] at hz
    rw [← a.box.injective hz]
    exact u.property
  · intro h
    have e := a.rim ⟨x.val,h⟩
    rw [show a.box x = _ from e]
    exact Circle.norm_coe _

variable {e : OpenPartialHomeomorph X S3} {r : ℝ}

theorem front (hr : 0 < r) (he : solid r ⊆ e.source) :
    frontier (exterior e r) = e '' wall r := by
  have sub : inside r ⊆ solid r := prod_mono subset_rfl ball_subset_closedBall
  have op : IsOpen (e '' inside r) := e.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_ball) (sub.trans he)
  have cl : closure (inside r) = solid r := by
    rw [inside,closure_prod_eq,closure_univ,closure_ball _ hr.ne']; rfl
  have eq : closure (e '' inside r) = e '' solid r := by
    refine le_antisymm (closure_minimal (image_mono sub) ?_) ?_
    · exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
        (e.continuousOn.mono he)).isClosed
    · rw [← cl]
      exact (e.continuousOn.mono (by rw [cl];exact he)).image_closure
  rw [exterior,frontier_compl,op.frontier_eq,eq]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    have hn : x ∉ inside r := fun z => h ⟨_,z,rfl⟩
    exact ⟨x,(wall_iff x).mpr (le_antisymm (solid_norm.mp hx)
      (le_of_not_gt (fun lt => hn ((inside_iff _).mpr lt)))),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    have hn := (wall_iff x).mp hx
    have hs : x ∈ solid r := solid_norm.mpr hn.le
    refine ⟨⟨_,hs,rfl⟩,?_⟩
    rintro ⟨z,hz,h⟩
    have e' := e.injOn (he (sub hz)) (he hs) h
    exact hn.not_lt ((inside_iff _).mp (e' ▸ hz))

end HKRim
end