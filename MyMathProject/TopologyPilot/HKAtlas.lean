import MyMathProject.TopologyPilot.HKRoundChart
import MyMathProject.TopologyPilot.HKCenter
import MyMathProject.TopologyPilot.HKThicken
import MyMathProject.TopologyPilot.HKPL069

/-!
# From a PL domain to charts on the actual disk

The original disk product of PoincareMT provides a relatively open
strip, including at the boundary of the domain. Extend that strip into
the knot tube. The square chart is changed to a round chart by a map
which is linear near zero. Only the chart transitions on the *interior*
of the exterior need to agree locally with finite Euclidean PL geometry.
-/
noncomputable section
namespace HKRoundChart
open Set Metric Topology HKRim HKDisk HKDisk.Tube HKSpace HKDirect HKFacePatch
open HKPresentation HKExterior HKCriterion Geometry PoincareMT.M76
variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {ι : Type*} {A : Charts ι}

theorem regular (hr : 0 < r) (he : solid r ⊆ e.source)
    (pl : PLDomain A (exterior e r))
    (compat : HKCenter.CompatibleOn A (interior (exterior e r))) :
    RegularPL A (exterior e r) := by
  intro j hj emb sub proper
  obtain ⟨P,_,strip⟩ := exists_small_original_disk_product pl.closed.isCompact pl hj emb sub proper
    isOpen_univ (subset_univ _)
  obtain ⟨op,op'⟩ := strip 1 one_pos le_rfl
  obtain ⟨c,hc⟩ := HKThicken.extend hr he P.map P.polyhedral.continuousOn P.injective
    P.inside P.proper op op'
  have box (x : V) (hx : x ∈ closedBall 0 1) :
      (x,(0:ℝ)) ∈ c.source ∧ c (x,0) = j x :=
    ⟨(hc x hx).1,(hc x hx).2.trans (P.central x hx)⟩
  obtain ⟨a,L,δ,hd,hu,sd,bd,eq⟩ := round_chart c box
  have hi : InjOn j (closedBall 0 1) := by
    intro x hx y hy h
    have z : (⟨x,hx⟩ : Square) = ⟨y,hy⟩ := emb.injective h
    exact congrArg Subtype.val z
  have inside : j 0 ∈ interior (exterior e r) := by
    have h0 : (0 : V) ∈ closedBall 0 1 := mem_closedBall_self one_pos.le
    by_contra h
    have edge : (0 : V) ∈ sphere 0 1 :=
      (proper ⟨0,h0⟩).mp ⟨subset_closure (sub h0),h⟩
    simp at edge
  exact ⟨a,sd,HKCenter.patch_on compat (isOpen_interior.mem_nhds inside) hj hi L hd hu eq,bd⟩

end HKRoundChart
end