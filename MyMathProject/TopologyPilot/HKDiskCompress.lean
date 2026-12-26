import MyMathProject.TopologyPilot.HKDiskAssemble
import MyMathProject.TopologyPilot.HKDiskClassify

/-!
# Compressing disk to the unknot

All conclusions are actual three-dimensional ambient isotopies. For a
section of the torus projection, or a given straightening inside the
two-torus, the classification theorem is unnecessary. The final version
shows exactly where it is needed if only winding data are available.

The disk need not be disjoint from the rest of the tube in these arguments.
It suffices that its boundary equals the given curve. This also applies
when the disk lies in the closed exterior of the tube.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric
variable {e : OpenPartialHomeomorph X E} {r : ℝ} {S : Set T} {p q : ℤ}

theorem section_compression (hr : 0 < r) (sub : solid r ⊆ e.source)
    (hs : IsCompact S) (one : Function.Bijective (fun z : S => z.val.1))
    (disk : RegularDisk (shell e r S)) : Ambient (e '' core) standard :=
  (transverse_ambient hr.le sub hs one).trans (regularDisk_ambient disk)

theorem straightened_compression (hr : 0 < r) (sub : solid r ⊆ e.source)
    (prim : IsCoprime p q) (frame : p ∣ q) (m : Motion T)
    (hm : m.run 1 '' S = straight p q) (disk : RegularDisk (shell e r S)) :
    Ambient (e '' core) standard :=
  (straighten_ambient hr sub prim frame m hm).trans (regularDisk_ambient disk)

theorem compression (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source)
    {γ : C(Circle, T)} (simple : Function.Injective γ) (essential : p ≠ 0 ∨ q ≠ 0)
    (winding : ContinuousMap.Homotopic γ (model p q)) (frame : p ∣ q)
    (disk : RegularDisk (shell e r (range γ))) : Ambient (e '' core) standard :=
  (classified_ambient classification hr sub simple essential winding frame).trans
    (regularDisk_ambient disk)

/-- Local three-dimensional parametrizations of the disk and solid torus
    suffice. Both are required to be injective on their respective compact
    sets, but are allowed self-overlap far from those sets. -/
theorem assembled_compression (classification : TorusClassification)
    (hr : 0 < r) {b : X → E} (bi : InjOn b (solid r))
    (bl : IsLocalHomeomorphOn b (solid r))
    {γ : C(Circle, T)} (simple : Function.Injective γ) (essential : p ≠ 0 ∨ q ≠ 0)
    (winding : ContinuousMap.Homotopic γ (model p q)) (frame : p ∣ q)
    {f : E → E} (fi : InjOn f disk) (fl : IsLocalHomeomorphOn f disk)
    {x : plane} (hx : ‖x‖ < 1) (reg : PlanePatch f x)
    (boundary : f '' standard = b '' (atRadius r '' range γ)) :
    Ambient (b '' core) standard := by
  have regdisk := assembled_patch fi fl hx reg
  rw [boundary] at regdisk
  obtain ⟨chart, sub, rfl⟩ :=
    compact_coordinates (isCompact_univ.prod (isCompact_closedBall _ _)) bi bl
  exact compression classification hr sub simple essential winding frame regdisk

/-- Direct version for one affine face and a single-valued boundary curve.
    No surface classification or prior isotopy is assumed. -/
theorem assembled_section (hr : 0 < r) {b : X → E} (bi : InjOn b (solid r))
    (bl : IsLocalHomeomorphOn b (solid r))
    (hs : IsCompact S) (one : Function.Bijective (fun z : S => z.val.1))
    {f : E → E} (fi : InjOn f disk) (fl : IsLocalHomeomorphOn f disk)
    {x : plane} (hx : ‖x‖ < 1) (B : plane →L[ℝ] E) (v : E)
    (affine : ∀ᶠ y : plane in 𝓝 x, B y + v = f y)
    (boundary : f '' standard = b '' (atRadius r '' S)) :
    Ambient (b '' core) standard := by
  have regdisk := assembled_affine fi fl hx B v affine
  rw [boundary] at regdisk
  obtain ⟨chart, sub, rfl⟩ :=
    compact_coordinates (isCompact_univ.prod (isCompact_closedBall _ _)) bi bl
  exact section_compression hr sub hs one regdisk

end HKDisk.Tube

