import MyMathProject.TopologyPilot.HKGeometric
import MyMathProject.TopologyPilot.HKFacePatch
import MyMathProject.TopologyPilot.HKSound

/-!
# Isotopy of the actual rim and a geometric compression criterion

A regular chart may parametrise a different spanning disk with the same
rim. No disjointness of that auxiliary disk from the core is needed.
The PL patch is measured in the finite Euclidean chart on the sphere,
not in an arbitrary topological chart on the exterior.
-/
noncomputable section
namespace HKDirect
open Set Metric Topology HKRim HKSpace HKDisk HKDisk.Tube HKExterior HKFacePatch
open HKPresentation HKCriterion Geometry
variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {ι : Type*} {A : Charts ι}

def RimChart (L : Set S3) : Prop :=
  ∃ a : OpenPartialHomeomorph E S3, disk ⊆ a.source ∧ PLPatch a ∧ a '' standard = L

theorem RimChart.unknot {L : Set S3} (h : RimChart L) : Unknot L := by
  obtain ⟨a,sd,hp,rfl⟩ := h
  obtain ⟨z,hz,patch⟩ := hp.exists_patch sd
  exact sphere_patch_unknot sd hz patch

theorem rim_of_pl_coordinates {K L : Set S3} (h : PLCoordinates K L) : RimChart L := by
  obtain ⟨a,sd,hp,_,bd⟩ := h
  exact ⟨a,sd,hp,bd⟩

theorem ambient_of_compression (hr : 0 < r) (he : solid r ⊆ e.source)
    {γ : C(Circle,T)} (hi : Function.Injective γ) (ess : Essential γ)
    (d : Embedded e r γ) :
    Ambient3 (e '' core) (e '' (atRadius r '' range γ)) := by
  obtain ⟨p,k,_,w⟩ := slope hr he hi ess d
  exact HKShear.sphere_classified hr he hi ess w

/-- A property of an ambient atlas and a closed domain only. It contains
no reference to a knot, winding, or a decision procedure. -/
def RegularPL (A : Charts ι) (R : Set S3) : Prop :=
  ∀ j : V → S3, PolyhedralPLInCharts A j (closedBall 0 1) →
    IsEmbedding (fun x : Square => j x) → MapsTo j (closedBall 0 1) R →
    (∀ z : Square, j z ∈ frontier R ↔ z.val ∈ sphere 0 1) →
    RimChart (j '' sphere 0 1)

/-- The actual boundary of the new disk is isotopic to the original
knot. This conclusion requires no regularity of the disk coordinates. -/
theorem pl_isotopy {hr : 0 < r} {he : solid r ⊆ e.source}
    (h : PLCompression A hr he) :
    ∃ j : V → S3, PolyhedralPLInCharts A j (closedBall 0 1) ∧
      IsEmbedding (fun x : Square => j x) ∧ MapsTo j (closedBall 0 1) (exterior e r) ∧
      (∀ z : Square, j z ∈ frontier (exterior e r) ↔ z.val ∈ sphere 0 1) ∧
      Ambient3 (e '' core) (j '' sphere 0 1) := by
  obtain ⟨j,rim,pl,hi,hj,hq,hp,hs⟩ := h
  obtain ⟨γ,inj,ess,bd,d⟩ := HKRim.output hr he j rim hi hj hq hp hs
  refine ⟨j,pl,hi,hj,hp,?_⟩
  rw [bd]
  exact ambient_of_compression hr he inj ess d

theorem pl_sound {hr : 0 < r} {he : solid r ⊆ e.source}
    (reg : RegularPL A (exterior e r)) (h : PLCompression A hr he) :
    Unknot (e '' core) := by
  obtain ⟨j,pl,hi,hj,hp,move⟩ := pl_isotopy h
  exact sphere_trans move (reg j pl hi hj hp).unknot

end HKDirect
end