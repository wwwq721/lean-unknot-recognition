import MyMathProject.TopologyPilot.HKDiskSpherePatch

/-!
# From a compressing disk to the unknot in the three-sphere

The hypotheses refer to an actual charted disk, its intersection with
the core and its boundary on the tube. No slope calculation, exterior
map, or avoiding point for the disk is supplied.
-/

noncomputable section
namespace HKDisk.Tube

open Set Topology Metric HKSpace

variable {e : OpenPartialHomeomorph X S3} {d : OpenPartialHomeomorph E S3}
  {r : ℝ} {γ : C(Circle,T)} {p : plane}

/-- The surface classification is the only imported mathematical hypothesis
    beyond the coordinates, essential boundary and regular patch. -/
theorem sphere_compression (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source) (simple : Function.Injective γ)
    (essential : Essential γ) (sd : disk ⊆ d.source)
    (hp : ‖p‖ < 1) (patch : SpherePlanePatch d p)
    (boundary : d '' standard = e '' (atRadius r '' range γ))
    (disj : Disjoint (d '' disk) (e '' core)) : Unknot (e '' core) := by
  let f : disk → S3 := fun x => d x
  let _ : CompactSpace disk := isCompact_iff_compactSpace.mp disk_compact
  have cf : Continuous f := d.continuousOn.comp_continuous continuous_subtype_val
    (fun x => sd x.property)
  have emb : IsEmbedding f := (cf.isClosedEmbedding
    (fun x y h => Subtype.ext (d.injOn (sd x.property) (sd y.property) h))).isEmbedding
  have bd : f '' rim = e '' (atRadius r '' range γ) := by
    rw [← boundary, ← val_image_rim, image_image]
  have avoid : Disjoint (range f) (e '' core) := disj.mono_left (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩)
  have move := sphere_core_to_boundary classification hr sub simple essential emb bd avoid
  rw [← boundary] at move
  exact sphere_trans move (sphere_patch_unknot sd hp patch)

/-- A single affine face with no rank certificate suffices. -/
theorem sphere_affine_compression (classification : TorusClassification)
    (hr : 0 < r) (sub : solid r ⊆ e.source) (simple : Function.Injective γ)
    (essential : Essential γ) (sd : disk ⊆ d.source)
    (hp : ‖p‖ < 1) (B : plane →L[ℝ] E) (v : E)
    (aff : ∀ᶠ x : plane in 𝓝 p, OnePoint.some (B x + v) = d x)
    (boundary : d '' standard = e '' (atRadius r '' range γ))
    (disj : Disjoint (d '' disk) (e '' core)) : Unknot (e '' core) :=
  sphere_compression classification hr sub simple essential sd hp
    (sphere_affine_patch sd hp B v aff) boundary disj

/-- For a section over longitude even surface classification and disjointness
    from the core are unnecessary. -/
theorem sphere_section_compression (hr : 0 < r) (sub : solid r ⊆ e.source)
    {S : Set T} (hs : IsCompact S) (one : Function.Bijective (fun z : S => z.val.1))
    (sd : disk ⊆ d.source) (hp : ‖p‖ < 1) (patch : SpherePlanePatch d p)
    (boundary : d '' standard = e '' (atRadius r '' S)) : Unknot (e '' core) := by
  obtain ⟨R,big,_,q,hq⟩ := room_beyond hr sub
  have incl : solid r ⊆ solid R := fun _ hx => solid_norm.mpr ((solid_norm.mp hx).trans big.le)
  have c : core ⊆ solid r := by
    rintro _ ⟨z,rfl⟩
    exact ⟨mem_univ _, mem_closedBall_self hr.le⟩
  have t : atRadius r '' S ⊆ solid r := by
    rintro _ ⟨z,_,rfl⟩
    exact level_mem hr.le z
  have move := relative_chart sub c t ⟨q,fun h => hq (image_mono incl h)⟩
    (fun _ h => transverse_ambient hr.le h hs one)
  rw [← boundary] at move
  exact sphere_trans move (sphere_patch_unknot sd hp patch)

end HKDisk.Tube

