import MyMathProject.TopologyPilot.HKCap
import MyMathProject.TopologyPilot.HKRetract

/-!
# From an actual spanning disk to a peripheral filling

This is a necessary condition for an ambient unknot. Cutting off the
outer annulus preserves the embedding. Radially pushing the punctured
tube to its boundary gives a continuous filling in the exterior; it
does not by itself prove embeddedness of the *pushed* filling.
-/
noncomputable section
namespace HKExterior
open Set Metric Topology HKDisk HKDisk.Tube HKSpace
variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M} {r : ℝ}

/-- A disk, still embedded, in the complement of the core, with an
annulus connecting its boundary back to the parametrised core. -/
structure Truncated (e : OpenPartialHomeomorph X M) (r : ℝ) where
  cap : disk → M
  emb : IsEmbedding cap
  avoid : ∀ p, cap p ∉ e '' core
  link : Circle → disk
  cont : Continuous link
  inj : Function.Injective link
  onto : range link = rim
  band : unitInterval × Circle → M
  cb : Continuous band
  bin : ∀ q, band q ∈ e '' inside r
  start : ∀ z, band (0,z) = cap (link z)
  stop : ∀ z, band (1,z) = e (z,0)

/-- The parametrised boundary loop bounds a disk in the exterior;
its projection to the core is homotopic to the identity. -/
structure Filling (e : OpenPartialHomeomorph X M) (r : ℝ) where
  cap : disk → M
  cc : Continuous cap
  ext : ∀ p, cap p ∈ exterior e r
  link : Circle → disk
  cont : Continuous link
  inj : Function.Injective link
  onto : range link = rim
  boundary : ∀ z, cap (link z) ∈ e '' wall r
  trace : unitInterval × Circle → Circle
  ct : Continuous trace
  start : ∀ z, trace (0,z) = (e.symm (cap (link z))).1
  stop : ∀ z, trace (1,z) = z

variable (hr : 0 < r) (he : solid r ⊆ e.source)
include hr he

theorem label {D : disk → M} (h : IsEmbedding D) (b : D '' rim = e '' core) :
    ∃ g : Circle → disk, Continuous g ∧ Function.Injective g ∧ range g = rim ∧
      ∀ z, D (g z) = e (z,0) := by
  have sub : core ⊆ e.source := (core_inside hr).trans
    ((prod_mono Subset.rfl ball_subset_closedBall).trans he)
  have mem (z : Circle) : (z,(0:ℂ)) ∈ core := ⟨z,rfl⟩
  have ex (z : Circle) : ∃ y ∈ rim, D y = e (z,0) := by
    change e (z,0) ∈ D '' rim
    rw [b]
    exact ⟨_,mem z,rfl⟩
  choose g hg k using ex
  refine ⟨g,?_,?_,?_,k⟩
  · apply h.isInducing.continuous_iff.mpr
    have eq : D ∘ g = e ∘ (fun z : Circle => (z,0)) := funext k
    rw [eq]
    exact e.continuousOn.comp_continuous (by fun_prop) (fun z => sub (mem z))
  · intro z w hzw
    have eq := e.injOn (sub (mem z)) (sub (mem w)) (by rw [← k,← k,hzw])
    exact congrArg Prod.fst eq
  · refine Subset.antisymm (range_subset_iff.mpr hg) ?_
    intro p hp
    have m : D p ∈ e '' core := b ▸ mem_image_of_mem D hp
    rcases m with ⟨_,⟨z,rfl⟩,hz⟩
    exact ⟨z,h.injective ((k z).trans hz)⟩

theorem truncate {D : disk → M} (h : IsEmbedding D) (b : D '' rim = e '' core) :
    Nonempty (Truncated e r) := by
  obtain ⟨g,cg,inj,onto,k⟩ := label hr he h b
  let f : unitInterval × Circle → M := fun q => D (HKCap.shrink q.1 (g q.2))
  have cf : Continuous f := h.continuous.comp (HKCap.continuous_shrink.comp
    (continuous_fst.prodMk (cg.comp continuous_snd)))
  have op : IsOpen (e '' inside r) := e.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_ball) ((prod_mono Subset.rfl ball_subset_closedBall).trans he)
  have stop (z : Circle) : f (1,z) = e (z,0) := by simp [f,HKCap.shrink_one,k]
  have ends (z : Circle) : f (1,z) ∈ e '' inside r := by
    rw [stop]
    exact ⟨_,core_inside hr ⟨z,rfl⟩,rfl⟩
  obtain ⟨s,hs,h1,a⟩ := HKCap.annulus cf op ends
  refine ⟨⟨D ∘ HKCap.shrink s,h.comp (HKCap.embed_shrink hs),?_,g,cg,inj,onto,
    fun q => f (HKCap.radial s q.1,q.2),cf.comp
      (((HKCap.radial_cont s).comp continuous_fst).prodMk continuous_snd),
    fun q => a q.1 q.2,?_,?_⟩⟩
  · intro p
    rw [← b]
    exact HKCap.inner_avoids h.injective h1 p
  · intro z
    rw [HKCap.radial_zero]
    rfl
  · intro z
    rw [HKCap.radial_one,stop]

theorem fill [T2Space M] (d : Truncated e r) : Nonempty (Filling e r) := by
  have ht (q : unitInterval × Circle) : d.band q ∈ e.target := by
    obtain ⟨p,hp,h⟩ := d.bin q
    rw [← h]
    exact e.map_source (he ⟨trivial,ball_subset_closedBall hp.2⟩)
  have w (z : Circle) := push_wall he (d.start z ▸ d.bin (0,z) :
    d.cap (d.link z) ∈ e '' inside r) (d.avoid _)
  refine ⟨⟨push e r ∘ d.cap,(push_cont hr he).comp_continuous d.emb.continuous d.avoid,
    fun p => pushes he _ (d.avoid p),d.link,d.cont,d.inj,d.onto,fun z => (w z).1,
    fun q => (e.symm (d.band q)).1,(e.symm.continuousOn.comp_continuous d.cb ht).fst,
    ?_,?_⟩⟩
  · intro z
    simp only [Function.comp_apply,d.start,(w z).2,radial]
  · intro z
    rw [d.stop,e.left_inv (he (show (z,(0:ℂ)) ∈ solid r by simp [solid_iff,hr.le]))]

omit hr he in
theorem necessary {e : OpenPartialHomeomorph X S3} {r : ℝ}
    (hr : 0 < r) (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    Nonempty (Filling e r) := by
  obtain ⟨D,i,b⟩ := h.spans
  obtain ⟨d⟩ := truncate hr he i b
  exact fill hr he d

end HKExterior