import MyMathProject.TopologyPilot.HKEmbedded
import MyMathProject.TopologyPilot.HKLongitude
import MyMathProject.TopologyPilot.HKDiskSphereCompress

/-!
# A normal disk in an actual triangulated knot exterior

A presentation supplies the geometric meaning of the finite input, namely
a boundary-preserving homeomorphism to the closed exterior. It does not
make any hypothesis about which knot it represents. The resulting disk
has exactly the image prescribed by its coordinate vector. Its torus
parametrisation is constructed here, including injectivity.
-/
noncomputable section
namespace HKPresentation
open HKSpace HKDisk HKDisk.Tube HKExterior HKSearch HKTile HKEmbedded
open HKTile.Straight Set Topology
open scoped Classical
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {e : OpenPartialHomeomorph X S3} {r : ℝ}

structure Chart (P : Triangulation t) (e : OpenPartialHomeomorph X S3) (r : ℝ) where
  positive : 0 < r
  source : solid r ⊆ e.source
  orient : Orientation P
  homeo : HKTile.Straight.Ambient P ≃ₜ exterior e r
  faces : ∀ x, (homeo x).val ∈ e '' wall r ↔ x ∈ HKTile.Straight.boundary P

def circleParam (z : Circle) : HKPolygon.Disk :=
  ⟨(z:ℂ), by simp⟩

theorem param_cont : Continuous circleParam :=
  Continuous.subtype_mk (continuous_subtype_val) _

theorem param_range : range circleParam = HKPolygon.outer := by
  ext z
  constructor
  · rintro ⟨v,rfl⟩
    exact Circle.norm_coe v
  · intro h
    refine ⟨⟨z.val,?_⟩,rfl⟩
    exact mem_sphere_zero_iff_norm.mpr h

def circleDisk := HKPlaneDisc.homeo ∘ circleParam
theorem continuous_circleDisk : Continuous circleDisk :=
  HKPlaneDisc.homeo.continuous.comp param_cont

theorem range_circleDisk : range circleDisk = rim := by
  rw [circleDisk,range_comp,param_range,HKPlaneDisc.image_outer]

theorem injective_circleDisk : Function.Injective circleDisk :=
  HKPlaneDisc.homeo.injective.comp fun _ _ h => Subtype.ext (congrArg (fun p : HKPolygon.Disk => p.val) h)

variable (C : Chart P e r)

def into (y : HKTile.Straight.Ambient P) : S3 := (C.homeo y).val

theorem emb_into : IsEmbedding (into C) :=
  IsEmbedding.subtypeVal.comp C.homeo.isEmbedding

def piece (C : Chart P e r) (hc : compatible x) (hm : Matches P x) : Set S3 :=
  range ((into C) ∘ embed hc hm)

structure Disc (C : Chart P e r) (hc : compatible x) (hm : Matches P x) where
  f : disk → S3
  emb : IsEmbedding f
  image : range f = piece C hc hm
  outside : ∀ z, f z ∈ exterior e r
  proper : ∀ z, f z ∈ e '' wall r ↔ z ∈ rim

theorem push_disk {hc : compatible x} {hm : Matches P x} (d : Realization hc hm) :
    Nonempty (Disc C hc hm) := by
  refine ⟨⟨(into C) ∘ d.map,(emb_into C).comp d.embeds,?_,fun z => (C.homeo (d.map z)).property,?_⟩⟩
  · rw [piece,range_comp,range_comp,d.exact_image]
  · exact fun z => (C.faces (d.map z)).trans (d.proper z)

theorem curve {hc : compatible x} {hm : Matches P x} (d : Disc C hc hm) :
    ∃ γ : C(Circle,T), Function.Injective γ ∧
      d.f '' rim = e '' (atRadius r '' range γ) ∧
      ∃ p k : ℤ, ContinuousMap.Homotopic γ (model p (p*k)) := by
  let u := d.f ∘ circleDisk
  have cu : Continuous u := d.emb.continuous.comp continuous_circleDisk
  have inj : Function.Injective u := d.emb.injective.comp injective_circleDisk
  let w (z : Circle) := e.symm (u z)
  have a (z : Circle) : ‖(w z).2‖ = r ∧ e (w z) = u z ∧ u z ∈ e.target := by
    have m := (d.proper (circleDisk z)).mpr (range_circleDisk ▸ mem_range_self z)
    change u z ∈ e '' wall r at m
    obtain ⟨p,hp,eq⟩ := m
    have h := (wall_iff p).mp hp
    have k := C.source ((solid_iff p).mpr h.le)
    have l : w z = p := by unfold w; rw [← eq,e.left_inv k]
    rw [l]
    exact ⟨h,eq,eq ▸ e.map_source k⟩
  have cw : Continuous w := e.symm.continuousOn.comp_continuous cu (fun z => (a z).2.2)
  have nz (z : Circle) : (w z).2 ≠ 0 := norm_ne_zero_iff.mp ((a z).1.symm ▸ C.positive.ne')
  let γ : C(Circle,T) := ⟨fun z => ((w z).1,phase (w z).2),
    cw.fst.prodMk (continuous_phase cw.snd nz)⟩
  have same (z : Circle) : e (atRadius r (γ z)) = u z := by
    have eq : atRadius r (γ z) = w z := by
      apply Prod.ext
      · rfl
      · change r • (phase (w z).2 : ℂ) = (w z).2
        rw [phase_coe (nz z),(a z).1,smul_smul,mul_inv_cancel₀ C.positive.ne',one_smul]
    rw [eq,(a z).2.1]
  have simple : Function.Injective γ := by
    intro z y h
    exact inj (by rw [← same,← same,h])
  have boundary : d.f '' rim = e '' (atRadius r '' range γ) := by
    rw [← range_circleDisk,← range_comp,← range_comp,← range_comp]
    exact congrArg Set.range (funext same).symm
  have disj : Disjoint (range d.f) (e '' core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,rfl⟩
    exact HKLongitude.outside_avoids C.positive (d.outside z)
  exact ⟨γ,simple,boundary,sphere_disk_winding C.positive C.source d.emb boundary disj⟩

end HKPresentation