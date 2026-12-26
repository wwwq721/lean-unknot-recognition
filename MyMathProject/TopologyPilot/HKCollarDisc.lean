import MyMathProject.TopologyPilot.HKProperFill
import MyMathProject.TopologyPilot.HKPolygonBoundary

/-!
# A disk map with a fixed embedded collar

Descend the collapsed end of the cylinder to the actual complex unit disk.
The collar of radii [3/4,1] is a closed product and all its points have
unique preimages in the full disk. This supplies the disk-map data for
the collar version of Dehn's lemma (Calegari, Combinatorial Foundations,
Corollary 1.2). The lemma itself is not assumed here.
-/

noncomputable section
namespace HKCollarDisc

open Set Topology Metric HKPolygon HKDisk.Tube HKSpace HKLongitude
open HKProperFill

/-- Polar coordinates, with the time parameter as radius. -/
def point (p : P) : Disk :=
  ⟨(p.1 : ℝ) • (p.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
      abs_of_nonneg p.1.property.1]
    exact p.1.property.2⟩

theorem norm_point (p : P) : ‖(point p : ℂ)‖ = (p.1 : ℝ) := by
  change ‖(p.1 : ℝ) • (p.2 : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg p.1.property.1]

theorem continuous_point : Continuous point := by
  unfold point
  apply Continuous.subtype_mk
  fun_prop

theorem point_surjective : Function.Surjective point := by
  intro x
  obtain ⟨p,rfl⟩ := cone_surjective 0 x
  refine ⟨(p.2, Circle.exp ((0 + (p.1 : ℝ)) * (2 * Real.pi))), Subtype.ext ?_⟩
  simp only [point, cone, radial, Complex.real_smul]

theorem point_quotient : IsQuotientMap point :=
  IsQuotientMap.of_surjective_continuous point_surjective continuous_point

theorem point_time {p q : P} (h : point p = point q) : p.1 = q.1 := by
  apply Subtype.ext
  rw [← norm_point p, ← norm_point q, h]

theorem point_inj {p q : P} (hp : (p.1 : ℝ) ≠ 0) (h : point p = point q) : p = q := by
  have ht := point_time h
  have eq : (p.1 : ℝ) • (p.2 : ℂ) = (q.1 : ℝ) • (q.2 : ℂ) := congrArg Subtype.val h
  rw [← ht] at eq
  exact Prod.ext ht (Circle.ext (smul_right_injective ℂ hp eq))

/-- The usual inclusion of the unit circle into the closed disk. -/
def rimPoint (z : Circle) : Disk := ⟨z, mem_closedBall_zero_iff.mpr z.norm_coe.le⟩

@[simp] theorem point_one (z : Circle) : point (1,z) = rimPoint z :=
  Subtype.ext (by simp [point,rimPoint])

theorem range_rimPoint : range rimPoint = outer := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact z.norm_coe
  · intro h
    exact ⟨⟨x,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩

/-- A closed annulus separated from the original disk by a positive gap. -/
def collar : Set Disk := {x | 3 / 4 ≤ ‖(x : ℂ)‖}

theorem closed_collar : IsClosed collar :=
  isClosed_le continuous_const continuous_subtype_val.norm

theorem collar_neighborhood : outer ⊆ interior collar := by
  have op : IsOpen {x : Disk | 3 / 4 < ‖(x : ℂ)‖} :=
    isOpen_lt continuous_const continuous_subtype_val.norm
  intro x hx
  have incl : {x : Disk | 3 / 4 < ‖(x : ℂ)‖} ⊆ collar := by
    intro y hy
    change 3 / 4 ≤ ‖(y : ℂ)‖
    exact le_of_lt hy
  apply interior_maximal incl op
  change (3 : ℝ) / 4 < ‖(x : ℂ)‖
  rw [show ‖(x : ℂ)‖ = 1 from hx]
  norm_num

abbrev Radius := ↥(Icc (3 / 4 : ℝ) 1)

def band (p : Radius × Circle) : Disk :=
  point (⟨p.1.val, (show (0 : ℝ) ≤ 3 / 4 by norm_num).trans p.1.property.1,
    p.1.property.2⟩,p.2)

theorem band_norm (p : Radius × Circle) : ‖(band p : ℂ)‖ = (p.1 : ℝ) := norm_point _

theorem band_range : range band = collar := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    change 3 / 4 ≤ ‖(band p : ℂ)‖
    rw [band_norm]
    exact p.1.property.1
  · intro hx
    obtain ⟨p,rfl⟩ := point_surjective x
    have h : 3 / 4 ≤ (p.1 : ℝ) := by rw [← norm_point p]; exact hx
    exact ⟨(⟨p.1.val,h,p.1.property.2⟩,p.2),rfl⟩

theorem band_embedding : IsClosedEmbedding band := by
  have c : Continuous band := by
    unfold band
    apply continuous_point.comp
    fun_prop
  apply c.isClosedEmbedding
  intro p q eq
  have h1 : (p.1 : ℝ) = (q.1 : ℝ) := by rw [← band_norm p, ← band_norm q, eq]
  have hp : (p.1 : ℝ) ≠ 0 :=
    ((show (0 : ℝ) < 3 / 4 by norm_num).trans_le p.1.property.1).ne'
  have h2 : (p.1 : ℝ) • (p.2 : ℂ) = (q.1 : ℝ) • (q.2 : ℂ) := congrArg Subtype.val eq
  rw [← h1] at h2
  exact Prod.ext (Subtype.ext h1) (Circle.ext (smul_right_injective ℂ hp h2))

theorem band_one (z : Circle) :
    band (⟨1,by constructor <;> norm_num⟩, z) = rimPoint z := point_one z

variable {M : Type} [TopologicalSpace M] {e : OpenPartialHomeomorph X M}
  {r : ℝ} {g : C(Circle,T)}

/-- A fixed-boundary singular disk with a separated collar. -/
structure Filling (g : C(Circle,T)) (e : OpenPartialHomeomorph X M) (r : ℝ) where
  f : C(Disk,M)
  out : ∀ x, f x ∈ HKExterior.exterior e r
  edge : ∀ z, f (rimPoint z) = e (atRadius r (g z))
  inner : ∀ x : Disk, ‖(x : ℂ)‖ < 1 → f x ∈ interior (HKExterior.exterior e r)
  unique : ∀ x y : Disk, 1 / 2 < ‖(x : ℂ)‖ → f x = f y → x = y

namespace Filling

variable (d : Filling g e r)

/-- The same disk with codomain restricted to the exterior itself. -/
def toExterior : C(Disk,HKExterior.exterior e r) :=
  ⟨fun x => ⟨d.f x,d.out x⟩,d.f.continuous.subtype_mk _⟩

theorem boundary : d.f '' outer = e '' (atRadius r '' range g) := by
  rw [← range_rimPoint, ← range_comp, ← range_comp, ← range_comp]
  exact congrArg range (funext d.edge)

theorem on_wall (hr : 0 < r) {x : Disk} (hx : x ∈ outer) :
    d.f x ∈ e '' HKExterior.wall r := by
  rw [← range_rimPoint] at hx
  obtain ⟨z,rfl⟩ := hx
  rw [d.edge]
  refine ⟨_,(HKExterior.wall_iff _).mpr ?_,rfl⟩
  change ‖r • ((g z).2 : ℂ)‖ = r
  rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,abs_of_pos hr]

theorem inner_of_not_outer {x : Disk} (hx : x ∉ outer) :
    d.f x ∈ interior (HKExterior.exterior e r) :=
  d.inner x (lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property) hx)

theorem separated {x y : Disk} (hx : x ∈ collar) (eq : d.f x = d.f y) : x = y :=
  d.unique x y ((show (1 : ℝ) / 2 < 3 / 4 by norm_num).trans_le hx) eq

/-- The restriction to the actual closed subset of the disk is embedded. -/
theorem embedding [T2Space M] : IsClosedEmbedding (fun x : collar => d.f x) := by
  let _ : CompactSpace collar := isCompact_iff_compactSpace.mp closed_collar.isCompact
  exact (d.f.continuous.comp continuous_subtype_val).isClosedEmbedding
    (fun x _ h => Subtype.ext (d.separated x.property h))

/-- Equivalently the explicit product collar maps by a closed embedding. -/
theorem product_embedding [T2Space M] : IsClosedEmbedding (d.f ∘ band) := by
  apply (d.f.continuous.comp band_embedding.continuous).isClosedEmbedding
  intro p q eq
  have h : band p ∈ collar := band_range ▸ mem_range_self p
  exact band_embedding.injective (d.separated h eq)

end Filling

/-- Descend the constant radius-zero fibre using the existing polygon
    quotient lemma. All other fibres consist of exactly one point. -/
theorem of_collared (h : Collared g e r) : Nonempty (Filling g e r) := by
  obtain ⟨F,h0,out,h1,inner,unique⟩ := h
  have agrees (p q : P) (eq : point p = point q) : F p = F q := by
    by_cases hp : (p.1 : ℝ) = 0
    · have a : p.1 = 0 := Subtype.ext hp
      have b := (point_time eq).symm.trans a
      exact (congrArg F (show p = (0,p.2) from Prod.ext a rfl)).trans
        (((h0 p.2).trans (h0 q.2).symm).trans
          (congrArg F (show q = (0,q.2) from Prod.ext b rfl)).symm)
    · exact congrArg F (point_inj hp eq)
  obtain ⟨f,cf,hf⟩ := descend point_quotient F.continuous agrees
  refine ⟨⟨⟨f,cf⟩,?_,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨p,rfl⟩ := point_surjective x
    change f (point p) ∈ HKExterior.exterior e r
    rw [hf]
    exact out p
  · intro z
    exact (congrArg f (point_one z).symm).trans ((hf (1,z)).trans (h1 z))
  · intro x hx
    obtain ⟨p,rfl⟩ := point_surjective x
    rw [norm_point] at hx
    change f (point p) ∈ interior (HKExterior.exterior e r)
    rw [hf]
    exact inner p hx
  · intro x y hx eq
    obtain ⟨p,rfl⟩ := point_surjective x
    obtain ⟨q,rfl⟩ := point_surjective y
    rw [norm_point] at hx
    exact congrArg point (unique p q hx ((hf p).symm.trans (eq.trans (hf q))))

theorem existence {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ k : ℤ, Function.Injective (sectionCurve k) ∧ Essential (sectionCurve k) ∧
      Nonempty (Filling (sectionCurve k) e (r / 2)) := by
  obtain ⟨k,inj,ess,b⟩ := HKProperFill.existence hr he h
  exact ⟨k,inj,ess,of_collared b⟩

/-- A fixed-collar disk in the exterior at the original tube radius.
    No larger tube needs to be included in the input. -/
theorem existence_same {e : OpenPartialHomeomorph X S3} (hr : 0 < r)
    (he : solid r ⊆ e.source) (h : Unknot (e '' core)) :
    ∃ k : ℤ, Function.Injective (sectionCurve k) ∧ Essential (sectionCurve k) ∧
      Nonempty (Filling (sectionCurve k) e r) := by
  obtain ⟨k,inj,ess,b⟩ := HKProperFill.existence_same hr he h
  exact ⟨k,inj,ess,of_collared b⟩

end HKCollarDisc

