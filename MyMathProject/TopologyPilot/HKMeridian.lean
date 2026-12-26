import MyMathProject.TopologyPilot.HKTileHits
import MyMathProject.TopologyPilot.HKMarked
import MyMathProject.TopologyPilot.HKTransverse

/-!
# Marked edge counts compute the true degree modulo two

The mark is a list of distinct global edges whose union equals the
parametrised meridian, up to vertices. Instead of postulating that an
odd count detects an essential curve, we prove the parity formula.
-/
noncomputable section
namespace HKMeridian
open HKSpace HKDisk.Tube HKTile HKTile.Straight HKSearch HKPresentation
open HKExterior HKCrossings HKTorusCount HKTransverse Set
open scoped Classical
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {e : OpenPartialHomeomorph X S3}
    {r : ℝ} {C : Chart P e r} {m : List (Edge t)}

structure Marked (C : Chart P e r) (m : List (Edge t)) : Prop where
  distinct : m.Pairwise fun a b => ¬ SameEdge P a b
  contained : carriers P m ⊆ into C ⁻¹' meridian e r
  covers : into C ⁻¹' meridian e r ⊆ carriers P m ∪ vertices P

theorem on_wall (hr : 0 < r) : meridian e r ⊆ e '' wall r := by
  rintro _ ⟨z,_,rfl⟩
  refine ⟨atRadius r z,?_,rfl⟩
  rw [wall_iff]
  simp [atRadius,abs_of_pos hr]

theorem actual (h : Marked C m) (hc : compatible x) (hm : Matches P x) :
    (piece C hc hm ∩ e '' wall r) ∩ meridian e r =
      into C '' (carriers P m ∩ range (embed hc hm)) := by
  rw [piece,range_comp]
  ext z
  constructor
  · rintro ⟨⟨⟨y,hy,rfl⟩,_⟩,km⟩
    rcases h.covers km with h'|h'
    · exact ⟨y,⟨h',hy⟩,rfl⟩
    · exact ((Set.disjoint_left.mp (avoids_vertices hc hm)) hy h').elim
  · rintro ⟨y,⟨hy,hr⟩,rfl⟩
    have k := h.contained hy
    exact ⟨⟨⟨y,hr,rfl⟩,on_wall C.positive k⟩,k⟩

theorem count (h : Marked C m) (hc : compatible x) (hm : Matches P x) :
    ((piece C hc hm ∩ e '' wall r) ∩ meridian e r).Finite ∧
    ((piece C hc hm ∩ e '' wall r) ∩ meridian e r).ncard = hits m x := by
  rw [actual h hc hm,ncard_image_of_injective _ (emb_into C).injective,
    carriers_ncard hc hm C.orient m h.distinct,eval_meridian]
  exact ⟨(carriers_finite hc hm m).image _,rfl⟩

theorem local_regular {γ : C(Circle,T)} (hr : 0 < r) (he : solid r ⊆ e.source)
    (hi : Function.Injective γ) (tr : Transverse (first γ))
    (fin : ((e '' (atRadius r '' range γ)) ∩ meridian e r).Finite) : Regular γ := by
  obtain ⟨a,ha⟩ := choose_start tr
  have hb : first γ (Circle.exp (a+τ)) ≠ 1 := by
    rw [Circle.exp_add,Circle.exp_two_pi,mul_one]
    exact ha
  rw [← image_contacts hr he a] at fin
  have expi : InjOn Circle.exp (Ico a (a+τ)) := Circle.exp_injOn_Ico (by unfold τ; linarith)
  have inj : InjOn (HKTorusCount.level e r ∘ γ ∘ Circle.exp) (contacts (first γ) a (a+τ)) :=
    fun _ ha _ hb eq => expi ha.1 hb.1 (hi (inject hr he eq))
  exact ⟨a,intervals tr (lt_add_of_pos_right _ tau_pos) ha hb (fin.of_finite_image inj)⟩

/-- This is a local geometric condition on the given chart, independent
of any global parity, homotopy classification or winding computation. -/
def Crosses (C : Chart P e r) : Prop :=
  ∀ {x : Vec t} {hc : compatible x} {hm : Matches P x} (γ : C(Circle,T)),
    Function.Injective γ → piece C hc hm ∩ e '' wall r = e '' (atRadius r '' range γ) →
      Transverse (first γ)

theorem parity (h : Marked C m) (tr : Crosses C)
    {hc : compatible x} {hm : Matches P x} {γ : C(Circle,T)}
    (hi : Function.Injective γ)
    (bd : piece C hc hm ∩ e '' wall r = e '' (atRadius r '' range γ))
    {p q : ℤ} (w : ContinuousMap.Homotopic γ (model p q)) :
    p % 2 = (hits m x : ℤ) % 2 := by
  have fin := count h hc hm
  rw [bd] at fin
  have reg := local_regular C.positive C.source hi (tr γ hi bd) fin.1
  rw [parity_of_intersections C.positive C.source hi reg w,fin.2]

end HKMeridian