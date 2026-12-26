import MyMathProject.TopologyPilot.HKHaken
import MyMathProject.TopologyPilot.HKTorusCount

/-!
# Positive-vector descent for the marked meridian algorithm

The executable test only examines basic vectors. The theorem below works
for an arbitrary connected matching vector with odd total intersection,
without assuming that it is itself basic. A finite auxiliary test can
exclude every relevant obstruction on a particular triangulation.
-/
namespace HKMarked
open HKTile HKSearch HKConnect HKRecognized HKDescent HKFinite
variable {t : ℕ} {P : Triangulation t} {m : List (Edge t)} {x : Vec t}

def check (P : Triangulation t) (m : List (Edge t)) : Bool :=
  decide (∀ y ∈ basics P, 0 < row (eulerCoeff P) y →
    triangleCoeff t ≤ y ∨ (0 < boundary P y ∧ hits m y % 2 = 1))

def CleanAlong (P : Triangulation t) (m : List (Edge t)) (x : Vec t) : Prop :=
  ∀ y, y < x → Basic P y → 0 < cellEuler P y → 0 < boundary P y ∧ hits m y % 2 = 1

theorem link_hits (m : List (Edge t)) : hits m (triangleCoeff t) = m.length * 2 := by
  have edge (a : Edge t) : eval (edgeCoeff a) (triangleCoeff t) = 2 := by
    have ex : ∀ u v : Vertex, ∃ w : Vertex, u ≠ w ∧ v ≠ w := by decide
    obtain ⟨w,hw,hv⟩ := ex a.2.val.1 a.2.val.2
    rw [edge_eval a (a.1,w) rfl hw hv,HKUpper.arc_link,HKUpper.arc_link]
    simp [hw,hv]
  induction m with
  | nil => rfl
  | cons a m ih =>
    change eval (edgeCoeff a) (triangleCoeff t) + hits m (triangleCoeff t) = _
    rw [edge,ih,List.length_cons]
    omega

theorem checked (pass : check P m = true)
    (hx : Admissible P x) (hj : Joined hx.2.1 hx.1) (ho : hits m x % 2 = 1) :
    CleanAlong P m x := by
  simp only [check,decide_eq_true_eq,mem_basics] at pass
  intro y hl hb he
  have hp : 0 < row (eulerCoeff P) y := by
    rw [row,dot_euler_eq_twice hb.1.1]
    omega
  rcases pass y hb hp with h|h
  · rw [HKLayer.connected_link (h.trans hl.le) hx.2.1 hx.1 hj,link_hits] at ho
    omega
  · exact h

def Witness (P : Triangulation t) (m : List (Edge t)) : Prop :=
  ∃ x : Vec t, ∃ h : Admissible P x, Joined h.2.1 h.1 ∧
    0 < boundary P x ∧ cellEuler P x = 1 ∧ hits m x % 2 = 1

theorem extract (O : Orientation P) (hx : Admissible P x) (b : 0 < boundary P x)
    (e : cellEuler P x = 1) (o : hits m x % 2 = 1) (cl : CleanAlong P m x) :
    HKSearch.recognize P m = true := by
  rw [HKSearch.recognize_iff]
  obtain ⟨y,h,hb,hp⟩ := positive_basic hx (by rw [e]; decide)
  refine ⟨y,hb,?_⟩
  rcases h.eq_or_lt with he|hl
  · subst y
    exact ⟨b,e,o⟩
  · obtain ⟨hd,ho⟩ := cl y hl hb hp
    have bound := HKEuler.bound O y hb hd
    exact ⟨hd,by omega,ho⟩

theorem correct (O : Orientation P) (pass : check P m = true) :
    HKSearch.recognize P m = true ↔ Witness P m := by
  constructor
  · intro h
    obtain ⟨x,h,b,e,k⟩ := HKSearch.recognize_iff.mp h
    exact ⟨x,h.1,basic_connected h _,b,e,k⟩
  · rintro ⟨x,h,j,b,e,k⟩
    exact extract O h b e k (checked pass h j k)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem solid_marked : check HKExamples.solid [HKExamples.a] = true := by decide +kernel

end HKMarked