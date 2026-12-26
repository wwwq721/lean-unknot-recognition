import MyMathProject.TopologyPilot.HKRecognized

/-!
# A computable hypothesis discharging the positive-summand exclusion

This is the single-vertex test suggested by the vertex-link step in
Burton–Ozlen, Algorithm 9. It is a sufficient condition on a particular
triangulation. A false outcome of this auxiliary test is inconclusive.
-/
namespace HKEfficient
open HKSearch HKTile HKConnect HKBoundary HKDescent HKFinite HKRecognized
variable {t : ℕ} {P : Triangulation t} {x : Vec t}

/-- Check only a finite set. No appeal to the topology of the exterior. -/
def check (P : Triangulation t) : Bool :=
  decide (∀ y ∈ basics P, 0 < row (eulerCoeff P) y →
    triangleCoeff t ≤ y ∨ (0 < boundary P y ∧ HKBoundary.odd P y = true))

theorem check_iff :
    check P = true ↔ ∀ y, Basic P y → 0 < cellEuler P y →
      triangleCoeff t ≤ y ∨ (0 < boundary P y ∧ ¬ Coboundary P y) := by
  simp only [check,decide_eq_true_eq,mem_basics,odd_iff_not_coboundary]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro hy
  rw [row,dot_euler_eq_twice hy.1.1]
  exact imp_congr_left (by omega)

theorem extract (O : Orientation P) (pass : check P = true)
    (hx : Admissible P x) (hp : 0 < cellEuler P x) (hl : ¬ triangleCoeff t ≤ x) :
    ∃ y ≤ x, HKBoundary.Certificate P y := by
  obtain ⟨y,le,hb,he⟩ := positive_basic hx hp
  obtain ⟨bd,ht⟩ := (check_iff.mp pass y hb he).resolve_left (fun h => hl (h.trans le))
  have hu := HKEuler.bound O y hb bd
  exact ⟨y,le,hb,bd,by omega,ht⟩

def Normal (P : Triangulation t) : Prop :=
  ∃ x : Vec t, ∃ h : Admissible P x,
      Joined h.2.1 h.1 ∧ 0 < cellEuler P x ∧ HKParity.OddLoop (equations P x)

theorem normal_nolink (h : Normal P) :
    ∃ x, Admissible P x ∧ 0 < cellEuler P x ∧ ¬ triangleCoeff t ≤ x := by
  obtain ⟨x,h,hc,he,ho⟩ := h
  refine ⟨x,h,he,fun hl => ?_⟩
  have hn := (odd_iff_not_coboundary P x).mp ((odd_iff P x).mpr ho)
  apply hn
  exact (HKLayer.connected_link hl h.2.1 h.1 hc).symm ▸ HKUpper.cob_link P

theorem normal_of_accept (h : HKBoundary.recognize P = true) : Normal P := by
  obtain ⟨x,h,_,hd,hb⟩ := (HKBoundary.recognize_iff P).mp h
  exact ⟨x,h.1,basic_connected h _,by rw [hd]; decide,
    (odd_iff P x).mp ((odd_iff_not_coboundary P x).mpr hb)⟩

theorem correct (O : Orientation P) (pass : check P = true) :
    HKBoundary.recognize P = true ↔ Normal P := by
  refine ⟨normal_of_accept,fun h => ?_⟩
  obtain ⟨x,hx,hp,hl⟩ := normal_nolink h
  obtain ⟨y,_,hy⟩ := extract O pass hx hp hl
  exact (HKBoundary.recognize_iff P).mpr ⟨y,hy⟩

theorem positive_iff (O : Orientation P) (pass : check P = true) :
    HKBoundary.recognize P = true ↔
      ∃ x, Admissible P x ∧ 0 < cellEuler P x ∧ ¬ triangleCoeff t ≤ x := by
  refine ⟨fun h => normal_nolink (normal_of_accept h),?_⟩
  rintro ⟨x,hx,hp,hl⟩
  obtain ⟨y,_,hy⟩ := extract O pass hx hp hl
  exact (HKBoundary.recognize_iff P).mpr ⟨y,hy⟩

end HKEfficient