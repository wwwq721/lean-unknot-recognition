import MyMathProject.TopologyPilot.HKConclusion

/-!
# Independent one-sided tests for Haken recognition

The obstruction uses no choice of meridian. The positive certificate
is local to one normal vector and one parametrisation of its boundary.
References: Burton–Ozlen (arXiv:1111.7055, Lemmas 9–10),
Hass–Lagarias–Pippenger (arXiv:math/9807016, Section 8).
No assertion that a positive Euler surface is itself a compression disk.
-/

namespace HKLocal
open HKTile HKSearch HKFinite HKConnect HKRecognized HKDescent HKMulti
variable {t : ℕ} {P : Triangulation t} {x : Vec t} {m : List (Edge t)}

/-- A necessary test for a connected positive normal surface containing
a quadrilateral. A positive result alone does not imply unknottedness. -/
def possible (P : Triangulation t) : Bool :=
  decide (∃ y ∈ basics P, 0 < row (eulerCoeff P) y ∧ ¬ Pure y)

theorem possible_iff : possible P = true ↔
    ∃ y, Basic P y ∧ 0 < cellEuler P y ∧ ¬ Pure y := by
  simp only [possible,decide_eq_true_eq,mem_basics]
  constructor
  · rintro ⟨y,hb,hp,hn⟩
    rw [row,dot_euler_eq_twice hb.1.1] at hp
    exact ⟨y,hb,by omega,hn⟩
  · rintro ⟨y,hb,hp,hn⟩
    refine ⟨y,hb,?_,hn⟩
    rw [row,dot_euler_eq_twice hb.1.1]
    omega

/-- No geometric input, meridian, orientation or boundary test is used. -/
theorem reduction : possible P = true ↔
    ∃ x, ∃ a : Admissible P x, Joined a.2.1 a.1 ∧ 0 < cellEuler P x ∧ ¬ Pure x := by
  rw [possible_iff]
  constructor
  · rintro ⟨x,hb,hp,hn⟩
    exact ⟨x,hb.1,basic_connected hb _,hp,hn⟩
  · rintro ⟨x,a,j,hp,hn⟩
    obtain ⟨y,le,hb,he⟩ := positive_basic a hp
    refine ⟨y,hb,he,fun hy => hn ?_⟩
    have eq := connected_pure hy hb.1.1 hb.1.2.2 le a.2.1 a.1 j
    exact eq.symm ▸ hy

/-- Positive evidence first. A failed marked search by itself says nothing.
The hypotheses permitting a knot interpretation are stated separately. -/
def classify (P : Triangulation t) (m : List (Edge t)) : Option Bool :=
  if HKSearch.recognize P m then some true
  else if possible P then none else some false

theorem yes_iff : classify P m = some true ↔ ∃ x, HKSearch.Certificate P m x := by
  rw [← HKSearch.recognize_iff]
  unfold classify
  cases HKSearch.recognize P m <;> cases possible P <;> decide

theorem no_iff : classify P m = some false ↔
    HKSearch.recognize P m = false ∧ possible P = false := by
  unfold classify
  cases HKSearch.recognize P m <;> cases possible P <;> decide

theorem unknown_iff : classify P m = none ↔
    HKSearch.recognize P m = false ∧ possible P = true := by
  unfold classify
  cases HKSearch.recognize P m <;> cases possible P <;> decide

noncomputable section
open HKSpace HKDisk.Tube HKPresentation HKCriterion HKMeridian HKExterior
open HKMarkedHaken HKTorusCount HKTransverse HKRim Set PoincareMT.M76
variable {e : OpenPartialHomeomorph X S3} {r : ℝ} {C : Chart P e r}
    {ι : Type*} {A : Charts ι}

/-- Geometric existence only. The resulting surface need not have a
prescribed boundary, embedded longitude, period law, or disk coordinates. -/
def NormalizeQuad (A : Charts ι) (C : Chart P e r) : Prop :=
  PLCompression A C.positive C.source →
    ∃ x, ∃ a : Admissible P x, Joined a.2.1 a.1 ∧ 0 < cellEuler P x ∧ ¬ Pure x

theorem of_weak (reg : NormalizeWeak A C) : NormalizeQuad A C := by
  intro h
  obtain ⟨x,hx⟩ := reg h
  have hn := not_pure C hx
  obtain ⟨a,j,hp,_⟩ := hx
  exact ⟨x,a,j,hp,hn⟩

theorem reject (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeQuad A C) (result : possible P = false) :
    ¬ Unknot (e '' core) := by
  intro h
  have yes := reduction.mpr (reg (pl_disk C.positive C.source pl h))
  simp [result] at yes

theorem no (C : Chart P e r) (pl : PLDomain A (exterior e r))
    (reg : NormalizeQuad A C) (result : classify P m = some false) :
    ¬ Unknot (e '' core) :=
  reject C pl reg (no_iff.mp result).2

/-- Geometric witness for just one vector and one parametrisation. -/
def OneTrace (C : Chart P e r) (m : List (HKTile.Edge t)) (x : Vec t) : Prop :=
  ∃ h : HKSearch.Certificate P m x, ∃ γ : C(Circle,T),
    Function.Injective γ ∧
    piece C h.1.1.2.1 h.1.1.1 ∩ e '' wall r = e '' (atRadius r '' range γ) ∧
    Transverse (first γ)

/-- A single transverse rim suffices. Use the parity theorem with the
constant model to rule out a null homotopy. No choice of slopes needed. -/
theorem one_compression (mark : Marked C m) (trace : OneTrace C m x) :
    Compression e r := by
  obtain ⟨h,γ,inj,bd,tr⟩ := trace
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  refine ⟨γ,inj,?_,HKDirect.embedded d ((traced d).symm.trans bd)⟩
  have fin := HKMeridian.count mark h.1.1.2.1 h.1.1.1
  rw [bd] at fin
  intro null
  have regular := HKMeridian.local_regular C.positive C.source inj tr fin.1
  have parity := parity_of_intersections C.positive C.source inj regular null
  rw [fin.2] at parity
  have odd := h.2.2.2
  omega

theorem yes (mark : Marked C m) (trace : OneTrace C m x)
    (pl : PLDomain A (exterior e r))
    (compat : HKCenter.CompatibleOn A (interior (exterior e r))) :
    classify P m = some true ∧ Unknot (e '' core) := by
  refine ⟨yes_iff.mpr ⟨x,?_⟩,(HKDirect.compression_iff C.positive C.source pl compat).mp
    (one_compression mark trace)⟩
  exact trace.choose

theorem trace_of_crosses (tr : Crosses C) (h : HKSearch.Certificate P m x) :
    OneTrace C m x := by
  obtain ⟨R⟩ := HKEmbedded.realize C.orient h.1.1.2.1 h.1.1.1
    (basic_connected h.1 _) h.2.1 h.2.2.1
  obtain ⟨d⟩ := push_disk C R
  obtain ⟨γ,hs,bd,_⟩ := curve C d
  have eq := (traced d).trans bd
  exact ⟨h,γ,hs,eq,tr γ hs eq⟩
end

/-- No enumeration of the eight-tetrahedron search space is needed. -/
theorem b5_absent : possible HKB5.P = false := by
  cases h : possible HKB5.P
  · rfl
  obtain ⟨y,hb,hp,hn⟩ := possible_iff.mp h
  have le := HKUpper.all_triangles HKB5.U_valid (fun j hj => ⟨_,_,HKB5.checked j hj⟩)
    hb.1.1 hp
  have eq := HKLayer.connected_link le hb.1.2.1 hb.1.1 (basic_connected hb _)
  exfalso
  apply hn
  intro c hc
  simp [eq,triangleCoeff,not_lt.mpr hc]

theorem b5 (m : List (Edge 8)) : classify HKB5.P m = some false :=
  no_iff.mpr ⟨(HKPairings.b5_marked m).1,b5_absent⟩

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 7500 in
theorem controls :
    classify HKExamples.solid [HKExamples.a] = some true ∧
    classify HKExamples.solid [HKExamples.b] = none ∧
    classify HKExamples.ball [] = none ∧
    classify HKMulti.paired [] = some false := by
  decide +kernel

end HKLocal
