import MyMathProject.TopologyPilot.HKEfficient
import MyMathProject.TopologyPilot.HKB5Result
import MyMathProject.TopologyPilot.HKExamples
import MyMathProject.TopologyPilot.HKPolygonFamilyBoundary

/-!
# Kernel-checked test cases for the normal search

These theorems concern the stated face pairings. In particular, they
do not assume that the tetrahedra represent the knots named in the
references. No external classifier participates in the two decisions.
-/
namespace HKTests
noncomputable section
open scoped Classical
open HKTile HKTile.Word HKConnect HKSearch HKRecognized HKPolygon HKEfficient
open HKExamples

def solidOrientation : Orientation solid where
  forward _ u v := decide (u < v)
  reverse := by decide
  preserved := by decide

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 7000 in
theorem solidCheck : check solid = true := by decide +kernel

theorem b5Check : check HKB5.P = true := by
  rw [check_iff]
  intro y h hy
  exact .inl (HKUpper.all_triangles HKB5.U_valid (fun j hj => ⟨_,_,HKB5.checked j hj⟩)
    h.1.1 hy)

theorem positive :
    HKBoundary.recognize solid = true ∧ Normal solid ∧
    ∃ hc : compatible HKExamples.disk, ∃ hm : Matches solid HKExamples.disk,
    ∃ H : Surface hc hm ≃ₜ Disk, H '' rim (words hc hm) = outer := by
  have h := solid_test.2.2.1
  refine ⟨h,(correct solidOrientation solidCheck).mp h,?_⟩
  have mem : HKExamples.disk ∈ HKBoundary.certificates solid := by
    rw [solid_test.2.1]
    exact Finset.mem_singleton_self _
  obtain ⟨hb,b,g,_⟩ := (HKBoundary.mem_certificates solid HKExamples.disk).mp mem
  let c := hb.1.2.1
  let m := hb.1.1
  exact ⟨c,m,family_disk_boundary (closed c m solidOrientation) (three_le c m)
    (uses_le c m) (exists_free c m b) (connected c m (basic_connected hb _))
    (count_eq c m solidOrientation g)⟩

theorem negative :
    HKBoundary.recognize HKB5.P = false ∧ ¬ Normal HKB5.P := by
  refine ⟨HKB5.reject,?_⟩
  rintro ⟨x,h,hj,hp,ho⟩
  exact hp.not_ge (HKB5.rejection.2 x h.2.1 h.1 hj ho)

end
end HKTests