import MyMathProject.TopologyPilot.HKPrimitive
import MyMathProject.TopologyPilot.HKPeriods

/-!
# Arbitrary primitive slopes on the torus

An integral change of coordinates of determinant one sends (p,q) to
(gcd(p,q),0). This supplies primitivity in both orientations without
straightening the embedded curve by an ambient isotopy.
-/

noncomputable section
namespace HKPrimitive
open HKDisk.Tube

private def change (a b c d : ℤ) : C(T,T) :=
  ⟨fun z => (z.1 ^ a * z.2 ^ b, z.1 ^ c * z.2 ^ d),by fun_prop⟩

private theorem combine (x y : Circle) (a b c d u v : ℤ) :
    (x ^ a * y ^ b) ^ u * (x ^ c * y ^ d) ^ v =
      x ^ (a * u + c * v) * y ^ (b * u + d * v) := by
  rw [mul_zpow,mul_zpow,mul_mul_mul_comm,zpow_add,zpow_add]
  simp only [zpow_mul]

private theorem change_injective {a b c d : ℤ} (det : a*d-b*c = 1) :
    Function.Injective (change a b c d) := by
  have left : Function.LeftInverse (change d (-b) (-c) a) (change a b c d) := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change (x ^ a * y ^ b) ^ d * (x ^ c * y ^ d) ^ (-b) = x
      rw [combine, show a*d + c*(-b) = 1 by linarith,
        show b*d + d*(-b) = 0 by ring,zpow_one,zpow_zero,mul_one]
    · change (x ^ a * y ^ b) ^ (-c) * (x ^ c * y ^ d) ^ a = y
      rw [combine,show a*(-c) + c*a = 0 by ring,
        show b*(-c) + d*a = 1 by linarith,zpow_zero,zpow_one,one_mul]
  exact left.injective

/-- Every nonzero class represented by a continuous injective torus
curve is primitive. See Martelli, Proposition 6.3.2. -/
theorem coprime {γ : C(Circle,T)} {p q : ℤ}
    (simple : Function.Injective γ) (essential : p ≠ 0 ∨ q ≠ 0)
    (w : ContinuousMap.Homotopic γ (model p q)) : IsCoprime p q := by
  let g : ℤ := Int.gcd p q
  have gn : g ≠ 0 := by
    have nz : Int.gcd p q ≠ 0 := by
      rw [Ne,Int.gcd_eq_zero_iff]
      omega
    exact Int.natCast_ne_zero.mpr nz
  obtain ⟨u,hu⟩ : g ∣ p := Int.gcd_dvd_left p q
  obtain ⟨v,hv⟩ : g ∣ q := Int.gcd_dvd_right p q
  let a := Int.gcdA p q
  let b := Int.gcdB p q
  have bezout : p*a + q*b = g := (Int.gcd_eq_gcd_ab p q).symm
  have det : a*u - b*(-v) = 1 := by
    apply mul_left_cancel₀ gn
    calc
      g * (a*u - b*(-v)) = g*u*a + g*v*b := by ring
      _ = g * 1 := by rw [← hu,← hv,bezout,mul_one]
  let L := change a b (-v) u
  have eq : L.comp (model p q) = model g (g*0) := by
    apply ContinuousMap.ext
    intro z
    apply Prod.ext
    · change (z ^ p) ^ a * (z ^ q) ^ b = z ^ g
      rw [← zpow_mul,← zpow_mul,← zpow_add,bezout]
    · change (z ^ p) ^ (-v) * (z ^ q) ^ u = z ^ (g*0)
      rw [← zpow_mul,← zpow_mul,← zpow_add]
      exact congrArg (fun n : ℤ => z ^ n) (by rw [hu,hv]; ring)
  have hw : ContinuousMap.Homotopic (L.comp γ) (model g (g*0)) := by
    rw [← eq]
    exact (ContinuousMap.Homotopic.refl L).comp w
  have unit := longitudinal ((change_injective det).comp simple) gn hw
  rw [Int.isCoprime_iff_gcd_eq_one]
  dsimp [g] at unit
  omega

end HKPrimitive

namespace HKPeriods
open HKTile HKDisk.Tube

/-- With a measured parity certificate and independent markings, the
odd-loop criterion for a simple curve needs no curve-classification input. -/
theorem Fit.odd_iff_essential_of_simple {t : ℕ} {P : Triangulation t}
    {m : Marking P} {x : HKSearch.Vec t} {p q : ℤ} {γ : C(Circle,T)}
    (fit : Fit m x p q) (ind : Independent m)
    (simple : Function.Injective γ) (w : ContinuousMap.Homotopic γ (model p q)) :
    HKParity.OddLoop (HKBoundary.equations P x) ↔ Essential γ :=
  ⟨fit.essential w,fun he => fit.odd_of_primitive ind
    (HKPrimitive.coprime simple ((essential_iff w).mp he) w)⟩

end HKPeriods
