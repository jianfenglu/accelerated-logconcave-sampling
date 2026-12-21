import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ColdStartV13.StandardAxiomAudit

/-! Explicit scalar accounting at the Gaussian entrance. The displacement
u is small but the momentum and the determinant are not replaced by zero. -/
namespace ColdStartV13.V0106SeedRootScalar
noncomputable section
theorem bound {x z s u b y a : ℝ} (hx : 0≤x) (hz : 0≤z) (hs : 0≤s) (_hu : 0≤u)
    (hb : 0≤b) (hy : 0≤y) (ha : 0≤a) (ha₁ : a≤1/16)
    (hdisp : u≤8*a*(x+z+2*s)) (hb' : b≤z+u) (hy' : y≤x+b/2) :
    (b^2-z^2)/2+16*a*s^2+a*(y^2+s^2) ≤ 500*a*(x^2+z^2+s^2) := by
  let B := x+z+2*s
  have hB : 0≤B := by dsimp [B];linarith
  have h1 : u≤B/2 := by
    have h := mul_le_mul_of_nonneg_right ha₁ hB
    change u≤8*a*B at hdisp
    linarith only [hdisp,h]
  have hzB : z≤B := by dsimp [B];linarith
  have hxB : x≤B := by dsimp [B];linarith
  have h2 : b≤2*B := by linarith only [hb',h1,hzB,hB]
  have h3 : y≤2*B := by linarith only [hy',hxB,h2]
  have h4 : b^2-z^2≤24*a*B^2 := by
    have hzz : 0≤b+z := by linarith
    have hzs : b+z≤3*B := by linarith only [h2,hzB]
    have hh := mul_le_mul_of_nonneg_right (show b-z≤u by linarith) hzz
    have ho := mul_le_mul hdisp hzs hzz (by change 0≤8*a*B;positivity)
    change u*(b+z)≤8*a*B*(3*B) at ho
    nlinarith only [hh,ho]
  have h5 := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hy (by positivity)).2 h3) ha
  have hB2 : B^2≤12*(x^2+z^2+s^2) := by
    dsimp [B]
    nlinarith only [sq_nonneg (x-z),sq_nonneg (x-2*s),sq_nonneg (z-2*s),sq_nonneg x,sq_nonneg z]
  have hw := mul_le_mul_of_nonneg_left hB2 ha
  nlinarith only [h4,h5,hw,mul_nonneg ha (sq_nonneg x),
    mul_nonneg ha (sq_nonneg z),mul_nonneg ha (sq_nonneg s)]

end
end ColdStartV13.V0106SeedRootScalar
#assert_standard_axioms ColdStartV13.V0106SeedRootScalar.bound
