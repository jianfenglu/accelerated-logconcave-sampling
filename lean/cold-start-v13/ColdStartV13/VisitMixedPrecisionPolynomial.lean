import ColdStartV13.VisitSpectralTailDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
namespace ColdStartV13.VisitMixedPrecisionPolynomial
open Real ColdStartV13.VisitSpectralTailDecay
noncomputable section

/-- Explicit polynomial in the source L and absolute fourth-moment constant C.
The shifted upper v lies at most p★+3, where p★=100L+10. -/
def price (C L : ℝ) : ℝ :=
  let V := 100*L+13
  let a := 4*V^2*(1+4*V^2)+(threshold (C+8) L V)^2+2+8
  2*(100*a+1+(1+4*V+4*V^2))+(2*V+1)*(2*V)

theorem normalize {C L v F U W e : ℝ} (hL : 1≤L) (hv : 0≤v) (hV : v≤100*L+13)
    (_hF : 0≤F) (hU : 0≤U) (hW : 0≤W) (he : 0≤e) :
    2*(√F*√(100*((4*v^2)*(W+4*v^2*U)+(((threshold (C+8) L v)^2+2)*U+8*e)))+
        (1+4*v+4*v^2)*√F*√U)+(2*v*√U+√W)*(2*v*√F)
      ≤ price C L*√F*√(U+W+e) := by
  let V := 100*L+13
  let T := U+W+e
  let a := 4*V^2*(1+4*V^2)+(threshold (C+8) L V)^2+2+8
  have hv' : 0≤V := hv.trans hV
  have hT : 0≤T := by dsimp [T]; positivity
  have hUT : U≤T := by dsimp [T]; linarith
  have hWT : W≤T := by dsimp [T]; linarith
  have heT : e≤T := by dsimp [T]; linarith
  have hV2 := pow_le_pow_left₀ hv (show v≤V from hV) 2
  have hth : threshold (C+8) L v ≤ threshold (C+8) L V := by
    unfold threshold; gcongr
  have ht0 : 0≤threshold (C+8) L v := by unfold threshold; positivity
  have a0 : 0≤a := by dsimp [a]; positivity
  have hinner : (4*v^2)*(W+4*v^2*U)+(((threshold (C+8) L v)^2+2)*U+8*e) ≤ a*T := by
    calc
      _ ≤ (4*V^2)*(T+4*V^2*T)+(((threshold (C+8) L V)^2+2)*T+8*T) := by gcongr
      _ = _ := by dsimp [a]; ring
  have hroot : √(100*((4*v^2)*(W+4*v^2*U)+(((threshold (C+8) L v)^2+2)*U+8*e)))
      ≤ (100*a+1)*√T := by
    calc
      _ ≤ √((100*a)*T) := Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hinner (by norm_num : (0:ℝ)≤100)).trans_eq (mul_assoc _ _ _).symm)
      _ = √(100*a)*√T := Real.sqrt_mul (by positivity) T
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        have ha : 0≤100*a := by positivity
        nlinarith [Real.sq_sqrt ha,sq_nonneg (√(100*a)-(1/2:ℝ))]
  have hsU := Real.sqrt_le_sqrt hUT
  have hsW := Real.sqrt_le_sqrt hWT
  calc
    _ ≤ 2*(√F*((100*a+1)*√T)+(1+4*V+4*V^2)*√F*√T)+(2*V*√T+√T)*(2*V*√F) := by gcongr
    _ = _ := by change _ = (2*(100*a+1+(1+4*V+4*V^2))+(2*V+1)*(2*V))*√F*√T; ring
end
end ColdStartV13.VisitMixedPrecisionPolynomial
#print axioms ColdStartV13.VisitMixedPrecisionPolynomial.normalize

