import ColdStartV13.VisitFreshScoreThreshold
namespace ColdStartV13.VisitFreshScoreTolerance
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitFreshAnchoredInterpolation ColdStartV13.VisitFreshSameTapeTaylor
open ColdStartV13.VisitFreshScoreThreshold
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
def threshold (T P Q A B C D N K : ℝ) := level T P Q (A*(1+(P+4))+B) (C*(1+(P+4))+D) N K

theorem reduce (γ : Measure F) [IsGaussian γ] (T P Q A B C D N K Z : ℝ)
    (hT : 0≤T) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C) (hD : 0≤D) (hK : 0≤K)
    (hP : (∫ z : F,(1+‖z‖)^2 ∂γ)≤P) (hQ : (∫ z : F,(1+‖z‖)^14 ∂γ)≤Q) :
    let t := threshold T P Q A B C D N K
    let β := t⁻¹^322/4
    let m := (∫ z : F,‖z‖ ∂γ)+2*(1+β)
    let G := A*(1+m)+B
    let H := C*(1+m)+D
    (∀ η h : ℝ,0<η→0<h→h≤1→
      let J := fourthBudget γ G (logBudget γ G (4*β) η)
      Z≤64*N^2*(3*(sqrt J+sqrt J*K+h^4*∫ z : F,(H*(2+‖z‖))^2 ∂γ)/h^2)) →
    Z≤t⁻¹ := by
  intro t β m G H hZ
  have P0 := (integral_nonneg (fun z : F=>sq_nonneg (1+‖z‖))).trans hP
  have Q0 := (integral_nonneg (fun z : F=>pow_nonneg (show 0≤1+‖z‖ by positivity) 14)).trans hQ
  let G' := A*(1+(P+4))+B
  let H' := C*(1+(P+4))+D
  have G0 : 0≤G' := by dsimp [G'];positivity
  have H0 : 0≤H' := by dsimp [H'];positivity
  have ht : 4≤t := by
    change 4≤4+T+P+Q+G'+G'*(16+12*P)+4*H'^2*P+192*N^2*(1+K)
    linarith only [hT,P0,Q0,G0,mul_nonneg G0 (by positivity : 0≤16+12*P),
      mul_nonneg (by positivity : 0≤4*H'^2) P0,mul_nonneg (by positivity : 0≤192*N^2) (by positivity : 0≤1+K)]
  have ht0 : 0<t := by linarith
  have hβ0 : 0≤β := by dsimp [β];positivity
  have hβ1 : β≤1 := by
    have h := pow_le_one₀ (inv_pos.mpr ht0).le (inv_le_one_of_one_le₀ (by linarith : 1≤t)) (n:=322)
    dsimp [β];linarith
  have hnorm : (∫ z : F,‖z‖ ∂γ)≤P :=
    (integral_mono_of_nonneg (ae_of_all _ fun z=>norm_nonneg z) (gaussian_radial_pow γ 2) (ae_of_all _ fun z=> by
        nlinarith only [norm_nonneg z,sq_nonneg ‖z‖])).trans hP
  have hm : m≤P+4 := by dsimp [m];linarith
  have hm0 : 0≤m := by dsimp [m];positivity
  have hG : 0≤G := by dsimp [G];positivity
  have hH : 0≤H := by dsimp [H];positivity
  have hGG : G≤G' := by dsimp [G,G'];gcongr
  have hHH : H≤H' := by dsimp [H,H'];gcongr
  have hcost : 4*β≤t⁻¹^322 := by dsimp [β];linarith
  obtain ⟨_,_,hη,hh,hh1,hout⟩ := absorb γ T P Q G' H' N K G H (4*β) hT G0 H0 hK hG hGG hH hHH hP hQ (by positivity) hcost
  exact (hZ _ _ hη hh hh1).trans hout
#print axioms reduce
end
end ColdStartV13.VisitFreshScoreTolerance
