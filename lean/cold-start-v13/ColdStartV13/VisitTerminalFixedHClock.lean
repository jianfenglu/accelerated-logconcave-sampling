import ColdStartV13.VisitTerminalJointFactor
import ColdStartV13.VisitInterpolatedMomentumLaw
namespace ColdStartV13.VisitTerminalFixedHClock
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalJointFactor
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
noncomputable section
def noiseSD (χ h p : ℝ) := gain p*√(1/p-χ*h^2)
theorem noise_sq {χ h p : ℝ} (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    (noiseSD χ h p)^2=1-(gain p)^2*(1+χ*h^2) := by
  have hp₀ : 0<p := by linarith
  rw [noiseSD,mul_pow,Real.sq_sqrt (usable hχ hχ₁ hh hh' hp hW).le,gain_sq hp₀]
  field_simp; ring
theorem clock_data {χ h p v : ℝ} (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (hp : 10≤p) (hpv : p≤v) (hW : h*(v+2)≤3/2) :
    let t := ouPrecisionClock 0 v p
    let a := exp (-t)
    let b := a*√(clock t)
    0≤t ∧ a*gain v=gain p ∧ 0≤b ∧ b^2=1-a^2 ∧
    (a*noiseSD χ h v)^2+b^2=(noiseSD χ h p)^2 := by
  intro t a b
  have hp₀ : 0<p := by linarith
  have hv₀ : 0<v := by linarith
  have hvg : 0<gain v := gain_pos hv₀
  have hpg : 0<gain p := gain_pos hp₀
  have hTk : t=log (gain v)-log (gain p) := by
    have H := scaled_clock_eq (χ:=0) (h:=h) le_rfl hp (hp.trans hpv)
    simpa only [scaledGain,zero_mul,add_zero,sqrt_one,one_mul,gain] using H.symm
  have hmono : gain p≤gain v := by
    have H := scaled_gain_mono (χ:=0) (h:=h) le_rfl hp hpv
    simpa only [scaledGain,zero_mul,add_zero,sqrt_one,one_mul,gain] using H
  have ht : 0≤t := hTk ▸ sub_nonneg.mpr (Real.log_le_log hpg hmono)
  have ha : a=gain p/gain v := by
    change exp (-t)=_; rw [hTk,neg_sub,exp_sub,exp_log hpg,exp_log hvg]
  have hc : 0≤clock t := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hb : b^2=1-a^2 := by
    change (a*√(clock t))^2=_
    rw [mul_pow,sq_sqrt hc,clock]
    have hh0 : a^2*exp (2*t)=1 := by
      change (exp (-t))^2*exp (2*t)=1
      rw [←Real.exp_nat_mul,←exp_add,show (2:ℕ)*(-t)+2*t=0 by norm_num,exp_zero]
    linarith [show a^2*(exp (2*t)-1)=a^2*exp (2*t)-a^2 by ring]
  have hgain : a*gain v=gain p := by rw [ha,div_mul_cancel₀ _ hvg.ne']
  refine ⟨ht,hgain,mul_nonneg (exp_pos _).le (sqrt_nonneg _),hb,?_⟩
  rw [mul_pow,noise_sq hχ hχ₁ hh hh' (hp.trans hpv) hW,hb,
    noise_sq hχ hχ₁ hh hh' hp ((mul_le_mul_of_nonneg_left (by linarith : p+2≤v+2) hh).trans hW),←hgain]
  ring
variable {A S E : Type*} [MeasurableSpace A] [MeasurableSpace S] [NormedAddCommGroup E]
 [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "γ" => stdGaussian E
/-- For fixed h, the same side and any raw marks are retained together during degradation
from precision v to p. This is an actual joint OU kernel statement, not just an equality of
the unconditioned momentum marginals. -/
theorem joint (μ : Measure A) [SFinite μ] (Y : A→S) (X : A→E) (hY : Measurable Y) (hX : Measurable X)
    {χ h p v : ℝ} (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10)
    (hp : 10≤p) (hpv : p≤v) (hW : h*(v+2)≤3/2) :
    (μ.prod ((stdGaussian E).prod γ)).map (fun z:A×(E×E)=>(Y z.1,
      observedPair (ouPrecisionClock 0 v p) (gain v • X z.1+noiseSD χ h v • z.2.1,z.2.2))) =
    (μ.prod γ).map (fun z:A×E=>(Y z.1,gain p • X z.1+noiseSD χ h p • z.2)) := by
  let t := ouPrecisionClock 0 v p
  let a := exp (-t)
  let b := a*√(clock t)
  obtain ⟨_,hgain,_,_,hvar⟩ := clock_data hχ hχ₁ hh hh' hp hpv hW
  have hpos : 0<noiseSD χ h p := mul_pos (gain_pos (by linarith)) (sqrt_pos.2
    (usable hχ hχ₁ hh hh' hp ((mul_le_mul_of_nonneg_left (by linarith : p+2≤v+2) hh).trans hW)))
  have H := VisitTerminalRetainedNoise.retained μ Y (fun z=>gain p • X z) hY (hX.const_smul _) hpos hvar
  simpa only [observedPair,smul_add,smul_smul,hgain] using H
end
end ColdStartV13.VisitTerminalFixedHClock
#print axioms ColdStartV13.VisitTerminalFixedHClock.joint
