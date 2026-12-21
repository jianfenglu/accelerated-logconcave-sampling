import ColdStartV13.VisitGainTimeSideLikelihoodRead
import ColdStartV13.VisitGainTimeSideSupport
import ColdStartV13.VisitGainTimeContinuousSideMass

/-! Native side likelihood equality on the whole actual erased subspace.
Since this set is independent of precision, no choice of a common
version of a disintegrated kernel is imposed as an additional premise. -/
namespace ColdStartV13.VisitGainTimeEverySideLikelihood
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitRetainedDensitySplit ColdStartV13.VisitNativeFibreMass
open ColdStartV13.VisitNativeCanonicalFibre ColdStartV13.VisitCanonicalLatentObservation
open ColdStartV13.VisitActualRetainedSource (split)
open ColdStartV13.VisitNativeSideFibres (retainedSwap)
open ColdStartV13.VisitNativeSideLogScore (sidePotential conditionalLog)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitCanonicalRelativeNativeDensity (positionOffset actual_density_formula)
open ColdStartV13.VisitCanonicalSideConvolution (heatSide)
open ColdStartV13.VisitActualNativeSideHaarConditional (sideTotal sideTotal_pos)
open ColdStartV13.VisitSideGaussianReference (rejoin)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitRetainedGaussianSplit (filled_cont)
open ColdStartV13.VisitPositiveNormalizedFibre (mass)
open ColdStartV13.HeatEquation (prefactor)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}

theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n)
    (f₁ fβ : State d n→ℝ) (hf₁ : Continuous f₁) (hfβ : Continuous fβ)
    (hP₁ : ∀z,0<f₁ z) (hPβ : ∀z,0<fβ z)
    {C₁ Cβ b₁ bβ : ℝ} (hC₁ : 0<C₁) (hCβ : 0<Cβ) (hb₁ : 0<b₁) (hbβ : 0<bβ)
    (h₁ : ∀z,f₁ z≤C₁*Real.exp (-b₁*‖z‖^2)) (hβG : ∀z,fβ z≤Cβ*Real.exp (-bβ*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁))) {β : ℝ} (hβ : β^2<1)
    (hNative : (densityLaw (vol d n) fβ).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) β)
    (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d) :
    ∀ a, readBlock j a=0 →
      let J := sidePotential P r D a
      let A := positionOffset j a f₁ (sideTotal j a f₁) J
      let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
      Function.uncurry (relativeJointLog Q A β) =
        conditionalLog P r D j a fβ (sideTotal j a fβ) := by
  have hi := VisitActualSideLikelihoodVersion.actual ν j f₁ fβ hf₁ hfβ hP₁ hPβ
    hC₁ hCβ hb₁ hbβ h₁ hβG hν hβ hNative P r D
  let κ := prefactor (Space d) (1-β^2)
  let m := fun a=>sideTotal j a f₁
  let mβ := fun a=>sideTotal j a fβ
  have hm (a : ArraySpace n d) : 0<m a := sideTotal_pos j a f₁ hf₁ hP₁ hC₁ hb₁ h₁
  have hmβ (a : ArraySpace n d) : 0<mβ a := sideTotal_pos j a fβ hfβ hPβ hCβ hbβ hβG
  have hh (z : Space d×Space d) :
      ∀ᵐ a ∂(retainedSwap ν).fst,
        κ*heatSide j a f₁ β (1-β^2) z/m a=fβ (rejoin j (a,z))/mβ a := by
    filter_upwards [hi] with a ha
    let J := sidePotential P r D a
    let A := positionOffset j a f₁ (sideTotal j a f₁) J
    let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
    let c := Real.exp (-J z.1)*stdDensity z.2
    have hc : 0<c := mul_pos (Real.exp_pos _) (stdDensity_pos _)
    have he := congrFun ha z
    change relativeJointLog Q A β z.1 z.2=Real.log ((fβ (rejoin j (a,z))/mβ a)/c) at he
    have hD := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ (hm a) hβ J z
    change Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      κ*heatSide j a f₁ β (1-β^2) z/m a at hD
    rw [←mul_assoc,he,Real.exp_log (div_pos (div_pos (hPβ _) (hmβ a)) hc)] at hD
    change c*(fβ (rejoin j (a,z))/mβ a/c)=_ at hD
    rw [mul_div_cancel₀ _ hc.ne'] at hD
    exact hD.symm
  intro a ha J A Q
  funext z
  have hL : Continuous (fun a=>κ*heatSide j a f₁ β (1-β^2) z/m a) :=
    (continuous_const.mul (VisitGainTimeContinuousSideMass.heat j f₁ z hf₁ hP₁ hC₁ hb₁ (sub_pos.mpr hβ) h₁)).div
      (VisitGainTimeContinuousSideMass.mass j f₁ hf₁ hP₁ hC₁ hb₁ h₁) (fun a=>(hm a).ne')
  have hR : Continuous (fun a=>fβ (rejoin j (a,z))/mβ a) := by
    have hArgs : Continuous (fun a : ArraySpace n d=>((z.1,a),z.2)) :=
      (continuous_const.prodMk continuous_id).prodMk continuous_const
    have hR : Continuous (fun a=>rejoin j (a,z)) := (filled_cont j).comp hArgs
    exact (hfβ.comp hR).div (VisitGainTimeContinuousSideMass.mass j fβ hfβ hPβ hCβ hbβ hβG)
      (fun a=>(hmβ a).ne')
  have hEq := VisitGainTimeSideSupport.actual j f₁ hf₁.measurable hP₁ ν hν _ _ hL hR (hh z) a ha
  have he := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ (hm a) hβ J z
  let c := Real.exp (-J z.1)*stdDensity z.2
  have hc : 0<c := mul_pos (Real.exp_pos _) (stdDensity_pos _)
  change Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
    κ*heatSide j a f₁ β (1-β^2) z/m a at he
  rw [←mul_assoc,hEq] at he
  change c*Real.exp (relativeJointLog Q A β z.1 z.2)=fβ (rejoin j (a,z))/mβ a at he
  change relativeJointLog Q A β z.1 z.2=Real.log ((fβ (rejoin j (a,z))/mβ a)/c)
  rw [←he,mul_div_cancel_left₀ _ hc.ne',Real.log_exp]

#print axioms actual
end
end ColdStartV13.VisitGainTimeEverySideLikelihood
