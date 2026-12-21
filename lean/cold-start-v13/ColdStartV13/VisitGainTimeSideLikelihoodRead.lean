import ColdStartV13.VisitGainTimeSideLogRead
import ColdStartV13.VisitRetainedLikelihoodBridge
import ColdStartV13.VisitNativeSideProjectedMark

/-! Identifies the finite-precision canonical conditional likelihood with the actual native raw density on each fixed retained array. This uses the named canonical Haar/disintegration bundle; it does not assert the quantitative mixed price. -/

namespace ColdStartV13.VisitCanonicalRelativeNativeDensity
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitCanonicalObservedSideLaw ColdStartV13.VisitCanonicalSideRowMass ColdStartV13.VisitCanonicalSideConvolution
open ColdStartV13.VisitNativeCanonicalFibre ColdStartV13.VisitNativeSideLogScore
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitComplementDensity
open ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 1100000
variable {d n : ℕ}

theorem ell_times_std (P : Measure (Space d)) [IsProbabilityMeasure P]
    {β : ℝ} (hβ : β^2<1) (z : Space d) :
    stdDensity z*Real.exp (ell P β z)=density (scaledPrior P β) (1-β^2) z := by
  let V := scaledPrior P β
  have hs : Measurable (fun y : Space d=>β • y) := by fun_prop
  let : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hD : 0<density V (1-β^2) z := (gaussian_density_contDiff_pos V (sub_pos.mpr hβ)).2 _
  have hW : 0<prefactor (Space d) 1 := by unfold prefactor; positivity
  have hG : stdDensity z=prefactor (Space d) 1*Real.exp (-‖z‖^2/2) := by
    simp [stdDensity,prefactor]
  rw [hG,ell,Real.exp_add,Real.exp_sub,Real.exp_log hD,Real.exp_log hW]
  rw [show prefactor (Space d) 1*Real.exp (-‖z‖^2/2)*
      (density V (1-β^2) z/prefactor (Space d) 1*Real.exp (‖z‖^2/2)) =
      (prefactor (Space d) 1*(density V (1-β^2) z/prefactor (Space d) 1))*
      (Real.exp (-‖z‖^2/2)*Real.exp (‖z‖^2/2)) by ring]
  rw [←Real.exp_add,show -(‖z‖^2)/2+‖z‖^2/2=0 by ring,Real.exp_zero,mul_one,mul_div_cancel₀ _ hW.ne']

def positionOffset (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ) (M : ℝ) (J : Space d→ℝ) (x : Space d) :=
  Real.log (rowMass j a f x/M)+J x

/-- The exact #89 canonical score likelihood is the same branch-native
fibre likelihood, with its naturally selected beta=1 spare kernel and
position marginal. Its apparent arbitrary conditional version is removed. -/
theorem actual_density_formula (j : Fin n) (a : ArraySpace n d) (f : State d n→ℝ)
    (hf : Continuous f) (hP : ∀x,0<f x) {C b M : ℝ} (hC : 0<C) (hb : 0<b)
    (h : ∀x,f x≤C*Real.exp (-b*‖x‖^2)) (hM : 0<M) {β : ℝ} (hβ : β^2<1)
    (J : Space d→ℝ) (z : Space d×Space d) :
    let Q := (canonicalSpare j f).comap (fun x : Space d=>(x,a)) (measurable_id.prodMk measurable_const)
    let A := positionOffset j a f M J
    Real.exp (-J z.1)*(stdDensity z.2*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      prefactor (Space d) (1-β^2)*heatSide j a f β (1-β^2) z/M := by
  intro Q A
  let : IsMarkovKernel (canonicalSpare j f) := canonicalSpare_markov j f hf.measurable hP hC hb h
  let : IsMarkovKernel Q := by unfold Q; infer_instance
  have hR := rowMass_pos j a f hf hP hC hb h z.1
  have hA : Real.exp (A z.1)=(rowMass j a f z.1/M)*Real.exp (J z.1) := by
    unfold A positionOffset
    rw [Real.exp_add,Real.exp_log (div_pos hR hM)]
  unfold relativeJointLog
  rw [Real.exp_add,hA,show Q z.1=canonicalSpare j f (z.1,a) from rfl]
  rw [show Real.exp (-J z.1)*
      (stdDensity z.2*(rowMass j a f z.1/M*Real.exp (J z.1)*
        Real.exp (ell (canonicalSpare j f (z.1,a)) β z.2))) =
      (Real.exp (-J z.1)*Real.exp (J z.1))*
        (rowMass j a f z.1/M*(stdDensity z.2*Real.exp (ell (canonicalSpare j f (z.1,a)) β z.2))) by ring]
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,
    ell_times_std (canonicalSpare j f (z.1,a)) hβ,
    densityValue j a f hf hP hC hb h z.1 hβ]
  field_simp [hR.ne',hM.ne']
end
end ColdStartV13.VisitCanonicalRelativeNativeDensity
#print axioms ColdStartV13.VisitCanonicalRelativeNativeDensity.actual_density_formula

namespace ColdStartV13.VisitActualSideLikelihoodVersion
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeCanonicalFibre ColdStartV13.VisitCanonicalLatentObservation
open ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitNativeSideCoupling ColdStartV13.VisitNativeSideFibres
open ColdStartV13.VisitNativeSideProjectedMark ColdStartV13.VisitRetainedDensitySplit
open ColdStartV13.VisitNativeSideLogScore ColdStartV13.VisitSideLogDensityIdentification
open ColdStartV13.VisitCanonicalSidePositionKernel ColdStartV13.VisitActualNativeSideHaarConditional
open ColdStartV13.VisitCanonicalRelativeNativeDensity ColdStartV13.VisitCanonicalObservedSideJoint
open ColdStartV13.VisitCanonicalSideConvolution ColdStartV13.VisitCanonicalSideRowMass
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitPositiveNormalizedFibre
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.HeatEquation ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSideGaussianReference (rejoin)
open ColdStartV13.VisitComplementDensity (stdDensity)
noncomputable section
set_option maxHeartbeats 1500000
variable {d n : ℕ}

theorem observe_section {γ : Type*} [MeasurableSpace γ] (K : Kernel (γ×Space d) (Space d)) [IsMarkovKernel K]
    (a : γ) (β : ℝ) :
    (observeKernel K β).comap (Prod.mk a) measurable_prodMk_left =
      observeKernel (K.comap (Prod.mk a) measurable_prodMk_left) β := by
  ext x s hs
  rw [Kernel.comap_apply,observeKernel_apply,observeKernel_apply,Kernel.comap_apply]

/-- For almost every true retained array side, the canonical likelihood
used by the one-observation theorem is pointwise the native conditional
log-ratio. In particular it is not an arbitrary version of a conditional
density used outside its measurable domain. -/
theorem actual (ν : Measure (State d n)) [IsProbabilityMeasure ν] (j : Fin n)
    (f₁ fβ : State d n→ℝ) (hf₁ : Continuous f₁) (hfβ : Continuous fβ)
    (hP₁ : ∀z,0<f₁ z) (hPβ : ∀z,0<fβ z)
    {C₁ Cβ b₁ bβ : ℝ} (hC₁ : 0<C₁) (hCβ : 0<Cβ) (hb₁ : 0<b₁) (hbβ : 0<bβ)
    (h₁ : ∀z,f₁ z≤C₁*Real.exp (-b₁*‖z‖^2)) (hβG : ∀z,fβ z≤Cβ*Real.exp (-bβ*‖z‖^2))
    (hν : ν=(retainedBase j).withDensity (mass volume (spareDensity j f₁))) {β : ℝ} (hβ : β^2<1)
    (hNative : (densityLaw (vol d n) fβ).map (split j)=ν ⊗ₘ observeKernel (canonicalSpare j f₁) β)
    (P : Measure (Space d)) (r : ℝ) (D : ArraySpace n d→L[ℝ]Space d) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst,
      let J := sidePotential P r D a
      let A := positionOffset j a f₁ (sideTotal j a f₁) J
      let Q := (canonicalSpare j f₁).comap (fun x=>(x,a)) (measurable_id.prodMk measurable_const)
      Function.uncurry (relativeJointLog Q A β) =
        conditionalLog P r D j a fβ (sideTotal j a fβ) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let P₁ := canonicalSpare j f₁
  let : IsMarkovKernel P₁ := canonicalSpare_markov j f₁ hf₁.measurable hP₁ hC₁ hb₁ h₁
  let κ := sideSpareKernel P₁
  let : IsMarkovKernel κ := sideSpareKernel_markov P₁
  let : IsMarkovKernel (observeKernel κ β) := observeKernel_markov κ β
  let Kβ := R.condKernel ⊗ₖ observeKernel κ β
  have hKLaw : ((densityLaw (vol d n) fβ).map (split j)).map side=R.fst ⊗ₘ Kβ :=
    (congrArg (Measure.map side) hNative).trans (VisitCanonicalLatentObservation.side ν P₁ β)
  have hX := VisitCanonicalSidePositionKernel.actual ν j f₁ hf₁ hP₁ hC₁ hb₁ h₁ hν
  have hF := VisitActualNativeSideHaarConditional.actual j fβ hfβ hPβ hCβ hbβ hβG R.fst Kβ hKLaw
  filter_upwards [hX,hF] with a hXa hFa
  intro J A Q
  have hM₁ : 0<sideTotal j a f₁ := sideTotal_pos j a f₁ hf₁ hP₁ hC₁ hb₁ h₁
  have hMβ : 0<sideTotal j a fβ := sideTotal_pos j a fβ hfβ hPβ hCβ hbβ hβG
  have he : Kβ a=R.condKernel a ⊗ₘ observeKernel Q β := by
    change (R.condKernel ⊗ₖ observeKernel κ β) a=_
    rw [compProd_section,observe_section]
    rfl
  have hJoint := VisitCanonicalObservedSideJoint.joint j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ hM₁ hβ
  have hNative' : densityLaw (sideHaar d) (fun z=>fβ (rejoin j (a,z))/sideTotal j a fβ) =
      densityLaw (sideHaar d) (fun z=>prefactor (Space d) (1-β^2) * heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) := by
    rw [←hFa,he,hXa]
    exact hJoint
  have hForm (z : Space d×Space d) := actual_density_formula j a f₁ hf₁ hP₁ hC₁ hb₁ h₁ hM₁ hβ J z
  have hC : Continuous (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) := by
    have he : (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      (fun z=>prefactor (Space d) (1-β^2)*heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) :=
      funext (fun z=>(mul_assoc _ _ _).trans (hForm z))
    rw [he]
    exact (continuous_const.mul (continuous_heatSide j a f₁ hf₁ hP₁ hC₁ hb₁ (sub_pos.mpr hβ) h₁ β)).div_const _
  refine identify P (r:=r) D j a fβ hfβ hPβ hMβ (Function.uncurry (relativeJointLog Q A β)) hC ?_
  have he : (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2)) =
      (fun z=>prefactor (Space d) (1-β^2)*heatSide j a f₁ β (1-β^2) z/sideTotal j a f₁) :=
    funext (fun z=>(mul_assoc _ _ _).trans (hForm z))
  change densityLaw (sideHaar d) (fun z=>fβ (rejoin j (a,z))/sideTotal j a fβ) =
    densityLaw (sideHaar d) (fun z : Space d×Space d=>
      (Real.exp (-J z.1)*stdDensity z.2)*Real.exp (relativeJointLog Q A β z.1 z.2))
  exact hNative'.trans ((congrArg (densityLaw (sideHaar d)) he).symm)
end
end ColdStartV13.VisitActualSideLikelihoodVersion
#print axioms ColdStartV13.VisitActualSideLikelihoodVersion.actual
