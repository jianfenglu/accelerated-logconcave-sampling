import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalRatePaid
import ColdStartV13.V0808GainChronologicalActualFTC
import ColdStartV13.V0808GainAllPathReceiver

/-! Exact chronological rate payments in the public FTC representatives.
The only representative changes are on null sets outside the physical
length/angle/precision supports. The two originally clocked bounds
give absolute L¹ on the whole product including the angle variable. -/
namespace ColdStartV13.V0808GainChronologicalFTCPrice
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitActualPathHessianPrice (pathRadius)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitLengthDensity (law hi)
open VisitLengthOmega (omega)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainChronologicalAngle (coefficient)
open V0808GainChronologicalCurvature (scalePath)
open V0808GainChronologicalReceiver (angleLaw)
open V0808GainAllPathReceiver (weightedProfile)
open V0808GainAllChartBook (height)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainChronologicalRatePaid (K Amin Geometry uniformCurvatureCap)
open V0808GainChronologicalPaidError (cost)
open V0808GainAvTail (bill)
open V0808InitialHeldOldFisherCanonical (fisher)
open V0808PaidGainHessian (prior)
open V0808StarCompactGainInputs (allowed)
open V0808UniformGainColumn (scaledReduction)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open HeatTail (heatLaw)
open V0106PrefixReceiver (Hist n theta T)
open private common_budget from ColdStartV13.V0808GainAllPathReceiver
open private observed_cast cast_scale from ColdStartV13.V0808GainChronologicalRatePaid
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "T2" => ℝ×ℝ
local notation "T3" => ℝ×(ℝ×ℝ)

def eta (C : Data d) : ℝ := 2*cost K C*√C.a

theorem angle_support : ∀ᵐ θ ∂angleLaw,θ∈Ioo (0:ℝ) 1 := by
  unfold angleLaw
  rw [←MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioo

private theorem length_alias (C : Data d) (r : Path C) (hist : Hist) (step : ℕ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
    let κ := oldLikelihood C (n C) (theta C) hist step
    let a := (pathRadius (C.w r.start r.clock r.row).d)^2
    let D := (lift (d:=d) c).adjoint
    V0808GainChronologicalRatePaid.lengthRate C r hist step E c =ᵐ[
      (survivalMeasure d (step+1)).prod (bracketMeasure C.L)]
      V0808GainChronologicalActualFTC.lengthRate Λ ζ E κ (prior C) a D := by
  intro Λ ζ κ a D
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let μ := survivalMeasure d (step+1)
  let ρ := bracketMeasure C.L
  let : IsFiniteMeasure μ := ⟨(survivalMeasure_mass_le_one d (step+1)).trans_lt (by norm_num)⟩
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  have hs : ∀ᵐ s ∂μ,s∈Ioo (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hS : ∀ᵐ z : T2 ∂μ.prod ρ,z.1∈Ioo (0:ℝ) (1/16) := Measure.quasiMeasurePreserving_fst.ae hs
  have hP : ∀ᵐ z : T2 ∂μ.prod ρ,10≤z.2 := Measure.quasiMeasurePreserving_snd.ae
    ((VisitCoefficientOmegaResidual.supportP C).mono (fun _ h=>h.1.le))
  filter_upwards [hS,hP] with z hz hp
  rw [V0808GainChronologicalActualFTC.length_on Λ ζ E κ (prior C) a D hz hp,
    observed_cast C Λ r.red z.1 z.2 E]
  rfl

private theorem angle_alias (C : Data d) (r : Path C) (hist : Hist) (step : ℕ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) {ϑ : ℝ} (hϑ : ϑ∈Ioo (0:ℝ) 1) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
    let κ := oldLikelihood C (n C) (theta C) hist step
    let a := (pathRadius (C.w r.start r.clock r.row).d)^2
    let D := (lift (d:=d) c).adjoint
    V0808GainChronologicalRatePaid.angleRate C r hist step E c ϑ =ᵐ[
      (law d (step+1)).prod (bracketMeasure C.L)]
      (fun z=>V0808GainChronologicalActualFTC.angleRate Λ ζ E κ (prior C) a D (ϑ,z)) := by
  intro Λ ζ κ a D
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let μ := law d (step+1)
  let ρ := bracketMeasure C.L
  let : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  have hs : ∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16) := VisitPathLengthFTC.support d (step+1)
  have hS : ∀ᵐ z : T2 ∂μ.prod ρ,z.1∈Icc (0:ℝ) (1/16) := Measure.quasiMeasurePreserving_fst.ae hs
  have hP : ∀ᵐ z : T2 ∂μ.prod ρ,10≤z.2 := Measure.quasiMeasurePreserving_snd.ae
    ((VisitCoefficientOmegaResidual.supportP C).mono (fun _ h=>h.1.le))
  let ζ' := scaledReduction r.red (allowed ϑ)
  have hC : (height C ▸ ζ' : Reduction C.p (n C+1))=scaledReduction ζ (allowed ϑ) :=
    cast_scale (height C) r.red (allowed ϑ)
  filter_upwards [hS,hP] with z hz hp
  rw [V0808GainChronologicalActualFTC.angle_on Λ ζ E κ (prior C) a D hz hp hϑ,←hC,
    observed_cast C Λ ζ' z.1 z.2 E]
  rfl

theorem actual (C : Data d) (hA : Amin≤C.A) (hd : 0<d)
    (r : Path C) (hStar : r.row≠some none) (hτ : 0<t₀ C r)
    (hist : Hist) (step : ℕ)
    (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) (g : Geometry C r E c) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ω := survivalMeasure d (step+1)
    let μ := law d (step+1)
    let ρ := bracketMeasure C.L
    let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
    let κ := oldLikelihood C (n C) (theta C) hist step
    let a := (pathRadius (C.w r.start r.clock r.row).d)^2
    let D := (lift (d:=d) c).adjoint
    let Rₛ := V0808GainChronologicalActualFTC.lengthRate Λ ζ E κ (prior C) a D
    let Rζ := V0808GainChronologicalActualFTC.angleRate Λ ζ E κ (prior C) a D
    Measurable Rζ →
    Integrable (weightedProfile C (step+1) Λ r) angleLaw →
    ∃ Eₛ Eζ : ℝ→ℝ, Integrable Rₛ (ω.prod ρ) ∧ Integrable Rζ (angleLaw.prod (μ.prod ρ)) ∧
      Integrable Eₛ ω ∧ Integrable Eζ angleLaw ∧
      (∀ᵐ s ∂ω,(∫p,Rₛ (s,p) ∂ρ)=(t₀ C r+coefficient C r)*Kpath C Λ r s+Eₛ s) ∧
      (∀ᵐ ϑ ∂angleLaw,(∫s,∫p,Rζ (ϑ,(s,p)) ∂ρ ∂μ)=
        coefficient C r*weightedProfile C (step+1) Λ r ϑ+Eζ ϑ) ∧
      (∀ᵐ ϑ ∂angleLaw,|t₀ C r*Eζ ϑ|+|t₀ C r*omega d (step+1) Eₛ|≤eta C*T C hist (step+1)) := by
  intro Λ ω μ ρ ζ κ a D Rₛ Rζ mRζ iθ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : IsProbabilityMeasure (prior C) := V0808PaidGainHessian.prior_probability C
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let : IsProbabilityMeasure μ := by unfold μ;infer_instance
  let : SFinite ρ := by unfold ρ bracketMeasure;infer_instance
  let : IsFiniteMeasure ω := ⟨(survivalMeasure_mass_le_one d (step+1)).trans_lt (by norm_num)⟩
  let I := fisher C (n C) (theta C) hist step
  let B := (bill C step Λ ν I).toReal
  let P := cost K C*√C.a*B
  let δ := coefficient C r
  have hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤ := (common_budget C hist step).1
  obtain ⟨Eₛ,iRawₛ,iEₛ,hRawₛ,hAng⟩ := V0808GainChronologicalRatePaid.paired C hA hd r hStar hτ hist step
    ν E c g hKL
  have hEqₛ := length_alias C r hist step E c
  have iRₛ : Integrable Rₛ (ω.prod ρ) := iRawₛ.congr hEqₛ
  have hS : ∀ᵐ s ∂ω,(∫p,Rₛ (s,p) ∂ρ)=(t₀ C r+δ)*Kpath C Λ r s+Eₛ s := by
    filter_upwards [Measure.ae_ae_of_ae_prod hEqₛ,hRawₛ] with s hEq hL
    rw [←integral_congr_ae hEq]
    exact hL
  have hJoint : ∀ᵐ ϑ ∂angleLaw,Integrable (fun z=>Rζ (ϑ,z)) (μ.prod ρ) ∧
      (∫z,|Rζ (ϑ,z)| ∂μ.prod ρ)≤P/(t₀ C r)+|δ| * uniformCurvatureCap C Λ ν := by
    filter_upwards [angle_support] with ϑ hϑ
    obtain ⟨_,iR,_,_,_,hAbs⟩ := hAng ϑ hϑ
    have hEq := angle_alias C r hist step E c hϑ
    exact ⟨iR.congr hEq,(integral_congr_ae (hEq.mono (fun z hz=>congrArg abs hz))).symm.trans_le hAbs⟩
  obtain ⟨iRζ,_⟩ := V0808GainChronologicalMeanRateBorel.paidAngle (μ.prod ρ) Rζ mRζ _ hJoint
  let H := fun θ=>∫z,Rζ (θ,z) ∂μ.prod ρ
  let Eζ := fun θ=>H θ-δ*weightedProfile C (step+1) Λ r θ
  have iEζ : Integrable Eζ angleLaw := iRζ.integral_prod_left.sub (iθ.const_mul δ)
  have hB : B=T C hist (step+1) := by
    unfold B
    rw [show bill C step Λ ν I=bill C (step+1) Λ ν I from by
      unfold bill
      rw [V0903QuantitativeClockIndex.maximum C step (step+1) Λ]]
    exact (common_budget C hist step).2.2.2.1
  have hPaired : ∀ᵐ ϑ ∂angleLaw,
      (∫s,∫p,Rζ (ϑ,(s,p)) ∂ρ ∂μ)=δ*weightedProfile C (step+1) Λ r ϑ+Eζ ϑ ∧
      |t₀ C r*Eζ ϑ|+|t₀ C r*omega d (step+1) Eₛ|≤eta C*T C hist (step+1) := by
    filter_upwards [angle_support] with ϑ hϑ
    obtain ⟨Eθ,iRaw,iE,hRaw,hPay,_⟩ := hAng ϑ hϑ
    have hEq := angle_alias C r hist step E c hϑ
    have iR : Integrable (fun z=>Rζ (ϑ,z)) (μ.prod ρ) := iRaw.congr hEq
    have hSplit : ∀ᵐ s ∂μ,(∫p,Rζ (ϑ,(s,p)) ∂ρ)=s*δ*Kpath C Λ (scalePath C r ϑ) s+Eθ s := by
      filter_upwards [Measure.ae_ae_of_ae_prod hEq,hRaw] with s hs hRaw
      rw [←integral_congr_ae hs]
      exact hRaw
    have iLead : Integrable (fun s=>s*δ*Kpath C Λ (scalePath C r ϑ) s) μ :=
      (iR.integral_prod_left.sub iE).congr (hSplit.mono (fun s hs=>by
        change (∫p,Rζ (ϑ,(s,p)) ∂ρ)-Eθ s=_
        rw [hs,add_sub_cancel_right]))
    have hH : H ϑ=δ*weightedProfile C (step+1) Λ r ϑ+∫s,Eθ s ∂μ := by
      unfold H
      rw [integral_prod _ iR,integral_congr_ae hSplit,integral_add iLead iE]
      congr 1
      unfold weightedProfile
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun _=>by ring)
    have hE : Eζ ϑ=∫s,Eθ s ∂μ := by
      unfold Eζ
      rw [hH,add_sub_cancel_left]
    refine ⟨?_,?_⟩
    · rw [←integral_prod _ iR]
      change H ϑ=_
      rw [hH,hE]
    · rw [hE]
      have hCost : 2*P=eta C*T C hist (step+1) := by
        unfold P eta
        rw [hB]
        ring
      exact hPay.trans_eq hCost
  exact ⟨Eₛ,Eζ,iRₛ,iRζ,iEₛ,iEζ,hS,hPaired.mono (fun _ h=>h.1),hPaired.mono (fun _ h=>h.2)⟩

end
end ColdStartV13.V0808GainChronologicalFTCPrice
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFTCPrice.actual
