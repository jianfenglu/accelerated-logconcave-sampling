import ColdStartV13.V0808GainAllPathReceiver
import ColdStartV13.V0808GainChronologicalPrimitiveSplice
import ColdStartV13.StandardAxiomAudit

/-! The exact pre-precision paid rates feed the chronological hGain
receiver. Signed averaging is carried out first. The two freshness
terms and the paired Ω/Av error are charged only once. -/
namespace ColdStartV13.V0808GainAllPathFromRates
open Set Filter MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space)
open ClockScheduledHstarPrice (Data)
open V0808GainMaximumReadback (Path t₀ Kpath)
open V0808GainChronologicalAngle (coefficient)
open V0808GainChronologicalReceiver (angleLaw angleProfile)
open V0808GainAllPathReceiver (NativePrimitives weightedProfile weightedAngle)
open V0808GainChronologicalPrimitiveSplice (splitLength angular removeLeading)
open V0808GainChronologicalCurvature (finite_curvature)
open V0808TimeOriginalPrefix (F C₀)
open V0808MixedT4WeightedQ (canonical)
open V0808OldPositionFisher (prior)
open V0106PrefixReceiver (Hist n theta T)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitLengthDensity (law hi)
open VisitLengthOmega (omega)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open HeatTail (heatLaw)
open private common_budget from ColdStartV13.V0808GainAllPathReceiver
open scoped Interval
noncomputable section

private theorem average_pair (τ B W : ℝ) (E : ℝ→ℝ)
    (iE : Integrable E angleLaw) (h : ∀ᵐ θ ∂angleLaw,|τ*E θ|+W≤B) :
    |τ*(∫θ,E θ ∂angleLaw)|+W≤B := by
  have iAbs : Integrable (fun θ=>|τ*E θ|) angleLaw := (iE.const_mul τ).abs
  have hb : (∫θ,|τ*E θ|+W ∂angleLaw)≤∫θ,B ∂angleLaw :=
    integral_mono_ae (iAbs.add (integrable_const W)) (integrable_const B) h
  simp only [integral_add iAbs (integrable_const W),integral_const,probReal_univ,one_smul] at hb
  have hL : |τ*(∫θ,E θ ∂angleLaw)|≤∫θ,|τ*E θ| ∂angleLaw :=
    (congrArg abs (integral_const_mul (μ:=angleLaw) τ E)).symm.le.trans
      abs_integral_le_integral_abs
  exact (add_le_add hL le_rfl).trans hb

set_option maxHeartbeats 1700000 in
/-- Join the physical per-precision length and angular FTCs, their named
original signed error bills, the actual zero-length endpoint, and the
actual zero-reduction root comparison. This yields the exact scalar
primitives independent of any final gain estimate. -/
theorem actual {d : ℕ} (C : Data d) (hist : Hist) (step : ℕ) (r : Path C)
    (J Rₛ Δ : ℝ×ℝ→ℝ) (Rζ : ℝ×(ℝ×ℝ)→ℝ)
    (Eₛ Eζ freshAt : ℝ→ℝ) (ηRate ηFresh ηZero : ℝ) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let D := canonical C (n C) hist step 0 0 0
    let μ := law d (step+1)
    let ω := survivalMeasure d (step+1)
    let ρ := bracketMeasure C.L
    let τ := t₀ C r
    let δ := coefficient C r
    let K := Kpath C Λ r
    let B := T C hist (step+1)
    Measurable J → Measurable Rₛ →
    Integrable (fun p=>J (0,p)) ρ →
    Integrable Rₛ (ω.prod ρ) → Integrable Rζ (angleLaw.prod (μ.prod ρ)) →
    (∀ᵐ p ∂ρ,∀s∈Icc (0:ℝ) hi,
      IntervalIntegrable (fun u=>Rₛ (u,p)) volume 0 s ∧ J (s,p)-J (0,p)=∫u in (0:ℝ)..s,Rₛ (u,p)) →
    (∀ᵐ z ∂μ.prod ρ,Δ z=∫θ,Rζ (θ,z) ∂angleLaw) →
    Integrable Eₛ ω → Integrable Eζ angleLaw → Integrable freshAt μ →
    Integrable (angleProfile C (step+1) Λ r) angleLaw →
    Integrable (weightedProfile C (step+1) Λ r) angleLaw →
    (∀ᵐ s ∂ω,(∫p,Rₛ (s,p) ∂ρ)=(τ+δ)*K s+Eₛ s) →
    (∀ᵐ θ ∂angleLaw,(∫s,∫p,Rζ (θ,(s,p)) ∂ρ ∂μ)=δ*weightedProfile C (step+1) Λ r θ+Eζ θ) →
    (∀ᵐ s ∂μ,(∫p,J (s,p) ∂ρ)-F D τ s=(∫p,Δ (s,p) ∂ρ)+freshAt s) →
    (∀ᵐ θ ∂angleLaw,|τ*Eζ θ|+|τ*omega d (step+1) Eₛ|≤ηRate*B) →
    |τ*(∫s,freshAt s ∂μ)|≤ηFresh*B →
    |τ*((∫p,J (0,p) ∂ρ)-C₀ D)|≤ηZero*B →
    NativePrimitives C hist step r (ηRate+ηFresh+ηZero) := by
  intro Λ D μ ω ρ τ δ K B mJ mR i0 iR iRθ hFTC hAng iEₛ iEζ iFresh iθ iθw hSplit hSplitθ hRejoin
    hPaid hFresh hZero
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let : SFinite ρ := by dsimp only [ρ,bracketMeasure]; infer_instance
  let : IsFiniteMeasure ω :=
    ⟨(survivalMeasure_mass_le_one d (step+1)).trans_lt (by norm_num)⟩
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  have hKL := (common_budget C hist step).1
  have iK : Integrable K ω := (finite_curvature C Λ ν hKL r ω).2
  obtain ⟨iJ,hL⟩ := splitLength d (step+1) ρ J Rₛ mJ mR i0 iR hFTC K Eₛ (τ+δ) iK iEₛ hSplit
  obtain ⟨iΔ,_⟩ := angular d (step+1) ρ Δ Rζ iRθ hAng
  let pair := fun s=>∫p,J (s,p) ∂ρ
  let angErr := ∫θ,Eζ θ ∂angleLaw
  let fresh := ∫s,freshAt s ∂μ
  let A := fun s=>∫p,Δ (s,p) ∂ρ
  have iA : Integrable A μ := iΔ.integral_prod_left
  have iCanon : Integrable (F D τ) μ := by
    apply (iJ.sub (iA.add iFresh)).congr
    exact hRejoin.mono (fun s h=>by
      change pair s-F D τ s=A s+freshAt s at h
      change pair s-(A s+freshAt s)=F D τ s
      linarith only [h])
  have hAngMean := removeLeading d (step+1) ρ Δ Rζ iRθ hAng
    (fun θ=>δ*weightedProfile C (step+1) Λ r θ) Eζ (iθw.const_mul δ) iEζ hSplitθ
  have hAnglePaid : (∫s,A s ∂μ)=weightedAngle C (step+1) Λ r+angErr := by
    exact hAngMean.trans (congrArg (fun z=>z+angErr)
      (integral_const_mul (μ:=angleLaw) δ (weightedProfile C (step+1) Λ r)))
  have hAv : (∫s,pair s-F D τ s ∂μ)=weightedAngle C (step+1) Λ r+angErr+fresh := by
    calc
      _ = ∫s,A s+freshAt s ∂μ := integral_congr_ae hRejoin
      _ = (∫s,A s ∂μ)+fresh := integral_add iA iFresh
      _ = _ := congrArg (fun z=>z+fresh) hAnglePaid
  have hMain := average_pair τ (ηRate*B) (|τ*omega d (step+1) Eₛ|) Eζ iEζ hPaid
  have hTot : |τ*angErr|+|τ*fresh|+|τ*omega d (step+1) Eₛ|+|τ*(pair 0-C₀ D)|≤
      (ηRate+ηFresh+ηZero)*B := by
    linarith only [hMain,hFresh,hZero]
  exact ⟨pair,Eₛ,angErr,fresh,iJ,iCanon,iθ,iθw,hL,hAv,hTot⟩

end
end ColdStartV13.V0808GainAllPathFromRates
#assert_standard_axioms ColdStartV13.V0808GainAllPathFromRates.actual
#print axioms ColdStartV13.V0808GainAllPathFromRates.actual
