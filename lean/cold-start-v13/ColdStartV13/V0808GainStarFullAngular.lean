import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarHeightCast
import ColdStartV13.V0808GainStarEndpointPrice
import ColdStartV13.V0808GainStarNormalBills
import ColdStartV13.V0808GainTableMaximumFinite
import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.V0808GainStarAngularOuter
import ColdStartV13.V0808GainStarWindowData
import ColdStartV13.V0808GainStarHeldWitness
import ColdStartV13.V0808GainAvTail
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.VisitPostChartClockRank
import ColdStartV13.VisitMixedBracketTail
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitTerminalRoughLagPolynomial

/-! Native terminal full-tree angular elimination, with the independent normal bills as its only quantitative provider. -/
namespace ColdStartV13.V0808GainStarFullAngular
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open V0808UniformGainColumn (scaledReduction)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808StarCompactGainInputs (allowed allowed_eq)
open V0808StarCompactGainRateBorel (domain)
open V0808PaidGainHessian (prior)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonPhysicalDraws (frozenImpulse)
open ComparisonMomentStep (beforeNoiseLaw)
open V0808CanonicalOldLikelihood (canonical)
open VisitGeneralMixedNormalize (price)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open V0808OldPositionFisher (potential)
open HeatTail (heatLaw)
open HeatEndpoint (isProbabilityMeasure_heatLaw)
open VisitTerminalNativeTail (Kex)
open V0808GainIntegratedSignedOuter (WindowData)
open VisitMatrixEntropyEndpoints (dimension)
open private geom from ColdStartV13.V0808GainStarHeldWitness
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "r" => (1-(1/2:ℝ)^2)
local notation "T" => ℝ×ℝ

open V0808StarCompactGainDerivative (expected signedRate)
open OuterTableColumns (bracketMeasure)
open VisitLengthDensity (law)
open ClockSurvivalTablePrice (survivalMeasure)
open V0808GainStarNormalBills (pf pg PF PG)

set_option maxHeartbeats 2000000 in
/-- This receiver has no premise on the angular signed derivative,
the endpoint difference, its Fubini, or its terminal precision tail.
Only the four explicitly identified normal square banks are supplied. -/
theorem actual :
    ∃ K Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p (h+1))
      (_hd : 0<dimension (Fin d)) (_hdL : Real.log (dimension (Fin d))≤(C.L:ℝ))
      (μ : Measure ℝ) [SFinite μ],μ univ≤1 →
    (μ=survivalMeasure d step ∨ μ=law d step) →
    (∀ᵐ s ∂μ,s∈Icc (0:ℝ) (1/16)) →
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ hist (step+1)
    letI := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
    let ℓ := length (hist step).1 (hist step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ hist step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (hist step).1 (hist step).2)
    let k := canonical P ℓ ξ
    let ν := heatLaw (prior C) 1
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (potential C) (step+1) (pastLengths (step+1) hist))
    let J := Kex Λ ν
    let _ε := (2:ℝ)^(-4*(C.L:ℝ))
    let ρ := bracketMeasure C.L
    let M := (C.maximum step Λ).toReal
    let T₀ := M+I.toReal+ξ*J.toReal+(Precision.ε₀ C.A C.k)^2
    let Cw := (10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ)
    let B := (Cw*Real.exp 3*√(pf C+1)*√(pg C+1))*√C.a*T₀
    let e := fun q : T=>expected Λ ζ q.1 q.2 E (k q.2) (prior C) r (lift c).adjoint
    let Δ := fun q=>e q 1-e q 0
    Integrable Δ (μ.prod ρ) ∧ (∫q,|Δ q| ∂μ.prod ρ)≤B ∧ (∫s,|∫p,Δ (s,p) ∂ρ| ∂μ)≤B := by
  obtain ⟨K,Amin,hWin⟩ := V0808GainStarWindowData.actual
  obtain ⟨AN,hNormal⟩ := V0808GainStarNormalBills.actual
  refine ⟨K,max Amin AN,?_⟩
  intro d C hA h H E c hStar hist step ζ hd hdL μ hμInst hμ hμChoice hSupp
    ξ Λ ℓ P k ν I J ε ρ M T₀ Cw B e Δ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ hist (step+1)).1
  let : IsProbabilityMeasure ρ := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw (prior C) 1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hKL := V0808GainOldEntropy.actual C.frame h hξ hist step (prior C)
  have nξ : 0≤ξ := hξ.le
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hPF : 0≤pf C := ENNReal.toReal_nonneg
  have hPG : 0≤pg C := ENNReal.toReal_nonneg
  have nT : 0≤T₀ := by unfold T₀; positivity
  let TT := V0808GainAvTail.bill C step Λ ν I
  have maxFin : C.maximum step Λ≠⊤ := V0808GainTableMaximumFinite.fin C step Λ ν hKL
  have miFin : C.maximum step Λ+I≠⊤ := ENNReal.add_ne_top.mpr ⟨maxFin,ENNReal.ofReal_ne_top⟩
  have xFin : ENNReal.ofReal ξ*J≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have mxFin : C.maximum step Λ+I+ENNReal.ofReal ξ*J≠⊤ := ENNReal.add_ne_top.mpr ⟨miFin,xFin⟩
  have epsFin : ENNReal.ofReal (Precision.ε₀ C.A C.k)^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have epsPos : 0≤Precision.ε₀ C.A C.k := (Precision.ε₀_pos (by have := C.k16; omega)).le
  have ttFin : TT≠⊤ := ENNReal.add_ne_top.mpr ⟨mxFin,epsFin⟩
  have ttReal : TT.toReal=T₀ := by
    change (C.maximum step Λ+I+ENNReal.ofReal ξ*J+ENNReal.ofReal (Precision.ε₀ C.A C.k)^2).toReal=T₀
    rw [ENNReal.toReal_add mxFin epsFin,ENNReal.toReal_add miFin xFin,
      ENNReal.toReal_add maxFin ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal nξ,ENNReal.toReal_ofReal epsPos]
  have nCw : 0≤Cw := by
    unfold Cw price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    positivity
  have nB : 0≤B := by unfold B; positivity
  obtain ⟨_,_,_,hX,_,_⟩ := geom C H E c hStar
  apply V0808GainStarAngularOuter.actual C H E c hStar hX hist step ζ μ hSupp nB
  intro t ht
  let θ : Ioo (0:ℝ) 1 := ⟨t,ht⟩
  let u := allowed θ
  let ζθ : Reduction C.p C.H := H.symm ▸ scaledReduction ζ u
  let Γ := fun s p=>observed Λ ζθ s p H E
  obtain ⟨Z,F,D,R,W,mZ,mF,mD,mR,mW,hZ,hRead,hWindow⟩ :=
    hWin C ((le_max_left _ _).trans hA) H E c hStar hist step ζ θ hd hdL
  let G := fun q=>4*(I+D q)+2*R q+W q+ENNReal.ofReal ε
  have mG : Measurable G :=
    (((measurable_const.mul (measurable_const.add mD)).add
      (measurable_const.mul mR)).add mW).add measurable_const
  have hBreal : (ENNReal.ofReal (C.q⁻¹^660)*(1+I+J)).toReal=C.q⁻¹^660*(1+I.toReal+J.toReal) := by
    have nQ : 0≤C.q⁻¹ := (by norm_num : (0:ℝ)≤2).trans (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
    have hFi : I≠⊤ := ENNReal.ofReal_ne_top
    have hJ : J≠⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨by norm_num,hFi⟩) hJ,
      ENNReal.toReal_add (by norm_num) hFi,ENNReal.toReal_one,ENNReal.toReal_ofReal (pow_nonneg nQ _)]
  have hW : ∀ᵐ s ∂μ,WindowData C.L Cw Z (fun q=>(F q).toReal) (fun q=>(G q).toReal)
      (fun _=>C.q⁻¹^660*(1+I.toReal+J.toReal)) (fun _=>C.q⁻¹^660*(1+I.toReal+J.toReal)) s := by
    filter_upwards [hSupp] with s hs
    have h := (hWindow s hs).2
    rw [hBreal] at h
    exact h
  have hPaid := hNormal C ((le_max_right _ _).trans hA) H E c hStar hξ hist step ζ u
    F D R W mD mR mW hRead
  have hNF : (∫⁻s,∫⁻p,F (s,p) ∂ρ ∂μ)≤PF C*ENNReal.ofReal C.a*TT := by
    rcases hμChoice with he|he
    · rw [he]; exact hPaid.1.1
    · rw [he]; exact hPaid.2.1
  have hNG : (∫⁻s,∫⁻p,G (s,p) ∂ρ ∂μ)≤PG C*TT := by
    rcases hμChoice with he|he
    · rw [he]; exact hPaid.1.2
    · rw [he]; exact hPaid.2.2
  have hPFtop : PF C*ENNReal.ofReal C.a*TT≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (V0808GainStarNormalBills.PF_finite C) ENNReal.ofReal_ne_top) ttFin
  have hPGtop : PG C*TT≠⊤ := ENNReal.mul_ne_top (V0808GainStarNormalBills.PG_finite C) ttFin
  have eF : PF C*ENNReal.ofReal C.a*TT=ENNReal.ofReal ((C.a*pf C)*T₀) := by
    nth_rewrite 1 [←ENNReal.ofReal_toReal hPFtop]
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal C.pars.1.le,ttReal]
    unfold pf
    rw [mul_comm (PF C).toReal C.a]
  have eG : PG C*TT=ENNReal.ofReal (pg C*T₀) := by
    nth_rewrite 1 [←ENNReal.ofReal_toReal hPGtop]
    rw [ENNReal.toReal_mul,ttReal]
    rfl
  obtain ⟨hiZ,hzPay⟩ := V0808GainStarEndpointPrice.apply_bills C K μ hμ Z mZ F G mF mG
    M I.toReal J.toReal (pf C) (pg C) hM ENNReal.toReal_nonneg ENNReal.toReal_nonneg hPF hPG
    (hNF.trans_eq eF) (hNG.trans_eq eG) hW
  let rateTape := fun w : ℝ×T=>∫y,signedRate ζ w.2.1 w.2.2 w.1 E (k w.2.2)
      (prior C) r (lift c).adjoint y
      ∂observed Λ (scaledReduction ζ (allowed w.1)) w.2.1 w.2.2 rfl E
  have hS : Z=ᵐ[μ.prod ρ] (fun q=>domain.indicator rateTape (t,q)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ρ)).ae hSupp,
      (Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ρ)).ae (VisitCoefficientOmegaResidual.supportP C)] with q hs hp
    rw [Set.indicator_of_mem (show (t,q)∈domain from ⟨ht,hs,hp.1.le⟩) rateTape,hZ q hs hp.1.le]
    have hΓ : Γ q.1 q.2=observed Λ (scaledReduction ζ (allowed t)) q.1 q.2 rfl E := by
      exact V0808GainStarHeightCast.observed_eq H Λ (scaledReduction ζ (allowed t)) q.1 q.2 E
    exact congrArg (fun m : Measure (State d (VisitStackAuxiliaryFullLabels.M C.p h)) =>
      ∫y,signedRate ζ q.1 q.2 t E (k q.2) (prior C) r (lift c).adjoint y ∂m) hΓ
  refine ⟨hiZ.congr hS,?_⟩
  rw [←integral_congr_ae (hS.mono (fun q hq=>congrArg abs hq))]
  exact hzPay

end
end ColdStartV13.V0808GainStarFullAngular
#assert_standard_axioms ColdStartV13.V0808GainStarFullAngular.actual
