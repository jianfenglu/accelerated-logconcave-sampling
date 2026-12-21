import ColdStartV13.V0808TimeOriginalMixedWindow
import ColdStartV13.V0808TimeOriginalPriceScalars

/-! Original V08.08 time endpoint. The derivative and subtracted leading
cost are the literal root-only ones on the actual sampled law. The
three exact averages are combined only after the signed and absolute
precisions have each passed their own integrability check. -/
namespace ColdStartV13.V0808TimeOriginalEnd
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw_hasMoment)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.V0808OldPositionFisher (prior)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808MixedT4WeightedQ (canonical)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectT4OuterSample (sampledMeasure)
open ColdStartV13.V0808DirectT4OuterHighSample (envelope envelopeENN)
open ColdStartV13.V0808TimeTerminalCompact (cap cap_ge_one)
open ColdStartV13.V0808DirectScalarAbsorption (budget polynomial)
open ColdStartV13.V0808DirectLeadingWindow (written)
open ColdStartV13.V0808InitialHeldSampledJoin (gramBudget)
open ColdStartV13.V0808TimeOriginalMixedWindow (actualError direct mixed old fisherRead)
open ColdStartV13.V0808TimeOriginalPriceScalars (price pricePoly gramPoly)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "Q" => (ℝ×ℝ)×ℝ

private theorem pricePoly_eq (C : Data d) :
    (V0808DirectScalarAbsorption.polynomial C).toReal=pricePoly C.q := rfl

private theorem priceFinite (b : ℝ) : pricePolynomial b≠⊤ := by
  unfold pricePolynomial
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.ofReal_ne_top⟩))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)⟩)

private theorem polyFinite (C : Data d) : polynomial C≠⊤ := by
  unfold polynomial
  exact ENNReal.add_ne_top.mpr ⟨by simp,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (priceFinite _)⟩

private theorem budget_real (C : Data d) (step : ℕ)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (Ipos : ℝ≥0∞) (hI : Ipos≠⊤) :
    let K := Data.excess Λ ν
    let ξ := Precision.ξ C.A C.k C.κ
    let ε := Precision.ε₀ C.A C.k
    let T := budget C step Λ ν Ipos
    T≠⊤ ∧ Ipos.toReal+ξ*K.toReal+ε^2≤T.toReal := by
  intro K ξ ε T
  have hM := V0808GainTableMaximumFinite.fin C step Λ ν hKL
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  have hA : (C.maximum step Λ+Ipos)≠⊤ := ENNReal.add_ne_top.mpr ⟨hM,hI⟩
  have hξ : ENNReal.ofReal ξ*K≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK
  have hR : ENNReal.ofReal ε^2≠⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hB : C.maximum step Λ+Ipos+ENNReal.ofReal ξ*K≠⊤ := ENNReal.add_ne_top.mpr ⟨hA,hξ⟩
  have nξ : 0≤ξ := by unfold ξ Precision.ξ; positivity
  have nε : 0≤ε := (Precision.ε₀_pos (by have := C.k16; omega)).le
  refine ⟨ENNReal.add_ne_top.mpr ⟨hB,hR⟩,?_⟩
  change _≤(C.maximum step Λ+Ipos+ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2).toReal
  rw [ENNReal.toReal_add hB hR,ENNReal.toReal_add hA hξ,ENNReal.toReal_add hM hI,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal nξ,ENNReal.toReal_pow,ENNReal.toReal_ofReal nε]
  linarith only [(C.maximum step Λ).toReal_nonneg]

private theorem gram_real (C : Data d) (step : ℕ)
    (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞)
    (hT : budget C step Λ ν Ipos≠⊤) :
    gramBudget C step Λ ν Ipos≠⊤ ∧
      (gramBudget C step Λ ν Ipos).toReal≤gramPoly C.q*(budget C step Λ ν Ipos).toReal := by
  let T := budget C step Λ ν Ipos
  let K := Data.excess Λ ν
  let ξ := Precision.ξ C.A C.k C.κ
  let ε := Precision.ε₀ C.A C.k
  let J := ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2
  let R := pricePolynomial C.q⁻¹
  let p := ENNReal.ofReal (cutoffConstant C.L)*R
  let q := ENNReal.ofReal (hi*5529600*Real.exp 1)
  let M := (ENNReal.ofReal (1/16:ℝ)*ENNReal.ofReal ((12*priceC C.q)^2))*(p+q)
  have hf : p≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (priceFinite _)
  have hq : q≠⊤ := ENNReal.ofReal_ne_top
  have hM : M≠⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.mpr ⟨hf,hq⟩)
  have hJ : J≤T := by
    change ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2≤
      C.maximum step Λ+Ipos+ENNReal.ofReal ξ*K+ENNReal.ofReal ε^2
    exact add_le_add (le_add_of_nonneg_left (zero_le : 0 ≤ C.maximum step Λ+Ipos)) le_rfl
  have ha : ENNReal.ofReal C.a≤1 := ENNReal.ofReal_le_one.mpr C.pars.2.1
  have hG : gramBudget C step Λ ν Ipos≤M*T := by
    unfold gramBudget
    change (ENNReal.ofReal (1/16:ℝ)*ENNReal.ofReal ((12*priceC C.q)^2*C.a))*
      (ENNReal.ofReal (cutoffConstant C.L)*(R*T)+q*(ENNReal.ofReal C.a*J))≤M*T
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    calc
      _ ≤ (ENNReal.ofReal (1/16:ℝ)*ENNReal.ofReal ((12*priceC C.q)^2))*(p*T+q*T) := by
        rw [show ENNReal.ofReal (cutoffConstant C.L)*(R*T)=p*T by unfold p; ring]
        apply mul_le_mul'
        · conv_rhs=>rw [←mul_one (ENNReal.ofReal ((12*priceC C.q)^2))]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl ha)
        · exact add_le_add le_rfl (mul_le_mul' le_rfl ((mul_le_mul' ha hJ).trans_eq (one_mul _)))
      _ = _ := by
        unfold M
        rw [←add_mul]
        exact (mul_assoc _ _ _).symm
  have hMT : M*T≠⊤ := ENNReal.mul_ne_top hM hT
  have hC : cutoffConstant C.L≤cutoffConstant C.q⁻¹ := by
    have hL := V0808TimeOriginalPriceScalars.length_le C
    unfold cutoffConstant
    gcongr
  have hMR : M.toReal≤gramPoly C.q := by
    unfold M p q gramPoly
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add hf hq,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/16),
      ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_ofReal (by unfold cutoffConstant; positivity),
      ENNReal.toReal_ofReal (by unfold hi; positivity)]
    gcongr
  refine ⟨ne_top_of_le_ne_top hMT hG,?_⟩
  exact (ENNReal.toReal_mono hMT hG).trans (by
    rw [ENNReal.toReal_mul]
    exact mul_le_mul_of_nonneg_right hMR ENNReal.toReal_nonneg)

set_option maxHeartbeats 3500000 in
theorem actual :
    ∃ Amin B : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (u : C.ClockChoice)
      (depth : ℕ) (hist : ℕ→ℝ×ℝ) (step time : ℕ),
    let D := canonical C depth hist step time 0 0
    let Λ := old D
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
    let Ipos := fisherRead D
    let ν := heatLaw (prior C) 1
    let T := budget C step Λ ν Ipos
    let Star := written C step u Λ (zeroLocal C.p C.H)
    Integrable (actualError D) (window C step) ∧
    (∫ t in I,∫ s,∫ p,|actualError D ((t,s),p)| ∂bracketMeasure C.L ∂law d step)≤
      price (B:ℝ) C.q*Real.sqrt C.a*(T.toReal+Star.toReal) := by
  obtain ⟨Aw,B,hW⟩ := V0808TimeOriginalMixedWindow.actual
  obtain ⟨Ae,hAe⟩ := V0808DirectT4OuterInputs.terminal
  obtain ⟨Ad,hAd⟩ := V0808DirectT4OuterDeltaSample.paid
  obtain ⟨Ag,hAg⟩ := V0808DirectT4OuterHighAverage.sampled_budget
  refine ⟨max (max Aw Ae) (max Ad Ag),B,?_⟩
  intro d C hA i a u depth hist step time D Λ Ipos ν T Star
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth D.ξ hist (step+1)).1
  let F := V0808DirectT4OuterDeltaSample.cost C Λ
  let H := envelope C Λ Ipos
  let Z := Data.excess Λ ν
  let S := cap Ipos Z
  let R := pricePoly C.q
  let ε := (2:ℝ)^(-4*(C.L:ℝ))
  let μ := sampledMeasure d step
  let ρ := bracketMeasure (C.L:ℝ)
  let γ := window C step
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw _ _
  have hP : 0<D.ξ := (V0808DirectFourthWidth.actual_inputs C).2.1
  have hI : Ipos≠⊤ := ENNReal.ofReal_ne_top
  have hKL : klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ :=
    V0808GainOldEntropy.actual C.frame depth hP hist step (prior C)
  obtain ⟨hT,hT₀⟩ := budget_real C step Λ ν hKL Ipos hI
  have nξ : 0≤Precision.ξ C.A C.k C.κ := by unfold Precision.ξ; positivity
  have hTm : Ipos.toReal≤T.toReal := by
    have h0' := mul_nonneg nξ Z.toReal_nonneg
    have h1' := sq_nonneg (Precision.ε₀ C.A C.k)
    linarith only [hT₀,h0',h1']
  have hStar := (V0808DirectLeadingWindow.actual C step u Λ ν hKL (zeroLocal C.p C.H)).2
  obtain ⟨mM,iD,hD,hWin⟩ := hW C (le_trans (le_trans (le_max_left Aw Ae) (le_max_left _ _)) hA)
    i a u depth hist step time
  obtain ⟨mF,iF,hF⟩ := hAd C (le_trans (le_trans (le_max_left Ad Ag) (le_max_right _ _)) hA)
    i a step u Λ ν hKL Ipos hI
  have hF₀ : (∫ q,F q ∂γ)≤C.a*(R/2)*T.toReal := by
    have hh := hF
    change _≤(ENNReal.ofReal (1/2:ℝ)*(ENNReal.ofReal C.a*polynomial C*T)).toReal at hh
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal C.pars.1.le,
      pricePoly_eq] at hh
    calc
      _ ≤ (1/2:ℝ)*(C.a*pricePoly C.q*T.toReal) := hh
      _ = _ := by dsimp only [R]; ring
  let J := gramBudget C step Λ ν Ipos
  obtain ⟨hJ,hJ₀⟩ := gram_real C step Λ ν Ipos hT
  let G := Ipos+(ENNReal.ofReal C.a*polynomial C*T+32*(Star+ENNReal.ofReal (1/2:ℝ)*J))
  have hG : (∫⁻ q,envelopeENN C Λ Ipos q ∂γ)≤G :=
    hAg C (le_trans (le_trans (le_max_right Ad Ag) (le_max_right _ _)) hA)
      i a step u Λ ν hKL Ipos hI
  have hDR : ENNReal.ofReal C.a*polynomial C*T≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (polyFinite _)) hT
  have hJR : ENNReal.ofReal (1/2:ℝ)*J≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ
  have hL : Star+ENNReal.ofReal (1/2:ℝ)*J≠⊤ := ENNReal.add_ne_top.mpr ⟨hStar,hJR⟩
  have hJ32 : 32*(Star+ENNReal.ofReal (1/2:ℝ)*J)≠⊤ := ENNReal.mul_ne_top (by simp) hL
  have hSum : ENNReal.ofReal C.a*polynomial C*T+32*(Star+ENNReal.ofReal (1/2:ℝ)*J)≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨hDR,hJ32⟩
  have hGfin : G≠⊤ := ENNReal.add_ne_top.mpr ⟨hI,hSum⟩
  obtain ⟨mH,iH,hH⟩ := V0808DirectT4OuterHighAverage.real_average C step Λ Ipos G hGfin hG
  have hH₀ : (∫ q,H q ∂γ)≤(1+R+16*gramPoly C.q)*T.toReal+32*Star.toReal := by
    have h := hH
    unfold G at h
    rw [ENNReal.toReal_add hI hSum,ENNReal.toReal_add hDR hJ32,ENNReal.toReal_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal C.pars.1.le,
      pricePoly_eq,ENNReal.toReal_mul,ENNReal.toReal_ofNat,
      ENNReal.toReal_add hStar hJR,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] at h
    have hp : C.a*R*T.toReal≤R*T.toReal := by
      rw [mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (V0808TimeOriginalPriceScalars.pricePoly_nonneg _) ENNReal.toReal_nonneg) C.pars.2.1
    nlinarith only [h,hp,hJ₀,hTm]
  have hEnd := hAe C (le_trans (le_trans (le_max_right Aw Ae) (le_max_left _ _)) hA)
    i a u depth hP hist step
  let : IsFiniteMeasure (volume.restrict I : Measure ℝ) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure μ := by unfold μ sampledMeasure; infer_instance
  let : IsProbabilityMeasure ρ :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hCst : Integrable (fun _ : ℝ×ℝ=>S) μ := integrable_const _
  change Integrable H ((sampledMeasure d step).prod (bracketMeasure C.L)) at iH
  change (∀ᵐ z ∂sampledMeasure d step,∀v∈Ioc (VisitPrecisionAverage.endPoint C.L) (VisitPrecisionAverage.endPoint C.L+2),
    F (z,v)≤(2:ℝ)^(20*(C.L:ℝ))*S ∧ H (z,v)+(2:ℝ)^(-4*(C.L:ℝ))≤(2:ℝ)^(20*(C.L:ℝ))*S) at hEnd
  obtain ⟨iM,hM⟩ := V0808DirectT4OuterSample.sampled d step C.L C.pars.2.2 (B:ℝ)
    (mixed D) F (fun _=>0) H mM mF measurable_const mH
    (V0808DirectT4OuterDeltaSample.nonneg C Λ) (fun _=>le_rfl)
    (fun _=>ENNReal.toReal_nonneg) (fun _=>S) measurable_const
    (fun _=>cap_ge_one Ipos Z) hCst iF
    (by simpa only [zero_add] using iH) hWin (by simpa only [zero_add] using hEnd)
  have hμMass : (∫ _ : ℝ×ℝ,S ∂μ)=S/2 := by
    rw [integral_const]
    change (μ Set.univ).toReal*S=S/2
    unfold μ sampledMeasure
    have hLaw : law d step Set.univ=1 := measure_univ
    rw [←Set.univ_prod_univ,Measure.prod_prod,hLaw,mul_one,
      Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hLoss : ε*(∫ _ : ℝ×ℝ,S ∂μ)≤C.a*T.toReal := by
    rw [hμMass]
    calc
      _ = ε*(1+Ipos.toReal+Z.toReal)/2 := by unfold S cap; ring
      _ ≤ _ := (V0808TimeOriginalPriceScalars.lost C Ipos Z).trans
        (mul_le_mul_of_nonneg_left hT₀ C.pars.1.le)
  have hEq : actualError D=(fun q=>mixed D q+direct D q) := by
    funext q
    unfold mixed
    ring
  have iE : Integrable (actualError D) γ := by rw [hEq]; exact iM.add iD
  have hE : (∫ q,|actualError D q| ∂γ)≤
      (∫ q,|direct D q| ∂γ)+(∫ q,|mixed D q| ∂γ) := by
    rw [hEq,←integral_add iD.abs iM.abs]
    apply integral_mono (iM.add iD).abs (iD.abs.add iM.abs)
    exact fun q=>(abs_add_le _ _).trans_eq (add_comm _ _)
  have hAbs := V0808TimeOriginalPriceScalars.close C B
    (∫ q,F q ∂γ) (∫ q,H q ∂γ) (ε*(∫ _ : ℝ×ℝ,S ∂μ)) T.toReal Star.toReal
    (∫ q,|actualError D q| ∂γ) ENNReal.toReal_nonneg ENNReal.toReal_nonneg hF₀ hH₀ hLoss (by
      have hD' := hD
      rw [pricePoly_eq] at hD'
      exact hE.trans (add_le_add hD' (by simpa only [zero_add,γ,μ,ε,window,sampledMeasure] using hM)))
  refine ⟨iE,?_⟩
  have hIter :
      (∫ q,|actualError D q| ∂γ)=∫ t in I,∫ s,∫ p,|actualError D ((t,s),p)| ∂ρ ∂law d step := by
    change (∫ q,|actualError D q| ∂μ.prod ρ)=_
    have iProduct : Integrable (fun q=>|actualError D q|) (μ.prod ρ) := iE.abs
    have iOuter : Integrable (fun z=>∫ p,|actualError D (z,p)| ∂ρ)
        (((volume : Measure ℝ).restrict I).prod (law d step)) := iProduct.integral_prod_left
    rw [integral_prod _ iProduct]
    exact integral_prod _ iOuter
  rw [←hIter]
  exact hAbs

end
end ColdStartV13.V0808TimeOriginalEnd
#assert_standard_axioms ColdStartV13.V0808TimeOriginalEnd.actual
