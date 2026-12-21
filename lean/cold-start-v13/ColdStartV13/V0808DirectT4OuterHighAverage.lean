import ColdStartV13.V0808DirectT4OuterHighSample

/-! Pay the original measurable high moment envelope by the sharp sampled
star and the paid lag/Gram. All integrals use the same sampled length and
precision; division by s uses the actual support s≥1/32. -/
namespace ColdStartV13.V0808DirectT4OuterHighAverage
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalCharts (clip_eq)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808InitialHeldWeightedAv (bracketRead)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (gram cost)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808DirectLeafAverage (actualAvg)
open ColdStartV13.V0808DirectNativeKernel (Param β e s)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeProject (window)
open ColdStartV13.V0808DirectFibreTonelli (raw)
open ColdStartV13.V0808DirectTapeFields (render render_meas)
open ColdStartV13.V0808DirectPhysicalBorel (clipClock clipClock_eq)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
open ColdStartV13.V0808DirectT4OuterHighSample
open private lag_point from ColdStartV13.V0808DirectT4OuterHighSample
open ColdStartV13.V0808InitialHeldSampledJoin (written gramBudget weightedAv)
open ColdStartV13.VisitScheduledInverseScore (priceC)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)
local notation "P" => (ℝ×ℝ)×ℝ
local notation "I" => Icc (0:ℝ) (1/2)
local notation "S" => Icc (0:ℝ) (1/16)

set_option maxHeartbeats 1100000 in
theorem native_bounded (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈I) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let r := sampleLength (1/16) D.g₁ D.g₂
    (∫⁻ y,ENNReal.ofReal (Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y)) ∂D.fullLaw E p)≤
      envelopeENN D.C Λ (fisher D.C D.depth D.ξ D.hist D.step) ((t,r),p) := by
  let C := D.C
  let Λ := phaseLaw C.frame D.depth D.ξ D.hist (D.step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame D.depth D.ξ D.hist (D.step+1)).1
  let r := sampleLength (1/16) D.g₁ D.g₂
  have hr : r∈S := VisitGaussianDirection.sampleLength_small D.g₁ D.g₂
  let k := V0808OldBracketL1.likelihood C D.depth D.ξ D.hist D.step p
  obtain ⟨hk,hkP,hK⟩ := (V0808CanonicalOldLikelihood.actual C.frame D.depth hξ D.hist D.step).2 p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual C ht D.root E he
  have hW :
      pricedRead (grid:=C.p) C.H Λ r p (cost C t) =
      pricedRead (grid:=C.p) C.H Λ r p (star C t)+
        ENNReal.ofReal ((12*priceC C.q)^2*C.a)*pricedRead (grid:=C.p) C.H Λ r p (gram C) :=
    (V0808InitialHeldWeightedPrices.actual C D.depth hξ D.hist D.step D.H D.nw D.time
      D.g₁ D.g₂ D.paths hpaths ht hp k hk hkP hK E hE.continuous hEi.continuous).2
  change (∫⁻ y,ENNReal.ofReal (Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y)) ∂D.fullLaw E p)≤_
  rw [envelopeENN,lag_fixed C Λ ht hr hp,weight_fixed C Λ ht hr hp,hW]
  exact V0808DirectT4OuterHighPrice.fixed D hξ hpaths ht hp E he rp

set_option maxHeartbeats 1100000 in
/-- Linearity for two measurable compact tests. Use the actual moving
conditional source rather than assuming each old-parameter section
measurable under disintegration. -/
theorem bracket_add_mul (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    {r : ℝ} (hr : r∈S) (f g : Q→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞) :
    bracketRead C Λ (zeroLocal C.p C.H) r (fun q=>f q+c*g q) =
      bracketRead C Λ (zeroLocal C.p C.H) r f+c*bracketRead C Λ (zeroLocal C.p C.H) r g := by
  let ζ := zeroLocal C.p C.H
  let : IsProbabilityMeasure (bracketMeasure (C.L:ℝ)) :=
    V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  let Ω := X×ℝ
  let Y := ArraySpace (Total C.p C.H+1) d
  let Q₀ : Ω→Param d := fun q=>((r,q.1),q.2)
  let K₀ : Ω×Y→Tape C := fun q=>((0,Q₀ q.1),q.2)
  let K₁ : Ω×Y→Q := fun q=>((render C Λ ζ (K₀ q)).2.1.2,(render C Λ ζ (K₀ q)).2.2)
  have mQ : Measurable Q₀ := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have mK₀ : Measurable K₀ :=
    (measurable_const.prodMk (mQ.comp measurable_fst)).prodMk measurable_snd
  have mK₁ : Measurable K₁ := (measurable_snd.fst.snd.prodMk measurable_snd.snd).comp
    ((render_meas C Λ ζ).comp mK₀)
  obtain ⟨J,hMark,hJ⟩ := V0808DirectNativeKernel.actual C Λ ζ
  let : IsMarkovKernel J := hMark
  let K : Kernel Ω Y := J.comap Q₀ mQ
  let A := fun q : Ω=>∫⁻ y,f (K₁ (q,y)) ∂K q
  let B := fun q : Ω=>∫⁻ y,g (K₁ (q,y)) ∂K q
  have mA : Measurable A := (hf.comp mK₁).lintegral_kernel_prod_right'
  have mB : Measurable B := (hg.comp mK₁).lintegral_kernel_prod_right'
  have hSlot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)
  have hRep (h : Q→ℝ≥0∞) :
      bracketRead C Λ ζ r h=∫⁻ x,∫⁻ p,∫⁻ y,h (K₁ ((x,p),y)) ∂K (x,p)
        ∂bracketMeasure C.L ∂Λ.fst := by
    unfold bracketRead
    apply lintegral_congr; intro x
    apply lintegral_congr; intro p
    rw [show K (x,p)=J (Q₀ (x,p)) from Kernel.comap_apply _ _ _,hJ]
    simp only [K₁,K₀,Q₀,render,V0808DirectNativeKernel.x,e,β,V0808DirectNativeKernel.p,
      hSlot,show s (d:=d) ((r,x),p)=r from clip_eq hr]
    rfl
  rw [hRep f,hRep g,hRep (fun q=>f q+c*g q)]
  have hYS (q : Ω) :
      (∫⁻ y,f (K₁ (q,y))+c*g (K₁ (q,y)) ∂K q)=A q+c*B q := by
    have hmF : Measurable (fun y=>f (K₁ (q,y))) :=
      (hf.comp mK₁).comp (measurable_const.prodMk measurable_id)
    have hmG : Measurable (fun y=>g (K₁ (q,y))) :=
      (hg.comp mK₁).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_add_left hmF,lintegral_const_mul c hmG]
  simp only [hYS]
  have hx (x : X) :
      (∫⁻ p,A (x,p)+c*B (x,p) ∂bracketMeasure C.L)=
        (∫⁻ p,A (x,p) ∂bracketMeasure C.L)+c*∫⁻ p,B (x,p) ∂bracketMeasure C.L := by
    have mAx : Measurable (fun p : ℝ=>A (x,p)) :=
      mA.comp (measurable_const.prodMk measurable_id)
    have mBx : Measurable (fun p : ℝ=>B (x,p)) :=
      mB.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_add_left mAx,lintegral_const_mul c mBx]
  simp only [hx,A,B]
  change (∫⁻ x,(∫⁻ p,A (x,p) ∂bracketMeasure C.L)+c*∫⁻ p,B (x,p) ∂bracketMeasure C.L ∂Λ.fst)=_
  have mAx : Measurable (fun x : X=>∫⁻ p,A (x,p) ∂bracketMeasure C.L) :=
    mA.lintegral_prod_right'
  have mBx : Measurable (fun x : X=>∫⁻ p,B (x,p) ∂bracketMeasure C.L) :=
    mB.lintegral_prod_right'
  rw [lintegral_add_left mAx,lintegral_const_mul c mBx]

set_option maxHeartbeats 1300000 in
theorem sampled_weight (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    (∫⁻ q,weightCost C Λ q ∂window C step)≤32*(∫⁻ t in I,weightedAv C step Λ t) := by
  let ζ := zeroLocal C.p C.H
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  let F := weightTape C Λ
  let G : Tape C→ℝ≥0∞ := fun y=>ENNReal.ofReal (s y.1.2)*F y
  have mF : Measurable F := weight_tape_meas C Λ
  have mG : Measurable G :=
    (((V0808DirectNativeKernel.parameters C ζ).2.2.1.comp measurable_fst.snd).ennreal_ofReal).mul mF
  have hAvg : (∫⁻ y,G y ∂M)=∫⁻ t in I,weightedAv C step Λ t := by
    rw [hM G mG]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    unfold weightedAv
    apply lintegral_congr_ae
    filter_upwards [length_support d step] with r hr
    let c := ENNReal.ofReal ((12*priceC C.q)^2*C.a)
    have hBG := bracket_add_mul C Λ hr (star C t) (gram C)
      (V0808InitialHeldWeightedPrices.star_continuous C ht).measurable
      (V0808InitialHeldWeightedPrices.gram_continuous C).measurable c
    rw [←hBG]
    change _=ENNReal.ofReal r*bracketRead C Λ ζ r (cost C t)
    unfold bracketRead
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr; intro x
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr; intro p
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hs' : s (d:=d) ((r,x),p)=r := clip_eq hr
    simp only [G,F,weightTape,render,clipClock_eq ht,e,hs',β,V0808DirectNativeKernel.p,
      V0808DirectNativeKernel.x,show ((0:Fin (Total C.p C.H)).castSucc :
        Fin (Total C.p C.H+1))=0 from Fin.ext (by simp)]
    rfl
  change (∫⁻ q,raw C Λ ζ F q ∂window C step)≤_
  rw [(V0808DirectFibreTonelli.actual C step Λ ζ M hM F mF).2,←hAvg]
  exact V0808DirectUnweightNative.actual C step Λ ζ M hM F mF

set_option maxHeartbeats 850000 in
theorem sampled_lag (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    (∫⁻ q,lagCost C Λ q ∂window C step)=∫⁻ t in I,actualAvg C step Λ
      (scoreEnergy C t Λ (zeroLocal C.p C.H)) := by
  let ζ := zeroLocal C.p C.H
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  let F := lagTape C Λ
  have hF : Measurable F := lag_tape_meas C Λ
  change (∫⁻ q,raw C Λ ζ F q ∂window C step)=_
  rw [(V0808DirectFibreTonelli.actual C step Λ ζ M hM F hF).2,hM F hF]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
  unfold actualAvg
  apply lintegral_congr_ae
  filter_upwards [length_support d step] with r hr
  apply lintegral_congr
  intro x
  apply lintegral_congr_ae
  filter_upwards [V0808OldBracketL1.support (C.L:ℝ)] with p hp
  have hp' := hp.1.le
  let q : Param d := ((r,x),p)
  have hb : β q=VisitCoefficientJointHessianPrice.gain p := by
    unfold q β V0808DirectNativeKernel.p
    rw [max_eq_right hp']
  have he : e C ζ q=VisitCoefficientPhysicalPath.full (β q)
      (VisitCoefficientPhysicalPath.retained C.p C.H ζ r) := by
    unfold e
    rw [show s q=r from clip_eq hr]
  rw [max_eq_right hp']
  unfold scoreEnergy VisitCoefficientInitialEndpoint.energyAt
  rw [←hb,←he]
  apply lintegral_congr
  exact lag_point C Λ ht hr hp' x

private theorem clock_mass (C : Data d) (step : ℕ) :
    window C step Set.univ=ENNReal.ofReal (1/2:ℝ) := by
  let μ : Measure ℝ := volume.restrict I
  let ρ := law d step
  let σ := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure ρ := inferInstance
  let : IsProbabilityMeasure σ := V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hμ : μ Set.univ=ENNReal.ofReal (1/2:ℝ) := by
    rw [show μ=volume.restrict I from rfl,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  have hρ : ρ Set.univ=1 := measure_univ
  have hσ : σ Set.univ=1 := measure_univ
  have hμρ : (μ.prod ρ) Set.univ=ENNReal.ofReal (1/2:ℝ) := by
    rw [←Set.univ_prod_univ,Measure.prod_prod,hρ,mul_one,hμ]
  change ((μ.prod ρ).prod σ) Set.univ=_
  rw [←Set.univ_prod_univ,Measure.prod_prod,hσ,mul_one,hμρ]

theorem sampled_budget :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (_i : Root C.p) (_a : Prefix C.p C.H) (step : ℕ) (u : C.ClockChoice)
      (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
      ∀ Ipos : ℝ≥0∞,Ipos≠⊤ →
      let B := ENNReal.ofReal C.a*VisitGainTimeInitialAvEnergy.polynomial C*
        VisitGainTimeInitialAvEnergy.budget C step Λ ν Ipos
      (∫⁻ q,envelopeENN C Λ Ipos q ∂window C step) ≤
        Ipos+(B+32*((∫⁻ t in I,written C step u Λ t)+
          ENNReal.ofReal (1/2:ℝ)*gramBudget C step Λ ν Ipos)) := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialAvEnergy.actual
  refine ⟨Amin,?_⟩
  intro d C hC i a step u Λ _ ν _ hKL Ipos hI B
  let ζ := zeroLocal C.p C.H
  obtain ⟨M,hM⟩ := V0808DirectNativeWindow.shared C step Λ ζ
  have mL : Measurable (lagCost C Λ) := (V0808DirectFibreTonelli.actual C step Λ ζ M hM
    (lagTape C Λ) (lag_tape_meas C Λ)).1
  have hL : (∫⁻ q,lagCost C Λ q ∂window C step)≤ENNReal.ofReal (1/2:ℝ)*B := by
    rw [sampled_lag]
    calc
      _ ≤ ∫⁻ _ in I,B := lintegral_mono_ae
        ((ae_restrict_mem (μ:=volume) measurableSet_Icc).mono
          (fun t ht=>(hA C hC i a step ht u Λ ν hKL Ipos ζ).1))
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm B]
  have hW := (sampled_weight C step Λ).trans
    (mul_le_mul' le_rfl (V0808InitialHeldSampledJoin.weighted_clock C step u Λ ν hKL Ipos))
  have half : (2:ℝ≥0∞)*ENNReal.ofReal (1/2:ℝ)=1 := by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  have mTwo : Measurable (fun q : P=>(2:ℝ≥0∞)*lagCost C Λ q) := measurable_const.mul mL
  have hConstant : (∫⁻ _ : P,(2:ℝ≥0∞)*Ipos ∂window C step)=Ipos := by
    rw [lintegral_const,clock_mass,mul_right_comm,half,one_mul]
  have hTwice : (2:ℝ≥0∞)*(∫⁻ q,lagCost C Λ q ∂window C step)≤B :=
    (mul_le_mul' (show (2:ℝ≥0∞)≤2 from le_rfl) hL).trans_eq (by rw [←mul_assoc,half,one_mul])
  unfold envelopeENN
  rw [lintegral_add_left measurable_const,lintegral_add_left mTwo,hConstant,lintegral_const_mul 2 mL]
  exact add_le_add le_rfl (add_le_add hTwice hW)

theorem real_average (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (Ipos B : ℝ≥0∞) (hB : B≠⊤)
    (h : (∫⁻ q,envelopeENN C Λ Ipos q ∂window C step)≤B) :
    Measurable (envelope C Λ Ipos) ∧ Integrable (envelope C Λ Ipos) (window C step) ∧
      (∫ q,envelope C Λ Ipos q ∂window C step)≤B.toReal := by
  have hm := measurable_envelopeENN C step Λ Ipos
  have hf := ne_top_of_le_ne_top hB h
  refine ⟨ENNReal.measurable_toReal.comp hm,
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable hf,?_⟩
  unfold envelope
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hf)]
  exact ENNReal.toReal_mono hB h


end
end ColdStartV13.V0808DirectT4OuterHighAverage

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighAverage.native_bounded
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighAverage.bracket_add_mul
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighAverage.sampled_weight
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighAverage.sampled_budget
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighAverage.real_average
