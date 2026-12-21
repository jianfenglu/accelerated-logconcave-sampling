import ColdStartV13.V0808GainPureRootZeroLength
import ColdStartV13.V0808GainZeroLengthBudgetRef

/-! The genuine pure initial root at each controller clock has the
same zero-length endpoint fee with the original heated stock budget. -/
namespace ColdStartV13.V0808GainPureRootZeroPaid
open V0808GainLiteralRootBook (RootMaterial)
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.V0808GainLiteralLocalAddress (box)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.VisitGrid (Cube time tilt)
open ColdStartV13.ComparisonTableTree (radius)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.KineticCanonicalFisherHistory (canonicalFisher)
open ColdStartV13.RandomLengthDisintegration (pastLengths)
open ColdStartV13.V0808OldPositionFisher (prior potential)
open ColdStartV13.V0808ZeroClockProduct (oldProduct)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.GibbsCurvature
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1600000
variable {d h : ℕ}


set_option linter.unusedVariables false in
theorem actual_uniform :
    ∃ Amin : ℕ,∀ {h d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      RootMaterial C E c t → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      ∀ (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p C.H)
        (k : ℝ→Joint (Space d)→ℝ) (mK : Measurable k.uncurry)
        (I M₀ : ℝ),0≤I → 0≤M₀ →
      ∀ (νRef : Measure (Space d)) [IsProbabilityMeasure νRef],
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let μ := prior C
      let ν := fun q=>momentumObservedLaw Λ (precisionGain q) (√(1-(precisionGain q)^2))
      klDiv Λ (νRef.prod (stdGaussian (Space d)))≠⊤ →
      (∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ (∀ y,0<k q y) ∧
        (ν q).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k q)) →
      let ρ := Real.sqrt (1-t^2)
      let T := M₀+I+Precision.ξ C.A C.k C.κ*(Data.excess Λ νRef).toReal+(Precision.ε₀ C.A C.k)^2
      let b := fun q=>column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let Γ := fun q=>observed Λ ζ 0 q H E
      let L := fun q y=>Real.log (obs E (raw (k q) (b q)) y/ref μ (ρ^2) (lift c).adjoint y)
      let Z := fun q=>observedMark (k q) q (b q) E
      let pairing₀ := fun p=>∫ y,⟪dx (fderiv ℝ (L (max 10 p)) y),Z (max 10 p) y⟫_ℝ ∂Γ (max 10 p)
      let old := fun p=>∫ z,oldProduct μ (k p) (precisionGain p) z ∂ν p
      let C₀ := ∫ p,old p ∂bracketMeasure C.L
      Integrable pairing₀ (bracketMeasure C.L) ∧
      |t*((∫ p,pairing₀ p ∂bracketMeasure C.L)-C₀)|≤(t*C.a)*T := by
  obtain ⟨Amin,hPay⟩ := V0808GainPureRootZeroLength.energy_uniform
  refine ⟨Amin,?_⟩
  intro h d C hA H t ht E c hMat hE hI depth ξ hist step ζ k mK I M₀ hI₀ hM₀
    νRef _ Λ hΛ μ ν hKL hk ρ T b Γ L Z pairing₀ old C₀
  let : IsProbabilityMeasure μ := (V0808OldPositionFisher.reference C).1
  let ζ' : Reduction C.p (h+1) := H ▸ ζ
  let p₀ := fun p : ℝ=>max 10 p
  have hp₀ (p : ℝ) : p₀ (p₀ p) = p₀ p := max_eq_right (le_max_left 10 p)
  let F := fun p (y : State d (M C.p h))=>dx (fderiv ℝ (L (p₀ p)) y)-
    dx (fderiv ℝ (rawLog μ (raw (k (p₀ p)) (b (p₀ p)))) (E.symm y))
  let error := fun p=>∫ y,⟪F (p₀ p) y,Z (p₀ p) y⟫_ℝ ∂Γ (p₀ p)
  let baseline := fun p=>∫ y,⟪dx (fderiv ℝ (rawLog μ (raw (k (p₀ p)) (b (p₀ p)))) (E.symm y)),
    Z (p₀ p) y⟫_ℝ ∂Γ (p₀ p)
  let P := bracketMeasure C.L
  let : IsProbabilityMeasure P := V0808OldBracketL1.bracket_probability (by exact_mod_cast C.pars.2.2)
  let b₀ := ColdStartV13.VisitSparePhysical.basis
    (Fin.last (ColdStartV13.VisitActualTraceSlots.physicalCount C.p h+
      ColdStartV13.VisitStackAuxiliaryFullLabels.size C.p h))
  have hb (p : ℝ) : b (p₀ p)=b₀ :=
    V0808GainChronologicalZeroLengthBorel.column_basis ζ' (le_max_left _ _)
  have hρ₂ : 0<1-t^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hρ : 0<ρ := Real.sqrt_pos.mpr hρ₂
  have hρExact : ρ^2=1-t^2 := Real.sq_sqrt hρ₂.le
  have hmPair := V0808GainChronologicalZeroLengthBorel.pointwise_borel μ E hE hI (lift c).adjoint
    hρ b₀ k mK (fun q hq=>⟨(hk q hq).1,(hk q hq).2.1⟩)
  have hmErr : Measurable (fun z : ℝ×State d (M C.p h)=>⟪F (p₀ z.1) z.2,Z (p₀ z.1) z.2⟫_ℝ) := by
    simpa only [F,hp₀,L,Z,hb] using hmPair.1
  have hmBase : Measurable (fun z : ℝ×State d (M C.p h)=>
      ⟪dx (fderiv ℝ (rawLog μ (raw (k (p₀ z.1)) (b (p₀ z.1)))) (E.symm z.2)),
        Z (p₀ z.1) z.2⟫_ℝ) := by
    simpa only [p₀,Z,hb] using hmPair.2
  have hObs {H₀ : ℕ} (ζ₀ : Reduction C.p H₀) (h₀ : H₀=h+1) (q : ℝ) :
      observed Λ ζ₀ 0 q h₀ E=observed Λ (h₀ ▸ ζ₀ : Reduction C.p (h+1)) 0 q rfl E := by
    subst H₀
    rfl
  have hΓ (p : ℝ) : Γ p=observed Λ ζ' 0 p rfl E := hObs ζ H p
  have hmError : Measurable error := by
    simpa only [error,hΓ,p₀] using
      V0808GainChronologicalZeroLengthBorel.mean_borel Λ C.p1 ζ' E hE.continuous.measurable _ hmErr
  have hmBaseline : Measurable baseline := by
    simpa only [baseline,hΓ,p₀] using
      V0808GainChronologicalZeroLengthBorel.mean_borel Λ C.p1 ζ' E hE.continuous.measurable _ hmBase
  have hFE (p : ℝ) := hPay C hA H ht E c hMat hE.continuous.measurable Λ ζ
    (le_max_left 10 p) (k (p₀ p)) (hk (p₀ p) (le_max_left 10 p)).1 (hk (p₀ p) (le_max_left 10 p)).2.1
  let Fᵣ := fun p (y : State d (M C.p h)) =>
    let kᵣ := k (p₀ p)
    let bᵣ := column (H ▸ ζ : Reduction C.p (h+1)) 0 (p₀ p)
    let μᵣ := gibbs (scaledPotential C.U C.a)
    dx (fderiv ℝ (fun z => Real.log (obs E (raw kᵣ bᵣ) z /
      ref μᵣ (1-t^2) (lift c).adjoint z)) y) -
    dx (fderiv ℝ (rawLog μᵣ (raw kᵣ bᵣ)) (E.symm y))
  have hFr (p : ℝ) : F p = Fᵣ p := by
    funext y
    change dx (fderiv ℝ (L (p₀ p)) y) -
      dx (fderiv ℝ (rawLog μ (raw (k (p₀ p)) (b (p₀ p)))) (E.symm y)) =
      dx (fderiv ℝ (fun z => Real.log (obs E (raw (k (p₀ p)) (b (p₀ p))) z /
        ref μ (1-t^2) (lift c).adjoint z)) y) -
      dx (fderiv ℝ (rawLog μ (raw (k (p₀ p)) (b (p₀ p)))) (E.symm y))
    unfold L
    rw [hρExact]
  have mF (p : ℝ) : Measurable (F p) := by
    rw [hFr p]
    have hCt : Continuous (Fᵣ p) := (hFE p).1
    exact hCt.measurable
  have hFc (p : ℝ) (hp : 10≤p) :
      (∫⁻ y,ENNReal.ofReal (‖F p y‖^2) ∂Γ p)≤ENNReal.ofReal (4*(Precision.ε₀ C.A C.k)^4) := by
    have hCostᵣ : (∫⁻ y,ENNReal.ofReal (‖Fᵣ p y‖^2) ∂Γ (p₀ p))≤
        ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := (hFE p).2
    have hCost : (∫⁻ y,ENNReal.ofReal (‖F p y‖^2) ∂Γ (p₀ p))≤
        ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
      rw [hFr p]
      exact hCostᵣ
    have h₀ : (∫⁻ y,ENNReal.ofReal (‖F p y‖^2) ∂Γ p)≤
        ENNReal.ofReal ((Precision.ε₀ C.A C.k)^4) := by
      rw [show p₀ p = p from max_eq_right hp] at hCost
      exact hCost
    exact h₀.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [sq_nonneg ((Precision.ε₀ C.A C.k)^2)]))
  obtain ⟨hEI,hPaid⟩ := V0808GainChronologicalActualBracket.actual C H Λ νRef hKL ζ
    (by norm_num : (0:ℝ)∈Icc 0 (1/16)) E hE.continuous.measurable hI.continuous.measurable
    k hk F mF hI₀ hM₀ hFc hmError.aestronglyMeasurable
  have hOld (p : ℝ) :
      Integrable (oldProduct μ (k (p₀ p)) (precisionGain (p₀ p))) (ν (p₀ p)) ∧
      (∫ z,‖oldProduct μ (k (p₀ p)) (precisionGain (p₀ p)) z‖ ∂ν (p₀ p))≤
        canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist)+
          3*(p₀ p)*max 0 (V0808ZeroClockPaidL1.excess Λ νRef) :=
    V0808GainZeroLengthBudgetRef.old C depth ξ hist step (le_max_left 10 p) νRef
      (k (p₀ p)) (hk (p₀ p) (le_max_left 10 p)).1 (hk (p₀ p) (le_max_left 10 p)).2.1
      hKL (hk (p₀ p) (le_max_left 10 p)).2.2
  have hBaseI (p : ℝ) :
      let q := p₀ p
      let U := fun y=>⟪dx (fderiv ℝ (rawLog μ (raw (k q) (b q))) (E.symm y)),Z q y⟫_ℝ
      Integrable U (Γ q) ∧ baseline p=old q := by
    intro q U
    let R := rawRead (b q) ∘ ⇑E.symm
    have hR : Measurable R := (rawRead_meas (b q)).comp hI.continuous.measurable
    have hMap : (Γ q).map R=ν q :=
      V0808GainRawHighPosition.original_map C H Λ ζ
        (by norm_num : (0:ℝ)∈Icc 0 (1/16)) (le_max_left 10 p) E hE.continuous hI.continuous
    have hU (y : State d (M C.p h)) : U y=oldProduct μ (k q) (precisionGain q) (R y) := by
      have h := V0808GainRawHighPosition.read_exact C (k q)
        (hk q (le_max_left 10 p)).1 (hk q (le_max_left 10 p)).2.1 (b q) (E.symm y)
      change ⟪dx (fderiv ℝ (rawLog μ (raw (k q) (b q))) (E.symm y)),Z q y⟫_ℝ=_
      rw [h]
      rfl
    have hI := (hOld p).1
    have hI' : Integrable (oldProduct μ (k q) (precisionGain q)) ((Γ q).map R) := hMap.symm ▸ hI
    refine ⟨((integrable_map_measure hI'.aestronglyMeasurable hR.aemeasurable).mp hI').congr
      (ae_of_all _ fun y=>(hU y).symm),?_⟩
    change (∫ y,U y ∂Γ q)=∫ z,oldProduct μ (k q) (precisionGain q) z ∂ν q
    simp_rw [hU]
    rw [←hMap,integral_map hR.aemeasurable hI'.aestronglyMeasurable]
  have hBio : Integrable baseline P := by
    let A := canonicalFisher C.frame depth ξ (potential C) (step+1) (pastLengths (step+1) hist)+
      C.q⁻¹^12*max 0 (V0808ZeroClockPaidL1.excess Λ νRef)
    apply (integrable_const A).mono' hmBaseline.aestronglyMeasurable
    filter_upwards [V0808GainChronologicalBracketCS.precision_cap C] with p hp
    rw [(hBaseI p).2]
    exact (norm_integral_le_integral_norm _).trans ((hOld p).2.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hp
        (le_max_left 0 (V0808ZeroClockPaidL1.excess Λ νRef)))))
  have hPairEq : pairing₀=fun p=>error p+baseline p := by
    funext p
    let q := p₀ p
    let D := fun y=>⟪F q y,Z q y⟫_ℝ
    let U := fun y=>⟪dx (fderiv ℝ (rawLog μ (raw (k q) (b q))) (E.symm y)),Z q y⟫_ℝ
    have hq : 10≤q := le_max_left 10 p
    have mZ : Measurable (Z q) := (VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark q
      (b q) E hI.continuous (k q) (hk q hq).1 (hk q hq).2.1).measurable
    have hDm : Measurable D := by
      change Measurable (fun y : State d (M C.p h) => ⟪F q y,Z q y⟫_ℝ)
      exact continuous_inner.measurable.comp ((mF q).prodMk mZ)
    have hZ :
        MemLp (Z q) 2 (Γ q) :=
      V0808GainCompactHighScore.high_L2 Λ νRef hKL C.p1 ζ H
        (by norm_num : (0:ℝ)∈Icc 0 (1/16)) (le_max_left 10 p) E hE.continuous hI.continuous
        (k q) (hk q (le_max_left 10 p)).1 (hk q (le_max_left 10 p)).2.1 (hk q (le_max_left 10 p)).2.2
    have hFm : MemLp (F q) 2 (Γ q) := by
      have hfI : Integrable (fun y=>‖F q y‖^2) (Γ q) :=
        ⟨(mF q).norm.aestronglyMeasurable.pow 2,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _=>sq_nonneg _)).mpr
            ((hFc q (le_max_left 10 p)).trans_lt ENNReal.ofReal_lt_top)⟩
      exact (memLp_two_iff_integrable_sq_norm (mF q).aestronglyMeasurable).2 hfI
    have hDI := (VisitDerivativePriceAssembly.dominate (Γ q) D (fun y=>‖F q y‖) (fun y=>‖Z q y‖)
      hDm.aestronglyMeasurable hFm.norm hZ.norm (ae_of_all _ fun _=>norm_nonneg _) (ae_of_all _ fun _=>norm_nonneg _)
      (ae_of_all _ fun y=>by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) (F q y) (Z q y))).1
    change (∫ y,⟪dx (fderiv ℝ (L q) y),Z q y⟫_ℝ ∂Γ q)=
      (∫ y,D y ∂Γ q)+(∫ y,U y ∂Γ q)
    rw [←integral_add hDI (hBaseI p).1]
    apply integral_congr_ae
    refine ae_of_all _ (fun y=>?_ )
    change ⟪dx (fderiv ℝ (L q) y),Z q y⟫_ℝ = D y + U y
    simp only [D,U,F,show p₀ q = q from max_eq_right hq,inner_sub_left,sub_add_cancel]
  refine ⟨hPairEq.symm ▸ hEI.add hBio,?_⟩
  have hC₀ : (∫ p,baseline p ∂P)=C₀ := by
    unfold C₀
    apply integral_congr_ae
    filter_upwards [V0808OldBracketL1.support C.L] with p hp
    exact (hBaseI p).2.trans (congrArg old (max_eq_right hp.1.le))
  change |t*((∫ p,pairing₀ p ∂P)-C₀)|≤_
  have ht₀ : 0≤t := ht.1
  have hPairInt : (∫ p,pairing₀ p ∂P) = (∫ p,error p ∂P)+(∫ p,baseline p ∂P) := by
    rw [hPairEq]
    exact integral_add hEI hBio
  rw [hPairInt,hC₀,add_sub_cancel_right,abs_mul,abs_of_nonneg ht₀]
  exact (mul_le_mul_of_nonneg_left hPaid ht₀).trans_eq (mul_assoc t C.a T).symm

set_option linter.unusedVariables false in
theorem actual :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
      ∀ (H : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
        (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ),
      RootMaterial C E c t → ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      ∀ (depth : ℕ) (ξ : ℝ) (hist : ℕ→ℝ×ℝ) (step : ℕ) (ζ : Reduction C.p C.H)
        (k : ℝ→Joint (Space d)→ℝ) (mK : Measurable k.uncurry)
        (I M₀ : ℝ),0≤I → 0≤M₀ →
      ∀ (νRef : Measure (Space d)) [IsProbabilityMeasure νRef],
      let Λ := phaseLaw C.frame depth ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ hist (step+1)).1
      let μ := prior C
      let ν := fun q=>momentumObservedLaw Λ (precisionGain q) (√(1-(precisionGain q)^2))
      klDiv Λ (νRef.prod (stdGaussian (Space d)))≠⊤ →
      (∀ q,10≤q→ContDiff ℝ 2 (k q) ∧ (∀ y,0<k q y) ∧
        (ν q).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k q)) →
      let ρ := Real.sqrt (1-t^2)
      let T := M₀+I+Precision.ξ C.A C.k C.κ*(Data.excess Λ νRef).toReal+(Precision.ε₀ C.A C.k)^2
      let b := fun q=>column (H ▸ ζ : Reduction C.p (h+1)) 0 q
      let Γ := fun q=>observed Λ ζ 0 q H E
      let L := fun q y=>Real.log (obs E (raw (k q) (b q)) y/ref μ (ρ^2) (lift c).adjoint y)
      let Z := fun q=>observedMark (k q) q (b q) E
      let pairing₀ := fun p=>∫ y,⟪dx (fderiv ℝ (L (max 10 p)) y),Z (max 10 p) y⟫_ℝ ∂Γ (max 10 p)
      let old := fun p=>∫ z,oldProduct μ (k p) (precisionGain p) z ∂ν p
      let C₀ := ∫ p,old p ∂bracketMeasure C.L
      Integrable pairing₀ (bracketMeasure C.L) ∧
      |t*((∫ p,pairing₀ p ∂bracketMeasure C.L)-C₀)|≤(t*C.a)*T := by
  obtain ⟨A,hA⟩ := actual_uniform
  exact ⟨A,fun C hC=>hA (h:=h) C hC⟩

end
end ColdStartV13.V0808GainPureRootZeroPaid
#assert_standard_axioms ColdStartV13.V0808GainPureRootZeroPaid.actual
#print axioms ColdStartV13.V0808GainPureRootZeroPaid.actual

#assert_standard_axioms ColdStartV13.V0808GainPureRootZeroPaid.actual_uniform
