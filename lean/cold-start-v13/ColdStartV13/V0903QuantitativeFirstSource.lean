import ColdStartV13.V0903QuantitativeFirstStage
import ColdStartV13.V0903QuantitativeUpperTame
import ColdStartV13.V0903QuantitativeOmega
import ColdStartV13.VisitStackAuxiliaryFixedLengthDensity
import ColdStartV13.VisitStackAuxiliaryBPReindex
import ColdStartV13.VisitActualTameRetained
import ColdStartV13.VisitTerminalOriginalCompactEta
import ColdStartV13.HeatShortTimeDrops

/-! The first precision loss is paid by the very same whole-tree Ω integrand
at the sampled length. The normalized k is supplied by the all-p selection;
its value is not reselected for this projection. -/
namespace ColdStartV13.V0903QuantitativeFirstSource
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots VisitController
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitOuterArithmetic (sampleLength)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take measurable_take)
open VisitActualNativeMomentumEnergy (observedMark)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open scoped ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Native upper and diagonal entropies, before any precision average. -/
def fullKL {m d : ℕ} (prior : Measure (Space d)) (μ : Measure (State d (m+1)))
    (η : Fin m→ℝ) (p : ℝ) : ℝ≥0∞ :=
  let ν:=prior.prod ((stdGaussian (vec (Fin m×Fin d))).map V0903QuantitativeUpperReference.body)
  let γ:=stdGaussian (Space d)
  klDiv (V0903SpareKLReduction.upper μ (fun z=>(pack z).1) (peek (Fin.last m)) p (rho η)⁻¹)
    (ν.prod (γ.prod γ))

def diagonalKL {m d : ℕ} (prior : Measure (Space d)) (μ : Measure (State d (m+1)))
    (η : Fin m→ℝ) (i:Fin m) (p : ℝ) : ℝ≥0∞ :=
  let γ:=stdGaussian (Space d)
  let F:=lo (fun z:State d (m+1)=>z.1) (fun z j=>peek j.castSucc z)
    (peek (Fin.last m)) η i (1/p) p
  klDiv (((μ.prod γ).prod γ).map F) ((prior.prod γ).prod γ)

theorem actual {d : ℕ} (D:Data d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀x,0<k x)
    (v:Fin (M D.p (D.H-1))→ℝ) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let J:=smoothedPotential prior r
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let m:=physicalCount D.p h+Wn D.p h
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C
    let Kf:=fullKL prior' μ η p
    let K₁:=diagonalKL prior' μ η i p
    (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
      densityLaw (stdGaussian (Joint X)) k →
    Kf≠⊤ ∧ K₁≠⊤ ∧ 0≤Kf.toReal-K₁.toReal ∧ ENNReal.ofReal (Kf.toReal-K₁.toReal)≤
      ENNReal.ofReal (1/2)*V0903QuantitativeOmega.native D H Λ ζ C₀ C J k s p v := by
  intro h ξ X prior r prior' J Λ _ m s ζh e R η μ Kf K₁ lk
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,hξ,C',⟨T,eT,_⟩,cc,ic,_,sp,tr,rows,old⟩:=allOld D
  have eh : C=C' := Equiv.ext (fun x=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) x)
  rw [←eh] at cc ic sp tr old
  let : IsProbabilityMeasure μ := (old hist step time g₁ g₂ ζh).1
  have aR(j):0≤R j := (reduceAt_mem ζh (j.cast e)).1
  have bR(j):R j≤1 := (reduceAt_mem ζh (j.cast e)).2
  let β:=precisionGain p
  let b:=observedColumn (spareCompletion η) (Fin.last m) β
  let g:=obs C (raw k b)
  let Γ₀:=rawLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R p
  let hh:=congrArg (·+1) e
  let Γ:=(reindex hh Γ₀).map C
  let : IsProbabilityMeasure Γ₀:=VisitActualTameRetained.rawLaw_probability _ _ _ _ _ _ _ _ _ _ _ _ _
  have hP {n j:ℕ} (ee:n=j) (N:Measure (State d n)) [IsProbabilityMeasure N]:IsProbabilityMeasure (reindex ee N):=by
    subst j
    exact inferInstanceAs (IsProbabilityMeasure N)
  let := hP hh Γ₀
  let : IsProbabilityMeasure Γ := (Measure.isProbabilityMeasure_map_iff cc.continuous.measurable.aemeasurable).2 inferInstance
  obtain ⟨pc,pi⟩:=V0903QuantitativeUpperTame.canonical D C ec
  obtain ⟨lg,cg,pg,tg⟩:=V0903QuantitativeUpperTame.actual D.frame h hξ hist step (h+1) (Wn D.p h) time
    D.p1 g₁ g₂ (paths D.p h) (paths_inj D.p h) R aR bR hp k hk pk e C cc ic pc pi lk
  obtain ⟨_,_,price⟩:=pc
  have hm : HasMoment Γ:=VisitNativeObservedMoment.map_reindex_moment hh
    (VisitNativeObservedMoment.actual_raw_moment D.frame h hξ hist step (h+1) (Wn D.p h) time
      D.p1 g₁ g₂ (paths D.p h) (paths_inj D.p h) R aR bR hp) price.lip
  have law:=VisitStackAuxiliaryBPReindex.actual D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂
    (paths D.p h) R p e C cc.continuous sp tr
  have hη : ∑j,(η j)^2≤1/128:=(VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1
  have hr : 0<r:=by dsimp [r];norm_num
  have hr' : r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  let : IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  have hπ' := HeatShortTimeDrops.heatLaw_eq_gibbs_smoothed prior (sq_pos_of_pos hr)
  rw [Real.sqrt_sq hr.le] at hπ'
  obtain ⟨hJ,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have mark:=VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C ic.continuous k hk pk
  obtain ⟨kf,k₁,nonneg,gap⟩:=V0903QuantitativeFirstStage.actual μ Γ η i hη hp prior (sq_pos_of_pos hr)
    J (hJ.of_le (by norm_num)) hπ'.1 hπ'.2 C k g cg pg tg hm lg law.symm mark.measurable
  refine ⟨kf,k₁,nonneg,gap.trans (mul_le_mul_right ?_ _)⟩
  let f:=fun y=>ENNReal.ofReal (‖V0903QuantitativeArray.E g J k p b C y‖^2)
  have ma:Continuous (V0903QuantitativeResidual.array (X:=X) (A:=VisitArrayConditioning.ArraySpace (m+1) d)):=by
    unfold V0903QuantitativeResidual.array
    fun_prop
  have mE:Measurable (V0903QuantitativeArray.E g J k p b C):=
    (ma.measurable.comp (measurable_fderiv ℝ _)).sub ((VisitArrayConditioning.lift _).continuous.comp mark).measurable
  have mf:Measurable f:=(mE.norm.pow_const 2).ennreal_ofReal
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  have eb:b=column ζh s p :=
    congrArg (fun a : Fin m→ℝ=>observedColumn (spareCompletion a) (Fin.last m) (precisionGain p))
      (VisitStackAuxiliaryCompactColumn.literal ζh g₁ g₂).symm
  have eg : Γ=(wide Λ ζ s p).map (C ∘ take H) := by
    change Γ=densityLaw (vol d (m+1)) (obs C (raw k b)) at lg
    rw [lg,eb]
    exact (VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ H hs hp k hk pk lk C cc ic).1.symm
  change (∫⁻y,f y ∂Γ)≤_
  rw [eg,lintegral_map mf (cc.continuous.measurable.comp (measurable_take H))]
  apply lintegral_mono
  intro w
  simp only [f,g,Function.comp_apply,congrFun es (take H w),eb]
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))).trans (le_add_of_nonneg_right bot_le)
end
end ColdStartV13.V0903QuantitativeFirstSource
#assert_standard_axioms ColdStartV13.V0903QuantitativeFirstSource.actual
