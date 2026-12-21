import ColdStartV13.V0106ConditionalRead
import ColdStartV13.V0903QuantitativeScalarLength
import ColdStartV13.KineticActualHistoryAveragingCore
import ColdStartV13.KineticSourceHistoryParam
import ColdStartV13.KineticSourceClockSelectorCore
import ColdStartV13.KineticUnitReference
import ColdStartV13.ComparisonEntropySchedule
import ColdStartV13.V13PosteriorForce
import ColdStartV13.VisitMeanForceManuscriptPressure
import ColdStartV13.VisitMeanForceOriginalConditionalLaw
import ColdStartV13.ActualMeanSlope

/-! Transport the already-priced literal conditional mean force onto the
retained-history mean-slope kernel in the one-step entropy proposition.
The conditional momentum and both innovations come from the same phase. -/
namespace ColdStartV13.V0106HistoryPressure
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open VisitArrayConditioning VisitController ComparisonTableTree ComparisonPhysicalDraws
open ScheduledComparisonLaw ComparisonLengthContinuous ActualMeanSlope PhysicalLengthReplay
open VisitMeanForceOriginalConditionalLaw VisitMeanForceOriginalConditional
open VisitMeanForceLiteralPressureRead VisitMeanForcePressureGeometry
open VisitOuterArithmetic KineticLengthHistoryLaw RandomLengthDisintegration
open KineticActualHistoryAveraging KineticSourceHistoryParam KineticSourceClockSelector
open ComparisonMixedMoment (lengthParameters)
open ComparisonEntropySchedule
open ClockScheduledHstarPrice HeatFlowVelocity ScoreAlgebra
open GibbsCurvature ModerateInitializationEntropy HeatGapSmoothing
open VisitMeanForcePressurePolynomial VisitMeanForceSurvivalBudget
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The conditional distribution of the normalized impulse read by each
formalization is the same a.e. on the entering position marginal. -/
theorem mean_eq (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (h : ℕ→ℝ×ℝ) (j : ℕ) :
    let Λ := phaseLaw F n ξ h j
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F n ξ h j).1
    let s := observedLengths h j
    ∀ᵐ x ∂Λ.fst,meanSlope F n ξ h j x=g F (n+1) (Λ.condKernel x) x s := by
  intro Λ s
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F n ξ h j).1
  let Y := NoiseBlock p (n+1) d
  let G := baseLaw p (n+1) d
  let K := physicalKernel (p:=p) (H:=n+1) Λ
  let b : (X×(X×Y))→Input p (n+1) d := MeasurableEquiv.prodAssoc.symm
  let W := slopeGraph F n (h j).1 (h j).2
  let f := fun z : X×(X×Y) => (W (b z)).2
  obtain ⟨_,hLip⟩ := slopeGraph_lipschitz F n (h j).1 (h j).2
  have hW : Measurable W := hLip.continuous.measurable
  have hf : Measurable f := (hW.comp MeasurableEquiv.prodAssoc.symm.measurable).snd
  let : IsMarkovKernel K := inferInstanceAs (IsMarkovKernel (physicalKernel (p:=p) (H:=n+1) Λ))
  let T := (Kernel.id ×ₖ K).map f
  let : IsMarkovKernel T := Kernel.IsMarkovKernel.map _ hf
  have hJ : slopeJoint F n ξ h j=Λ.fst ⊗ₘ T := by
    rw [← V0106ConditionalRead.keep_map Λ.fst K hf,disintegrates Λ]
    unfold joint
    rw [Measure.map_map (measurable_fst.prodMk hf) MeasurableEquiv.prodAssoc.measurable]
    rfl
  have hfst : (slopeJoint F n ξ h j).fst=Λ.fst := by rw [hJ,Measure.fst_compProd]
  have hj : slopeJoint F n ξ h j=(slopeJoint F n ξ h j).fst ⊗ₘ T := by rw [hfst]; exact hJ
  have he := eq_condKernel_of_measure_eq_compProd T hj
  rw [hfst] at he
  filter_upwards [he] with x hx
  have hm : Measurable (fun z : X×Y=>((x,z.1),z.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  change (∫ y,y ∂(slopeJoint F n ξ h j).condKernel x)=_
  have hId : AEStronglyMeasurable (fun y : X => y) (((Kernel.id ×ₖ K) x).map f) :=
    continuous_id.aestronglyMeasurable
  rw [←hx,show T x=((Kernel.id ×ₖ K) x).map f from Kernel.map_apply _ hf x,
    integral_map hf.aemeasurable hId,
    V0106ConditionalRead.keep_kernel_apply K x,
    integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable,
    show K x=_ from kernel_apply (p:=p) (H:=n+1) Λ x]
  change (∫ y, (W ((x,y.1),y.2)).2 ∂(Λ.condKernel x).prod G) =
    ∫ z : Input p (n+1) d,(s/2)⁻¹ • (z.1.2-impulseAtLength F n s z)
      ∂((Λ.condKernel x).prod G).map (fun y : X×Y=>((x,y.1),y.2))
  have hPair : Measurable (fun z : Input p (n+1) d => (s,z)) :=
    measurable_const.prodMk measurable_id
  have hImp : Measurable (fun z : Input p (n+1) d => impulseAtLength F n s z) :=
    (impulseAtLength_continuous F n).measurable.comp hPair
  have hDiff : Measurable (fun z : Input p (n+1) d => z.1.2-impulseAtLength F n s z) :=
    measurable_fst.snd.sub hImp
  have hI : Measurable (fun z : Input p (n+1) d =>
      (s/2)⁻¹ • (z.1.2-impulseAtLength F n s z)) := by
    exact (continuous_const_smul ((s/2)⁻¹) :
      Continuous fun y : X => (s/2)⁻¹ • y).measurable.comp hDiff
  rw [integral_map hm.aemeasurable hI.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  change (length (h j).1 (h j).2)⁻¹ • ((y.1)-frozenImpulse F n (h j).1 (h j).2 ((x,y.1),y.2)) =
    (s/2)⁻¹ • (y.1-impulseAtLength F n s ((x,y.1),y.2))
  rw [show s/2=length (h j).1 (h j).2 from ComparisonPhaseMeasurable.historyLength_half_eq j h]
  rw [show impulseAtLength F n s ((x,y.1),y.2)=_ from impulseAtLength_actual F n (h j).1 (h j).2 _]

private theorem historyCondKernel_congr {μ ν : Measure (X×X)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : μ = ν) :
    μ.condKernel = ν.condKernel := by
  subst ν
  rfl

/-- The same retained prefix and same scalar length give the already
priced mean force; the target is the exact potential used by the source. -/
theorem history_eq (F : Frame p q L X) (n : ℕ) (ξ : ℝ) (h : ℕ→ℝ×ℝ) (j : ℕ)
    (V : X→ℝ) {s : ℝ} (hs : s∈Ico (1/32:ℝ) (1/16)) :
    let Λ := phaseLaw F n ξ h j
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F n ξ h j).1
    historyMeanGap F n ξ j V (pastLengths j h,s)=
      ∫ x,forceGap V x (gradient V x) (g F (n+1) (Λ.condKernel x) x s) ξ ∂Λ.fst := by
  intro Λ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment F n ξ h j).1
  obtain ⟨h',hP,hS⟩ := exists_realized_fresh_scalar j h hs
  let : IsProbabilityMeasure (phaseLaw F n ξ h' j) := (phaseLaw_hasMoment F n ξ h' j).1
  have ha : lengthParameters j h'=(pastLengths j h,s) := Prod.ext hP hS
  have hΛ : phaseLaw F n ξ h' j=Λ := by
    change phaseLaw F n ξ h' j = phaseLaw F n ξ h j
    rw [← phaseReplayLaw_eq_frozen, ← phaseReplayLaw_eq_frozen]
    congr 1
    funext y
    exact phaseReplay_congr_history F n ξ j y (fun i hi => congrFun hP (⟨i,hi⟩ : Fin j))
  rw [←ha,historyMeanGap_realized]
  have hm := mean_eq F n ξ h' j
  change ∀ᵐ x ∂(phaseLaw F n ξ h' j).fst,
    meanSlope F n ξ h' j x=g F (n+1) ((phaseLaw F n ξ h' j).condKernel x) x (observedLengths h' j) at hm
  have hKernel := historyCondKernel_congr hΛ
  rw [hKernel,hS] at hm
  have hMarginal : (phaseLaw F n ξ h' j).fst = Λ.fst := congrArg Measure.fst hΛ
  rw [hMarginal] at hm ⊢
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  rw [hx]

/-- The pressure bound holds at every realized phase, including the Gaussian
entrance. The right hand side uses the same original clock maximum as the
pre-noise error. No finite derivative or transport fit is postulated. -/
theorem pressure : ∃ A₀ : ℕ,∀ {d : ℕ} (C : Data d), A₀≤C.A →
    ∀ (h : ℕ→ℝ×ℝ) (j step : ℕ),
    let n := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let V := J (scaledPotential C.U C.a)
    let ν := gibbs V
    let Λ := phaseLaw C.frame n ξ h j
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame n ξ h j).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ENNReal.ofReal (ξ*(∫ s,historyMeanGap C.frame n ξ j V (pastLengths j h,s) ∂lengthScalarLaw))≤
      qPolynomial C.q⁻¹*(ENNReal.ofReal (ξ^2)*Data.excess Λ ν+
        ENNReal.ofReal C.a*pressureT C step Λ ν 0) := by
  obtain ⟨A₀,HH⟩ := VisitMeanForceFinalLiteralPressure.actual
  refine ⟨A₀,?_⟩
  intro d C hA h j step n ξ V ν Λ hKL
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame n ξ h j).1
  let H := fun s=>historyMeanGap C.frame n ξ j V (pastLengths j h,s)
  let G := fun s (x : Space d)=>forceGap V x (gradient V x) (g C.frame C.H (Λ.condKernel x) x s) ξ
  let W := scaledPotential C.U C.a
  have hW : Continuous W := C.hU.continuous.comp (continuous_id.const_smul (Real.sqrt C.a))
  have hi : Integrable (fun x => Real.exp (-W x)) volume :=
    scaled_integrable C.pars.1 (gibbs_integrable_of_mode
      (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode)
  have hsc : StrongConvexOn univ (C.a*C.κ⁻¹) W :=
    ColdStartV13.V13PosteriorForce.scaled_strongConvexOn C.pars.1.le C.hsc
  have hα := mul_pos C.pars.1 (inv_pos.mpr (zero_lt_one.trans_le C.hk))
  obtain ⟨hV,hIV,hSC,_,_,_⟩ := KineticUnitReference.actual_unit_reference hW hi hα hsc
  let : IsProbabilityMeasure ν := gibbs_probability hIV
  have hξ := VisitMeanForceManuscriptPressure.parameter_range C
  let α := C.a*C.κ⁻¹
  have hm : 0<α/(1+α) := div_pos hα (by change 0<1+C.a*C.κ⁻¹;linarith only [hα])
  have hG (s : ℝ) (x : Space d) : 0≤G s x := by
    let b := g C.frame C.H (Λ.condKernel x) x s
    have hG' := ShiftedPlaneAlgebra.conjugate_support
      (SourceShiftedPlane.finite_conjugate_of_strong_convex hm hV.continuous hSC b) x
    change 0≤V x+ShiftedPlaneAlgebra.conjugate V b-inner ℝ b x+‖b-gradient V x‖^2/(2*ξ)
    have hξn : 0 ≤ ξ := hξ.1.le
    have hsq : 0 ≤ ‖b-gradient V x‖^2/(2*ξ) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hξn)
    linarith only [hG',hsq]
  have hHH (s : ℝ) : 0≤H s := historyMeanGap_nonnegative C.frame n ξ j hξ.1.le hV.continuous hm hSC _
  have hpos : 0<C.H := by have := C.k16; unfold Data.H;omega
  have hHeq : ∀ᵐ s ∂lengthScalarLaw, H s=∫ x,G s x ∂Λ.fst := by
    filter_upwards [fresh_scalar_supported] with s hs
    have eh : n+1=C.H := by unfold n;omega
    simpa only [H,G,eh] using history_eq C.frame n ξ h j V hs
  have hb := HH C hA step Λ (phaseLaw_hasMoment C.frame n ξ h j).2 ν hKL 0 ξ hξ.1 hξ.2
  rw [V0903QuantitativeScalarLength.actual d step] at hb
  change ENNReal.ofReal (ξ*(∫ s,H s ∂lengthScalarLaw))≤_
  rw [← integral_const_mul]
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal (ξ*H s) ∂lengthScalarLaw :=
      V0106ConditionalRead.ofReal_integral_le lengthScalarLaw (fun s=>mul_nonneg hξ.1.le (hHH s))
    _ ≤ ∫⁻ s,∫⁻ x,ENNReal.ofReal (ξ*G s x) ∂Λ.fst ∂lengthScalarLaw := by
      apply lintegral_mono_ae
      filter_upwards [hHeq] with s hs
      rw [hs,←integral_const_mul]
      exact V0106ConditionalRead.ofReal_integral_le Λ.fst (fun x=>mul_nonneg hξ.1.le (hG s x))
    _ ≤ _ := hb

end
end ColdStartV13.V0106HistoryPressure

#assert_standard_axioms ColdStartV13.V0106HistoryPressure.history_eq

#assert_standard_axioms ColdStartV13.V0106HistoryPressure.pressure
