import ColdStartV13.VisitRetainedGaussianSplit
import ColdStartV13.VisitPositiveFibreScoreUniqueness
import ColdStartV13.VisitSparePhysicalLikelihood
namespace ColdStartV13.VisitNativeFibreScore
open Set Filter WithLp MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace ENNReal
open ColdStartV13.VisitNativeRetainedAffine ColdStartV13.VisitActualRetainedSource ColdStartV13.VisitRetainedGaussianSplit
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitGainNativeSpare ColdStartV13.VisitActualAngularMixed
open ColdStartV13.VisitAmbientGainPDE ColdStartV13.FisherHeatPointwise ColdStartV13.VisitSpareTranslation
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead ColdStartV13.VisitSparePhysical ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitNativeSpareReadSplit ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitPositiveFibreScoreUniqueness ColdStartV13.VisitSparePhysicalLikelihood
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock ColdStartV13.RetainedWarmLikelihood ColdStartV13.RelativeDeBruijn
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 1350000

def inputLikelihood {d n : ℕ} (k : Joint (Space d)→ℝ) (b : Fin n→ℝ) (x : State d n) : ℝ :=
  k (WithLp.toLp 2 (x.1,(lift b).adjoint x.2))

theorem inputLikelihood_C2 {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (b : Fin n→ℝ) :
    ContDiff ℝ 2 (inputLikelihood k b) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  change ContDiff ℝ 2 (k ∘ T ∘ (fun x : State d n=>(x.1,(lift b).adjoint x.2)))
  exact hk.comp (T.contDiff.comp (by fun_prop))

theorem fibre_direction {d n : ℕ} (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkpos : ∀x,0<k x)
    (b : Fin n→ℝ) (j : Fin n) (x : State d n) (y u : Space d) :
    fderiv ℝ (fun w=>Real.log (inputLikelihood k b (x+atom j w))) y u =
      b j * ⟪momentum k b (x+atom j y),u⟫_ℝ := by
  let M := fun w : Space d=>(lift b).adjoint x.2+b j • w
  have hM (w : Space d) : (lift b).adjoint (x+atom j w).2=M w := by
    change (lift b).adjoint (x.2+(atom j w).2)=_
    rw [map_add,read_atom]
  let g := fun z=>mid k (x.1,z)
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm
  have hg : ContDiff ℝ 2 g := ((hk.log (fun z=>(hkpos z).ne')).comp T.contDiff).comp (contDiff_const.prodMk contDiff_id)
  have hdM : HasFDerivAt M (b j • ContinuousLinearMap.id ℝ (Space d)) y :=
    ((hasFDerivAt_id y).const_smul (b j)).const_add ((lift b).adjoint x.2)
  have hd := ((hg.differentiable (by norm_num) (M y)).hasFDerivAt.comp y hdM).fderiv
  have hF : (fun w=>Real.log (inputLikelihood k b (x+atom j w)))=g ∘ M := by
    funext w
    change Real.log (k (WithLp.toLp 2 (x.1+0,(lift b).adjoint (x+atom j w).2)))=_
    rw [add_zero,hM]; rfl
  rw [hF,hd]
  change (fderiv ℝ g (M y)) (b j • u)=b j * ⟪momentum k b (x+atom j y),u⟫_ℝ
  rw [map_smul,smul_eq_mul,←inner_gradient_left]
  unfold momentum
  change b j * ⟪gradient g (M y),u⟫_ℝ=b j * ⟪gradient (fun z=>mid k (x.1+0,z)) ((lift b).adjoint (x+atom j y).2),u⟫_ℝ
  rw [hM,add_zero]

theorem observed_spare_read {n : ℕ} (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p) :
    observedColumn (spareCompletion η) (Fin.last n) (precisionGain p) (Fin.last n) =
      Real.sqrt (spareVariance (∑i,(η i)^2) p)/precisionGain p := by
  have hρ : 0<Real.sqrt (1-∑i,(η i)^2) := Real.sqrt_pos.mpr (by linarith)
  change ((if Fin.last n=Fin.last n then
    spareGain (spareCompletion η) (Fin.last n) (precisionGain p)*spareCompletion η (Fin.last n)
    else spareCompletion η (Fin.last n))/precisionGain p)=_
  rw [ite_eq_left rfl,native_gain η hη hp,spareCompletion,Fin.snoc_last,div_mul_cancel₀ _ hρ.ne']

theorem matched {d n : ℕ} (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkpos : ∀x,0<k x)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ν : Measure (State d (n+1))) [IsProbabilityMeasure ν]
    (K : Kernel (State d (n+1)) (Space d)) [IsMarkovKernel K] :
    let c := ∑i,(η i)^2
    let β := precisionGain p
    let j := Fin.last n
    let b := observedColumn (spareCompletion η) j β
    let m := contraction η ∘ C.symm
    let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))
    ((densityLaw Γ (inputLikelihood k b)).map C).map (split j) = ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p →
    ∀ᵐ R ∂ν, ∀ y u : Space d,
      ⟪Z k b C (filled j (R,y)),u⟫_ℝ/β =
        spareCovector (sourceSparePrior K (fun _=>c) m R) c p y u := by
  intro c β j b m Γ h
  let γ := stdGaussian (Space d)
  let μ := (Γ.map (erase j)).map C
  let f := fun z : State d (n+1)×Space d=>inputLikelihood k b (C.symm z.1+atom j z.2)
  let g := spareLikelihood K c m p
  have hfC := inputLikelihood_C2 k hk b
  have hf : Measurable f := hfC.continuous.measurable.comp
    ((hI.measurable.comp measurable_fst).add ((atom j).continuous.measurable.comp measurable_snd))
  have hf' (R : State d (n+1)) : Continuous (fun y=>f (R,y)) := by
    change Continuous (inputLikelihood k b ∘ (fun y=>C.symm R+atom j y))
    exact hfC.continuous.comp (by fun_prop)
  have hm : Measurable m := (contraction η).continuous.measurable.comp hI.measurable
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hC.measurable.aemeasurable).2
    ((Measure.isProbabilityMeasure_map_iff (erase_cont j).measurable.aemeasurable).2 inferInstance)
  let : γ.IsOpenPosMeasure := stdGauss_open
  let : IsMarkovKernel (sourceSpareKernel K (fun _=>c) m p) := sourceSpareKernel_markov K measurable_const hm p
  have hLaw := (split_density j C hC hI hs ht _ hfC.continuous.measurable).symm.trans h
  have hg' (a : State d (n+1)) : ContDiff ℝ 2 (fun y=>Real.log (g (a,y))) :=
    (spareLikelihood_law K hc₀ hη m hm hp a).2
  have hG (a : State d (n+1)) : Continuous (fun y=>g (a,y)) := by
    have q : Continuous (fun y : Space d=>Real.exp (Real.log (g (a,y)))) :=
      Real.continuous_exp.comp (hg' a).continuous
    convert q using 1
    funext y
    exact (Real.exp_log (Real.exp_pos _)).symm
  have hprop := proportional μ ν γ (sourceSpareKernel K (fun _=>c) m p) f g
    hf (spareLikelihood_measurable K c m hm p) hf' hG
    (fun z=>hkpos _) (fun z=>Real.exp_pos _) (fun a=>(spareLikelihood_law K hc₀ hη m hm hp a).1) hLaw.symm
  filter_upwards [hprop] with R hR
  obtain ⟨A,hA,hA'⟩ := hR
  intro y u
  have hD := log_derivative (fun y=>f (R,y)) (fun y=>g (R,y))
    (fun a=>Real.exp_pos _) hA hA' y ((hg' R).differentiable (by norm_num) y)
  have hD' := congrArg (fun T : Space d→L[ℝ]ℝ=>T u) hD
  have hE := fibre_direction k hk hkpos b j (C.symm R) y u
  change fderiv ℝ (fun w=>Real.log (inputLikelihood k b (C.symm R+atom j w))) y u =
    fderiv ℝ (fun w=>Real.log (Real.exp (ell (sourceSparePrior K (fun _=>c) m R) (absoluteGain c p) w))) y u at hD'
  simp only [Real.log_exp] at hD'
  rw [hE] at hD'
  have hbet := observed_spare_read η hη hp
  change b j=Real.sqrt (spareVariance c p)/β at hbet
  have hr : 0<Real.sqrt (spareVariance c p) := by
    apply Real.sqrt_pos.mpr
    unfold spareVariance
    have hβ₀ := (precisionGain_bounds hp).2.1
    unfold precisionGain at hβ₀
    rw [Real.sq_sqrt (show 0≤p/(1+p) by positivity)] at hβ₀
    linarith [show c≤1/128 from hη]
  rw [hbet] at hD'
  unfold spareCovector Z
  have hsym := inverse_atom C (atom j y) (fun x=>ht x y) R
  change ⟪momentum k b (C.symm (R+atom j y)),u⟫_ℝ/β = _
  rw [hsym,←hD']
  field_simp [hr.ne',(precisionGain_bounds hp).1.ne']
end
end ColdStartV13.VisitNativeFibreScore
#print axioms ColdStartV13.VisitNativeFibreScore.matched
