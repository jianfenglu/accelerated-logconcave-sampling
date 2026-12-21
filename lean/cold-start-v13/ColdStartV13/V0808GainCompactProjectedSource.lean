import ColdStartV13.ConditionalFibres
import ColdStartV13.HeatMarkCoupling
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainCompactSourceBridge
import ColdStartV13.VisitSourceSpareScoreProjection
import ColdStartV13.VisitSpareTranslation
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Canonical identification of the literal fixed-length score on its own
p-independent source, not a high/low surrogate. Gaussian splitting, positive
fibre uniqueness and derivative formulas follow the original pinned modules. -/
namespace ColdStartV13.V0808GainCompactCanonicalMark
namespace Spare
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitParametricRetainedMap ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.RelativeDeBruijn ColdStartV13.HeatEquation ColdStartV13.VisitComplementDensity
noncomputable section
set_option maxHeartbeats 1000000
variable {A I : Type*} [MeasurableSpace A] [Fintype I]
local notation "X" => V I

theorem stdGauss_open : (stdGaussian X).IsOpenPosMeasure := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  have hm := (stdDensity_contDiff (E:=X)).continuous.measurable.ennreal_ofReal
  have hpos : ∀ᵐ x : X ∂(volume : Measure X), ENNReal.ofReal (stdDensity x) ≠ 0 :=
    Eventually.of_forall (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
  exact (withDensity_absolutelyContinuous' hm.aemeasurable hpos).isOpenPosMeasure

def spareLikelihood (K : Kernel A X) (c : ℝ) (m : A→X) (p : ℝ) (z : A×X) : ℝ :=
  Real.exp (ell (sourceSparePrior K (fun _=>c) m z.1) (absoluteGain c p) z.2)

theorem spareLikelihood_measurable (K : Kernel A X) [IsMarkovKernel K] (c : ℝ)
    (m : A→X) (hm : Measurable m) (p : ℝ) :
    Measurable (spareLikelihood K c m p) := by
  let N := sourceSparePrior K (fun _=>c) m
  let β := absoluteGain c p
  let v := 1-β^2
  let : IsMarkovKernel N := sourceSparePrior_markov K measurable_const hm
  let S := retainingMap N (fun q : A×X=>β • q.2)
  have hS : Measurable (fun q : A×X=>β • q.2) := by fun_prop
  let : IsMarkovKernel S := retainingMap_markov N hS
  have hw : Measurable (fun z : (A×X)×X => weight v z.1.2 z.2) := by unfold weight; fun_prop
  let η : Kernel (A×X) X := S.comap Prod.fst measurable_fst
  have hZs : StronglyMeasurable (fun z : A×X=>∫ r,weight v z.2 r ∂S z.1) :=
    hw.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  have hZ := hZs.measurable
  have hEQ : spareLikelihood K c m p = fun z : A×X =>
    Real.exp (Real.log (prefactor X v * (∫ r,weight v z.2 r ∂S z.1)) -
      Real.log (prefactor X 1) + ‖z.2‖^2/2) := by
    funext z
    have h := retainingMap_apply N hS z.1
    unfold spareLikelihood ell density normalizer
    rw [h]
    rfl
  rw [hEQ]
  exact (((measurable_const.mul hZ).log.sub measurable_const).add ((measurable_snd.norm.pow_const 2).div_const 2)).exp

theorem spareLikelihood_law (K : Kernel A X) [IsMarkovKernel K] {c : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (m : A→X) (hm : Measurable m) {p : ℝ} (hp : 10≤p) (z : A) :
    let k := spareLikelihood K c m p
    sourceSpareKernel K (fun _=>c) m p z=(stdGaussian X).withDensity (fun y=>ENNReal.ofReal (k (z,y))) ∧
    ContDiff ℝ 2 (fun y=>Real.log (k (z,y))) := by
  intro k
  let P := sourceSparePrior K (fun _=>c) m z
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) := sourceSparePrior_markov K measurable_const hm
  let : IsProbabilityMeasure P := inferInstance
  have hβ : (absoluteGain c p)^2<1 := by
    have h := physical_noise_lower hc₀ hc₁ hp
    exact sub_pos.mp ((show 0<(1:ℝ)/(2*p) by positivity).trans_le h)
  refine ⟨?_,?_⟩
  · rw [sourceSpareKernel_apply K measurable_const hm p z (by linarith),physical_law_is_absolute_observation]
    exact retainedLaw_eq_tilted_reference_density P hβ
  · change ContDiff ℝ 2 (fun y=>Real.log (Real.exp (ell P (absoluteGain c p) y)))
    simp only [Real.log_exp]
    exact ell_contDiff P hβ
end
end Spare
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitSpareRead ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitRankOneGaussian ColdStartV13.ComparisonPhysicalDraws ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitAmbientGainPDE ColdStartV13.VisitSpareTranslation
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.VisitPositiveFibreScoreUniqueness
open ColdStartV13.VisitSourceSpareScoreProjection ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark.Spare
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal Gradient RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000

def momentum {d n : ℕ} (k : Joint (Space d)→ℝ) (c : Fin n→ℝ) (x : State d n) :=
  gradient (fun y=>mid k (x.1,y)) ((lift c).adjoint x.2)

def Z {d n : ℕ} (k : Joint (Space d)→ℝ) (b : Fin n→ℝ) (C : State d n≃State d n) :=
  momentum k b ∘ C.symm

def filled {d n : ℕ} (j : Fin n) (z : State d n×Space d) : State d n := z.1+atom j z.2
theorem filled_cont {d n : ℕ} (j : Fin n) : Continuous (filled (d:=d) j) := by
  unfold filled
  fun_prop

theorem filled_split {d n : ℕ} (j : Fin n) (x : State d n) : filled j (split j x)=x := by
  unfold filled split erase
  exact sub_add_cancel _ _

theorem read_adj {d n : ℕ} (j : Fin n) (w : ArraySpace n d) :
    (lift (basis j)).adjoint w=readBlock j w := by
  ext i
  rw [basis_adjoint,readBlock_apply]

theorem erase_as_rem {d n : ℕ} (j : Fin n) (w : State d n) :
    erase j w=(w.1,remainder (lift (basis j)) w.2) := by
  apply Prod.ext (by change w.1-0=w.1; rw [sub_zero])
  change w.2-lift (basis j) (readBlock j w.2)=remainder (lift (basis j)) w.2
  rw [←read_adj,show remainder (lift (basis j)) w.2=w.2-lift (basis j) ((lift (basis j)).adjoint w.2) from rfl]

theorem gaussian_factor {d n : ℕ} (j : Fin n) :
    let γ := stdGaussian (Space d)
    let Γ := γ.prod (stdGaussian (ArraySpace n d))
    Γ.map (split j) = (Γ.map (erase j)).prod γ := by
  intro γ Γ
  let J := lift (d:=d) (basis j)
  let μ := stdGaussian (ArraySpace n d)
  let K := fun z : ArraySpace n d => (remainder J z,J.adjoint z)
  let A : (Space d×ArraySpace n d)×Space d ≃ᵐ Space d×(ArraySpace n d×Space d) := MeasurableEquiv.prodAssoc
  have hJ := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hI : μ.map K=(μ.map (remainder J)).prod γ := by
    have hi := (projection_indep_remainder J hJ).symm
    have hh := (indepFun_iff_map_prod_eq_prod_map_map (remainder J).continuous.aemeasurable J.adjoint.continuous.aemeasurable).1 hi
    rw [projection_stdGaussian J hJ] at hh
    exact hh
  have hK : Measurable K := (remainder J).continuous.measurable.prodMk J.adjoint.continuous.measurable
  have hE : erase (d:=d) j=Prod.map id (remainder J) := funext (erase_as_rem j)
  have hS : split (d:=d) j=A.symm ∘ Prod.map id K := by
    funext x
    exact Prod.ext (erase_as_rem j x) ((read_adj j x.2).symm)
  change (γ.prod μ).map (split j)=((γ.prod μ).map (erase j)).prod γ
  rw [hS,hE,←Measure.map_map A.symm.measurable (measurable_id.prodMap hK),
    ←Measure.map_prod_map γ μ measurable_id hK,
    ←Measure.map_prod_map γ μ measurable_id (remainder J).continuous.measurable,
    Measure.map_id,hI]
  exact (measurePreserving_prodAssoc γ (μ.map (remainder J)) γ).symm.map_eq

theorem map_density_leftInverse {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (S : A→B) (T : B→A) (hS : Measurable S) (hT : Measurable T)
    (ht : Function.LeftInverse T S) (h : A→ℝ≥0∞) (hh : Measurable h) :
    (μ.withDensity h).map S=(μ.map S).withDensity (h ∘ T) := by
  ext U hU
  rw [Measure.map_apply hS hU,withDensity_apply _ (hS hU),withDensity_apply _ hU]
  rw [←lintegral_indicator (hS hU),←lintegral_indicator hU,
    lintegral_map ((hh.comp hT).indicator hU) hS]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,Function.comp_apply,ht x]
  rfl

theorem split_density {d n : ℕ} (j : Fin n) (C : State d n≃State d n)
    (hC : Continuous C) (hi : Continuous C.symm)
    (hs : ∀x,peek j (C x)=peek j x)
    (ht : ∀x w,C (x+atom j w)=C x+atom j w)
    (f : State d n→ℝ) (hf : Measurable f) :
    let γ := stdGaussian (Space d)
    let Γ := γ.prod (stdGaussian (ArraySpace n d))
    let μ := (Γ.map (erase j)).map C
    ((densityLaw Γ f).map C).map (split j) =
      (μ.prod γ).withDensity (fun z=>ENNReal.ofReal (f (C.symm z.1+atom j z.2))) := by
  intro γ Γ μ
  let F := Prod.map C (id : Space d→Space d)
  let S := split (d:=d) j
  let B := filled (d:=d) j
  let I := Prod.map C.symm (id : Space d→Space d)
  have hF : Measurable F := hC.measurable.prodMap measurable_id
  have hI : Measurable I := hi.measurable.prodMap measurable_id
  have hS : Measurable S := (split_cont j).measurable
  have hB : Measurable B := (filled_cont j).measurable
  have hB' : Function.LeftInverse B S := filled_split j
  have hI' : Function.LeftInverse I F := fun x=>Prod.ext (Equiv.symm_apply_apply C x.1) rfl
  have hSC : split j ∘ C = F ∘ S := funext (split_C C j hs ht)
  change (((Γ.withDensity (ENNReal.ofReal ∘ f)).map C).map (split j)) = _
  rw [Measure.map_map hS hC.measurable,hSC,←Measure.map_map hF hS,
    map_density_leftInverse Γ S B hS hB hB' _ (ENNReal.measurable_ofReal.comp hf),
    map_density_leftInverse _ F I hF hI hI' _ ((ENNReal.measurable_ofReal.comp hf).comp hB),
    gaussian_factor,←Measure.map_prod_map _ _ hC.measurable measurable_id,Measure.map_id]
  rfl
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
theorem matched_read {d n : ℕ} (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (k : Joint (Space d)→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (C : State d (n+1)≃State d (n+1)) (hC : Continuous C) (hI : Continuous C.symm)
    (hs : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (ht : ∀x u,C (x+atom (Fin.last n) u)=C x+atom (Fin.last n) u)
    (ν : Measure (State d (n+1))) [IsProbabilityMeasure ν] (K : Kernel (State d (n+1)) (Space d))
    [IsMarkovKernel K] :
    let c := ∑i,(η i)^2
    let j := Fin.last n
    let b := observedColumn (spareCompletion η) j (precisionGain p)
    let m := contraction η ∘ C.symm
    let Γ := (stdGaussian (Space d)).prod (stdGaussian (ArraySpace (n+1) d))
    ((densityLaw Γ (inputLikelihood k b)).map C).map (split j) =
      ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p →
    ∀ᵐ R ∂ν,∀y u : Space d,
      ⟪observedMark k p b C (filled j (R,y)),u⟫_ℝ =
        spareCovector (sourceSparePrior K (fun _=>c) m R) c p y u := by
  intro c j b m Γ hLaw
  have h := matched η hη hp k hk hkP C hC hI hs ht ν K hLaw
  filter_upwards [h] with R hR
  intro y u
  have hN : observedMark k p b C (filled j (R,y)) =
      (precisionGain p)⁻¹ • Z k b C (filled j (R,y)) := by
    unfold observedMark score Z momentum
    exact map_smul (toDual ℝ (Space d)).symm _ _
  rw [hN,real_inner_smul_left]
  simpa only [div_eq_mul_inv,mul_comm] using hR y u

open ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.OUIntegratedMark (ouMark)
open InformationTheory

variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

/-- The very same two native high and low scores on one retained side in the
real fixed-length bank, at every pertinent pair of real precisions. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hi : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    (k : ℝ→Joint X→ℝ) (hk : ∀ b,10≤b→ContDiff ℝ 2 (k b)) (hkP : ∀ b,10≤b→∀ z,0<k b z)
    (hLaw : ∀ b,10≤b→ (momentumObservedLaw Λ (precisionGain b) (Real.sqrt (1-(precisionGain b)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k b)) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)
    MemLp (z v) 2 (M.fst ⊗ₘ K) ∧
    ∀ᵐ R ∂M.fst, ∀ y u : X, ⟪z p (R,y),u⟫_ℝ =
      ouMark (K R) (fun w=>⟪z v (R,w),u⟫_ℝ) (ouPrecisionClock c v p) y := by
  intro η c m ρ M K z
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  have hη : mass η≤1/128 := by
    change mass (physicalCoeffs _ s)≤1/128
    rw [physical_mass]
    exact (retained_mass hg _ s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hm : Measurable m := (contraction η).continuous.measurable.comp hi.measurable
  have hv := hp.trans hpv.le
  have hp' := V0808GainCompactSourceHigh.actual Λ ν hKL hg ζ hH hs E hE hi hsp ht hp (k p)
    (hk p hp) (hkP p hp) (hLaw p hp)
  have hv' := V0808GainCompactSourceHigh.actual Λ ν hKL hg ζ hH hs E hE hi hsp ht hv (k v)
    (hk v hv) (hkP v hv) (hLaw v hv)
  refine ⟨hv'.2,?_⟩
  have hP := matched_read η hη hp (k p) (hk p hp) (hkP p hp) E hE hi hsp ht M.fst M.condKernel hp'.1
  have hV := matched_read η hη hv (k v) (hk v hv) (hkP v hv) E hE hi hsp ht M.fst M.condKernel hv'.1
  filter_upwards [hP,hV] with R hR hU
  intro y u
  have hh := actual_spare_kernel_relative_projection M.condKernel measurable_const hm hp hpv R hc₀ hη y u
  have hf : (fun w=>⟪z v (R,w),u⟫_ℝ)=
      fun w=>spareCovector (sourceSparePrior M.condKernel (fun _=>c) m R) c v w u :=
    funext (fun w=>hU w u)
  rw [hf]
  exact (hR y u).trans hh

end
end ColdStartV13.V0808GainCompactCanonicalMark
#assert_standard_axioms ColdStartV13.V0808GainCompactCanonicalMark.matched_read
#print axioms ColdStartV13.V0808GainCompactCanonicalMark.matched_read
#assert_standard_axioms ColdStartV13.V0808GainCompactCanonicalMark.actual
#print axioms ColdStartV13.V0808GainCompactCanonicalMark.actual



/-! Reindexing the true retained pair by the observed array neither changes
the conditional source nor loses the actual upper score's L² control. -/
namespace ColdStartV13.V0808GainCompactSideMark
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark (filled filled_cont)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1250000

def side {n d : ℕ} (z : State d n×Space d) : ArraySpace n d×(Space d×Space d) :=
  (z.1.2,(z.1.1,z.2))
theorem side_measurable {d n : ℕ} : Measurable (side (d:=d) (n:=n)) := by unfold side; fun_prop
theorem map_retained {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (ν : Measure A) [IsFiniteMeasure ν] (K : Kernel A E) [IsMarkovKernel K] (e : A≃ᵐ B) :
    (ν ⊗ₘ K).map (Prod.map e id)=ν.map e ⊗ₘ (K.comap e.symm e.symm.measurable) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have h1 : Measurable (Prod.map e id : A×E→B×E) := e.measurable.prodMap measurable_id
  have h2 : Measurable (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) := by
    exact hg.lintegral_kernel_prod_right' (κ:=K.comap e.symm e.symm.measurable)
  rw [lintegral_map hg h1]
  change (∫⁻ a : A×E, (g ∘ Prod.map e id) a ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd (hg.comp h1),
    Measure.lintegral_compProd hg,show (fun y : B=>∫⁻ z,g (y,z) ∂(K.comap e.symm e.symm.measurable) y)=
      (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) from rfl,lintegral_map h2 e.measurable]
  simp only [Prod.map_apply,id_eq,MeasurableEquiv.symm_apply_apply,Function.comp_apply]

variable {d n : ℕ}

def retainedSwap (ν : Measure (State d n)) : Measure (ArraySpace n d×Space d) :=
  ν.map MeasurableEquiv.prodComm

theorem retainedSwap_prob (ν : Measure (State d n)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (retainedSwap ν) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodComm.measurable.aemeasurable).2 inferInstance

def sideSpareKernel (K : Kernel (State d n) (Space d)) :
    Kernel (ArraySpace n d×Space d) (Space d) :=
  K.comap Prod.swap measurable_swap

theorem sideSpareKernel_markov (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    IsMarkovKernel (sideSpareKernel K) := by
  unfold sideSpareKernel
  infer_instance

theorem actual_factor (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    (ν ⊗ₘ K).map side=R.fst ⊗ₘ (R.condKernel ⊗ₖ sideSpareKernel K) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let e : State d n ≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  let S := sideSpareKernel K
  let : IsMarkovKernel S := sideSpareKernel_markov K
  let A : (ArraySpace n d×Space d)×Space d ≃ᵐ ArraySpace n d×(Space d×Space d) :=
    MeasurableEquiv.prodAssoc
  have hE : (ν ⊗ₘ K).map (Prod.map e id)=R ⊗ₘ S := map_retained ν K e
  have hSide : side (d:=d) (n:=n)=A ∘ Prod.map e id := rfl
  rw [hSide,←Measure.map_map A.measurable (e.measurable.prodMap measurable_id),hE]
  conv_lhs => rw [←R.disintegrate R.condKernel]
  exact Measure.compProd_assoc'

/-- A genuine global tested-score projection can be used at a.e. fixed
retained array state, under the same exact physical (X,spare) fibre. -/
theorem projection_fibres (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K]
    (H L : State d n×Space d→Space d) {t : ℝ}
    (h : ∀ᵐ R ∂ν, ∀ y u : Space d, ⟪L (R,y),u⟫_ℝ=
      ouMark (K R) (fun w=>⟪H (R,w),u⟫_ℝ) t y) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst, ∀ᵐ x ∂R.condKernel a, ∀ y u : Space d,
      ⟪L ((x,a),y),u⟫_ℝ=ouMark (sideSpareKernel K (a,x)) (fun w=>⟪H ((x,a),w),u⟫_ℝ) t y := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  have hF : Measure.QuasiMeasurePreserving (Prod.swap : ArraySpace n d×Space d→State d n) R ν := by
    refine ⟨measurable_swap,?_⟩
    have he : R.map Prod.swap=ν := by
      unfold R retainedSwap
      rw [Measure.map_map measurable_swap MeasurableEquiv.prodComm.measurable]
      exact Measure.map_id
    rw [he]
  have h' := hF.ae h
  rw [←R.disintegrate R.condKernel] at h'
  exact Measure.ae_ae_of_ae_compProd h'
theorem side_high (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K]
    (H L : State d n×Space d→Space d) {t : ℝ}
    (hM : StronglyMeasurable H) (hI : MemLp H 2 (ν ⊗ₘ K))
    (h : ∀ᵐ R ∂ν, ∀ y u : Space d, ⟪L (R,y),u⟫_ℝ=
      ouMark (K R) (fun w=>⟪H (R,w),u⟫_ℝ) t y) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K
    ∀ᵐ a ∂R.fst,
      MemLp (fun z : Space d×Space d=>H ((z.1,a),z.2)) 2 ((R.condKernel ⊗ₖ κ) a) ∧
      ∀ᵐ x ∂R.condKernel a,∀ y u : Space d, ⟪L ((x,a),y),u⟫_ℝ=
        ouMark (κ (a,x)) (fun w=>⟪H ((x,a),w),u⟫_ℝ) t y := by
  intro R κ
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel κ := sideSpareKernel_markov K
  let J := R.condKernel ⊗ₖ κ
  let F := fun z : ArraySpace n d×(Space d×Space d)=>H ((z.2.1,z.1),z.2.2)
  have hF : StronglyMeasurable F := hM.comp_measurable (by fun_prop)
  have hLp : MemLp F 2 (R.fst ⊗ₘ J) := by
    rw [←actual_factor ν K]
    exact (memLp_map_measure_iff hF.aestronglyMeasurable side_measurable.aemeasurable).2 hI
  have hi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hLp
  have hCond := (Measure.integrable_compProd_iff (by fun_prop :
    AEStronglyMeasurable (fun z=>‖F z‖^2) (R.fst ⊗ₘ J))).1 hi
  filter_upwards [hCond.1,projection_fibres ν K H L h] with a ha hp
  have hC : StronglyMeasurable (fun z : Space d×Space d=>H ((z.1,a),z.2)) := hM.comp_measurable (by fun_prop)
  exact ⟨(memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).2 ha,hp⟩
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

/-- The very same two native high and low scores on one retained side in the
real fixed-length bank, at every pertinent pair of real precisions. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hi : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    (k : ℝ→Joint X→ℝ) (hk : ∀ b,10≤b→ContDiff ℝ 2 (k b)) (hkP : ∀ b,10≤b→∀ z,0<k b z)
    (hLaw : ∀ b,10≤b→ (momentumObservedLaw Λ (precisionGain b) (Real.sqrt (1-(precisionGain b)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k b)) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)

    letI : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp hi.measurable) v
    let R := retainedSwap M.fst
    letI := retainedSwap_prob M.fst
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K
    ∀ᵐ a ∂R.fst,
      MemLp (fun w : X×X=>z v ((w.1,a),w.2)) 2 ((R.condKernel ⊗ₖ κ) a) ∧
      ∀ᵐ x ∂R.condKernel a,∀y u : X, ⟪z p ((x,a),y),u⟫_ℝ =
        ouMark (κ (a,x)) (fun w=>⟪z v ((x,a),w),u⟫_ℝ) (ouPrecisionClock c v p) y := by
  intro η c m ρ M K z R κ
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  let : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
    ((contraction η).continuous.measurable.comp hi.measurable) v
  have hv := hp.trans hpv.le
  have hz : StronglyMeasurable (z v) := ((VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark v
    (column (hH ▸ ζ : Reduction grid (h+1)) s v) E hi (k v) (hk v hv) (hkP v hv)).comp
      (filled_cont (Fin.last n))).stronglyMeasurable
  obtain ⟨hZ,hS⟩ := V0808GainCompactCanonicalMark.actual Λ ν hKL hg ζ hH hs E hE hi hsp ht hp hpv k hk hkP hLaw
  exact side_high M.fst K (z v) (z p) hz hZ hS

end
end ColdStartV13.V0808GainCompactSideMark
#assert_standard_axioms ColdStartV13.V0808GainCompactSideMark.actual
#print axioms ColdStartV13.V0808GainCompactSideMark.actual



/-! The conditional expectation is on the true (same retained X, lower
spare) observation, at fixed retained array, with the genuine joint high
mark from the preceding compact source theorem. -/
namespace ColdStartV13.V0808GainCompactSideCE
namespace Core
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.OUIntegratedMark ColdStartV13.OUJointMark ColdStartV13.GaussianConvolution
open ColdStartV13.HeatMarkCoupling ColdStartV13.OUGradientBudget ColdStartV13.ConditionalFibres
open private clock_pos from ColdStartV13.OUIntegratedMark
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

local notation "S" => (ℝ × A) × E

omit [FiniteDimensional ℝ F] in
theorem kernel_ouMark_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A × E → F) (hf : StronglyMeasurable f) :
    Measurable (fun z : S => ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1 z.2) := by
  let K : Kernel S E := κ.comap (fun z : S => z.1.2) (measurable_snd.comp measurable_fst)
  let W := fun q : S × E => Real.exp
    (-‖q.2-Real.exp q.1.1.1 • q.1.2‖^2/(2*(√(clock q.1.1.1))^2))
  have hW : Measurable W := by unfold W clock; fun_prop
  have hF : StronglyMeasurable (fun q : S × E => f (q.1.1.2,q.2)) :=
    hf.comp_measurable (((measurable_snd.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
  have hn : Measurable (fun z : S => ∫ y, W (z,y) • f (z.1.2,y) ∂K z) :=
    (hW.stronglyMeasurable.smul hF).integral_kernel_prod_right'.measurable
  have hd : Measurable (fun z : S => ∫ y, W (z,y) ∂K z) :=
    hW.stronglyMeasurable.integral_kernel_prod_right'.measurable
  have he (z : S) : ouMark (κ z.1.2) (fun y => f (z.1.2,y)) z.1.1 z.2 =
      (∫ y, W (z,y) ∂K z)⁻¹ • (∫ y, W (z,y) • f (z.1.2,y) ∂K z) := by
    unfold ouMark heatMark posterior W K
    rw [integral_tilted,← integral_smul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp [div_eq_inv_mul, mul_comm, smul_smul]
  simp_rw [he]
  exact hd.inv.smul hn

variable [CompleteSpace F]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem physical_ou_condExp (p : Measure E) [IsProbabilityMeasure p]
    {t : ℝ} (ht : 0<t) {f : E → F} (hfM : StronglyMeasurable f) (hf : Integrable f p) :
    (p.prod (stdGaussian E))[fun z : E×E => f z.1 |
      (inferInstance : MeasurableSpace E).comap (observedPair t)] =ᵐ[p.prod (stdGaussian E)]
      fun z => ouMark p f t (observedPair t z) := by
  let Y := fun z : E×E => z.1 + √(clock t) • z.2
  have hY : Measurable Y := by unfold Y; fun_prop
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  have hMap : (p.prod (stdGaussian E)).map (fun z => (Y z,z.1)) =
      ColdStartV13.GaussianPosterior.observationJoint p (√(clock t)) := rfl
  have ht' := clock_pos ht
  have he := condExp_eq_posterior_of_joint (p.prod (stdGaussian E)) p
    measurable_fst hY (Real.sqrt_pos.mpr ht') hMap hfM hf
  have hInv (z : E×E) : Real.exp t • observedPair t z = Y z := by
    rw [observedPair,smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
  have hC : (inferInstance : MeasurableSpace E).comap (observedPair (E:=E) t) =
      (inferInstance : MeasurableSpace E).comap Y := by
    apply le_antisymm
    · change (inferInstance : MeasurableSpace E).comap
        ((fun z : E => Real.exp (-t) • z) ∘ Y) ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable (fun z : E => Real.exp (-t) • z)).comap_le
    · have hComp : Y = (fun z : E => Real.exp t • z) ∘ observedPair t := by
        funext z
        change Y z = Real.exp t • observedPair t z
        exact (hInv z).symm
      rw [hComp,← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (by fun_prop : Measurable (fun z : E => Real.exp t • z)).comap_le
  rw [hC]
  refine he.trans (Filter.Eventually.of_forall fun z => ?_)
  change (∫ x, f x ∂ColdStartV13.GaussianConvolution.posterior p (√(clock t)) (Y z)) =
    ∫ x, f x ∂ColdStartV13.GaussianConvolution.posterior p (√(clock t))
      (Real.exp t • observedPair t z)
  rw [hInv]

set_option maxHeartbeats 600000 in
/-- Canonical joint OU conditional expectation on the actual lower
realization with retained first coordinate, not a conditional premise. -/
theorem retained_physical_ou_condExp
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    {t : ℝ} (ht : 0<t) {f : A×E → F} (hfM : StronglyMeasurable f)
    (hf : Integrable f (ν ⊗ₘ κ)) :
    let η := κ.prod (Kernel.const A (stdGaussian E))
    let μ := ν ⊗ₘ η
    let Z := fun z : A×(E×E) => (z.1,observedPair t z.2)
    μ[fun z : A×(E×E) => f (z.1,z.2.1) |
      (inferInstance : MeasurableSpace (A×E)).comap Z] =ᵐ[μ]
      fun z => ouMark (κ z.1) (fun y => f (z.1,y)) t (observedPair t z.2) := by
  intro η μ Z
  let F₀ := fun z : A×(E×E) => f (z.1,z.2.1)
  let g := fun z : A×E => ouMark (κ z.1) (fun y => f (z.1,y)) t z.2
  have hG : StronglyMeasurable g :=
    ((kernel_ouMark_measurable κ f hfM).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hO : Measurable (observedPair (E:=E) t) := by unfold observedPair; fun_prop
  have hF₀m : StronglyMeasurable F₀ :=
    hfM.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hfi := (Measure.integrable_compProd_iff hf.aestronglyMeasurable).1 hf
  have hF : Integrable F₀ μ := by
    apply (Measure.integrable_compProd_iff hF₀m.aestronglyMeasurable).2
    constructor
    · filter_upwards [hfi.1] with x hx
      change Integrable (fun y : E×E => f (x,y.1)) (η x)
      rw [show η x = (κ x).prod (stdGaussian E) by
        unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
      exact hx.comp_fst (stdGaussian E)
    · change Integrable (fun x => ∫ z, ‖f (x,z.1)‖ ∂η x) ν
      apply hfi.2.congr
      filter_upwards [hfi.1] with x hx
      rw [show η x = (κ x).prod (stdGaussian E) by
        unfold η; rw [Kernel.prod_apply,Kernel.const_apply], integral_prod _ (hx.norm.comp_fst _)]
      simp [probReal_univ]
  have hFib : ∀ᵐ x ∂ν, (fun z => g (x,observedPair t z)) =ᵐ[η x]
      (η x)[fun z : E×E => F₀ (x,z) |
        (inferInstance : MeasurableSpace E).comap (observedPair t)] := by
    filter_upwards [hfi.1] with x hx
    rw [show η x = (κ x).prod (stdGaussian E) by
      unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
    exact (physical_ou_condExp (κ x) ht
      (hfM.comp_measurable (measurable_const.prodMk measurable_id)) hx).symm
  exact (conditional_of_fibres ν η hO hF hG hFib).symm

end
end Core
namespace Vector
open ColdStartV13.V0808GainCompactSideCE.Core
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
noncomputable section
set_option maxHeartbeats 1200000
variable {A : Type*} [MeasurableSpace A] {d : ℕ}

theorem high_integrable (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A (Space d))
    [IsMarkovKernel K] (H : A×Space d→Space d) (hM : StronglyMeasurable H)
    (hI : Integrable H (ν ⊗ₘ K)) :
    Integrable (fun z : A×(Space d×Space d)=>H (z.1,z.2.1))
      (ν ⊗ₘ K.prod (Kernel.const A (stdGaussian (Space d)))) := by
  let Γ := stdGaussian (Space d)
  let η := K.prod (Kernel.const A Γ)
  let F := fun z : A×(Space d×Space d)=>H (z.1,z.2.1)
  have hFM : StronglyMeasurable F := hM.comp_measurable (measurable_fst.prodMk measurable_snd.fst)
  have h := (Measure.integrable_compProd_iff hM.aestronglyMeasurable).1 hI
  apply (Measure.integrable_compProd_iff hFM.aestronglyMeasurable).2
  constructor
  · filter_upwards [h.1] with a ha
    change Integrable (fun x : Space d×Space d=>H (a,x.1)) (η a)
    rw [show η a=(K a).prod Γ by unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
    exact ha.comp_fst Γ
  · change Integrable (fun a=>∫ z,‖H (a,z.1)‖ ∂η a) ν
    apply h.2.congr
    filter_upwards [h.1] with a ha
    rw [show η a=(K a).prod Γ by unfold η; rw [Kernel.prod_apply,Kernel.const_apply],
      integral_prod _ (ha.norm.comp_fst _)]
    simp [probReal_univ]

/-- Scalar OU projection in each tested spatial direction is the actual
conditional expectation of the vector. This uses the true joint
conditional expectation, not a new assumption on the lower vector. -/
theorem vector (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A (Space d)) [IsMarkovKernel K]
    {t : ℝ} (ht : 0<t) (H L : A×Space d→Space d)
    (hM : StronglyMeasurable H) (hI : Integrable H (ν ⊗ₘ K))
    (hProj : ∀ᵐ a ∂ν, ∀ y u : Space d,
      ⟪L (a,y),u⟫_ℝ=ouMark (K a) (fun w=>⟪H (a,w),u⟫_ℝ) t y) :
    let μ := ν ⊗ₘ K.prod (Kernel.const A (stdGaussian (Space d)))
    let Y := fun z : A×(Space d×Space d)=>(z.1,observedPair t z.2)
    μ[fun z=>H (z.1,z.2.1) | (inferInstance : MeasurableSpace (A×Space d)).comap Y] =ᵐ[μ] L ∘ Y := by
  intro μ Y
  let F := fun z : A×(Space d×Space d)=>H (z.1,z.2.1)
  let m := (inferInstance : MeasurableSpace (A×Space d)).comap Y
  let η := K.prod (Kernel.const A (stdGaussian (Space d)))
  have hF : Integrable F μ := high_integrable ν K H hM hI
  have hQ : Measure.QuasiMeasurePreserving (Prod.fst : A×(Space d×Space d)→A) μ ν := by
    refine ⟨measurable_fst,?_⟩
    change μ.fst ≪ ν
    rw [show μ=ν ⊗ₘ η from rfl,Measure.fst_compProd]
  have hP := hQ.ae hProj
  have hOne (i : Fin d) :
      ∀ᵐ z ∂μ, (μ[F|m] z) i=(L (Y z)) i := by
    let u := EuclideanSpace.basisFun (Fin d) ℝ i
    let T := innerSL ℝ u
    have hTM : StronglyMeasurable (T ∘ H) := T.continuous.comp_stronglyMeasurable hM
    have hTI : Integrable (T ∘ H) (ν ⊗ₘ K) := T.integrable_comp hI
    have hcan := retained_physical_ou_condExp ν K ht hTM hTI
    have hh := (ContinuousLinearMap.comp_condExp_comm (m:=m) hF T).trans hcan
    filter_upwards [hh,hP] with z hz hp
    change T (μ[F|m] z)=ouMark (K z.1) (fun y=>T (H (z.1,y))) t (Y z).2 at hz
    have e (w : Space d) : T w=⟪w,u⟫_ℝ :=
      (innerSL_apply_apply _ _ _).trans (real_inner_comm _ _)
    simp_rw [e] at hz
    have hp' := hp (Y z).2 u
    change ⟪L (Y z),u⟫_ℝ=_ at hp'
    rw [←hp',EuclideanSpace.inner_basisFun_real,EuclideanSpace.inner_basisFun_real] at hz
    exact hz
  filter_upwards [ae_all_iff.2 hOne] with z hz
  ext i
  exact hz i
end
end Vector
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace InformationTheory
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitActualNativeMomentumEnergy ColdStartV13.VisitSparePhysical ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitMomentumClock ColdStartV13.OUIntegratedMark
open ColdStartV13.V0808GainCompactDisintegration
open ColdStartV13.V0808GainCompactCanonicalMark (filled filled_cont)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1250000

open ColdStartV13.V0808GainCompactSideMark
open ColdStartV13.OUGradientBudget (observedPair)
theorem compProd_section {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (F : Kernel A B) [IsMarkovKernel F] (K : Kernel (A×B) E) [IsMarkovKernel K] (a : A) :
    (F ⊗ₖ K) a=F a ⊗ₘ K.comap (Prod.mk a) measurable_prodMk_left := by
  ext s hs
  rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
  rfl
variable {d grid H h : ℕ}
local notation "X" => Space d
local notation "n" => VisitActualTraceSlots.physicalCount grid h + VisitStackAuxiliaryFullLabels.size grid h
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

/-- The very same two native high and low scores on one retained side in the
real fixed-length bank, at every pertinent pair of real precisions. -/
theorem actual (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (hg : 1≤grid) (ζ : Reduction grid H) (hH : H=h+1) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : S≃S) (hE : Continuous E) (hi : Continuous E.symm)
    (hsp : ∀ y,peek (Fin.last n) (E y)=peek (Fin.last n) y)
    (ht : ∀ y z,E (y+atom (Fin.last n) z)=E y+atom (Fin.last n) z)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v)
    (k : ℝ→Joint X→ℝ) (hk : ∀ b,10≤b→ContDiff ℝ 2 (k b)) (hkP : ∀ b,10≤b→∀ z,0<k b z)
    (hLaw : ∀ b,10≤b→ (momentumObservedLaw Λ (precisionGain b) (Real.sqrt (1-(precisionGain b)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k b)) :
    let η := physicalCoeffs (hH ▸ ζ : Reduction grid (h+1)) s
    let c := ∑i,(η i)^2
    let m := contraction η ∘ E.symm
    let ρ := Λ.map Prod.swap
    let M := lawSource id η E ρ (stdGaussian A)
    letI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    letI : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
    let K := sourceSpareKernel M.condKernel (fun _=>c) m v
    let z := fun b=>observedMark (k b) b (column (hH ▸ ζ : Reduction grid (h+1)) s b) E ∘ filled (Fin.last n)

    letI : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
      ((contraction η).continuous.measurable.comp hi.measurable) v
    let R := retainedSwap M.fst
    letI := retainedSwap_prob M.fst
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K

    ∀ᵐ a ∂R.fst,
      let ψ := fun w : X×X=>z v ((w.1,a),w.2)
      let φ := fun w : X×X=>z p ((w.1,a),w.2)
      let Kₐ := κ.comap (Prod.mk a) measurable_prodMk_left
      let μ := R.condKernel a ⊗ₘ Kₐ.prod (Kernel.const X (stdGaussian X))
      let Y := fun w : X×(X×X)=>(w.1,observedPair (ouPrecisionClock c v p) w.2)
      MemLp ψ 2 ((R.condKernel ⊗ₖ κ) a) ∧
        μ[fun w=>ψ (w.1,w.2.1) | (inferInstance : MeasurableSpace (X×X)).comap Y] =ᵐ[μ] φ ∘ Y := by
  intro η c m ρ M K z R κ
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := lawSource_prob id measurable_id η E hE ρ (stdGaussian A)
  let : IsMarkovKernel K := sourceSpareKernel_markov M.condKernel measurable_const
    ((contraction η).continuous.measurable.comp hi.measurable) v
  let : IsProbabilityMeasure R := retainedSwap_prob M.fst
  let : IsMarkovKernel κ := sideSpareKernel_markov K
  have hv := hp.trans hpv.le
  have hη : ColdStartV13.VisitCoefficientPhysicalPath.mass η≤1/128 := by
    change ColdStartV13.VisitCoefficientPhysicalPath.mass (physicalCoeffs _ s)≤1/128
    rw [VisitStackAuxiliaryColumnIdentity.physical_mass]
    exact (VisitCoefficientPhysicalPath.retained_mass hg _ s).trans
      (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have hc₀ : 0≤c := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hτ : 0<ouPrecisionClock c v p := clock_image_positive hc₀ hη hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  have hz : StronglyMeasurable (z v) := ((VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark v
    (column (hH ▸ ζ : Reduction grid (h+1)) s v) E hi (k v) (hk v hv) (hkP v hv)).comp
      (filled_cont (Fin.last n))).stronglyMeasurable
  have h := V0808GainCompactSideMark.actual Λ ν hKL hg ζ hH hs E hE hi hsp ht hp hpv k hk hkP hLaw
  filter_upwards [h] with a ha
  intro ψ φ Kₐ μ Y
  have hψ : StronglyMeasurable ψ := hz.comp_measurable (by fun_prop)
  have hψI : Integrable ψ (R.condKernel a ⊗ₘ Kₐ) := by
    rw [←compProd_section R.condKernel κ a]
    exact ha.1.integrable (by norm_num)
  exact ⟨ha.1,Vector.vector (R.condKernel a) Kₐ hτ ψ φ hψ hψI ha.2⟩

end
end ColdStartV13.V0808GainCompactSideCE
#assert_standard_axioms ColdStartV13.V0808GainCompactSideCE.actual
#print axioms ColdStartV13.V0808GainCompactSideCE.actual

namespace ColdStartV13.V0808GainCompactProjectedSource
alias tested := ColdStartV13.V0808GainCompactCanonicalMark.actual
alias fixed_side := ColdStartV13.V0808GainCompactSideMark.actual
alias actual := ColdStartV13.V0808GainCompactSideCE.actual
end ColdStartV13.V0808GainCompactProjectedSource
#assert_standard_axioms ColdStartV13.V0808GainCompactProjectedSource.tested
#print axioms ColdStartV13.V0808GainCompactProjectedSource.tested
#assert_standard_axioms ColdStartV13.V0808GainCompactProjectedSource.fixed_side
#print axioms ColdStartV13.V0808GainCompactProjectedSource.fixed_side
#assert_standard_axioms ColdStartV13.V0808GainCompactProjectedSource.actual
#print axioms ColdStartV13.V0808GainCompactProjectedSource.actual
