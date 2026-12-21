import ColdStartV13.V0808MixedT4RawMatrixFourth
import ColdStartV13.V0808MixedT4PhysicalBorelCore
import ColdStartV13.V0808InitialHeldFromUnitAndHigh
import ColdStartV13.VisitShiftedDerivativeBudget

/-! The fourth of the literal unaveraged Gaussian-smoothed momentum
operator on a retained position and array, high spare, fresh Gaussian
and original lower precision window. The transported lower output is
the actual physical observation, not a reference or replacement law. -/
namespace ColdStartV13.V0808MixedT4RawMatrixTape
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression
  (absoluteGain physicalNoiseVariance physical_noise_lower physicalMomentumLaw physical_law_is_absolute_observation)
open ColdStartV13.VisitMomentumSemigroup (physical_lower_law_matches_observedPair)
open ColdStartV13.VisitPhysicalMomentumMatrix
  (absoluteGain_measurable physicalStd physicalStd_measurable physicalMatrixObserver physicalMatrixObserver_measurable)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.VisitMatrixCoordinates (toOperator)
open ColdStartV13.V0808MixedT4RawMatrixFourth (rawBlock cost fibre)
noncomputable section
variable {R : Type*} [MeasurableSpace R] {d : ℕ}
local notation "X" => Space d
local notation "W" => ℝ×((R×X)×X)

def tapeBlock (K : Kernel R X) (c v : ℝ) (q : W) : X→L[ℝ]X :=
  rawBlock (K q.2.1.1) c q.1 (physicalMatrixObserver c v (q.1,(q.2.1.2,q.2.2)))

theorem tapeBlock_stronglyMeasurable (K : Kernel R X) [IsMarkovKernel K] (c v : ℝ) :
    StronglyMeasurable (tapeBlock K c v) := by
  let O : W→X := fun q=>physicalMatrixObserver c v (q.1,(q.2.1.2,q.2.2))
  have hO : Measurable O :=
    (physicalMatrixObserver_measurable (I:=Fin d) c v).comp
      (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))
  let L : W→R×(ℝ×X) := fun q=>(q.2.1.1,(q.1,O q))
  have hL : Measurable L := measurable_snd.fst.fst.prodMk (measurable_fst.prodMk hO)
  let Mat := EuclideanSpace ℝ (Fin d×Fin d)
  let M : R×(ℝ×X)→Mat := fun q=>
    VisitGaussianFibreClock.fibreQ (K q.1) (absoluteGain c) (physicalStd c) q.2
  have hM : Measurable M := V0808MixedT4PhysicalBorel.matrix (R:=R) (P:=ℝ) (d:=d) K
    (absoluteGain_measurable c) (physicalStd_measurable c)
  let F : W→Mat := M ∘ L
  have hF : Measurable F := hM.comp hL
  let T : Mat→L[ℝ](X→L[ℝ]X) := toOperator (I:=Fin d)
  have hEq : tapeBlock K c v = T ∘ F := rfl
  rw [hEq]
  exact T.continuous.comp_stronglyMeasurable hF.stronglyMeasurable

theorem tapeBlock_norm (K : Kernel R X) [IsMarkovKernel K] (c v : ℝ) :
    Measurable (fun q : W=>‖tapeBlock K c v q‖) :=
  (tapeBlock_stronglyMeasurable K c v).norm.measurable

theorem fixed_lintegral (K : Kernel R X) [IsMarkovKernel K]
    {c a v p : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a)
    (hp : p∈Icc a (a+1)) (hv : v∈Icc (a+2) (a+3)) (r : R) :
    (∫⁻ z : X×X,ENNReal.ofReal (‖tapeBlock K c v (p,((r,z.1),z.2))‖^4)
      ∂(((observe K (absoluteGain c v)) r).prod (stdGaussian X)))≤ENNReal.ofReal (cost d (2*v)) := by
  let M := K r
  let O := fun z : X×X=>physicalMatrixObserver (I:=Fin d) c v (p,z)
  have mO : Measurable O :=
    (physicalMatrixObserver_measurable (I:=Fin d) c v).comp (measurable_const.prodMk measurable_id)
  have hB : Measurable (fun x : X=>‖rawBlock M c p x‖) := by
    let F : X→EuclideanSpace ℝ (Fin d×Fin d) :=
      fun x=>VisitGaussianFibreClock.fibreQ M (absoluteGain c) (physicalStd c) (p,x)
    have hF : Measurable F :=
      (VisitGaussianFibreClock.fibreQ_measurable M (absoluteGain_measurable c) (physicalStd_measurable c)).comp
        (measurable_const.prodMk measurable_id)
    exact (toOperator (I:=Fin d)).continuous.norm.measurable.comp hF
  have hp0 := ha.trans hp.1
  have hPos : 0<p := by linarith
  have hpv : p≤v := by linarith [hp.2,hv.1]
  have hN := physical_noise_lower hc hc' hp0
  have hN' : 0<physicalNoiseVariance c p := (show 0<1/(2*p) by positivity).trans_le hN
  have hC : (physicalNoiseVariance c p)⁻¹≤2*v := by
    have hI := inv_le_inv₀ hN' (by positivity : 0<(2*p)⁻¹)
    rw [one_div] at hN
    have hh : (physicalNoiseVariance c p)⁻¹≤2*p := by
      simpa only [inv_inv] using hI.mpr hN
    linarith
  have hT := (shifted_ou_time_and_noise hc hc' ha hp hv).1
  have hLaw : (((observe K (absoluteGain c v)) r).prod (stdGaussian X)).map O =
      physicalMomentumLaw M c p := by
    rw [show (observe K (absoluteGain c v)) r=physicalMomentumLaw M c v from
      (observe_apply K _ r).trans (physical_law_is_absolute_observation M c v).symm]
    exact (physical_lower_law_matches_observedPair M hc hc' hp0 hpv hT.le).symm
  let ζ := ((observe K (absoluteGain c v)) r).prod (stdGaussian X)
  let F := fun x : X=>ENNReal.ofReal (‖rawBlock M c p x‖^4)
  have h4 := fibre M hN' hC
  have hMap : (∫⁻ x,F x ∂ζ.map O)=∫⁻ z : X×X,F (O z) ∂ζ :=
    lintegral_map (hB.pow_const 4).ennreal_ofReal mO
  have hL : ζ.map O=physicalMomentumLaw M c p := hLaw
  change (∫⁻ z : X×X,F (O z) ∂ζ)≤_
  rw [←hMap,hL]
  have hF : ENNReal.ofReal (∫ x,‖rawBlock M c p x‖^4 ∂physicalMomentumLaw M c p)=
      ∫⁻ x,F x ∂physicalMomentumLaw M c p :=
    ofReal_integral_eq_lintegral_ofReal h4.1 (ae_of_all _ (fun _=>by positivity))
  rw [←hF]
  exact ENNReal.ofReal_le_ofReal h4.2

theorem joint (τ : Measure R) [IsProbabilityMeasure τ]
    (K : Kernel R X) [IsMarkovKernel K] {c a v : ℝ}
    (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3)) :
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let Γ := τ ⊗ₘ observe K (absoluteGain c v)
    Integrable (fun q : W=>‖tapeBlock K c v q‖^4) (ρ.prod (Γ.prod (stdGaussian X))) := by
  intro ρ Γ
  let γ := stdGaussian X
  let κ := observe K (absoluteGain c v)
  let F := fun q : W=>ENNReal.ofReal (‖tapeBlock K c v q‖^4)
  let C := ENNReal.ofReal (cost d (2*v))
  have hm := (tapeBlock_norm K c v).pow_const 4
  have mF : Measurable F := hm.ennreal_ofReal
  have hAt : ∀ᵐ p ∂ρ,(∫⁻ z : (R×X)×X,F (p,z) ∂Γ.prod γ)≤C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have mFp : Measurable (fun z : (R×X)×X=>F (p,z)) :=
      mF.comp (measurable_const.prodMk measurable_id)
    have mG : Measurable (fun z : R×X=>∫⁻ g,F (p,(z,g)) ∂γ) :=
      mFp.lintegral_prod_right'
    rw [lintegral_prod _ mFp.aemeasurable]
    change (∫⁻ z : R×X,∫⁻ g,F (p,(z,g)) ∂γ ∂(τ ⊗ₘ κ))≤C
    rw [Measure.lintegral_compProd mG]
    calc
      _ ≤ ∫⁻ _ ,C ∂τ := by
        apply lintegral_mono
        intro r
        have hEq : (∫⁻ z : X×X,F (p,((r,z.1),z.2)) ∂((κ r).prod γ))=
            ∫⁻ o,∫⁻ g,F (p,((r,o),g)) ∂γ ∂κ r :=
          lintegral_prod _ ((mF.comp (show Measurable
            (fun z : X×X=>(p,((r,z.1),z.2))) from by fun_prop)).aemeasurable)
        change (∫⁻ o,∫⁻ g,F (p,((r,o),g)) ∂γ ∂κ r)≤C
        rw [←hEq]
        exact fixed_lintegral K hc hc' ha hp hv r
      _ = C := by simp
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>by positivity))]
  change (∫⁻ q,F q ∂ρ.prod (Γ.prod γ))<∞
  rw [lintegral_prod _ mF.aemeasurable]
  exact (lintegral_mono_ae hAt).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))

end
end ColdStartV13.V0808MixedT4RawMatrixTape
#assert_standard_axioms ColdStartV13.V0808MixedT4RawMatrixTape.tapeBlock_stronglyMeasurable
#assert_standard_axioms ColdStartV13.V0808MixedT4RawMatrixTape.fixed_lintegral
#assert_standard_axioms ColdStartV13.V0808MixedT4RawMatrixTape.joint
