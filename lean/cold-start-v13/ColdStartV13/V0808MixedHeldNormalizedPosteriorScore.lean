import ColdStartV13.V0808MixedHeldNormalizedPositionRead
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual disintegrated OU posterior integrates the old high
relative position score to the old low relative position score. This
pointwise fiber identity does not assert joint integrability of the
high score over the full sampled law. -/
namespace ColdStartV13.V0808MixedHeldNormalizedPosteriorScore
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal MeasureTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.HeatEquation (prefactor)
open ColdStartV13.V0808MixedHeldNativeOUTransition (variance)
open ColdStartV13.V0808MixedHeldNativeOUTriple (triple dropHigh)
open ColdStartV13.V0808MixedHeldNativeOUHaarJoint
  (hiBase swapSpares densityLo densityLo_measurable)
open ColdStartV13.V0808MixedHeldNativeOUBayes (mass posterior measurable_mass)
open ColdStartV13.V0808MixedHeldNativeOULowerAEMass
  (w lowerDensity w_positive mass_eq weighted_integrable)
open ColdStartV13.V0808MixedHeldNativeOUPositionDerivative
  (positionJet weightedJet weighted_bound weightedJet_continuous)
open ColdStartV13.V0808MixedHeldNormalizedPositionRead (Reads)
noncomputable section
variable {n : ℕ}
local notation "X" => Space n
local notation "S" => X×X
local notation "V" => (volume : Measure X)

def U (F : S→ℝ) (J : X→ℝ) (x o : X) : X :=
  gradient (fun u : X=>Real.log (F (u,o))+J u) x

def primal : (X→L[ℝ]ℝ)→L[ℝ]X :=
  (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem score_log (F : S→ℝ) (J : X→ℝ) (x o : X)
    (hP : 0<F (x,o)) (hJ : DifferentiableAt ℝ J x) (D : X→L[ℝ]ℝ)
    (hF : HasFDerivAt (fun u : X=>F (u,o)) D x) :
    U F J x o=(F (x,o))⁻¹ • primal D+primal (fderiv ℝ J x) := by
  change primal (fderiv ℝ (fun u : X=>Real.log (F (u,o))+J u) x)=_
  have hD : fderiv ℝ (fun u : X=>Real.log (F (u,o))+J u) x=
      (F (x,o))⁻¹ • D+fderiv ℝ J x :=
    ((hF.log hP.ne').add hJ.hasFDerivAt).fderiv
  rw [hD,map_add,map_smul]

theorem score_pull {s : ℝ} (F G : S→ℝ) (J : X→ℝ) (x y : X)
    (hF : ContDiff ℝ 1 F) (hFP : ∀o,0<F (x,o)) (hGP : 0<G (x,y))
    (hJ : DifferentiableAt ℝ J x)
    (hVal : Integrable (fun o=>w s y o*F (x,o)) V)
    (hJet : Integrable (weightedJet s F y x) V)
    (hValue : G (x,y)=lowerDensity s F (x,y))
    (hDeriv : HasFDerivAt (fun u : X=>G (u,y))
      (∫ o,w s y o • positionJet F x o ∂V) x) :
    U G J x y=(G (x,y))⁻¹ • ∫ o,(w s y o*F (x,o)) • U F J x o ∂V := by
  let D : (X→L[ℝ]ℝ)→L[ℝ]X := primal
  let L := D (fderiv ℝ J x)
  let A := fun o : X=>w s y o*F (x,o)
  let T := weightedJet s F y x
  have hPt (o : X) : A o • U F J x o=D (T o)+A o • L := by
    have hPair : Differentiable ℝ (fun u : X=>(u,o)) :=
      differentiable_id.prodMk (differentiable_const o)
    have hF' : Differentiable ℝ (fun u : X=>F (u,o)) := hF.differentiable_one.comp hPair
    rw [score_log F J x o (hFP o) hJ _ (hF' x).hasFDerivAt,smul_add,smul_smul,
      show A o*(F (x,o))⁻¹=w s y o by dsimp [A];field_simp [(hFP o).ne']]
    change (w s y o) • D (positionJet F x o)+A o • L=
      D (w s y o • positionJet F x o)+A o • L
    rw [map_smul]
  have hSum : (∫ o,A o • U F J x o ∂V)=D (∫ o,T o ∂V)+G (x,y) • L := by
    simp_rw [hPt]
    rw [integral_add (D.integrable_comp hJet) (hVal.smul_const _),
      D.integral_comp_comm hJet,integral_smul_const]
    change D (∫ o,T o ∂V)+(lowerDensity s F (x,y)) • L=_
    rw [←hValue]
  change U G J x y=(G (x,y))⁻¹ • ∫ o,A o • U F J x o ∂V
  rw [score_log G J x y hGP hJ _ hDeriv]
  change (G (x,y))⁻¹ • D (∫ o,T o ∂V)+L=(G (x,y))⁻¹ • ∫ o,A o • U F J x o ∂V
  rw [hSum,smul_add,smul_smul,inv_mul_cancel₀ hGP.ne',one_smul]

theorem posterior_read {Q O E : Type*} [MeasurableSpace Q] [MeasurableSpace O]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure O) [SFinite μ] (d : Q×O→ℝ≥0∞) (hd : Measurable d) (q : Q)
    (hZ : mass μ d q≠0) (hTop : ∀o,d (q,o)≠⊤) (u : O→E) :
    (∫ o,u o ∂posterior μ d q) =
      (mass μ d q).toReal⁻¹ • ∫ o,(d (q,o)).toReal • u o ∂μ := by
  have hD : Measurable (Function.uncurry (fun q o=>d (q,o)/(mass μ d q))) :=
    hd.div ((measurable_mass μ d hd).comp measurable_fst)
  have hDq : Measurable (fun o : O=>d (q,o)/(mass μ d q)) :=
    hD.comp measurable_prodMk_left
  rw [posterior,Kernel.withDensity_apply _ hD,Kernel.const_apply,
    integral_withDensity_eq_integral_toReal_smul hDq
      (ae_of_all _ fun o=>(ENNReal.div_lt_top (hTop o) hZ))]
  rw [←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun o=>by
    change (d (q,o)/mass μ d q).toReal • u o=
      (mass μ d q).toReal⁻¹ • (d (q,o)).toReal • u o
    rw [ENNReal.toReal_div,div_eq_mul_inv,mul_comm,smul_smul]

theorem actual {s : ℝ} (hs : 0<s) (F G : S→ℝ) (J : X→ℝ)
    (hF : ContDiff ℝ 1 F) (hFP : ∀q,0<F q) (hGP : ∀q,0<G q)
    (hJ : Differentiable ℝ J) (hSec : ∀x : X,Integrable (fun o : X=>F (x,o)) V)
    (hRead : Reads s F G)
    (hDom : ∀x₀ : X,∃ B : X→ℝ,Integrable B V ∧ ∀ x∈Metric.closedBall x₀ 1,∀ o : X,
      ‖positionJet F x o‖≤B o) :
    let hi := (hiBase V).withDensity (fun q=>ENNReal.ofReal (F q))
    let τ := (hi.prod (stdGaussian X)).map (triple s)
    let K := posterior V (densityLo s (fun q=>ENNReal.ofReal (F q)))
    IsMarkovKernel K ∧ τ.map swapSpares=(τ.map dropHigh) ⊗ₘ K ∧
      ∀ᵐ y ∂V,∀ x : X,U G J x y=∫ o,U F J x o ∂K (x,y) := by
  intro hi τ K
  let f := fun q : S=>ENNReal.ofReal (F q)
  let d := densityLo s f
  have hf : Measurable f := hF.continuous.measurable.ennreal_ofReal
  have hd : Measurable d := densityLo_measurable s f hf
  have hFinite (x : X) : (∫⁻ o,f (x,o) ∂V)≠⊤ := by
    change (∫⁻ o,ENNReal.ofReal (F (x,o)) ∂V)≠⊤
    rw [←ofReal_integral_eq_lintegral_ofReal (hSec x) (ae_of_all _ (fun o=>(hFP (x,o)).le))]
    exact ENNReal.ofReal_ne_top
  obtain ⟨hK,_,hJoint⟩ := V0808MixedHeldNativeOUBayes.actual V hs f hf
    (fun q=>ENNReal.ofReal_pos.mpr (hFP q)) hFinite
  refine ⟨hK,hJoint,?_⟩
  unfold Reads at hRead
  filter_upwards [hRead] with y hy
  intro x
  obtain ⟨hValue,hDeriv⟩ := hy x
  have hVal : Integrable (fun o : X=>w s y o*F (x,o)) V :=
    weighted_integrable hs F hF.continuous.measurable hFP hFinite (x,y)
  obtain ⟨B,hB,hBnd⟩ := hDom x
  have hJet : Integrable (weightedJet s F y x) V :=
    (hB.const_mul (prefactor X (variance s))).mono'
      (weightedJet_continuous s F hF y x).aestronglyMeasurable
      (ae_of_all _ (fun o=>weighted_bound hs F y x o B (hBnd x (Metric.mem_closedBall_self (by norm_num)) o)))
  have hM : mass V d (x,y)=ENNReal.ofReal (G (x,y)) := by
    rw [hValue]
    exact mass_eq hs F (fun q=>(hFP q).le) (x,y) hVal
  have hD (o : X) : d ((x,y),o)=ENNReal.ofReal (w s y o*F (x,o)) := by
    change ENNReal.ofReal (F (x,o))*ENNReal.ofReal (w s y o)=_
    rw [←ENNReal.ofReal_mul (hFP (x,o)).le,mul_comm]
  have hPost := posterior_read V d hd (x,y)
    (by rw [hM];exact (ENNReal.ofReal_pos.mpr (hGP (x,y))).ne')
    (fun o=>by rw [hD];exact ENNReal.ofReal_ne_top) (U F J x)
  have hReal (o : X) : (d ((x,y),o)).toReal=w s y o*F (x,o) := by
    rw [hD,ENNReal.toReal_ofReal (mul_nonneg (w_positive hs y o).le (hFP (x,o)).le)]
  rw [hM,ENNReal.toReal_ofReal (hGP (x,y)).le] at hPost
  simp only [hReal] at hPost
  exact (score_pull F G J x y hF (fun o=>hFP (x,o)) (hGP (x,y)) (hJ x)
    hVal hJet hValue hDeriv).trans hPost.symm

end
end ColdStartV13.V0808MixedHeldNormalizedPosteriorScore
#assert_standard_axioms ColdStartV13.V0808MixedHeldNormalizedPosteriorScore.actual
#print axioms ColdStartV13.V0808MixedHeldNormalizedPosteriorScore.actual
