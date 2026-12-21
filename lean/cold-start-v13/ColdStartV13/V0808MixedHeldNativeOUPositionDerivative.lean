import ColdStartV13.V0808MixedHeldNativeOUPositionValues
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Held position differentiation of the original lower Haar law.
The low y is held fixed and no extra Gaussian or velocity is used.
The local, original high-density x-derivative envelope is explicit;
it is not a postulated score equality or posterior conditional mean. -/
namespace ColdStartV13.V0808MixedHeldNativeOUPositionDerivative
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal MeasureTheory ProbabilityTheory Topology
open ColdStartV13.HeatEquation (prefactor weight)
open ColdStartV13.V0808MixedHeldNativeOUTransition (variance positive_variance)
open ColdStartV13.V0808MixedHeldNativeOULowerAEMass
  (w w_positive w_bound lowerDensity weighted_integrable)
noncomputable section
variable {n : ℕ}
local notation "X" => VisitArrayConditioning.Space n
local notation "S" => X×X
local notation "V" => (volume : Measure X)

def positionJet (f : S→ℝ) (x o : X) : X→L[ℝ]ℝ :=
  fderiv ℝ (fun u : X=>f (u,o)) x

theorem jet_continuous (f : S→ℝ) (hf : ContDiff ℝ 1 f) (x : X) :
    Continuous (positionJet f x) := by
  have h (o : X) : positionJet f x o=
      (fderiv ℝ f (x,o)).comp (ContinuousLinearMap.inl ℝ X X) :=
    ((hf.differentiable_one (x,o)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) x o)).fderiv
  have hPair : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
  have hD : Continuous (fun o : X=>fderiv ℝ f (x,o)) :=
    (hf.fderiv_right (m:=0) (by norm_num)).continuous.comp hPair
  rw [show positionJet f x=(fun o : X=>
    (fderiv ℝ f (x,o)).comp (ContinuousLinearMap.inl ℝ X X)) from funext h]
  exact hD.clm_comp continuous_const

def weightedFun (s : ℝ) (f : S→ℝ) (y x o : X) : ℝ :=
  w s y o*f (x,o)

def weightedJet (s : ℝ) (f : S→ℝ) (y x o : X) : X→L[ℝ]ℝ :=
  w s y o • positionJet f x o

theorem weight_continuous (s : ℝ) (y : X) : Continuous (w s y) := by
  change Continuous (fun o : X=>w s y o)
  unfold w weight
  fun_prop

theorem weightedFun_continuous (s : ℝ) (f : S→ℝ) (hf : Continuous f) (y x : X) :
    Continuous (weightedFun s f y x) := by
  have hPair : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
  exact (weight_continuous s y).mul (hf.comp hPair)

theorem weightedJet_continuous (s : ℝ) (f : S→ℝ) (hf : ContDiff ℝ 1 f) (y x : X) :
    Continuous (weightedJet s f y x) :=
  (weight_continuous s y).smul (jet_continuous f hf x)

theorem weighted_hasFDerivAt (s : ℝ) (f : S→ℝ) (hf : ContDiff ℝ 1 f) (y x o : X) :
    HasFDerivAt (fun u : X=>weightedFun s f y u o) (weightedJet s f y x o) x := by
  have hPair : Differentiable ℝ (fun u : X=>(u,o)) :=
    differentiable_id.prodMk (differentiable_const o)
  have hD : Differentiable ℝ (fun u : X=>f (u,o)) :=
    (hf.differentiable (by norm_num)).comp hPair
  exact ((hD x).hasFDerivAt.const_mul (w s y o))

theorem weighted_bound {s : ℝ} (hs : 0<s) (f : S→ℝ) (y x o : X) (B : X→ℝ)
    (h : ‖positionJet f x o‖≤B o) :
    ‖weightedJet s f y x o‖≤prefactor X (variance s)*B o := by
  have hP : 0≤prefactor X (variance s) := by
    have := positive_variance hs
    unfold prefactor
    positivity
  unfold weightedJet
  rw [norm_smul,Real.norm_of_nonneg (w_positive hs y o).le]
  exact mul_le_mul (w_bound hs y o) h (norm_nonneg _) hP

theorem differentiate {s : ℝ} (hs : 0<s) (f : S→ℝ) (hf : ContDiff ℝ 1 f)
    (x₀ y : X) (hVal : Integrable (weightedFun s f y x₀) V)
    (B : X→ℝ) (hB : Integrable B V)
    (hDom : ∀ x∈Metric.closedBall x₀ 1,∀o : X,‖positionJet f x o‖≤B o) :
    HasFDerivAt (fun x : X=>lowerDensity s f (x,y))
      (∫ o,w s y o • positionJet f x₀ o ∂V) x₀ := by
  let Q := Metric.closedBall x₀ 1
  let F : X→X→ℝ := weightedFun s f y
  let D : X→X→(X→L[ℝ]ℝ) := weightedJet s f y
  let R : X→ℝ := fun o=>prefactor X (variance s)*B o
  have hQ : Q∈𝓝 x₀ := Metric.closedBall_mem_nhds x₀ (by norm_num)
  have hR : Integrable R V := hB.const_mul _
  have hF (x : X) : AEStronglyMeasurable (F x) V :=
    (weightedFun_continuous s f hf.continuous y x).aestronglyMeasurable
  have hD : AEStronglyMeasurable (D x₀) V :=
    (weightedJet_continuous s f hf y x₀).aestronglyMeasurable
  have hb : ∀ᵐ o : X ∂V,∀ x : X, x∈Q → ‖D x o‖≤R o := ae_of_all _
    (fun o x hx=>weighted_bound hs f y x o B (hDom x hx o))
  have hd : ∀ᵐ o : X ∂V,∀ x : X, x∈Q → HasFDerivAt (fun u : X=>F u o) (D x o) x :=
    ae_of_all _ (fun o x _=>weighted_hasFDerivAt s f hf y x o)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=V) (F:=F) (F':=D) (bound:=R)
    hQ (Filter.Eventually.of_forall hF) hVal hD hb hR hd

/-- This derivative is that of the original lower density g, not of a
coincident value at a single x or of an artificial posterior. -/
theorem actual {s : ℝ} (hs : 0<s) (f g : S→ℝ) (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hP : ∀q,0<f q) (R : X→ℝ) (hR : Integrable R V) (hTail : ∀q,f q≤R q.2)
    (hAE : g=ᵐ[(V).prod V] lowerDensity s f)
    (hLocal : ∀x₀ : X,∃ B : X→ℝ,Integrable B V ∧
      ∀ x∈Metric.closedBall x₀ 1,∀o : X,‖positionJet f x o‖≤B o) :
    ∀ᵐ y ∂V,∀x : X,HasFDerivAt (fun u : X=>g (u,y))
      (∫ o,w s y o • positionJet f x o ∂V) x := by
  have hE := V0808MixedHeldNativeOUPositionValues.actual hs f g hf.continuous hg
    (fun z=>(hP z).le) R hR hTail hAE
  have hFinite (x : X) : (∫⁻ o,ENNReal.ofReal (f (x,o)) ∂V)≠⊤ := by
    have hPair : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
    have hF₀ : Continuous (fun o : X=>f (x,o)) := hf.continuous.comp hPair
    have hI : Integrable (fun o : X=>f (x,o)) V := hR.mono' hF₀.aestronglyMeasurable
      (ae_of_all _ (fun o=>by
        rw [Real.norm_of_nonneg (hP (x,o)).le]
        exact hTail (x,o)))
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun o=>(hP (x,o)).le))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [hE] with y hy
  intro x
  obtain ⟨B,hB,hDom⟩ := hLocal x
  have hI : Integrable (fun o : X=>w s y o*f (x,o)) V :=
    weighted_integrable hs f hf.continuous.measurable hP hFinite (x,y)
  rw [show (fun u : X=>g (u,y))=fun u=>lowerDensity s f (u,y) from funext hy]
  exact differentiate hs f hf x y hI B hB hDom

end
end ColdStartV13.V0808MixedHeldNativeOUPositionDerivative
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUPositionDerivative.differentiate
#print axioms ColdStartV13.V0808MixedHeldNativeOUPositionDerivative.differentiate
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUPositionDerivative.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOUPositionDerivative.actual
