import ColdStartV13.ParametricRetainedLikelihood
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.VisitGaussianArrayLikelihood
import ColdStartV13.VisitObservedPhaseWhite
import ColdStartV13.VisitRetainedKernelLaw
import ColdStartV13.VisitTerminalPhaseBudget
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Kernel.Composition.WithDensity

namespace ColdStartV13.VisitPositiveFibreScoreUniqueness
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 750000

/-- Under a genuine composition-product, the smooth likelihood in a fibre is
the canonical conditional likelihood up to a positive retained-only constant.
No measurability or differentiability of that constant in the retained row is needed. -/
theorem proportional {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (γ : Measure E) [IsProbabilityMeasure γ] [γ.IsOpenPosMeasure]
    (K : Kernel A E) [IsMarkovKernel K] (f g : A×E→ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ a, Continuous (fun y=>f (a,y))) (hg' : ∀ a, Continuous (fun y=>g (a,y)))
    (hfpos : ∀ z,0<f z) (hgpos : ∀ z,0<g z)
    (hK : ∀ a,K a=γ.withDensity (fun y=>ENNReal.ofReal (g (a,y))))
    (h : ν ⊗ₘ K = (μ.prod γ).withDensity (ENNReal.ofReal ∘ f)) :
    ∀ᵐ a ∂ν, ∃ b : ℝ, 0<b ∧ ∀ y,f (a,y)=b*g (a,y) := by
  have hν : ν ≪ μ := by
    have habs : (ν ⊗ₘ K) ≪ μ.prod γ := by rw [h]; exact withDensity_absolutelyContinuous _ _
    have he := habs.map measurable_fst
    rw [←Measure.fst,←Measure.fst,Measure.fst_compProd,Measure.fst_prod] at he
    exact he
  let c := ν.rnDeriv μ
  let D := Kernel.const A γ
  let g' := fun a y=>ENNReal.ofReal (g (a,y))
  have hc : Measurable c := Measure.measurable_rnDeriv _ _
  have hg'' : Measurable (Function.uncurry g') := ENNReal.measurable_ofReal.comp hg
  have hD : D.withDensity g'=K := by
    ext a s hs
    rw [Kernel.withDensity_apply D hg'',Kernel.const_apply,hK]
  let : IsSFiniteKernel (D.withDensity g') := hD.symm ▸ (inferInstance : IsSFiniteKernel K)
  have hJ : (μ.prod γ).withDensity (fun z=>c z.1*g' z.1 z.2) = ν ⊗ₘ K := by
    have h' := Measure.withDensity_compProd_withDensity (μ:=μ) (κ:=D) hc hg''
    rw [Measure.compProd_const,Measure.withDensity_rnDeriv_eq ν μ hν,hD] at h'
    exact h'.symm
  have hG : Measurable (fun z : A×E=>c z.1*g' z.1 z.2) := (hc.comp measurable_fst).mul hg''
  have hEq := (withDensity_eq_iff_of_sigmaFinite (μ:=μ.prod γ)
    hG.aemeasurable (ENNReal.measurable_ofReal.comp hf).aemeasurable).mp (hJ.trans h)
  have hE := hν.ae_le (Measure.ae_ae_eq_curry_of_prod hEq)
  filter_upwards [hE] with a ha
  let b := (c a).toReal
  have hh : (fun y=>f (a,y)) = fun y=>b*g (a,y) := by
    apply Measure.eq_of_ae_eq (μ:=γ) _ (hf' a) (continuous_const.mul (hg' a))
    filter_upwards [ha] with y hy
    have hR := congrArg ENNReal.toReal hy
    change (c a*ENNReal.ofReal (g (a,y))).toReal=(ENNReal.ofReal (f (a,y))).toReal at hR
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hgpos (a,y)).le,ENNReal.toReal_ofReal (hfpos (a,y)).le] at hR
    exact hR.symm
  have hPos : 0<b := by
    obtain ⟨y⟩ := (inferInstance : Nonempty E)
    have i := hfpos (a,y)
    rw [congrFun hh y] at i
    exact pos_of_mul_pos_left i (hgpos (a,y)).le
  exact ⟨b,hPos,congrFun hh⟩

theorem log_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E→ℝ) (hg : ∀y,0<g y) {b : ℝ} (hb : 0<b) (h : ∀y,f y=b*g y)
    (y : E) (hd : DifferentiableAt ℝ (Real.log ∘ g) y) :
    fderiv ℝ (Real.log ∘ f) y=fderiv ℝ (Real.log ∘ g) y := by
  rw [show Real.log ∘ f=(fun x=>Real.log (g x)+Real.log b) by
    funext x
    exact (congrArg Real.log (h x)).trans ((Real.log_mul hb.ne' (hg x).ne').trans (add_comm _ _))]
  exact (hd.hasFDerivAt.add_const (Real.log b)).fderiv
end
end ColdStartV13.VisitPositiveFibreScoreUniqueness
#print axioms ColdStartV13.VisitPositiveFibreScoreUniqueness.proportional
#print axioms ColdStartV13.VisitPositiveFibreScoreUniqueness.log_derivative


namespace ColdStartV13.VisitActualPhaseMomentumL2
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection ColdStartV13.OUGradientBudget
open ColdStartV13.VisitGaussianArrayLikelihood ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitFullMomentumHeatScore ColdStartV13.VisitTerminalPhaseBudget
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.ParametricRetainedLikelihood
open ColdStartV13.VisitPositiveFibreScoreUniqueness
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.VisitSparePhysical
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 1300000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "Γ" => (stdGaussian X)

def fibre (κ : Kernel X X) (β : ℝ) : Kernel X X :=
  lowerMomentumKernel κ (-Real.log β)

instance fibre_markov (κ : Kernel X X) [IsMarkovKernel κ] (β : ℝ) : IsMarkovKernel (fibre κ β) := by
  constructor
  intro x
  rw [fibre,lowerMomentumKernel_apply]
  apply (Measure.isProbabilityMeasure_map_iff ?_).2 inferInstance
  exact (show Measurable (observedPair (E:=X) (-Real.log β)) from by unfold observedPair; fun_prop).aemeasurable

theorem actual_observed_read {β : ℝ} (hβ : 0<β) (hβ₁ : β≤1) (y : S) :
    observedPair (-Real.log β) y=β • y.1+√(1-β^2) • y.2 := by
  let t := -Real.log β
  have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hβ.le hβ₁)
  have hE : Real.exp (-t)=β := by simp [t,Real.exp_log hβ]
  have hE₂ : Real.exp (-2*t)=β^2 := by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add,hE,pow_two]
  exact (observedPair_eq_ou ht y).trans (by rw [hE,hE₂])

theorem fibre_eq (κ : Kernel X X) [IsMarkovKernel κ]
    {β : ℝ} (hβ : 0<β) (hβ₁ : β≤1) (x : X) :
    fibre κ β x=retainedLaw (κ x) β := by
  rw [fibre,lowerMomentumKernel_apply,retainedLaw]
  exact congrArg (((κ x).prod Γ).map) (funext (actual_observed_read hβ hβ₁))

theorem actual_observed_cond (Λ : Measure S) [IsProbabilityMeasure Λ]
    {β : ℝ} (hβ : 0<β) (hβ₁ : β≤1) :
    momentumObservedLaw Λ β (√(1-β^2))=Λ.fst ⊗ₘ fibre Λ.condKernel β := by
  let t := -Real.log β
  have hEq : observeMomentum β (√(1-β^2))=retainedRead (I:=Fin d) t := by
    funext w
    exact Prod.ext rfl (actual_observed_read hβ hβ₁ (w.1.2,w.2)).symm
  have hh := retained_lower_measure_disintegration Λ.fst Λ.condKernel t
  rw [Λ.disintegrate Λ.condKernel] at hh
  exact (congrArg ((Λ.prod Γ).map) hEq).trans hh

theorem actual_observed_relative_density (Λ : Measure S) (β : ℝ)
    (k : Joint X→ℝ) (hk : Measurable k)
    (hLaw : (momentumObservedLaw Λ β (√(1-β^2))).map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    momentumObservedLaw Λ β (√(1-β^2))=
      densityLaw ((Γ).prod Γ) (k ∘ WithLp.toLp 2) := by
  let T : S→Joint X := WithLp.toLp 2
  let U : Joint X→S := WithLp.ofLp
  let μ := momentumObservedLaw Λ β (√(1-β^2))
  have hT : Measurable T := WithLp.measurable_toLp 2 _
  have hU : Measurable U := WithLp.measurable_ofLp 2 _
  have hMap : (densityLaw ((Γ).prod Γ) (k ∘ T)).map T=densityLaw (stdGaussian (Joint X)) k := by
    let g : Joint X→ℝ≥0∞ := fun x=>ENNReal.ofReal (k x)
    have hg : Measurable g := hk.ennreal_ofReal
    have hPull := map_density_pullback ((Γ).prod Γ) hT hg
    rw [show ((Γ).prod Γ).map T=stdGaussian (Joint X) from gaussian_pair_to_L2] at hPull
    exact hPull
  have he := congrArg (fun m : Measure (Joint X)=>m.map U) (hLaw.trans hMap.symm)
  rw [Measure.map_map hU hT,Measure.map_map hU hT,show U ∘ T=id from rfl,Measure.map_id,Measure.map_id] at he
  exact he

private theorem std_open : (stdGaussian (Space d)).IsOpenPosMeasure := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  have hM := (stdDensity_contDiff (E:=X)).continuous.measurable.ennreal_ofReal
  have hP : ∀ᵐ x : X ∂(volume : Measure X),ENNReal.ofReal (stdDensity x)≠0 :=
    ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (stdDensity_pos x)).ne')
  exact (withDensity_absolutelyContinuous' hM.aemeasurable hP).isOpenPosMeasure

def score (k : Joint X→ℝ) (p : ℝ) (z : S) : X→L[ℝ]ℝ :=
  (precisionGain p)⁻¹ • fderiv ℝ (fun y=>mid k (z.1,y)) z.2

theorem continuous_score (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x) (p : ℝ) :
    Continuous (score k p) := by
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hf : ContDiff ℝ 2 (mid k) := ((hk.log (fun x=>(hkP x).ne')).comp L.contDiff)
  let D := (compL ℝ X S ℝ).flip (inr ℝ X X)
  have hD (a : S) : fderiv ℝ (fun y=>mid k (a.1,y)) a.2=D (fderiv ℝ (mid k) a) := by
    have h := ((hf.differentiable (by norm_num) a).hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) a.1 a.2)).fderiv
    change fderiv ℝ (fun y : X=>mid k (a.1,y)) a.2=(fderiv ℝ (mid k) a).comp (inr ℝ X X) at h
    exact h
  have h : score k p=(fun a=>(precisionGain p)⁻¹ • D (fderiv ℝ (mid k) a)) := by
    funext a
    rw [score,hD]
  rw [h]
  exact (D.continuous.comp (hf.continuous_fderiv (by norm_num))).const_smul
    ((precisionGain p)⁻¹ : ℝ)

/-- This is the missing identification: the score obtained by literal
differentiation of the joint native density is the already priced
one-dimensional-in-time OU score of Λ's true position conditional,
not a separately chosen density or a uniform assertion on all sides. -/
theorem fibre_score (Λ : Measure S) [IsProbabilityMeasure Λ] {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) :
    ∀ᵐ x ∂Λ.fst,∀ y,score k p (x,y)=normalizedMomentumScore (Λ.condKernel x) p y := by
  let β := precisionGain p
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hβlt : β^2<1 := by
    change (Real.sqrt (p/(1+p)))^2<1
    have hd : 0<1+p := by linarith
    rw [Real.sq_sqrt (div_nonneg (by linarith) hd.le)]
    exact (div_lt_one₀ hd).2 (by linarith)
  let K := fibre Λ.condKernel β
  let f : S→ℝ := k ∘ WithLp.toLp 2
  let g := fun y : S=>Real.exp (ell (Λ.condKernel y.1) β y.2)
  let : (stdGaussian X).IsOpenPosMeasure := std_open
  have hF : Continuous f := hk.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.continuous
  have hG : Measurable g := (parametric_ell_measurable Λ.condKernel
    (measurable_const (a:=β))).exp
  have hK (x : X) : K x=(Γ).withDensity (fun y=>ENNReal.ofReal (g (x,y))) := by
    rw [show K x=retainedLaw (Λ.condKernel x) β from fibre_eq Λ.condKernel hβ hβ₁ x,
      retainedLaw_eq_tilted_reference_density _ hβlt]
  have hD := (actual_observed_cond Λ hβ hβ₁).symm.trans
    (actual_observed_relative_density Λ β k hk.continuous.measurable hLaw)
  have hh := proportional Γ Λ.fst Γ K f g hF.measurable hG
    (fun x=>hF.comp (continuous_const.prodMk continuous_id))
    (fun x=>Real.continuous_exp.comp (ell_contDiff (Λ.condKernel x) hβlt).continuous)
    (fun y=>hkP _) (fun y=>Real.exp_pos _) hK hD
  filter_upwards [hh] with x hx
  obtain ⟨b,hb,hbEq⟩ := hx
  intro y
  have hLog : Real.log ∘ (fun u=>g (x,u))=ell (Λ.condKernel x) β := by
    funext u
    exact Real.log_exp _
  have hd : DifferentiableAt ℝ (Real.log ∘ (fun u=>g (x,u))) y := by
    rw [hLog]
    exact (ell_contDiff (Λ.condKernel x) hβlt).differentiable (by norm_num) y
  have h := log_derivative (fun u=>f (x,u)) (fun u=>g (x,u)) (fun _=>Real.exp_pos _) hb hbEq y hd
  rw [hLog] at h
  have h' : fderiv ℝ (fun u=>mid k (x,u)) y=fderiv ℝ (ell (Λ.condKernel x) β) y := h
  unfold score normalizedMomentumScore
  rw [h']

/-- Actual one-observation normalized momentum L², integrated over the
genuine phase at fixed p (not a hypothetical per-side KL cap).
The retained observed array and arbitrary deterministic observation
chart will consume this through their exact read pushforward. -/
theorem phase_energy (Λ : Measure S) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod Γ)≠⊤) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)
      =densityLaw (stdGaussian (Joint X)) k) :
    let K := (klDiv Λ (ν.prod Γ)).toReal-(klDiv Λ.fst ν).toReal
    (∫⁻ z,ENNReal.ofReal (‖score k p z‖^2)
      ∂momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2)))≤
      ENNReal.ofReal (3*p)*ENNReal.ofReal K := by
  intro K
  let β := precisionGain p
  let H := fibre Λ.condKernel β
  obtain ⟨hβ,_,hβsq⟩ := precisionGain_bounds hp
  have hβ₁ : β≤1 := (sq_le_sq₀ hβ.le zero_le_one).mp (by simpa using hβsq)
  have hμ := actual_observed_cond Λ hβ hβ₁
  let F : X→ℝ≥0∞ := fun x=>∫⁻ y,ENNReal.ofReal (‖score k p (x,y)‖^2) ∂H x
  have hScore := fibre_score Λ hp k hk hkP hLaw
  have hF : ∀ᵐ x ∂Λ.fst,klDiv (Λ.condKernel x) Γ≠⊤ →
      F x≤2*(0:ℝ≥0∞)+ENNReal.ofReal (3*p)*klDiv (Λ.condKernel x) Γ := by
    filter_upwards [hScore] with x hx
    intro h
    unfold F
    simp only [hx,mul_zero,zero_add]
    rw [show H x=retainedLaw (Λ.condKernel x) β from fibre_eq Λ.condKernel hβ hβ₁ x,←ENNReal.ofReal_toReal h,
      ←ENNReal.ofReal_mul (show 0≤3*p by linarith)]
    let S₀ := normalizedMomentumScore (Λ.condKernel x) p
    have hM : MemLp S₀ 2 (retainedLaw (Λ.condKernel x) β) :=
      (actual_precision_score_energy (Λ.condKernel x) (by linarith) h).1
    have hI := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (actual_precision_score_bound (Λ.condKernel x) hp h)
  have h := phase Λ ν hKL F (fun _=>0) (ENNReal.ofReal (3*p)) hF
  have hM : Measurable (fun z : S=>ENNReal.ofReal (‖score k p z‖^2)) :=
    ((continuous_score k hk hkP p).norm.pow 2).measurable.ennreal_ofReal
  rw [hμ,Measure.lintegral_compProd hM]
  simpa only [F,K,lintegral_zero,mul_zero,zero_add] using h
end
end ColdStartV13.VisitActualPhaseMomentumL2
#print axioms ColdStartV13.VisitActualPhaseMomentumL2.actual_observed_cond
#print axioms ColdStartV13.VisitActualPhaseMomentumL2.fibre_score
#print axioms ColdStartV13.VisitActualPhaseMomentumL2.phase_energy


