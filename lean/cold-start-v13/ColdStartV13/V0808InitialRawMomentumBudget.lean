import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808OldMomentumIdentity
import ColdStartV13.KineticPhaseEntropyBudget
import ColdStartV13.VisitFullMomentumHeatScore

/-! The literal normalized momentum of the selected finite-p density,
priced by 3p times the true conditional Gaussian entropy. This is the
raw bivariate read of the same padded phase; no terminal-chart import. -/
namespace ColdStartV13.V0808InitialRawMomentumBudget
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open scoped ENNReal ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitRetainedKernelLaw (lowerMomentumKernel lowerMomentumKernel_apply)
open ColdStartV13.OUGradientBudget (observedPair observedPair_eq_ou)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
open ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitAmbientGainPDE (mid)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitSparePhysical (precisionGain)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open ColdStartV13.TauCetiPort ColdStartV13.KineticPhaseEntropyBudget
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "γ" => stdGaussian X

theorem continuous_momentum (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀v,0<k v) (b : ℝ) : Continuous (momentum k b) := by
  let T := (WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm
  have hf : ContDiff ℝ 2 (mid k) := (hk.log (fun x=>(hkP x).ne')).comp T.contDiff
  let D := (compL ℝ X S ℝ).flip (inr ℝ X X)
  have hD (a : S) : fderiv ℝ (fun y=>mid k (a.1,y)) a.2=D (fderiv ℝ (mid k) a) := by
    have h := ((hf.differentiable (by norm_num) a).hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) a.1 a.2)).fderiv
    change fderiv ℝ (fun y : X=>mid k (a.1,y)) a.2=(fderiv ℝ (mid k) a).comp (inr ℝ X X) at h
    exact h
  have h : momentum k b=fun a=>(toDual ℝ X).symm (b⁻¹ • D (fderiv ℝ (mid k) a)) := by
    funext a
    rw [momentum,hD]
  rw [h]
  exact (toDual ℝ X).symm.continuous.comp
    ((D.continuous.comp (hf.continuous_fderiv (by norm_num))).const_smul (b⁻¹ : ℝ))

private theorem fibre_eq (Λ : Measure S) [IsProbabilityMeasure Λ] {b : ℝ}
    (hb : 0<b) (hb₁ : b≤1) (x : X) :
    lowerMomentumKernel Λ.condKernel (-Real.log b) x=retainedLaw (Λ.condKernel x) b := by
  let t := -Real.log b
  have ht : 0≤t := neg_nonneg.mpr (Real.log_nonpos hb.le hb₁)
  have hE : Real.exp (-t)=b := by simp [t,Real.exp_log hb]
  have hE₂ : Real.exp (-2*t)=b^2 := by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add,hE,pow_two]
  rw [lowerMomentumKernel_apply,retainedLaw]
  refine congrArg (((Λ.condKernel x).prod γ).map) ?_
  funext z
  exact (observedPair_eq_ou ht z).trans (by rw [hE,hE₂])

/-- The original sharp 3p conditional excess bound for the same chosen
smooth retained read. Its finite L² conclusion is the input to the zero
clock Cauchy--Schwarz and the weighted endpoint curvature bills. -/
theorem actual (Λ : Measure S) [IsProbabilityMeasure Λ]
    (P : Measure X) [IsProbabilityMeasure P] (hKL : klDiv Λ (P.prod γ)≠⊤)
    {p : ℝ} (hp : 10≤p) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀v,0<k v) :
    let b := precisionGain p
    let ρ := momentumObservedLaw Λ b (√(1-b^2))
    ρ.map (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    MemLp (momentum k b) 2 ρ ∧
      (∫⁻ z,ENNReal.ofReal (‖momentum k b z‖^2) ∂ρ)≤
        ENNReal.ofReal (3*p)*ENNReal.ofReal ((klDiv Λ (P.prod γ)).toReal-(klDiv Λ.fst P).toReal) := by
  intro b ρ hLaw
  let κ := lowerMomentumKernel Λ.condKernel (-Real.log b)
  let D := fun x=>klDiv (Λ.condKernel x) γ
  let K := klDiv Λ (Λ.fst.prod γ)
  let F := fun z : S=>ENNReal.ofReal (‖momentum k b z‖^2)
  have hF : Measurable F := ((continuous_momentum k hk hkP b).norm.pow 2).measurable.ennreal_ofReal
  obtain ⟨hb,_,hbs⟩ := precisionGain_bounds hp
  have hb₁ : b≤1 := (sq_le_sq₀ hb.le zero_le_one).mp (by simpa using hbs)
  let : IsMarkovKernel κ := by
    constructor
    intro x
    change IsProbabilityMeasure (lowerMomentumKernel Λ.condKernel (-Real.log b) x)
    rw [lowerMomentumKernel_apply]
    have hm : Measurable (observedPair (E:=X) (-Real.log b)) := by unfold observedPair; fun_prop
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hρ : ρ=Λ.fst ⊗ₘ κ := V0808OldMomentumIdentity.disintegration Λ hb hb₁
  have hz : ∀ᵐ z ∂ρ, momentum k b z=
      (toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel z.1) p z.2) :=
    V0808OldMomentumIdentity.actual Λ hp k hk hkP hLaw
  rw [hρ] at hz
  have hFib := Measure.ae_ae_of_ae_compProd hz
  have hEk := phase_conditional_entropy_eq Λ P γ hKL
  have hfin : K≠⊤ := hEk.2.1
  have hD : Measurable D := by
    simpa only [D,Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const X γ)
  have hI : (∫⁻ x,D x ∂Λ.fst)=K := by
    have h := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X γ)
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at h
    simpa only [D,K,Kernel.const_apply] using h.symm
  have hB : ∀ᵐ x ∂Λ.fst, (∫⁻ y,F (x,y) ∂κ x)≤ENNReal.ofReal (3*p)*D x := by
    filter_upwards [hFib,ae_lt_top hD (hI.symm ▸ hfin)] with x hx hDx
    let u := normalizedMomentumScore (Λ.condKernel x) p
    have hv : κ x=retainedLaw (Λ.condKernel x) b := fibre_eq Λ hb hb₁ x
    have he : (∫⁻ y,F (x,y) ∂κ x)=(∫⁻ y,ENNReal.ofReal (‖u y‖^2) ∂κ x) := by
      refine lintegral_congr_ae (hx.mono (fun y hy=>?_))
      change ENNReal.ofReal (‖momentum k b (x,y)‖^2)=ENNReal.ofReal (‖u y‖^2)
      rw [hy,(toDual ℝ X).symm.norm_map]
    have hL := (actual_precision_score_energy (Λ.condKernel x) (by linarith : 0<p) hDx.ne).1
    have hM := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
    rw [he,hv,←ofReal_integral_eq_lintegral_ofReal hM (ae_of_all _ (fun _=>sq_nonneg _))]
    rw [←ENNReal.ofReal_toReal hDx.ne,←ENNReal.ofReal_mul (show 0≤3*p by linarith)]
    exact ENNReal.ofReal_le_ofReal (actual_precision_score_bound (Λ.condKernel x) hp hDx.ne)
  have hCap : (∫⁻ z,F z ∂ρ)≤ENNReal.ofReal (3*p)*K := by
    rw [hρ,Measure.lintegral_compProd hF,←hI,←lintegral_const_mul _ hD]
    exact lintegral_mono_ae hB
  have hK : K=ENNReal.ofReal ((klDiv Λ (P.prod γ)).toReal-(klDiv Λ.fst P).toReal) := by
    rw [←hEk.2.2,ENNReal.ofReal_toReal hfin]
  have hf := (continuous_momentum k hk hkP b).aestronglyMeasurable (μ:=ρ)
  have hFinite : (∫⁻ z,F z ∂ρ)≠⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hCap
  have hReal : Integrable (fun z=>‖momentum k b z‖^2) ρ :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.norm.pow 2)
      (ae_of_all _ (fun _=>sq_nonneg _))).mp hFinite
  exact ⟨(memLp_two_iff_integrable_sq_norm hf).mpr hReal,hCap.trans_eq (congrArg (fun a=>ENNReal.ofReal (3*p)*a) hK)⟩

end
end ColdStartV13.V0808InitialRawMomentumBudget

#assert_standard_axioms ColdStartV13.V0808InitialRawMomentumBudget.actual
#print axioms ColdStartV13.V0808InitialRawMomentumBudget.actual
