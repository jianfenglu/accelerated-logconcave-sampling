import ColdStartV13.VisitShiftedActualScoreJet
import ColdStartV13.VisitShiftedMomentumScore
import ColdStartV13.VisitLiteralShiftedEasyPriced
namespace ColdStartV13.VisitWeightedMomentumMeasurability
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.VisitKernelOUScoreMeasurability
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ambient_weighted_OU_measurable (κ : Kernel A E) [IsMarkovKernel κ]
    (f : A×E → E) (hf : StronglyMeasurable f)
    (t : ℝ → ℝ) (ht : Measurable t) :
    Measurable (fun s : ℝ×(A×(E×E)) => Real.exp (-(t s.1)) •
      ouMark (κ s.2.1) (fun y => f (s.2.1,y)) (t s.1) (observedPair (t s.1) s.2.2)) := by
  let O := fun q : ℝ×(A×(E×E)) => observedPair (t q.1) q.2.2
  have hO : Measurable O := by unfold O observedPair clock; fun_prop
  let Z := fun q : ℝ×(A×(E×E)) => ((t q.1,q.2.1),O q)
  have hZ : Measurable Z :=
    ((ht.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk hO
  have hM := (kernel_ouMark_measurable κ f hf).comp hZ
  have hT : Measurable (fun q : ℝ×(A×(E×E)) => Real.exp (-(t q.1))) :=
    Real.continuous_exp.measurable.comp (ht.comp measurable_fst).neg
  exact hT.smul hM

end
end ColdStartV13.VisitWeightedMomentumMeasurability

namespace ColdStartV13.VisitActualWeightedShiftedWindow
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionAugmentedHessian (hNPos)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitShiftedMomentumScore ColdStartV13.VisitKernelOUScoreMeasurability
open ColdStartV13.GibbsCurvature (gibbs)
open private starL from ColdStartV13.VisitActualGramField
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace Gradient
noncomputable section

private theorem high_forget {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (ν : Measure A) [IsProbabilityMeasure ν] (κ : Kernel A E) [IsMarkovKernel κ]
    (γ : Measure E) [IsProbabilityMeasure γ] :
    MeasurePreserving (fun z : A×(E×E) => (z.1,z.2.1)) (ν ⊗ₘ κ.prod (Kernel.const A γ)) (ν ⊗ₘ κ) := by
  have hm : Measurable (fun z : A×(E×E) => (z.1,z.2.1)) := by fun_prop
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [Kernel.prod_apply,Kernel.const_apply]
  have hp : MeasurePreserving Prod.fst ((κ a).prod γ) (κ a) := measurePreserving_fst
  exact hp.measure_preimage (measurable_prodMk_left hs).nullMeasurableSet

variable {I K : Type*} [Fintype I] [Fintype K]
local notation "E" => V I
local notation "F" => V K
local notation "Ω" => E×(E×E)
local notation "S" => E×E
local notation "Γ" => stdGaussian E

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 450000 in
/-- No abstract lower score, arbitrary observation sigma-algebra, gain
ratio, or derivative multiplier. The genuine differentiated position matrix
on a shifted unit precision window is paid by the actual high H_N. -/
theorem actual_weighted_DxN_window_strong
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (P : E → E → ℝ) (hk : ∀ x, κ x = gibbs (P x)) (hP : ∀ x, Differentiable ℝ (P x))
    (hZ : ∀ x, Integrable (fun y => Real.exp (-(P x y))) volume)
    (hG : ∀ x, MemLp (gradient (P x)) 2 (κ x))
    (N : E → F →L[ℝ] E) (hN : ContDiff ℝ 1 N)
    (J : E → ℝ) (hJ : ∀ x w, 0 ≤ fderiv ℝ (fderiv ℝ J) x w w)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hbv : a+1<v) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let t := ouPrecisionClock c v
    let wh := fun z : S => z.2-gradient (P z.1) z.2
    let DN := fun x i => fderiv ℝ N x (std i)
    let W := fun (p : ℝ) (z : Ω) => gradient (fun y : E => (1/2:ℝ)*‖y‖^2 +
        Real.log (HeatEquation.density (κ z.1) (clock (t p)) (Real.exp (t p) • y)))
        (observedPair (t p) z.2)
    let H := fun z : S => inner ℝ (wh z) (hNPos J N z.1 (wh z))
    StronglyMeasurable wh → Integrable wh (ν ⊗ₘ κ) →
    (∀ i, MemLp (fun z : S => (DN z.1 i).adjoint (wh z)) 2 (ν ⊗ₘ κ)) →
    Integrable H (ν ⊗ₘ κ) →
    ((∫ p, ∫ z, ∑ i, ‖(DN z.1 i).adjoint (W p z)‖^2 ∂μ ∂ζ) ≤ ∫ z, H z ∂ν ⊗ₘ κ) ∧
    ∃ low : ℝ×Ω → E, StronglyMeasurable low ∧
      (∀ᵐ p ∂ζ, ∀ z : Ω, W p z = low (p,z)) ∧
      Integrable (fun s : ℝ×Ω => ∑ i, ‖(DN s.2.1 i).adjoint (low s)‖^2) (ζ.prod μ) ∧
      (∫ s : ℝ×Ω, ∑ i, ‖(DN s.2.1 i).adjoint (low s)‖^2 ∂ζ.prod μ) ≤ ∫ z, H z ∂ν ⊗ₘ κ := by
  intro ζ μ t wh DN W H hwm hwi hWnorm hHi
  have hμ := high_forget ν κ Γ
  let wf := fun z : Ω => wh (z.1,z.2.1)
  have hwf : Integrable wf μ := hμ.integrable_comp_of_integrable hwi
  let Z := fun p (z : Ω) => (z.1,observedPair (t p) z.2)
  let M := fun p => (inferInstance : MeasurableSpace S).comap (Z p)
  let θ := fun p => Real.exp (-(t p))
  let lo := fun s : ℝ×Ω => θ s.1 • ouMark (κ s.2.1) (fun y => wh (s.2.1,y)) (t s.1) (Z s.1 s.2).2
  have ht : Measurable t := by
    unfold t ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
    fun_prop
  have hLo := (VisitWeightedMomentumMeasurability.ambient_weighted_OU_measurable κ wh hwm t ht).stronglyMeasurable
  change StronglyMeasurable lo at hLo
  have hDN (i : I) : Continuous (fun x : E => (DN x i).adjoint) :=
    (starL : (F →L[ℝ] E) →L[ℝ] (E →L[ℝ] F)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (F →L[ℝ] E) (std i)).continuous.comp (hN.continuous_fderiv one_ne_zero))
  have hR (i : I) (p : ℝ) : StronglyMeasurable[M p] (fun z : Ω => (DN z.1 i).adjoint) :=
    ((hDN i).measurable.comp (measurable_fst.comp (comap_measurable (Z p)))).stronglyMeasurable
  have hT : ∀ᵐ p ∂ζ, 0 < t p := (ae_restrict_mem measurableSet_Icc).mono (fun p hp =>
    clock_image_positive hc₀ hc₁ ha (by linarith : a≤a+1) hbv ⟨p,hp,rfl⟩)
  have hProb : IsProbabilityMeasure ζ := by
    constructor
    simp [ζ,Measure.restrict_apply,Real.volume_Icc]
  have hproj : ∀ᵐ p ∂ζ, (fun z => lo (p,z)) =ᵐ[μ] fun z => θ p • μ[wf | M p] z := by
    filter_upwards [hT] with p hp
    have hh := VisitExactOUProjectionDerivative.retained_physical_ou_condExp ν κ (t:=t p) hp hwm hwi
    dsimp only at hh
    filter_upwards [hh] with z hz
    exact congrArg (fun w : E => θ p • w) hz.symm
  have hRwf (i : I) : MemLp (fun z : Ω => (DN z.1 i).adjoint (wf z)) 2 μ := by
    have h' := MemLp.comp_measurePreserving
      (g:=fun z : S => (DN z.1 i).adjoint (wh z)) (f:=fun z : Ω => (z.1,z.2.1))
      (p:=(2:ENNReal)) (hWnorm i) hμ
    exact h'
  have hJoint (i : I) : StronglyMeasurable (fun s : ℝ×Ω => (DN s.2.1 i).adjoint (lo s)) := by
    have hJ1 : StronglyMeasurable (fun s : ℝ×Ω => (DN s.2.1 i).adjoint) :=
      (hDN i).stronglyMeasurable.comp_measurable (measurable_fst.comp measurable_snd)
    have hEval : Continuous (fun q : (E →L[ℝ] F)×E => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hEval.comp_stronglyMeasurable (hJ1.prodMk hLo)
  have hRatio : ∀ᵐ p ∂ζ, |θ p| ≤ 1 :=
    hT.mono fun p hp => by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)
  have hRet (i : I) : ∀ᵐ p ∂ζ, StronglyMeasurable[M p] (fun z : Ω => (DN z.1 i).adjoint) :=
    Filter.Eventually.of_forall (hR i)
  have hc := VisitRetainedWeightJensen.unit_window_retained_gram
    («E» := V I) («F» := V K) (I := I) («Ω» := (V I)×((V I)×(V I))) (μ:=μ) ζ
    (fun (z : Ω) (i : I) => DN z.1 i) wf hwf hRwf lo hJoint M θ hRet hRatio hproj
  let price := fun (p : ℝ) (z : Ω) => ∑ i, ‖(DN z.1 i).adjoint (lo (p,z))‖^2
  let Ghi := fun z : S => ∑ i, ‖(DN z.1 i).adjoint (wh z)‖^2
  have he (B : F →L[ℝ] E) (w : E) : inner ℝ (B (B.adjoint w)) w = ‖B.adjoint w‖^2 := by
    rw [← B.adjoint_inner_right,real_inner_self_eq_norm_sq]
  simp_rw [he] at hc
  change Integrable (fun s : ℝ×Ω => price s.1 s.2) (ζ.prod μ) ∧
    (∫ s : ℝ×Ω, price s.1 s.2 ∂ζ.prod μ) ≤ ∫ z : Ω, Ghi (z.1,z.2.1) ∂μ at hc
  have hig : Integrable Ghi (ν ⊗ₘ κ) := integrable_finsetSum _ (fun i _ => (hWnorm i).integrable_norm_pow (by norm_num))
  have hph : (∫ z : Ω, Ghi (z.1,z.2.1) ∂μ) = (∫ z, Ghi z ∂ν ⊗ₘ κ) :=
    by
      have hm := hig.aestronglyMeasurable
      rw [← hμ.map_eq] at hm
      have hh := (integral_map hμ.measurable.aemeasurable hm).symm
      rw [hμ.map_eq] at hh
      exact hh
  have hiq : (∫ z, Ghi z ∂ν ⊗ₘ κ) ≤ ∫ z, H z ∂ν ⊗ₘ κ := by
    apply integral_mono hig hHi
    intro z
    simpa only [he] using VisitShiftedActualScoreJet.actual_position_gram_le_augmented J N z.1 (wh z) (hJ _ _)
  have heq : ∀ᵐ p ∂ζ, ∀ z : Ω, W p z = lo (p,z) := by
    filter_upwards [hT] with p hp
    intro z
    have hg := hG z.1
    rw [hk z.1] at hg
    change gradient _ _ = Real.exp (-(t p)) • ouMark (κ z.1) _ _ _
    rw [relative_ou_log_gradient (κ z.1) hp,hk z.1]
    exact actual_weighted_momentum (P z.1) (hP _) (hZ _) hg hp _
  have hbound := hc.2.trans (hph.trans_le hiq)
  refine ⟨?_,lo,hLo,heq,hc.1,hbound⟩
  rw [integral_prod _ hc.1] at hbound
  refine (le_of_eq ?_).trans hbound
  apply integral_congr_ae
  filter_upwards [heq] with p hp
  exact integral_congr_ae (.of_forall fun z => by simp only [price,hp z])

set_option synthInstance.maxHeartbeats 20000 in
set_option maxHeartbeats 450000 in
/-- No abstract lower score, arbitrary observation sigma-algebra, gain
ratio, or derivative multiplier. The genuine differentiated position matrix
on a shifted unit precision window is paid by the actual high H_N. -/
theorem actual_weighted_DxN_window
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E E) [IsMarkovKernel κ]
    (P : E → E → ℝ) (hk : ∀ x, κ x = gibbs (P x)) (hP : ∀ x, Differentiable ℝ (P x))
    (hZ : ∀ x, Integrable (fun y => Real.exp (-(P x y))) volume)
    (hG : ∀ x, MemLp (gradient (P x)) 2 (κ x))
    (N : E → F →L[ℝ] E) (hN : ContDiff ℝ 1 N)
    (J : E → ℝ) (hJ : ∀ x w, 0 ≤ fderiv ℝ (fderiv ℝ J) x w w)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hbv : a+1<v) :
    let ζ := (volume : Measure ℝ).restrict (Set.Icc a (a+1))
    let μ := ν ⊗ₘ κ.prod (Kernel.const E Γ)
    let t := ouPrecisionClock c v
    let wh := fun z : S => z.2-gradient (P z.1) z.2
    let DN := fun x i => fderiv ℝ N x (std i)
    let W := fun (p : ℝ) (z : Ω) => gradient (fun y : E => (1/2:ℝ)*‖y‖^2 +
        Real.log (HeatEquation.density (κ z.1) (clock (t p)) (Real.exp (t p) • y)))
        (observedPair (t p) z.2)
    let H := fun z : S => inner ℝ (wh z) (hNPos J N z.1 (wh z))
    StronglyMeasurable wh → Integrable wh (ν ⊗ₘ κ) →
    (∀ i, MemLp (fun z : S => (DN z.1 i).adjoint (wh z)) 2 (ν ⊗ₘ κ)) →
    Integrable H (ν ⊗ₘ κ) →
    (∫ p, ∫ z, ∑ i, ‖(DN z.1 i).adjoint (W p z)‖^2 ∂μ ∂ζ) ≤ ∫ z, H z ∂ν ⊗ₘ κ := by
  intro ζ μ t wh DN W H hwm hwi hNorm hHi
  exact (actual_weighted_DxN_window_strong ν κ P hk hP hZ hG N hN J hJ hc₀ hc₁ ha hbv hwm hwi hNorm hHi).1

end
end ColdStartV13.VisitActualWeightedShiftedWindow
#print axioms ColdStartV13.VisitActualWeightedShiftedWindow.actual_weighted_DxN_window_strong
