import ColdStartV13.StandardAxiomAudit
import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.VisitPostChartPhysicalRaw
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/- The stock log-chain, pointwise bound and transport proof are kept exactly
   below under a V0808 namespace, avoiding one redundant named stock build.
   Original raw and chart-law definitions are not replaced. -/
namespace ColdStartV13.V0808DirectFourthTransportInline
open MeasureTheory ProbabilityTheory Set Module
open ColdStartV13.VisitPostChartFourthTransport (absScore fourth price fourth_add)
open ColdStartV13.VisitChartContinuity ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitNativeLogJacobianTraceBound ColdStartV13.VisitFullArrayChart
open ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "S" => X×E

theorem log_chain (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) (x : S) :
    absScore (obs C f) (C x)=((absScore f x)-fderiv ℝ (logdet C) x).comp (fderiv ℝ C.symm (C x)) := by
  let k := fun y=>Real.log (f y)-logdet C y
  have hlog : Real.log ∘ obs C f = k ∘ C.symm := by
    funext y
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,k] using congrFun (log_pull (hC.differentiable (by norm_num)) hi f hf) (C.symm y)
  have hd' : Differentiable ℝ (Real.log ∘ f) := hd.log hf
  have hdet := logdet_diff hC hi
  have hD : HasFDerivAt k ((absScore f x)-fderiv ℝ (logdet C) x) x :=
    (hd' x).hasFDerivAt.sub (hdet x).hasFDerivAt
  change fderiv ℝ (Real.log ∘ obs C f) (C x)=_
  rw [hlog]
  have hh : HasFDerivAt k ((absScore f x)-fderiv ℝ (logdet C) x) (C.symm (C x)) := (C.symm_apply_apply x).symm ▸ hD
  exact (hh.comp (C x) (hi (C x)).hasFDerivAt).fderiv

private local instance {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] :
    NormedAddCommGroup (V₁ →L[ℝ] V₂) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] :
    NormedSpace ℝ (V₁ →L[ℝ] V₂) := ContinuousLinearMap.toNormedSpace

private local instance : SeminormedAddCommGroup ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedAddCommGroup.toSeminormedAddCommGroup
private local instance : NormedSpace ℝ ((X×E) →L[ℝ] (X×E)) :=
  ContinuousLinearMap.toNormedSpace
private local instance : Norm ((X×E) →L[ℝ] ((X×E) →L[ℝ] (X×E))) :=
  ContinuousLinearMap.hasOpNorm


set_option maxHeartbeats 1400000 in
theorem point (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) {L H : ℝ} (hL : 0≤L) (hH : 0≤H)
    (hInv : ∀x,‖fderiv ℝ C.symm (C x)‖≤L) (hJet : ∀x,‖fderiv ℝ (fderiv ℝ C) x‖≤H) (x : S) :
    let n : ℝ := finrank ℝ X+finrank ℝ E
    ‖absScore (obs C f) (C x)‖^4 ≤
      16*L^4*(‖absScore f x‖^4+(n*L*H)^4) := by
  intro n
  have hn : 0≤n := by dsimp [n];positivity
  have ht : ‖fderiv ℝ (logdet C) x‖ ≤ n*L*H :=
    (native_logdet_derivative_bound C hC hi x).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hInv x) hn) (hJet x) ((fderiv ℝ (fderiv ℝ C) x).opNorm_nonneg) (mul_nonneg hn hL))
  let A := absScore f x
  let B := fderiv ℝ (logdet C) x
  let D := fderiv ℝ C.symm (C x)
  have hAB : ‖A-B‖≤‖A‖+‖B‖ := norm_sub_le A B
  have hbound : ‖absScore (obs C f) (C x)‖ ≤ (‖A‖+n*L*H)*L := by
    rw [log_chain C hC hi f hd hf x]
    exact ((A-B).opNorm_comp_le D).trans (mul_le_mul (hAB.trans (add_le_add_right ht ‖A‖))
      (hInv x) D.opNorm_nonneg (add_nonneg A.opNorm_nonneg (mul_nonneg (mul_nonneg hn hL) hH)))
  have hfour := pow_le_pow_left₀ (absScore (obs C f) (C x)).opNorm_nonneg hbound 4
  rw [mul_pow] at hfour
  have hs := fourth_add ‖A‖ (n*L*H) A.opNorm_nonneg (mul_nonneg (mul_nonneg hn hL) hH)
  exact hfour.trans ((mul_le_mul_of_nonneg_right hs (pow_nonneg hL 4)).trans_eq (by ring))

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]
theorem transport (μ : Measure S) [IsProbabilityMeasure μ]
    (C : S≃S) (hC : ContDiff ℝ 2 C) (hi : Differentiable ℝ C.symm)
    (f : S→ℝ) (hd : Differentiable ℝ f) (hf : ∀x,f x≠0) {L H : ℝ} (hL : 0≤L) (hH : 0≤H)
    (hInv : ∀x,‖fderiv ℝ C.symm (C x)‖≤L) (hJet : ∀x,‖fderiv ℝ (fderiv ℝ C) x‖≤H) :
    fourth (μ.map C) (obs C f) ≤ price (finrank ℝ X+finrank ℝ E) L H (fourth μ f) := by
  let n : ℝ := finrank ℝ X+finrank ℝ E
  have hm (g : S→ℝ) : Measurable (fun x=>ENNReal.ofReal (‖absScore g x‖^4)) := by
    let : MeasurableSpace (S→L[ℝ]ℝ) := borel _
    let : BorelSpace (S→L[ℝ]ℝ) := ⟨rfl⟩
    exact ((measurable_fderiv ℝ (Real.log ∘ g)).norm.pow_const 4).ennreal_ofReal
  unfold fourth
  rw [lintegral_map (hm _) hC.continuous.measurable]
  calc
    _ ≤ ∫⁻x,ENNReal.ofReal (16*L^4)*(ENNReal.ofReal (‖absScore f x‖^4)+ENNReal.ofReal ((n*L*H)^4)) ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (point C hC hi f hd hf hL hH hInv hJet x)
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one];rfl
end
end ColdStartV13.V0808DirectFourthTransportInline

/-! Charge the fourth moment of the *already selected* positive native Haar
density. The measure is literal old-phase rawLaw at step+1, pushed by exactly
the continuously fitted chart. No extra conditional moment or density
version enters the conclusion. -/
namespace ColdStartV13.V0808DirectNativeAmbientFourth
open Set MeasureTheory ProbabilityTheory Module ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State rawLaw vol)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitController (Edge)
open ColdStartV13.VisitReducedInitialRow (paddedRows)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitFullArrayChart (positive_C2_density_of_chart)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {d : ℕ}

theorem density_unique {S : Type*} [TopologicalSpace S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] (V : Measure S) [SigmaFinite V] [V.IsOpenPosMeasure]
    (f g : S→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀x,0≤f x) (hg₀ : ∀x,0≤g x)
    (h : densityLaw V f=densityLaw V g) : f=g := by
  have he := (withDensity_eq_iff_of_sigmaFinite (μ:=V)
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp h
  apply Measure.eq_of_ae_eq (μ:=V) _ hf hg
  filter_upwards [he] with x hx
  have hr := congrArg ENNReal.toReal hx
  exact (ENNReal.toReal_ofReal (hf₀ x)).symm.trans (hr.trans (ENNReal.toReal_ofReal (hg₀ x)))

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ)
    (hist : ℕ→ℝ×ℝ) (step H nw time : ℕ) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge C.p)) (hpaths : Function.Injective paths)
    (ζ : Fin (paddedRows C.p H nw g₁ g₂).length→ℝ)
    (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) {v : ℝ} (hv : 10≤v) :
    let n := (paddedRows C.p H nw g₁ g₂).length+1
    let S := State d n
    let μ := rawLaw C.frame depth ξ hist step H nw time g₁ g₂ paths ζ v
    ∀ (E : S≃S), ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm →
      (∀x,‖fderiv ℝ E.symm (E x)‖≤10) →
      (∀x,‖fderiv ℝ (fderiv ℝ E) x‖≤117440512) →
      let Γ := μ.map E
      ∀ [IsProbabilityMeasure Γ] (f : S→ℝ), Continuous f → (∀y,0<f y) →
        Γ=densityLaw (vol d n) f →
        fourth Γ f≤price (finrank ℝ (Space d)+finrank ℝ (ArraySpace n d)) 10 117440512
          (ENNReal.ofReal (rawCap d n ξ)) := by
  intro n S μ E hE hI hInv hH Γ hΓ f hf hPos hLaw
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hE.continuous.aemeasurable).1 hΓ
  obtain ⟨g,hμ,hG,hP,hM⟩ := VisitPostChartPhysicalRaw.native C.frame depth hξ hist step
    H nw time C.p1 g₁ g₂ paths hpaths ζ hζ₀ hζ₁ hv
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  have hC := positive_C2_density_of_chart (vol d n) E hE hI g hG hP
  have hμ' : μ=densityLaw (vol d n) g := hμ
  have hObs : Γ=densityLaw (vol d n) (obs E g) := by
    change μ.map E=_
    rw [hμ']
    exact hC.1
  have hEq : f=obs E g := density_unique _ f _ hf hC.2.1.continuous
    (fun y=>(hPos y).le) (fun y=>(hC.2.2 y).le) (hLaw.symm.trans hObs)
  have hTransport := V0808DirectFourthTransportInline.transport μ E
    (hE.of_le (by norm_num)) (hI.differentiable (by norm_num)) g
    (hG.differentiable (by norm_num)) (fun y=>(hP y).ne')
    (by norm_num : 0≤(10:ℝ)) (by norm_num : 0≤(117440512:ℝ)) hInv hH
  rw [hEq]
  refine hTransport.trans ?_
  unfold price
  exact mul_le_mul_right (add_le_add hM le_rfl) _

end
end ColdStartV13.V0808DirectNativeAmbientFourth
#assert_standard_axioms ColdStartV13.V0808DirectNativeAmbientFourth.density_unique
#assert_standard_axioms ColdStartV13.V0808DirectNativeAmbientFourth.actual
#print axioms ColdStartV13.V0808DirectNativeAmbientFourth.actual
#assert_standard_axioms ColdStartV13.V0808DirectFourthTransportInline.transport
