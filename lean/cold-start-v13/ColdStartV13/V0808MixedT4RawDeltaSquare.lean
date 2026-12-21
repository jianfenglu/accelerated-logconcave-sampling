import ColdStartV13.V0808MixedT4RawFittedLipschitz
import ColdStartV13.V0808MixedT4RawUpperFourth
import ColdStartV13.V0808MixedT4LowerRowLaw

/-! The actual fitted-chart velocity and state heat reference are
qualitatively square integrable on the same original high law. This
does not charge the quantitative H/Q window estimate or a new moment. -/
namespace ColdStartV13.V0808MixedT4RawDeltaSquare
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (rawLaw)
open ColdStartV13.VisitLiteralTimeVelocity (fitted)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedT4RawUpperMoment (law_hasMoment)
open ColdStartV13.V0808MixedT4RawUpperFourth (reference_fourth)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def fitRead (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (y : D.Ambient) : X :=
  let z := E.symm y
  fitted D.C.frame D.C.p1 t z.1 (D.rootMap.adjoint z.2)

def refRead (D : Inputs d) (t : ℝ) (y : D.Ambient) : X :=
  gradient (D.heatField t (face D.spare y).1) (face D.spare y).2.1

def delta (D : Inputs d) (E : D.Ambient≃D.Ambient) (t : ℝ) (y : D.Ambient) : X :=
  -(fitRead D E t y)+refRead D t y

theorem fit_read_sq (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (hv : 10≤v) (E : D.Ambient≃D.Ambient)
    (hE : Continuous E) (hEi : Continuous E.symm) :
    Continuous (fitRead D E t) ∧ Integrable (fun y=>‖fitRead D E t y‖^2) (D.fullLaw E v) := by
  let P : D.Ambient→L[ℝ](X×X) :=
    (fst ℝ X D.Erased).prod (D.rootMap.adjoint.comp (snd ℝ X D.Erased))
  let f : D.Ambient→X := fun y=>fitted D.C.frame D.C.p1 t (P y).1 (P y).2
  obtain ⟨C,hFit⟩ := V0808MixedT4RawFittedLipschitz.actual D.C.frame D.C.p1 t
  have hLip : LipschitzWith (C*‖P‖₊) f := hFit.comp P.lipschitzWith
  have hf : Continuous (fitRead D E t) := hLip.continuous.comp hEi
  let μ := rawLaw D.C.frame D.depth D.ξ D.hist D.step D.H D.nw D.time
    D.g₁ D.g₂ D.paths D.reduction v
  have hMom : ExponentialSquareMoment.HasMoment μ :=
    VisitNativeObservedMoment.actual_raw_moment D.C.frame D.depth hξ D.hist D.step
      D.H D.nw D.time D.C.p1 D.g₁ D.g₂ D.paths hpaths D.reduction
      (fun i=>(D.reduction_bounds i).1) (fun i=>(D.reduction_bounds i).2) hv
  let K : ℝ := ↑(C*‖P‖₊)+‖f 0‖
  have hB : ∀ y : D.Ambient, ‖f y‖≤K*(1+‖y‖) :=
    VisitActualArrayEnvelope.uniform_linear_growth_of_lipschitz (T:=Unit) (fun _=>f)
      (norm_nonneg _) (fun _=>hLip) (fun _=>le_rfl) ()
  have hN : MemLp (fun y=>‖f y‖) 2 μ := by
    apply VisitActualArrayEnvelope.polynomial_test_memLp_two hMom _ hLip.continuous.norm.aestronglyMeasurable
      (show 0≤K by unfold K; positivity) 1
    intro y
    rw [Real.norm_of_nonneg (norm_nonneg _),pow_one]
    exact hB y
  have hSquare : Integrable (fun y=>‖f y‖^2) μ := by
    have hN' := hN.integrable_norm_pow (p:=2) (by norm_num)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hN'
  have hOld : MeasurePreserving E.symm (D.fullLaw E v) μ := ⟨hEi.measurable,by
    change (μ.map E).map E.symm=μ
    rw [Measure.map_map hEi.measurable hE.measurable]
    rw [show (E.symm : D.Ambient→D.Ambient) ∘ E=id from
      funext (fun y=>E.symm_apply_apply y),Measure.map_id]⟩
  exact ⟨hf,hOld.integrable_comp_of_integrable hSquare⟩

theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hv : 10≤v)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rv : D.Factor E v) :
    Continuous (delta D E t) ∧ Integrable (fun y=>‖delta D E t y‖^2) (D.fullLaw E v) := by
  let μ := D.fullLaw E v
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual D.C ht D.root E he
  have hF := fit_read_sq D hξ hpaths (t:=t) hv E hE.continuous hEi.continuous
  have hJ := reference_fourth D ht (law_hasMoment D hξ hpaths ht hv E he)
  let τ := V0808MixedT4PhysicalLower.retained D E
  let : IsProbabilityMeasure τ := rv.retainedProb
  let κ := V0808MixedT4PhysicalLower.K D rv
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let γ := V0808InitialHeldFromUnitAndHigh.observe κ
    (VisitMomentumRegression.absoluteGain D.retainedMass v)
  have hS : Measurable (V0808InitialHeldSideAE.split (d:=d) D.spare) := by
    unfold V0808InitialHeldSideAE.split V0808InitialHeldSideAE.eraseArray V0808InitialHeldSideAE.spare
    fun_prop
  have hΓ : μ.map (V0808InitialHeldSideAE.split D.spare)=τ ⊗ₘ γ := rv.fullSplit
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).1
    (hΓ.symm ▸ (inferInstance : IsProbabilityMeasure (τ ⊗ₘ γ)))
  have hi : Integrable (fun y=>‖refRead D t y‖^2) μ := by
    refine ((integrable_const 1).add hJ.2).mono' (hJ.1.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change ‖refRead D t y‖^2≤1+‖refRead D t y‖^4
    nlinarith only [sq_nonneg (‖refRead D t y‖^2-(1/2:ℝ))]
  have hC : Continuous (delta D E t) := hF.1.neg.add hJ.1
  refine ⟨hC,((hF.2.add hi).const_mul 2).mono' (hC.norm.pow 2).aestronglyMeasurable ?_⟩
  filter_upwards with y
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hD : ‖delta D E t y‖≤‖fitRead D E t y‖+‖refRead D t y‖ := by
    unfold delta
    simpa only [norm_neg] using norm_add_le (-(fitRead D E t y)) (refRead D t y)
  change ‖delta D E t y‖^2≤2*(‖fitRead D E t y‖^2+‖refRead D t y‖^2)
  exact (pow_le_pow_left₀ (norm_nonneg _) hD 2).trans
    (by nlinarith only [sq_nonneg (‖fitRead D E t y‖-‖refRead D t y‖)])

end
end ColdStartV13.V0808MixedT4RawDeltaSquare
#assert_standard_axioms ColdStartV13.V0808MixedT4RawDeltaSquare.fit_read_sq
#assert_standard_axioms ColdStartV13.V0808MixedT4RawDeltaSquare.actual
