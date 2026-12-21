import ColdStartV13.VisitOUPositionAdjoint
import ColdStartV13.PosteriorMoments
import ColdStartV13.V0808MixedT4RawScalarTape
import ColdStartV13.V0808MixedT4NativeLowerBlockTape

/-! Move the reference derivative through the exact scheduled OU average
of a fixed retained position and erased array. The tested mark is a
constant in the spare coordinate because the native perturbation is
spare invariant. -/
namespace ColdStartV13.V0808MixedT4SignedNativeAdjointAverage
open Set Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitMomentumRegression (absoluteGain)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.OUIntegratedMark (ouMark clock)
open ColdStartV13.OUJointMark (heatMark)
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.WeightedRowBochner (adjoint)
open ColdStartV13.VisitOUPositionAdjoint
  (referencePositionScore projectedPositionRows derivativeEnvelope actual_projected_position_adjoint)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe observe_apply)
open ColdStartV13.V0808MixedT4PhysicalLower (K)
open ColdStartV13.V0808MixedT4RawScalarTape (Ret lowerWindow)
open ColdStartV13.V0808MixedT4NativeQ (retained_mass_bounds)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem constant_read (ν : Measure X) [IsProbabilityMeasure ν] {s : ℝ}
    (hs : 0<s) (b : ℝ) (y : X) :
    ouMark ν (fun _=>b) s y=b := by
  have hE : (1:ℝ)<Real.exp (2*s) := by
    rw [←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hS : 0<Real.sqrt (clock s) := Real.sqrt_pos.mpr (sub_pos.mpr hE)
  let : IsProbabilityMeasure (posterior ν (Real.sqrt (clock s)) (Real.exp s • y)) :=
    (ColdStartV13.PosteriorMoments.position_memLp ν hS (Real.exp s • y)).1
  unfold ouMark heatMark
  simp

theorem actual (D : Inputs d) {E : D.Ambient≃D.Ambient}
    {t a v : ℝ} (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (rv : D.Factor E v) (r : Ret D) (i : Fin d) (b : ℝ)
    (ψ : ℝ→ℝ) (R : X→ℝ→X→ℝ)
    (hR : ∀ p o,Differentiable ℝ (fun x=>R x p o)) :
    let c := D.retainedMass
    let K₀ := K D rv
    let ν := observe K₀ (absoluteGain c v) r
    let νlo := fun p=>observe K₀ (absoluteGain c p) r
    let s := ouPrecisionClock c v
    let J := D.heatField t r.2
    let x := r.1
    let ρ := lowerWindow a
    let γ := stdGaussian X
    (∀ᵐ p ∂ρ,StronglyMeasurable (referencePositionScore J i R x p) ∧
        MemLp (referencePositionScore J i R x p) 2 (νlo p)) →
    Integrable (fun q : ℝ×(X×X)=>ψ q.1*referencePositionScore J i R x q.1
      (observedPair (s q.1) q.2)) (ρ.prod (ν.prod γ)) →
    (∀ᵐ y ∂ν,derivativeEnvelope (ρ.prod γ) (projectedPositionRows ψ s R y) x) →
    (∫ p,ψ p*(∫ o,b*referencePositionScore J i R x p o ∂νlo p) ∂ρ)=
      ∫ y,b*adjoint J i
        (fun x' => ∫ w : ℝ×X,projectedPositionRows ψ s R y x' w ∂ρ.prod γ) x ∂ν := by
  intro c K₀ ν νlo s J x ρ γ hG hK hData
  let : IsMarkovKernel K₀ := rv.unitSpareMarkov
  let : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let : IsFiniteMeasure ρ := by unfold ρ lowerWindow; infer_instance
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hWin : ∀ᵐ p ∂ρ,p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have hStep (p : ℝ) (hp : p∈Icc a (a+1)) :
      0<s p ∧ (ν.prod γ).map (observedPair (s p))=νlo p := by
    have hPos : 0<s p := (shifted_ou_time_and_noise hc hc' ha hp hv).1
    have hpv : p≤v := by linarith only [hp.2,hv.1]
    refine ⟨hPos,?_⟩
    have h := V0808MixedHeldScheduledOU.source_step (K₀ r) hc hc' (ha.trans hp.1) hpv hPos.le
    unfold ν νlo
    rw [observe_apply,observe_apply]
    exact h
  have hG' : ∀ᵐ p ∂ρ,0<s p ∧ StronglyMeasurable (referencePositionScore J i R x p) ∧
      MemLp (referencePositionScore J i R x p) 2 ((ν.prod γ).map (observedPair (s p))) := by
    filter_upwards [hWin,hG] with p hp hGp
    obtain ⟨hPos,hL⟩ := hStep p hp
    rw [hL]
    exact ⟨hPos,hGp⟩
  have hH := actual_projected_position_adjoint ρ ν s ψ J i x (fun _=>b) R hR
    stronglyMeasurable_const (memLp_const b) hG' hK (hK.const_mul b) hData
  calc
    _ = ∫ p,ψ p*(∫ o,ouMark ν (fun _=>b) (s p) o*referencePositionScore J i R x p o
          ∂(ν.prod γ).map (observedPair (s p))) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [hWin] with p hp
      obtain ⟨hs,hL⟩ := hStep p hp
      simp only [hL,constant_read ν hs]
    _ = _ := hH

end
end ColdStartV13.V0808MixedT4SignedNativeAdjointAverage
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeAdjointAverage.constant_read
#assert_standard_axioms ColdStartV13.V0808MixedT4SignedNativeAdjointAverage.actual
