import ColdStartV13.VisitRetainedFibreMeasurability
import ColdStartV13.VisitParametricRetainedMap
import ColdStartV13.VisitInterpolatedMomentumLower

/-! The actual spare and scaled interpolated averaged Hessian norms
are jointly measurable even when the retained conditional prior and
the physical direction vary, so no uniform pointwise score moment is
needed to integrate their spectral bounds. -/
namespace ColdStartV13.VisitPhysicalRetainedClock
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedFibreMeasurability ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitGaussianFibreClock ColdStartV13.VisitClockPayoffFubini
open ColdStartV13.VisitPhysicalMomentumMatrix ColdStartV13.VisitPhysicalMomentumLower
open ColdStartV13.VisitInterpolatedMomentumMatrix ColdStartV13.VisitInterpolatedMomentumLower
open ColdStartV13.VisitInterpolatedMomentumLaw ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitScaledPrecisionGain
open ColdStartV13.VisitInterpolatedMomentumPotential ColdStartV13.VisitInterpolatedMomentumPrice
open ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.OUGradientBudget
open ColdStartV13.OUIntegratedMark
noncomputable section
set_option maxHeartbeats 350000
variable {A I P : Type*} [MeasurableSpace A] [MeasurableSpace P] [Fintype I]
local notation "M" => (EuclideanSpace ℝ (I×I))
local notation "X" => (V I)
local notation "Γ" => (stdGaussian (V I))
local notation "Ω" => (A×X)×(ℝ×X)


theorem parametrized_fibreQ_measurable (K : Kernel A X) [IsMarkovKernel K] {g r : A×P → ℝ}
    (hg : Measurable g) (hr : Measurable r) :
    Measurable (fun q : A×(P×X) => fibreQ (K q.1) (fun p => g (q.1,p)) (fun p => r (q.1,p)) q.2) := by
  let F : A×(P×X) → A×((A×P)×X) := fun q => (q.1,((q.1,q.2.1),q.2.2))
  have hF : Measurable F := by unfold F; fun_prop
  have hQ : Measurable (fun q : A×((A×P)×X) => fibreQ (K q.1) g r q.2) :=
    retained_fibreQ_measurable K hg hr
  have h : ∀ q : A×(P×X), fibreQ (K q.1) g r (F q).2 =
    fibreQ (K q.1) (fun p => g (q.1,p)) (fun p => r (q.1,p)) q.2 := fun _ => rfl
  have hh := hQ.comp hF
  change Measurable (fun q : A×(P×X) => fibreQ (K q.1) g r (F q).2) at hh
  simpa only [h] using hh

private theorem integral_operator_norm_measurable (F : Ω → M) (hf : Measurable F) (a l : ℝ) :
    Measurable (fun q : A×X => ‖toOperator (∫ w : ℝ×X, F (q,w) ∂((volume.restrict (Icc a l)).prod Γ))‖) := by
  let G := fun q : A×X => ∫ w, F (q,w) ∂((volume.restrict (Icc a l)).prod Γ)
  have hG : Measurable G := hf.stronglyMeasurable.integral_prod_right'.measurable
  let B : M →L[ℝ] (X →L[ℝ] X) := toOperator
  exact Continuous.measurable (continuous_norm.comp B.continuous) |>.comp hG
theorem physical_averaged_norm_measurable (K : Kernel A X) [IsMarkovKernel K]
    {c : A → ℝ} (hc : Measurable c) {χ : ℝ → ℝ} (hχ : Measurable χ) (a l v : ℝ) :
    Measurable (fun q : A×X => ‖physicalClockOperator (K q.1) χ (c q.1) a l v q.2‖) := by
  let g := fun q : A×ℝ => absoluteGain (c q.1) q.2
  let r := fun q : A×ℝ => physicalStd (c q.1) q.2
  have hg : Measurable g := by unfold g absoluteGain spareVariance; fun_prop
  have hr : Measurable r := by
    change Measurable (fun q : A×ℝ => √(1-(g q)^2))
    fun_prop
  have ht : Measurable (fun w : Ω => ouPrecisionClock (c w.1.1) v w.2.1) := by
    change Measurable (fun w : Ω => log (g (w.1.1,v))-log (g (w.1.1,w.2.1)))
    have hp : Measurable (fun w : Ω => (w.1.1,v)) := measurable_fst.fst.prodMk measurable_const
    have hq : Measurable (fun w : Ω => (w.1.1,w.2.1)) := measurable_fst.fst.prodMk measurable_snd.fst
    exact (Real.measurable_log.comp (hg.comp hp)).sub (Real.measurable_log.comp (hg.comp hq))
  have ho : Measurable (fun w : Ω =>
      physicalMatrixObserver (c w.1.1) v (w.2.1,(w.1.2,w.2.2))) := by
    change Measurable (fun w : Ω => exp (-ouPrecisionClock (c w.1.1) v w.2.1) •
      (w.1.2+√(exp (2*ouPrecisionClock (c w.1.1) v w.2.1)-1) • w.2.2))
    exact (Real.measurable_exp.comp ht.neg).smul (measurable_fst.snd.add
      ((Real.continuous_sqrt.measurable.comp ((Real.measurable_exp.comp (measurable_const.mul ht)).sub
        measurable_const)).smul measurable_snd.snd))
  let F : Ω → M := fun w => physicalClockMatrixKernel (K w.1.1) χ (c w.1.1) v (w.2.1,(w.1.2,w.2.2))
  let W : Ω → A×(ℝ×X) := fun w =>
    (w.1.1,(w.2.1,physicalMatrixObserver (c w.1.1) v (w.2.1,(w.1.2,w.2.2))))
  have hW : Measurable W := measurable_fst.fst.prodMk (measurable_snd.fst.prodMk ho)
  have hQ := parametrized_fibreQ_measurable (A:=A) (I:=I) (P:=ℝ) K hg hr
  have hmQ := hQ.comp hW
  have hχ' : Measurable (fun w : Ω => χ w.2.1) := hχ.comp measurable_snd.fst
  have hf : Measurable F := by
    have hEq (w : Ω) : F w = χ w.2.1 • fibreQ (K (W w).1)
        (fun p => g ((W w).1,p)) (fun p => r ((W w).1,p)) (W w).2 := rfl
    rw [funext hEq]
    exact hχ'.smul hmQ
  exact integral_operator_norm_measurable F hf a l

theorem interpolated_averaged_norm_measurable (K : Kernel A X) [IsMarkovKernel K]
    {k h : A → ℝ} (hk : Measurable k) (hh : Measurable h)
    {χ : ℝ → ℝ} (hχ : Measurable χ) (a l v : ℝ) :
    Measurable (fun q : A×X => ‖interpolatedClockOperator (K q.1) χ (k q.1) (h q.1) a l v q.2‖) := by
  let f := fun q : A×X => (√(1+k q.1*(h q.1)^2))⁻¹ • q.2
  have hf : Measurable f := by unfold f; fun_prop
  let J := retainingMap K f
  let : IsMarkovKernel J := retainingMap_markov K hf
  have hJ (y : A) : J y = normalizedPrior (K y) (k y) (h y) :=
    retainingMap_apply K hf y
  let g := fun q : A×ℝ => scaledGain (k q.1) (h q.1) q.2
  let r := fun q : A×ℝ => scaledStd (k q.1) (h q.1) q.2
  have hg : Measurable g := by unfold g scaledGain; fun_prop
  have hr : Measurable r := by
    change Measurable (fun q : A×ℝ => √(1-(g q)^2))
    fun_prop
  have ho : Measurable (fun w : Ω => physicalMatrixObserver 0 v (w.2.1,(w.1.2,w.2.2))) :=
    (physicalMatrixObserver_measurable 0 v).comp
      (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
  let F := fun w : Ω => interpolatedClockKernel (K w.1.1) χ (k w.1.1) (h w.1.1) v
    (w.2.1,(w.1.2,w.2.2))
  let W : Ω → A×(ℝ×X) := fun w =>
    (w.1.1,(w.2.1,physicalMatrixObserver 0 v (w.2.1,(w.1.2,w.2.2))))
  have hW : Measurable W := measurable_fst.fst.prodMk (measurable_snd.fst.prodMk ho)
  have hQ := parametrized_fibreQ_measurable (A:=A) (I:=I) (P:=ℝ) J hg hr
  have hmQ := hQ.comp hW
  have hχ' : Measurable (fun w : Ω => χ w.2.1) := hχ.comp measurable_snd.fst
  have hF : Measurable F := by
    have hEq (w : Ω) : F w = χ w.2.1 • fibreQ (J (W w).1)
        (fun p => g ((W w).1,p)) (fun p => r ((W w).1,p)) (W w).2 := by
      unfold F interpolatedClockKernel
      rw [←hJ w.1.1]
    rw [funext hEq]
    exact hχ'.smul hmQ
  exact integral_operator_norm_measurable F hF a l

end
end ColdStartV13.VisitPhysicalRetainedClock
open ColdStartV13.VisitPhysicalRetainedClock
#print axioms physical_averaged_norm_measurable
#print axioms interpolated_averaged_norm_measurable
