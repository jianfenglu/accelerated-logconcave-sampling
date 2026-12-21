import ColdStartV13.VisitMomentumForm
import ColdStartV13.VisitSpectralEvent
import ColdStartV13.VisitMatrixConditionalEntropy

/-! Exact conditional transfer of the actual momentum Q:P pairing. -/
namespace ColdStartV13.VisitMomentumPair

open Finset Real MeasureTheory ProbabilityTheory Filter InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixConditionalEntropy ColdStartV13.VisitRegularizedKlein
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget ColdStartV13.OUJointMark
open ColdStartV13.HeatMarkCoupling
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 360000

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ω" => (V I×V I)×V I

open private clock_pos continuous_early from ColdStartV13.OUIntegratedMark
open private partial_contDiff from ColdStartV13.GaussianSobolev

def momentumPair (W : V I → ℝ) (x : V I) (P : Mat I) : ℝ :=
  ∑ ij : I×I, qEntry W ij.2 ij.1 x * P ij

theorem momentumPair_trace (W : V I → ℝ) (x : V I) (P : Mat I) :
    momentumPair W x P = tr (toOperator (qCoordinates W x)*toOperator P) := by
  rw [trace_fixed_coordinates,toCoordinates_toOperator,toCoordinates_toOperator]
  unfold momentumPair
  rw [←Fintype.sum_equiv (Equiv.prodComm I I) _ _ (fun _ => rfl)]
  rfl

private theorem qEntry_continuous (W : V I → ℝ) (hW : ContDiff ℝ 2 W) (i j : I) :
    Continuous (qEntry W i j) := by
  unfold qEntry
  exact continuous_const.sub (partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous

/-- Move the upper spectral mark to its true conditional posterior,
while leaving the actual entry of Q=I−D²W on the observed row. -/
theorem conditional_ou_momentum_pair (μ : Measure (V I)) [IsProbabilityMeasure μ]
    (f : V I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    {t : ℝ} (ht : 0 < t)
    (hQi : ∀ i j, Integrable (fun z : Ω => qEntry W i j (ouObserved t z)) (coupledLaw μ)) :
    (∫ z : Ω, momentumPair W (ouObserved t z) (f (priorPoint z)) ∂coupledLaw μ) =
      ∫ z : Ω, momentumPair W (ouObserved t z) (ouMark μ f t (ouObserved t z)) ∂coupledLaw μ := by
  let ν := coupledLaw μ
  let : IsProbabilityMeasure ν := by unfold ν coupledLaw; infer_instance
  let Y := ouObserved (E:=V I) t
  have hY : Measurable Y := by
    have hh : Continuous (early (E := V I) (clock t)) :=
      continuous_early.comp (continuous_const.prodMk continuous_id)
    exact ((continuous_const (y:=exp (-t))).smul hh).measurable
  let A := fun z : Ω => f (priorPoint z)
  let B := fun z : Ω => ouMark μ f t (Y z)
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  have hA : Integrable A ν := (hi.comp_fst (stdGaussian (V I))).comp_fst (stdGaussian (V I))
  have hCE := ouMark_eq_condExp hf hi ht
  have hBf : Integrable B ν := integrable_condExp.congr hCE
  have hBoundB (z : Ω) : ‖B z‖ ≤ C :=
    (heat_mark_psd_contraction μ f hf hB hPSD (clock_pos ht) (exp t • Y z)).2
  have hMean : Continuous (ouMark μ f t) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hC : Continuous (fun x : V I => (clock t,exp t • x)) := by fun_prop
    exact ContinuousAt.comp' (f:=fun x : V I => (clock t,exp t • x))
      (heatMark_differentiableAt hi (z := (clock t,exp t • y)) (clock_pos ht)).continuousAt
      hC.continuousAt
  let m := (inferInstance : MeasurableSpace (V I)).comap Y
  have hm := hY.comap_le
  let X := fun (i : I×I) z => A z i
  let Z := fun (i : I×I) z => B z i
  let K := fun (i : I×I) z => qEntry W i.2 i.1 (Y z)
  have hZ (i : I×I) : StronglyMeasurable[m] (Z i) :=
    (((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hMean).measurable.comp
      (comap_measurable Y)).stronglyMeasurable
  have hK (i : I×I) : StronglyMeasurable[m] (K i) :=
    ((qEntry_continuous W hW i.2 i.1).measurable.comp (comap_measurable Y)).stronglyMeasurable
  have hXi (i : I×I) : Integrable (X i) ν := (EuclideanSpace.proj (𝕜:=ℝ) i).integrable_comp hA
  have hZi (i : I×I) : Integrable (Z i) ν := (EuclideanSpace.proj (𝕜:=ℝ) i).integrable_comp hBf
  have hPick (i : I×I) : ν[X i | m] =ᵐ[ν] Z i := by
    have hp := (EuclideanSpace.proj (𝕜:=ℝ) i).comp_condExp_comm (m:=m) hA
    exact hp.symm.trans (hCE.mono (fun _ hz => congrArg (fun M : Mat I => M i) hz))
  have hBound (i : I×I) (z : Ω) : ‖X i z‖+‖Z i z‖ ≤ 2*C := by
    have hx := (PiLp.norm_apply_le (A z) i).trans (hB _)
    have hz := (PiLp.norm_apply_le (B z) i).trans (hBoundB z)
    change ‖A z i‖+‖B z i‖ ≤ _
    linarith
  have hMix (i : I×I) : Integrable (K i*(X i-Z i)) ν := by
    refine ((hQi i.2 i.1).norm.mul_const (2*C)).mono' ?_ ?_
    · exact ((hK i).mono hm).aestronglyMeasurable.mul (((hXi i).sub (hZi i)).aestronglyMeasurable)
    · filter_upwards with z
      simp only [Pi.mul_apply,Pi.sub_apply,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (hBound i z)) (norm_nonneg _)
  have hZero := conditional_tangent_zero ν hm X Z K hXi hZi
    (fun i => (hK i).aestronglyMeasurable) hPick hZ hMix
  have hLX (i : I×I) : Integrable (fun z => K i z*X i z) ν := by
    refine ((hQi i.2 i.1).norm.mul_const C).mono'
      (((hK i).mono hm).aestronglyMeasurable.mul (hXi i).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (A z) i).trans (hB _)) (norm_nonneg _)
  have hLZ (i : I×I) : Integrable (fun z => K i z*Z i z) ν := by
    refine ((hQi i.2 i.1).norm.mul_const C).mono'
      (((hK i).mono hm).aestronglyMeasurable.mul (hZi i).aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (B z) i).trans (hBoundB z)) (norm_nonneg _)
  have hDiff : (∫ z, ∑ i, K i z*(X i z-Z i z) ∂ν) =
      (∫ z, ∑ i, K i z*X i z ∂ν)-(∫ z, ∑ i, K i z*Z i z ∂ν) := by
    simp_rw [mul_sub,sum_sub_distrib]
    exact integral_sub (integrable_finsetSum _ (fun i _ => hLX i))
      (integrable_finsetSum _ (fun i _ => hLZ i))
  change (∫ z, ∑ i, K i z*X i z ∂ν) = (∫ z, ∑ i, K i z*Z i z ∂ν)
  rwa [hDiff,sub_eq_zero] at hZero

end
end ColdStartV13.VisitMomentumPair
