import ColdStartV13.VisitMatrixCoordinates
import ColdStartV13.VisitPosteriorStep
import ColdStartV13.VisitTransformedOU

/-! The true positive-time matrix posterior stays in the PSD contraction cone. -/

namespace ColdStartV13.VisitMatrixPosterior
open Finset Real InnerProductSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitTransformedOU
open ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open ColdStartV13.GaussianConvolution ColdStartV13.GaussianPosterior
open scoped RealInnerProductSpace MeasureTheory ENNReal ProbabilityTheory
noncomputable section

variable {I E : Type*} [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))
local notation "Ω" => (E×E)×E

def isPSDContraction (A : Mat I) : Prop :=
  (toOperator A).IsSymmetric ∧ ∀ v : Vec I, 0 ≤ ⟪v,toOperator A v⟫ ∧
    ⟪v,toOperator A v⟫ ≤ ‖v‖^2

def linearTest (x y : Vec I) : Mat I →L[ℝ] ℝ :=
  (innerSL ℝ x).comp ((ContinuousLinearMap.apply ℝ (Vec I) y).comp toOperator)

theorem linearTest_apply (x y : Vec I) (A : Mat I) :
    linearTest x y A = ⟪x,toOperator A y⟫ := rfl

theorem heat_mark_psd_contraction (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {v : ℝ} (hv : 0 < v) (y : E) :
    isPSDContraction (heatMark p f (v,y)) ∧ ‖heatMark p f (v,y)‖ ≤ C := by
  let r := √v
  let ν := posterior p r y
  let : IsMarkovKernel (posteriorKernel p r) := posteriorKernel_markov p (sqrt_pos.mpr hv)
  let : IsProbabilityMeasure ν := by
    rw [show ν = posteriorKernel p r y from (posteriorKernel_apply p r y).symm]
    infer_instance
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  let A := heatMark p f (v,y)
  have hL (x y : Vec I) : ⟪x,toOperator A y⟫ = ∫ z, ⟪x,toOperator (f z) y⟫ ∂ν := by
    change linearTest x y (∫ z, f z ∂ν) = ∫ z, linearTest x y (f z) ∂ν
    exact ((linearTest x y).integral_comp_comm hi).symm
  have hSym : (toOperator A).IsSymmetric := by
    intro x y
    change ⟪toOperator A x,y⟫ = ⟪x,toOperator A y⟫
    rw [←real_inner_comm (toOperator A x) y,hL y x,hL x y]
    apply integral_congr_ae
    filter_upwards with z
    rw [real_inner_comm (toOperator (f z) x) y]
    exact (hPSD z).1 x y
  have hP (x : Vec I) : 0 ≤ ⟪x,toOperator A x⟫ ∧ ⟪x,toOperator A x⟫ ≤ ‖x‖^2 := by
    rw [hL x x]
    constructor
    · exact integral_nonneg (fun z => (hPSD z).2 x |>.1)
    · have hI : Integrable (fun z => ⟪x,toOperator (f z) x⟫) ν := (linearTest x x).integrable_comp hi
      calc
        _ ≤ ∫ _ : E, ‖x‖^2 ∂ν :=
          integral_mono hI (integrable_const _) (fun z => (hPSD z).2 x |>.2)
        _ = _ := by simp
  refine ⟨⟨hSym,hP⟩,?_⟩
  change ‖∫ z, f z ∂ν‖ ≤ C
  simpa using (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ hB))

theorem regularized_ou_hs_of_drop (p : Measure E) [IsProbabilityMeasure p] (f : E → Mat I)
    (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (e : ℝ → ℝ) (M : ℝ) (he : Measurable e)
    (hE : ∀ t ∈ Set.Ici (0:ℝ), 0 ≤ e t ∧ e t ≤ M) (hAnt : AntitoneOn e (Set.Ici 0))
    (hStep : ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 < s →
      (∫⁻ z : Ω, ENNReal.ofReal (postprocessedStepSquared (p := p) f (rootCoordinates η) t s z/s)
        ∂(coupledLaw p)) ≤ ENNReal.ofReal ((e t-e (t+s))/s)) :
    (∫⁻ t in Set.Ioi (0:ℝ), ∫⁻ z : E×E,
      ENNReal.ofReal (2*ColdStartV13.GaussianHilbertSchmidt.hsSq
        (fderiv ℝ (fun x => rootCoordinates η (ouMark p f t x))
         (ColdStartV13.OUGradientBudget.observedPair t z))) ∂(p.prod (stdGaussian E))) ≤
      ENNReal.ofReal M := by
  have hi : Integrable f p := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  refine transformed_hs_budget hi (rootCoordinates η) (fun v hv y => ?_) e M he hE hAnt hStep
  have hh := (heat_mark_psd_contraction p f hf hB hPSD hv y).1
  exact rootCoordinates_differentiableAt hη _ hh.1 (fun x => (hh.2 x).1)

end
end ColdStartV13.VisitMatrixPosterior
