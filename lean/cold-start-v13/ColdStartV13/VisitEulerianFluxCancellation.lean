import ColdStartV13.VisitAggregateAdjoint
namespace ColdStartV13.VisitEulerianFluxCancellation
open Set MeasureTheory
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartDivergence
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitWeakAggregateIBP
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment ColdStartV13.VisitAggregateAdjoint
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
set_option maxHeartbeats 700000
def conv (p φ : E→ℝ) (W : E→E) (x : E) : ℝ :=
  φ x*(div W x+fderiv ℝ (Real.log ∘ p) x (W x)) + fderiv ℝ φ x (W x)
omit [FiniteDimensional ℝ E] in
theorem expand_vec (b : Module.Basis I ℝ E) (f : E→ℝ) (w x : E) :
    fderiv ℝ f x w = ∑ i, dir f (b i) x * b.repr w i := by
  have h := congrArg (fderiv ℝ f x) (b.sum_repr w)
  rw [map_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl
variable [MeasurableSpace E] [BorelSpace E]
theorem cancel (m : Measure E) [m.IsAddHaarMeasure] (p φ : E→ℝ)
    (W : E→E) (b : Module.Basis I ℝ E) (hp : ContDiff ℝ 1 p) (hpos : ∀ x,0<p x)
    (hφ : ContDiff ℝ 1 φ) (hW : ContDiff ℝ 1 W)
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hP : ∀ i,Poly (dir (Real.log ∘ p) (b i))) (hT : Poly φ) (hDT : ∀ i,Poly (dir φ (b i)))
    (hF0 : ∀ i,Poly (coord b W i)) (hF1 : ∀ i,Poly (dir (coord b W i) (b i))) :
    Integrable (conv p φ W) (densityLaw m p) ∧ (∫ x,conv p φ W x ∂densityLaw m p) = 0 := by
  classical
  let μ := densityLaw m p
  let F := coord b W
  let S := fun i => dir (Real.log ∘ p) (b i)
  let H := fun i => dir φ (b i)
  let U := fun i => weight p φ (b i)
  let DF := fun i => dir (F i) (b i)
  have hF (i) : ContDiff ℝ 1 (F i) := (b.coord i).toContinuousLinearMap.contDiff.comp hW
  have hT1 (i) : Integrable (fun x=>φ x*DF i x) μ :=
    poly_int hm (hT.mul (hF1 i)) (hφ.continuous.mul (dir_cont (hF i) _))
  have hT2 (i) : Integrable (fun x=>U i x*F i x) μ :=
    poly_int hm ((poly_add (hDT i) (hT.mul (hP i))).mul (hF0 i))
      (((dir_cont hφ _).add (hφ.continuous.mul (dir_cont (hp.log (fun x => (hpos x).ne')) _))).mul (hF i).continuous)
  have hE (i) : (∫ x,φ x*DF i x ∂μ) = -(∫ x,U i x*F i x ∂μ) :=
    once m p φ (F i) (b i) hp hpos hφ (hF i) hm (hP i) hT (hF0 i) (hDT i) (hF1 i)
  have eq : conv p φ W = fun x=>∑ i, (φ x*DF i x+U i x*F i x) := by
    funext x
    dsimp only [conv]
    rw [trace_coord b W hW,expand_vec b (Real.log ∘ p),expand_vec b φ,mul_add,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change φ x*DF i x+φ x*(S i x*F i x)+H i x*F i x = φ x*DF i x+(H i x+φ x*S i x)*F i x
    ring
  rw [eq]
  have hh (i) : Integrable (fun x=>φ x*DF i x+U i x*F i x) μ := (hT1 i).add (hT2 i)
  refine ⟨integrable_finsetSum _ (fun i _=>hh i),?_⟩
  rw [integral_finsetSum _ (fun i _=>hh i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_add (hT1 i) (hT2 i),hE,neg_add_cancel]
end
end ColdStartV13.VisitEulerianFluxCancellation
#print axioms ColdStartV13.VisitEulerianFluxCancellation.cancel
