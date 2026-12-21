import ColdStartV13.VisitWeakAggregateIBP
import ColdStartV13.VisitChartDivergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable
namespace ColdStartV13.VisitAggregateAdjoint
open Set MeasureTheory
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitChartDivergence
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitWeakAggregateIBP
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.ExponentialSquareMoment
noncomputable section
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
set_option maxHeartbeats 800000

def coord (b : Module.Basis I ℝ E) (W : E→E) (i : I) (x : E) := b.repr (W x) i

omit [Fintype I] in
theorem dir_coord (b : Module.Basis I ℝ E) (W : E→E) (hW : ContDiff ℝ 1 W) (i : I) (v x : E) :
    dir (coord b W i) v x = b.repr (fderiv ℝ W x v) i := by
  let B := (b.coord i).toContinuousLinearMap
  exact congrArg (fun a : E→L[ℝ]ℝ => a v)
    ((B.hasFDerivAt.comp x (hW.differentiable_one x).hasFDerivAt).fderiv)

theorem trace_coord (b : Module.Basis I ℝ E) (W : E→E) (hW : ContDiff ℝ 1 W) (x : E) :
    div W x = ∑ i, dir (coord b W i) (b i) x := by
  classical
  rw [div,LinearMap.trace_eq_matrix_trace ℝ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [dir_coord b W hW,Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

theorem expand (b : Module.Basis I ℝ E) (f : E→ℝ) (W : E→E) (hW : ContDiff ℝ 1 W) (u x : E) :
    fderiv ℝ f x (fderiv ℝ W x u) = ∑ i, dir f (b i) x * dir (coord b W i) u x := by
  have h := congrArg (fderiv ℝ f x) (b.sum_repr (fderiv ℝ W x u))
  rw [map_sum] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,dir_coord b W hW,smul_eq_mul,mul_comm]
  rfl

variable [MeasurableSpace E] [BorelSpace E]
/-- Tested native adjoint for one manuscript column, on a genuine noncompact
density. No second derivative of W appears among any assumptions, even in a
single coordinate. The derivative-of-divergence term is scalar and is
available through the observed-gain orthogonality cancellation. -/
theorem tested_native (m : Measure E) [m.IsAddHaarMeasure] (p φ : E→ℝ)
    (W : E→E) (b : Module.Basis I ℝ E) (u : E) (hp : ContDiff ℝ 1 p) (hpos : ∀ x,0<p x)
    (hφ : ContDiff ℝ 1 φ) (hW : ContDiff ℝ 1 W) (hdiv : Differentiable ℝ (div W))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (hP : ∀ i,Poly (dir (Real.log ∘ p) (b i))) (hT : Poly φ) (hDT : ∀ i,Poly (dir φ (b i)))
    (hF0 : ∀ i,Poly (coord b W i)) (hF1 : ∀ i,Poly (dir (coord b W i) (b i)))
    (hFu : ∀ i,Poly (dir (coord b W i) u)) (hG0 : Poly (div W)) (hGu : Poly (dir (div W) u)) :
    (∫ x,φ x*(-dir (div W) u x - fderiv ℝ (Real.log ∘ p) x (fderiv ℝ W x u)) ∂densityLaw m p) =
      ∫ x, fderiv ℝ φ x (fderiv ℝ W x u) ∂densityLaw m p := by
  classical
  let μ := densityLaw m p
  let F := coord b W
  let S := fun i => dir (Real.log ∘ p) (b i)
  let H := fun i => dir φ (b i)
  let K := fun i => dir (F i) u
  have hF (i) : ContDiff ℝ 1 (F i) := (b.coord i).toContinuousLinearMap.contDiff.comp hW
  have hS (i) : Continuous (S i) := dir_cont (hp.log (fun z=>(hpos z).ne')) _
  have hH (i) : Continuous (H i) := dir_cont hφ _
  have hK (i) : Continuous (K i) := dir_cont (hF i) _
  have hGm : AEStronglyMeasurable (dir (div W) u) μ := (measurable_fderiv_apply_const ℝ (div W) u).aestronglyMeasurable
  have hGint : Integrable (fun x=>φ x*dir (div W) u x) μ := by
    obtain ⟨C,hC,n,h⟩ := hT.mul hGu
    exact (ColdStartV13.VisitActualArrayEnvelope.polynomial_test_memLp_two hm _ (hφ.continuous.aestronglyMeasurable.mul hGm) hC n h).integrable (by norm_num)
  have ha := translated_aggregate m p φ (div W) F (fun i=>b i) u hp hpos hφ hF hdiv
    (trace_coord b W hW) hm hP hT hDT hF0 hF1 hFu hG0 hGu hGm
  have hT1 (i) : Integrable (fun x=> H i x*K i x) μ := poly_int hm ((hDT i).mul (hFu i)) ((hH i).mul (hK i))
  have hT2 (i) : Integrable (fun x=>φ x*(S i x*K i x)) μ :=
    poly_int hm (hT.mul ((hP i).mul (hFu i))) (hφ.continuous.mul ((hS i).mul (hK i)))
  have he (i : I) : (∫ x, weight p φ (b i) x * K i x ∂μ) =
      (∫ x,H i x*K i x ∂μ)+(∫ x,φ x*(S i x*K i x) ∂μ) := by
    rw [← integral_add (hT1 i) (hT2 i)]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change (H i x+φ x*S i x)*K i x = _; ring)
  change (∫ x,φ x*dir (div W) u x ∂μ) = -∑ i, ∫ x,weight p φ (b i) x*K i x ∂μ at ha
  simp_rw [he] at ha
  rw [Finset.sum_add_distrib] at ha
  have hr (x : E) : fderiv ℝ φ x (fderiv ℝ W x u) = ∑ i,H i x*K i x := expand b φ W hW u x
  have hl (x : E) : φ x*(-dir (div W) u x - fderiv ℝ (Real.log ∘ p) x (fderiv ℝ W x u)) =
    -(φ x*dir (div W) u x) - ∑ i,φ x*(S i x*K i x) := by
    rw [expand b (Real.log ∘ p) W hW,← Finset.mul_sum]
    ring
  simp_rw [hr,hl]
  rw [integral_sub (f:=fun x => -(φ x*dir (div W) u x)) (g:=fun x=>∑ i,φ x*(S i x*K i x)) hGint.neg (integrable_finsetSum Finset.univ (fun i _=>hT2 i)),integral_neg,
    integral_finsetSum _ (fun i _=>hT2 i),integral_finsetSum _ (fun i _=>hT1 i)]
  change - (∫ x,φ x*dir (div W) u x ∂μ) - _ = _
  rw [ha]; ring
end
end ColdStartV13.VisitAggregateAdjoint
#print axioms ColdStartV13.VisitAggregateAdjoint.tested_native
