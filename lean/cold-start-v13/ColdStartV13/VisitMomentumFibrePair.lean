import ColdStartV13.VisitMomentumSemigroup
import ColdStartV13.VisitMomentumIntegrability
import ColdStartV13.VisitMomentumPair
import ColdStartV13.VisitMatrixTraceBudget

/-! On any actual upper-to-lower observation, conditioning the
upper mark and preserving its trace are genuine Gaussian identities.
No ridge energy is needed for this bridge. -/
namespace ColdStartV13.VisitMomentumFibrePair
open Real MeasureTheory ProbabilityTheory Set Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumRegression
open ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitMomentumIntegrability
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumPair ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixTraceBudget ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.OUJointMark ColdStartV13.HeatMarkCoupling
open private clock_pos from ColdStartV13.OUIntegratedMark
open private qEntry_continuous from ColdStartV13.VisitMomentumPair
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ω" => (V I×V I)×V I

set_option maxHeartbeats 190000 in
theorem true_observation_pairings (ν νlow : Measure (V I)) [IsProbabilityMeasure ν]
    (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hQi : ∀ i j, Integrable (qEntry W i j) νlow) {t : ℝ} (ht₀ : 0 < t)
    (hMap : νlow = (ν.prod (stdGaussian (V I))).map (observedPair t))
    (f : V I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) :
    let A := ouMark ν f t
    ((∫ z : V I×V I, momentumPair W (observedPair t z) (f z.1) ∂ν.prod (stdGaussian (V I))) =
       ∫ x, momentumPair W x (A x) ∂νlow) ∧
    ((∫ x, traceCLM (A x) ∂νlow) = meanTrace ν f) := by
  dsimp only
  let A := ouMark ν f t
  have hM : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  let F := fun z : V I×V I => momentumPair W (observedPair t z) (f z.1)
  have hCMF : (∫ z : V I×V I, F z ∂ν.prod (stdGaussian (V I))) =
      ∫ z : Ω, momentumPair W (ouObserved t z) (f (priorPoint z)) ∂coupledLaw ν := by
    change _ = ∫ z : Ω, F z.1 ∂((ν.prod (stdGaussian (V I))).prod (stdGaussian (V I)))
    rw [integral_fun_fst (f:=F)]
    simp only [probReal_univ,one_smul]
  have hCMap : (coupledLaw ν).map (ouObserved t) = νlow := by
    rw [hMap,coupledLaw]
    have he : ouObserved (E:=V I) t = observedPair t ∘ Prod.fst := rfl
    rw [he,←Measure.map_map hM measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hCM : Measurable (ouObserved (E:=V I) t) := hM.comp measurable_fst
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hB)
  have hP : 0 < clock t := clock_pos ht₀
  have hA : Continuous A := by
    apply continuous_iff_continuousAt.mpr
    intro x
    let Y := fun z : V I => (clock t,exp t • z)
    have hY : Continuous Y := by unfold Y; fun_prop
    exact (heatMark_differentiableAt hi (z:=Y x) hP).continuousAt.comp hY.continuousAt
  have hQpair (i j : I) : Integrable (fun z : Ω => qEntry W i j (ouObserved t z)) (coupledLaw ν) :=
    (hCMap.symm ▸ hQi i j).comp_measurable hCM
  constructor
  · rw [hCMF,conditional_ou_momentum_pair ν f hf hB hPSD W hW ht₀ hQpair]
    have hPoint : Continuous (fun x => momentumPair W x (A x)) :=
      continuous_finsetSum _ fun ij _ => (qEntry_continuous W hW ij.2 ij.1).mul
        ((EuclideanSpace.proj ij).continuous.comp hA)
    change (∫ z : Ω, momentumPair W (ouObserved t z) (A (ouObserved t z)) ∂(coupledLaw ν)) =
      ∫ x, momentumPair W x (A x) ∂νlow
    rw [←hCMap,integral_map hCM.aemeasurable hPoint.aestronglyMeasurable]
  · have hPoint : Continuous (fun x => traceCLM (A x)) := traceCLM.continuous.comp hA
    change (∫ x, traceCLM (A x) ∂νlow) = meanTrace ν f
    rw [←hCMap,integral_map hCM.aemeasurable hPoint.aestronglyMeasurable]
    have hh (z : Ω) : A (ouObserved t z) = heatMark ν f (clock t,early (clock t) z) := by
      unfold A ouMark ouObserved
      rw [smul_smul,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]
    simp_rw [hh]
    exact (heat_trace_conserves ν f hf hi hP).2

end
end ColdStartV13.VisitMomentumFibrePair

open ColdStartV13.VisitMomentumFibrePair
#print axioms true_observation_pairings
