import ColdStartV13.VisitRidgeRowEnergy
import ColdStartV13.VisitRidgeRootSmooth
import ColdStartV13.VisitMomentumCutoff
import ColdStartV13.VisitMatrixMarkSmooth
import ColdStartV13.VisitMomentumIntegrability

/-! A genuine lower conditional momentum potential spends its canonical
matrix ridge-root entropy price whenever its observed law is the
actual OU marginal of the upper row. -/
namespace ColdStartV13.VisitMomentumFibreConsumer

open MeasureTheory ProbabilityTheory Real Set Finset Filter InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.GaussianGibbsIBP (gibbs)
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumIntegrability ColdStartV13.VisitMomentumCutoff
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitRidgeMomentumTest
open ColdStartV13.VisitRidgeRowEnergy ColdStartV13.VisitRidgeRootSmooth
open ColdStartV13.VisitMatrixMarkSmooth ColdStartV13.VisitSpectralClockBudget
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitMatrixTraceBudget ColdStartV13.VisitMatrixKlein ColdStartV13.VisitRegularizedKlein
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open ColdStartV13.GaussianHilbertSchmidt
open scoped RealInnerProductSpace ContDiff ENNReal
open private clock_pos from ColdStartV13.OUIntegratedMark
open private partial_contDiff from ColdStartV13.GaussianSobolev
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Ω" => (V I×V I)×V I

set_option maxHeartbeats 200000 in
theorem actual_fibre_momentum_payoff (ν νlow : Measure (V I))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure νlow]
    (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => exp (-W x)) (volume : Measure (V I)))
    (hνlow : νlow = gibbs W) (hQi : ∀ i j, Integrable (qEntry W i j) νlow)
    {k : ℝ} (hK : ∀ x z : V I, -k*‖z‖^2 ≤ ⟪z,toOperator (qCoordinates W x) z⟫)
    {t : ℝ} (ht₀ : 0 < t)
    (hMap : νlow = (ν.prod (stdGaussian (V I))).map (observedPair t))
    (f : V I → Mat I) (hf : StronglyMeasurable f) {C : ℝ} (hB : ∀ x, ‖f x‖ ≤ C)
    (hPSD : ∀ x, isPSDContraction (f x)) {η : ℝ} (hη : 0 < η)
    (hE : regularizedOUintegrand ν f η t ≠ ⊤) :
    let d := (Fintype.card I:ℝ)
    let A := ouMark ν f t
    (∫ x, momentumPair W x (A x) ∂νlow) ≤
      (∫ x, traceCLM (A x) ∂νlow) + (1/2)*((regularizedOUintegrand ν f η t).toReal)+η*d*(1+k) := by
  dsimp only
  let A := ouMark ν f t
  let S := fun x => rootCoordinates η (A x)
  let R := fun k i x => S x (k,i)
  let d := (Fintype.card I:ℝ)
  have hTrace (x : V I) : -k*d ≤ tr (toOperator (qCoordinates W x)) := by
    let e := EuclideanSpace.basisFun I ℝ
    have hB (i : I) : -k ≤ ⟪e i,toOperator (qCoordinates W x) (e i)⟫ := by
      have h := hK x (e i)
      rw [e.orthonormal.norm_eq_one,one_pow,mul_one] at h
      exact h
    rw [trace_on_orthonormal e]
    have h := sum_le_sum (s:=Finset.univ) (fun i (_ : i∈(Finset.univ : Finset I)) => hB i)
    simpa only [d,sum_const,card_univ,nsmul_eq_mul,mul_comm] using h
  have hM : Measurable (observedPair (E:=V I) t) := by unfold observedPair; fun_prop
  have hPS (x : V I) : isPSDContraction (A x) ∧ ‖A x‖ ≤ C :=
    heat_mark_psd_contraction ν f hf hB hPSD (clock_pos ht₀) _
  have hA : ContDiff ℝ 2 A := matrix_ou_mark_c2 ν f hf hB ht₀
  have hS : ContDiff ℝ 2 S := ridge_root_family_contDiff A hA (fun x => (hPS x).1) hη
  have hRi (k i : I) : ContDiff ℝ 2 (R k i) := (EuclideanSpace.proj (𝕜:=ℝ) (k,i)).contDiff.comp hS
  have hAI : Integrable A νlow := Integrable.of_bound hA.continuous.aestronglyMeasurable C (ae_of_all _ fun x => (hPS x).2)
  have hF (x : V I) : rowSquare R x = traceCLM (A x)+η*d :=
    (mat_rowSquare_eq S x).trans (ridge_rowSquare_exact (A x) (hPS x).1 hη.le)
  have hFI : Integrable (rowSquare R) νlow := by
    rw [show rowSquare R = (fun x => traceCLM (A x)+η*d) from funext hF]
    exact (traceCLM.integrable_comp hAI).add (integrable_const _)
  have hD (x : V I) : rowDerivSquare R x = hsSq (fderiv ℝ S x) :=
    mat_rowDerivSquare_eq S x (hS.differentiable (by decide) x)
  have hDmeas : Measurable (rowDerivSquare R) := by
    exact (continuous_finsetSum univ fun k _ => continuous_finsetSum univ fun i _ =>
      continuous_finsetSum univ fun j _ => ((partial_contDiff (k:=1) (hRi k i) j).continuous.pow 2)).measurable
  have hEl : (∫⁻ x, ENNReal.ofReal (2*rowDerivSquare R x) ∂νlow) = regularizedOUintegrand ν f η t := by
    have hMeas : Measurable (fun x => ENNReal.ofReal ((2:ℝ)*rowDerivSquare R x)) :=
      (hDmeas.const_mul 2).ennreal_ofReal
    rw [hMap,lintegral_map hMeas hM]
    simp_rw [hD,regularizedOUintegrand]
    rfl
  have hDI : Integrable (rowDerivSquare R) νlow := by
    have hNon (x : V I) : 0 ≤ rowDerivSquare R x := by rw [hD]; exact hsSq_nonneg _
    have hFin := hE
    rw [← hEl] at hFin
    have hh := (lintegral_ofReal_ne_top_iff_integrable (hDmeas.const_mul 2).aestronglyMeasurable
      (ae_of_all _ fun x => mul_nonneg (by norm_num) (hNon x))).mp hFin
    have hC := hh.const_mul (1/2:ℝ)
    exact hC.congr (ae_of_all _ fun x => by change (1/2:ℝ)*(2*rowDerivSquare R x) = _; ring)
  have hDP : (∫ x, rowDerivSquare R x ∂νlow) = (1/2)*(regularizedOUintegrand ν f η t).toReal := by
    rw [←hEl,←ofReal_integral_eq_lintegral_ofReal (hDI.const_mul 2)
      (ae_of_all _ fun x => mul_nonneg (by norm_num) (by rw [hD]; exact hsSq_nonneg _))]
    rw [ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (by norm_num)
      (by rw [hD]; exact hsSq_nonneg _)),integral_const_mul]
    ring
  have hAP (x : V I) : momentumQTest W R x = momentumPair W x (A x)+
      η*tr (toOperator (qCoordinates W x)) := by
    rw [root_test_pair_exact W A x hη.le (hPS x).1,ridge_pair_shift]
  have hPairI : Integrable (fun x => momentumPair W x (A x)) νlow := by
    unfold momentumPair
    refine integrable_finsetSum _ (fun ij _ => ?_)
    refine ((hQi ij.2 ij.1).norm.mul_const C).mono'
      ((hQi ij.2 ij.1).aestronglyMeasurable.mul (((EuclideanSpace.proj ij).continuous.comp hA.continuous).aestronglyMeasurable))
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    have hh : ‖A x ij‖ ≤ C := (PiLp.norm_apply_le (A x) ij).trans (hPS x).2
    exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)
  have hTraceI : Integrable (fun x => tr (toOperator (qCoordinates W x))) νlow := by
    simp_rw [←traceCLM_apply,traceCLM,_root_.sum_apply]
    exact integrable_finsetSum _ (fun i _ => hQi i i)
  have hQI : Integrable (momentumQTest W R) νlow := by
    rw [show momentumQTest W R = (fun x => momentumPair W x (A x)+η*tr (toOperator (qCoordinates W x))) from funext hAP]
    exact hPairI.add (hTraceI.const_mul _)
  have hIn := conditional_momentum_form_noncompact W hW hZ R hRi
    (hνlow ▸ hQI) (hνlow ▸ hFI) (hνlow ▸ hDI)
  rw [←hνlow] at hIn
  have hCorr : (∫ x, momentumPair W x (A x) ∂νlow) ≤
      (∫ x, momentumQTest W R x ∂νlow)+η*k*d := by
    have hI := integral_mono hPairI (hQI.add (integrable_const (η*k*d)))
      (fun x => by
        change momentumPair W x (A x) ≤ momentumQTest W R x+η*k*d
        rw [root_test_pair_exact W A x hη.le (hPS x).1]
        rw [ridge_pair_shift]
        linarith only [mul_le_mul_of_nonneg_left (hTrace x) hη.le])
    change (∫ x, momentumPair W x (A x) ∂νlow) ≤
      ∫ x, momentumQTest W R x+η*k*d ∂νlow at hI
    rwa [integral_add hQI (integrable_const _),integral_const,probReal_univ,one_smul] at hI
  simp_rw [hF] at hIn
  rw [integral_add (traceCLM.integrable_comp hAI) (integrable_const _),
    integral_const,probReal_univ,one_smul,hDP] at hIn
  have hAlg : η*d+η*k*d = η*d*(1+k) := by ring
  change _ ≤ (∫ x, traceCLM (A x) ∂νlow) + (1/2)*(regularizedOUintegrand ν f η t).toReal+η*d*(1+k)
  linarith only [hIn,hCorr,hAlg]

end
end ColdStartV13.VisitMomentumFibreConsumer

open ColdStartV13.VisitMomentumFibreConsumer
#print axioms actual_fibre_momentum_payoff
