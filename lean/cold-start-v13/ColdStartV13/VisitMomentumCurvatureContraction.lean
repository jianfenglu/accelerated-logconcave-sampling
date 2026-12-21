import ColdStartV13.VisitOUFibreL2
import ColdStartV13.VisitSpareMehlerProjection
import ColdStartV13.VisitActualMatrixAdjoint

/-! The actual Hessian-weighted momentum score loses no L² budget
under a weaker OU observation. The position/side-information matrix is
held fixed in the physical fibre. -/
namespace ColdStartV13.VisitMomentumCurvatureContraction
open MeasureTheory ProbabilityTheory Finset Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitOUFibreL2 ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
open ColdStartV13.VisitSpareMehlerProjection ColdStartV13.RetainedWarmLikelihood
open ColdStartV13.VisitGainFamilyObservation (gain_lower_law_from_upper)
open scoped ContDiff RealInnerProductSpace Gradient
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => stdGaussian X

def weightedScore (ν : Measure X) (M : X →L[ℝ] X) (β : ℝ) (y : X) : X :=
  M (gradient (ell ν β) y)

def scoreCoord (ν : Measure X) (M : X →L[ℝ] X) (β : ℝ) (i : I) (y : X) : ℝ :=
  fderiv ℝ (ell ν β) y (M.adjoint (std i))

theorem scoreCoord_inner (ν : Measure X) (M : X →L[ℝ] X) (β : ℝ) (i : I) (y : X) :
    scoreCoord ν M β i y = ⟪weightedScore ν M β y,std i⟫_ℝ := by
  rw [weightedScore,←M.adjoint_inner_right]
  exact toDual_symm_apply.symm

theorem weightedScore_norm_square (ν : Measure X) (M : X →L[ℝ] X) (β : ℝ) (y : X) :
    ‖weightedScore ν M β y‖^2 = ∑ i, ‖scoreCoord ν M β i y‖^2 := by
  simp_rw [scoreCoord_inner,Real.norm_eq_abs,sq_abs]
  exact ((std (I:=I)).sum_sq_inner_left _).symm

theorem lower_law_same_ou (ν : Measure X) [IsProbabilityMeasure ν] {t β : ℝ}
    (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1) :
    retainedLaw ν (exp (-t)*β) = ((retainedLaw ν β).prod Γ).map (observedPair t) := by
  have ha : 0<exp (-t) := exp_pos _
  have h1 : exp (-t)≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
  have hβ₁ : β≤1 := by nlinarith only [hβ,sq_nonneg (β-1)]
  have hT := gain_lower_law_from_upper ν (mul_pos ha hβ₀) (show exp (-t)*β≤β by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hβ₀.le) hβ₁
  rw [mul_div_cancel_right₀ _ hβ₀.ne'] at hT
  have hEq : (observedPair (E:=X) t) = fun z : X×X =>
      exp (-t) • z.1 + √(1-(exp (-t))^2) • z.2 := by
    funext z
    rw [observedPair_eq_ou ht.le,←Real.exp_nat_mul]
    rw [show ((-2:ℝ)*t) = (2:ℕ)*(-t) by norm_num]
  rw [hEq]
  exact hT

theorem actual_fibre_curvature_score_contraction (ν : Measure X) [IsProbabilityMeasure ν]
    {t β : ℝ} (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1) (M : X →L[ℝ] X)
    (hW : MemLp (weightedScore ν M β) 2 (retainedLaw ν β)) :
    let θ := exp (-t)*β
    MemLp (weightedScore ν M θ) 2 (retainedLaw ν θ) ∧
    (∫ y, ‖weightedScore ν M θ y‖^2 ∂retainedLaw ν θ) ≤
      ∫ y, ‖weightedScore ν M β y‖^2 ∂retainedLaw ν β := by
  intro θ
  let hi := retainedLaw ν β
  let lo := retainedLaw ν θ
  have hMap := lower_law_same_ou ν ht hβ₀ hβ
  have hν : IsProbabilityMeasure hi := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hθ : θ^2<1 := by
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)
    have h0:=exp_nonneg (-t)
    have h : θ≤β := mul_le_of_le_one_left hβ₀.le h1
    exact (pow_le_pow_left₀ (mul_nonneg h0 hβ₀.le) h 2).trans_lt hβ
  have hβs (i : I) : Continuous (scoreCoord ν M β i) :=
    ((ell_contDiff ν hβ).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hHigh (i : I) : MemLp (scoreCoord ν M β i) 2 hi := by
    have he : scoreCoord ν M β i = fun y => ⟪std (I:=I) i,weightedScore ν M β y⟫_ℝ :=
      funext fun y => (scoreCoord_inner ν M β i y).trans (real_inner_comm _ _)
    rw [he]
    exact (innerSL ℝ (std (I:=I) i)).comp_memLp' hW
  have hLo (i : I) : MemLp (scoreCoord ν M θ i) 2 lo ∧
      (∫ y, ‖scoreCoord ν M θ i y‖^2 ∂lo) ≤ ∫ y, ‖scoreCoord ν M β i y‖^2 ∂hi := by
    obtain ⟨hA,hB⟩ := ou_mark_norm_square hi ht (scoreCoord ν M β i) (hβs i).stronglyMeasurable (hHigh i)
    rw [←hMap] at hA hB
    have hp := funext (fun y => actual_lower_score_projected ν ht hβ₀ hβ y (M.adjoint (std i)))
    change scoreCoord ν M θ i =
      fun y => exp (-t)*ouMark hi (scoreCoord ν M β i) t y at hp
    rw [hp]
    refine ⟨hA.const_mul _,?_⟩
    refine le_trans ?_ hB
    apply integral_mono ((hA.const_mul (exp (-t))).integrable_norm_pow (p:=2) (by norm_num))
      (hA.integrable_norm_pow (p:=2) (by norm_num))
    intro y
    change ‖exp (-t)*ouMark hi (scoreCoord ν M β i) t y‖^2 ≤ ‖ouMark hi (scoreCoord ν M β i) t y‖^2
    rw [norm_mul,Real.norm_of_nonneg (exp_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr ht.le))) 2
  have hLowInt (i : I) : Integrable (fun y => ‖scoreCoord ν M θ i y‖^2) lo :=
    (hLo i).1.integrable_norm_pow (p:=2) (by norm_num)
  have hHighInt (i : I) : Integrable (fun y => ‖scoreCoord ν M β i y‖^2) hi := by
    exact (hHigh i).integrable_norm_pow (p:=2) (by norm_num)
  have hC : Continuous (weightedScore ν M θ) :=
    M.continuous.comp ((toDual ℝ X).symm.continuous.comp
      ((ell_contDiff ν hθ).continuous_fderiv (by norm_num)))
  refine ⟨(memLp_two_iff_integrable_sq_norm hC.stronglyMeasurable.aestronglyMeasurable).mpr ?_,?_⟩
  · simp_rw [weightedScore_norm_square]
    exact integrable_finsetSum _ (fun i _ => hLowInt i)
  · simp_rw [weightedScore_norm_square]
    rw [integral_finsetSum _ (fun i _ => hLowInt i),integral_finsetSum _ (fun i _ => hHighInt i)]
    exact sum_le_sum (fun i _ => (hLo i).2)

end
end ColdStartV13.VisitMomentumCurvatureContraction
