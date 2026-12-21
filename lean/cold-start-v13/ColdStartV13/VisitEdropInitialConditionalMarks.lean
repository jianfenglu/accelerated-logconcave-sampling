import ColdStartV13.VisitTerminalBorelJets
import ColdStartV13.VisitInitialRawMarkDerivative
import Mathlib.Probability.Kernel.Composition.MapComap

namespace ColdStartV13.VisitEdropInitialConditionalMarks
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitInitialSignedNeumann ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.VisitInitialRawMarkDerivative ColdStartV13.VisitActualPhaseMomentumL2
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitCoefficientReadJets
open scoped RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" => (ℝ×X)×X

def floor (p : ℝ) : ℝ := max 10 p

def sourceZ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (p : ℝ) (a : X×X) : X :=
  (toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel a.1) p a.2)

theorem sourceZ_eq (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (p : ℝ) (a : X×X) :
    sourceZ Λ p a=VisitCoefficientReadJets.z (Λ.condKernel a.1) (precisionGain p) a.2 := by
  unfold sourceZ VisitCoefficientReadJets.z normalizedMomentumScore
  rw [map_smul]

theorem sourceQ_eq (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (p : ℝ) (a : X×X) :
    sourceQ Λ p a=VisitCoefficientReadJets.Q (Λ.condKernel a.1) (precisionGain p) a.2 := by
  unfold sourceQ VisitCoefficientReadJets.Q
  have h : (fun v=> (toDual ℝ X).symm (normalizedMomentumScore (Λ.condKernel a.1) p v)) =
      VisitCoefficientReadJets.z (Λ.condKernel a.1) (precisionGain p) :=
    funext (fun v=>sourceZ_eq Λ p (a.1,v))
  rw [h]

private theorem gain_strict (p : ℝ) : (precisionGain (floor p))^2<1 := by
  have hp : 10≤floor p := le_max_left _ _
  have hp₀ : 0≤floor p := by linarith
  have hb : 0<1+floor p := by linarith
  unfold precisionGain
  rw [Real.sq_sqrt (div_nonneg hp₀ hb.le)]
  exact (div_lt_one₀ hb).2 (by linarith)

private def beta (a : ℝ×X) : ℝ := precisionGain (floor a.1)

private theorem beta_measurable : Measurable (beta (d:=d)) := by
  unfold beta floor precisionGain
  fun_prop

private def κ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] : Kernel (ℝ×X) X :=
  Λ.condKernel.comap (Prod.snd : ℝ×X→X) measurable_snd

private instance κ_markov (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    IsMarkovKernel (κ Λ) := by unfold κ; infer_instance

/-- These are the actual physical conditional score and Hessian, at
every precision and every value of the retained position. The
measurability is for the specified kernel, not a separated choice of
a version for each scalar clock. -/
theorem score (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (fun a : A=>sourceZ Λ (floor a.1.1) (a.1.2,a.2)) := by
  simpa only [κ,beta,Kernel.comap_apply,sourceZ_eq] using
    VisitTerminalBorelJets.z_joint (κ Λ) beta beta_measurable (fun a=>gain_strict a.1)

theorem q_column (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Fin (Module.finrank ℝ X)) :
    Measurable (fun a : A=>sourceQ Λ (floor a.1.1) (a.1.2,a.2)
      (stdOrthonormalBasis ℝ X i)) := by
  simpa only [κ,beta,Kernel.comap_apply,VisitCoefficientJointFramePrice.column,sourceQ_eq] using
    VisitTerminalBorelJets.column_joint (κ Λ) beta beta_measurable
      (fun a=>gain_strict a.1) (some i)

theorem q_eval (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] :
    Measurable (fun a : A×X=>sourceQ Λ (floor a.1.1.1) (a.1.1.2,a.1.2) a.2) := by
  let b := stdOrthonormalBasis ℝ X
  let P := fun a : A=>sourceQ Λ (floor a.1.1) (a.1.2,a.2)
  have hEq (a : A×X) : P a.1 a.2=∑ i,inner ℝ (b i) a.2 • P a.1 (b i) := by
    calc
      _ = P a.1 (∑ i,inner ℝ (b i) a.2 • b i) := congrArg (P a.1) (b.sum_repr' a.2).symm
      _ = _ := by simp only [map_sum,map_smul]
  change Measurable (fun a : A×X=>P a.1 a.2)
  simp_rw [hEq]
  apply Finset.measurable_sum
  intro i _
  have hS : Measurable (fun a : A×X=>inner ℝ (b i) a.2) :=
    (continuous_inner : Continuous (fun z : X×X=>inner ℝ z.1 z.2)).measurable.comp
      (measurable_const.prodMk measurable_snd)
  exact hS.smul ((q_column Λ i).comp measurable_fst)

/-- The actual scheduled likelihood's normalized score is the same
literal conditional value for a.e. position and all observed momenta. -/
theorem vec_ae (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z)
    {p : ℝ} (hp : 10≤p)
    (hkL : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    ∀ᵐ x ∂Λ.fst,∀ v,vec k p (x,v)=sourceZ Λ p (x,v) := by
  filter_upwards [fibre_score Λ hp k hk hkP hkL] with x hx
  intro v
  exact congrArg (toDual ℝ X).symm (hx v)

end
end ColdStartV13.VisitEdropInitialConditionalMarks
#print axioms ColdStartV13.VisitEdropInitialConditionalMarks.sourceQ_eq
#print axioms ColdStartV13.VisitEdropInitialConditionalMarks.score
#print axioms ColdStartV13.VisitEdropInitialConditionalMarks.q_column
#print axioms ColdStartV13.VisitEdropInitialConditionalMarks.q_eval
#print axioms ColdStartV13.VisitEdropInitialConditionalMarks.vec_ae
