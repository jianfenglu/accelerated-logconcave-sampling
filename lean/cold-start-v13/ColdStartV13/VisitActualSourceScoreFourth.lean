import ColdStartV13.KineticAfterFisherPhase
import ColdStartV13.KineticSourcePhaseClock
import ColdStartV13.PolynomialMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Actual incoming position score fourth moment under the comparison
history. The centered score is minus the real physical Gaussian heat
increment divided by its scale, projected on the refreshed phase.
This is not yet the score after composing the full A′,Y transport. -/
namespace ColdStartV13.VisitActualSourceScoreFourth
open MeasureTheory ProbabilityTheory Filter Real Finset InnerProductSpace
open ColdStartV13.KineticAfterFisherPhase ColdStartV13.TwoNoiseScoreProjection
open ColdStartV13.TwoNoiseScoreLaws ColdStartV13.RetainedHeatNoiseScore ColdStartV13.HeatNoiseScore
open ColdStartV13.ComparisonMomentStep ColdStartV13.KineticSourcePhaseClock
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.PolynomialMoment
open ColdStartV13.ExponentialSquareMoment ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitOuterArithmetic ColdStartV13.HeatTail
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section

def scalarGaussianFourth : ℝ := ∫ x : ℝ, ‖x‖^4 ∂gaussianReal 0 1

theorem scalarGaussianFourth_nonneg : 0 ≤ scalarGaussianFourth := integral_nonneg fun _ => by positivity

variable {I : Type*} [Fintype I]

private theorem stdCoordinate_law (i : I) :
    (stdGaussian (EuclideanSpace ℝ I)).map (fun x => x i) = gaussianReal 0 1 := by
  classical
  have hf : Measurable (fun x : EuclideanSpace ℝ I => x i) := by fun_prop
  have hm : Measurable (WithLp.toLp 2 : (I→ℝ) → EuclideanSpace ℝ I) := by fun_prop
  rw [←map_pi_eq_stdGaussian,Measure.map_map hf hm]
  change (Measure.pi (fun _ : I => gaussianReal 0 1)).map (fun x => x i) = gaussianReal 0 1
  rw [Measure.pi_map_eval]
  simp

theorem stdGaussian_fourth_dim_bound :
    (∫ x : EuclideanSpace ℝ I, ‖x‖^4 ∂stdGaussian (EuclideanSpace ℝ I)) ≤
      (Fintype.card I:ℝ)^2*scalarGaussianFourth := by
  classical
  let γ := stdGaussian (EuclideanSpace ℝ I)
  have hG : MemLp (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) 4 γ :=
    IsGaussian.memLp_id _ _ (by norm_num)
  have hGauss : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by norm_num)
  have hI (i : I) : Integrable (fun x : EuclideanSpace ℝ I => ‖x i‖^4) γ := by
    have hm : Measurable (fun x : EuclideanSpace ℝ I => x i) := by fun_prop
    apply (integrable_map_measure (g:=fun x : ℝ => ‖x‖^4) (by fun_prop) hm.aemeasurable).1
    rw [stdCoordinate_law]
    simpa using hGauss.integrable_norm_pow (p:=4) (by norm_num)
  have hJ (i : I) : (∫ x : EuclideanSpace ℝ I, ‖x i‖^4 ∂γ) = scalarGaussianFourth := by
    have hm : Measurable (fun x : EuclideanSpace ℝ I => x i) := by fun_prop
    rw [←integral_map hm.aemeasurable (show AEStronglyMeasurable (fun x : ℝ => ‖x‖^4)
      (γ.map fun y => y i) from by fun_prop),stdCoordinate_law]
    rfl
  have hsum (x : EuclideanSpace ℝ I) : ‖x‖^4 ≤ (Fintype.card I:ℝ)*∑ i, ‖x i‖^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,PiLp.norm_sq_eq_of_L2]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
      (fun _ : I => (1:ℝ)) (fun i => ‖x i‖^2)
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,pow_mul] using hh
  have hL : Integrable (fun x : EuclideanSpace ℝ I => ‖x‖^4) γ := by
    simpa using hG.integrable_norm_pow (p:=4) (by norm_num)
  have hR : Integrable (fun x : EuclideanSpace ℝ I => (Fintype.card I:ℝ)*∑ i, ‖x i‖^4) γ :=
    (integrable_finsetSum _ (fun i _ => hI i)).const_mul _
  refine (integral_mono hL hR hsum).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hI i)]
  simp only [hJ,sum_const,card_univ,nsmul_eq_mul]
  ring

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "G" => stdGaussian E
local notation "Z" => ((E×E)×E)×E

def physicalAbsolutePositionScore (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) (z : E×E) : E :=
  let p := (ρ.prod G).map (preheatLate ξ)
  let : IsFiniteMeasure p := Measure.isFiniteMeasure_map _ _
  logDensityScore (p.condKernel z.2) (b^2) z.1

theorem centered_actual_score_eq_absolute (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (b ξ : ℝ) (ref : Measure E) (z : E×E) :
    actualAfterScore ρ b ξ ref z + logDensityScore ref (b^2) z.1 =
      physicalAbsolutePositionScore ρ b ξ z := by
  unfold actualAfterScore physicalAbsolutePositionScore
  exact sub_add_cancel _ _

theorem physical_absolute_position_fourth (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E → E) ρ) {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    MemLp (physicalAbsolutePositionScore ρ b ξ) 4 (noisyPhase ρ b ξ) ∧
      (∫ q, ‖physicalAbsolutePositionScore ρ b ξ q‖^4 ∂noisyPhase ρ b ξ) ≤
        (b⁻¹)^4*(∫ y, ‖y‖^4 ∂G) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod G).prod G
  let Y := fun z : Z => latePhase ξ (earlyPhase (b^2) z.1,z.2)
  let S := physicalAbsolutePositionScore ρ b ξ
  let f := fun z : Z => -(Real.sqrt (b^2))⁻¹ • z.1.2
  have hv : 0 < b^2 := sq_pos_of_pos hb
  have hY : Measurable Y := by unfold Y earlyPhase latePhase; fun_prop
  let A := (MeasurableEquiv.prodAssoc : ((E×E)×E)×E ≃ᵐ (E×E)×(E×E))
  have hA : μ.map A = ρ.prod ((G).prod G) := Measure.prodAssoc_prod
  have hYeq : Y = physicalNoises b ξ ∘ A := by
    funext z
    change (z.1.1.1+Real.sqrt (b^2) • z.1.2,(Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2)) =
      (z.1.1.1+b • z.1.2,(Real.sqrt (1+ξ))⁻¹ • (z.1.1.2+Real.sqrt ξ • z.2))
    rw [Real.sqrt_sq hb.le]
  obtain ⟨_,hP⟩ := physicalNoises_lipschitz (E:=E) b ξ
  have hLaw : μ.map Y = noisyPhase ρ b ξ := by
    rw [hYeq,←Measure.map_map hP.continuous.measurable A.measurable,hA]
    rfl
  have hS : StronglyMeasurable S := by
    exact (measurable_conditional_logScore ((ρ.prod G).map (preheatLate ξ)).condKernel hv).comp_measurable measurable_swap
  have hRaw : MemLp (id : E → E) 4 G := IsGaussian.memLp_id _ _ (by norm_num)
  have hF : MemLp f 4 μ := ((hRaw.const_smul _).comp_snd ρ).comp_fst G
  have hC : μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] =ᵐ[μ] fun z => S (Y z) := late_absolute_score ρ hX ξ hv
  have hCE : MemLp (fun z => S (Y z)) 4 μ :=
    (memLp_congr_ae hC).1 (hF.condExp (m:=(inferInstance : MeasurableSpace (E×E)).comap Y) (by norm_num))
  constructor
  · rw [←hLaw]
    exact (memLp_map_measure_iff hS.aestronglyMeasurable hY.aemeasurable).mpr hCE
  · change (∫ q, ‖S q‖^4 ∂noisyPhase ρ b ξ) ≤ _
    have hs4 : AEStronglyMeasurable (fun q => ‖S q‖^4) (μ.map Y) := (hS.norm.pow 4).aestronglyMeasurable
    rw [←hLaw,integral_map hY.aemeasurable hs4]
    have hJ : (∫ z, ‖μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] z‖^4 ∂μ) ≤ ∫ z, ‖f z‖^4 ∂μ := by
      have hI : Integrable (fun z => ‖f z‖^((4:ℕ):ℝ)) μ := by
        simpa using hF.integrable_norm_pow (p:=4) (by norm_num)
      simpa only [Real.rpow_natCast] using
        (integral_norm_condExp_rpow_le (m:=(inferInstance : MeasurableSpace (E×E)).comap Y) (p:=((4:ℕ):ℝ)) (by norm_num) hI)
    calc
      _ = ∫ z, ‖μ[f | (inferInstance : MeasurableSpace (E×E)).comap Y] z‖^4 ∂μ :=
        integral_congr_ae (hC.symm.mono (fun z hz => congrArg (fun y : E => ‖y‖^4) hz))
      _ ≤ _ := hJ
      _ = _ := by
        let f₀ := fun y : E => ‖-(Real.sqrt (b^2))⁻¹ • y‖^4
        change (∫ z : Z, (fun u : (E×E)×E => f₀ u.2) z.1 ∂(ρ.prod G).prod G) = _
        rw [integral_fun_fst (fun u : (E×E)×E => f₀ u.2),integral_fun_snd f₀]
        simp only [probReal_univ,one_smul,f₀,norm_smul,Real.norm_eq_abs,abs_neg,
          Real.sqrt_sq hb.le,abs_of_nonneg (inv_nonneg.mpr hb.le),mul_pow,integral_const_mul]

end Hilbert

theorem actual_comparison_length_lower (g₁ g₂ : ℝ) : (1/64:ℝ) ≤ length g₁ g₂ := by
  unfold length sampleLength
  linarith [Real.sqrt_nonneg ((g₁^2+g₂^2)/2/(1+(g₁^2+g₂^2)/2))]

theorem next_comparison_input_absolute_position_fourth {p d : ℕ} {q L : ℝ}
    [Nontrivial (Space d)] (F : Frame p q L (Space d)) (n : ℕ) (ξ : ℝ)
    (hist : ℕ → ℝ×ℝ) (j : ℕ) :
    let Λ := actualShiftedPhase F n ξ hist j
    let b := length (hist j).1 (hist j).2
    let S := physicalAbsolutePositionScore Λ b ξ
    MemLp S 4 (phaseLaw F n ξ hist (j+1)) ∧
      (∫ z, ‖S z‖^4 ∂phaseLaw F n ξ hist (j+1)) ≤ (64:ℝ)^4*(d:ℝ)^2*scalarGaussianFourth := by
  dsimp only
  let Λ := actualShiftedPhase F n ξ hist j
  let b := length (hist j).1 (hist j).2
  have hM : HasMoment Λ := by
    have hh := phaseLaw_hasMoment F n ξ hist j
    let : IsProbabilityMeasure (phaseLaw F n ξ hist j) := hh.1
    obtain ⟨_,hW⟩ := frozenImpulse_lipschitz F n (hist j).1 (hist j).2
    exact beforeNoiseLaw_hasMoment hh.2 (baseLaw_exponential _ _ _) _ hW
  have hx : Integrable (Prod.fst : Space d×Space d → Space d) Λ := by
    refine integrable_of_growth hM measurable_fst.stronglyMeasurable.aestronglyMeasurable (C:=1) 1 ?_
    filter_upwards with z
    have hF := norm_fst_le z
    simp only [one_mul,pow_one]
    linarith
  have hp : 0 < b := length_pos _ _
  have hb := actual_comparison_length_lower (hist j).1 (hist j).2
  have hg : (∫ y : Space d, ‖y‖^4 ∂stdGaussian (Space d)) ≤ (d:ℝ)^2*scalarGaussianFourth := by
    simpa only [Fintype.card_fin] using (stdGaussian_fourth_dim_bound (I:=Fin d))
  have hbi : b⁻¹ ≤ 64 := by
    have h := inv_anti₀ (show 0 < (1/64:ℝ) by norm_num) hb
    convert h using 1; norm_num
  obtain ⟨hLp,hEstimate⟩ := physical_absolute_position_fourth Λ hx hp ξ
  change MemLp _ 4 (noisyPhase Λ b ξ) ∧ (∫ z, ‖_‖^4 ∂noisyPhase Λ b ξ) ≤ _
  refine ⟨hLp,hEstimate.trans ?_⟩
  have hu := mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hbi 4) hg
    (integral_nonneg fun _ => by positivity) (by positivity)
  exact hu.trans_eq (by ring)

end
end ColdStartV13.VisitActualSourceScoreFourth
open ColdStartV13.VisitActualSourceScoreFourth
#print axioms stdGaussian_fourth_dim_bound
#print axioms centered_actual_score_eq_absolute
#print axioms physical_absolute_position_fourth
#print axioms next_comparison_input_absolute_position_fourth
