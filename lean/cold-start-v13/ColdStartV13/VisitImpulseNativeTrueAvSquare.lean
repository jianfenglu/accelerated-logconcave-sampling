import ColdStartV13.VisitImpulseNativeTrueAvSource
import ColdStartV13.VisitImpulseNativePhaseDrawBound
import ColdStartV13.ComparisonMomentStep

namespace ColdStartV13.VisitImpulseNativeTrueAvSquare
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.OuterTableColumns
open ColdStartV13.VisitImpulseNativeTypedCovector ColdStartV13.VisitImpulseNativeTrueAvSource
open ColdStartV13.VisitImpulseNativePhaseSource ColdStartV13.VisitImpulseNativePhaseDrawBound
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ComparisonMomentStep ColdStartV13.ExponentialSquareMoment
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

private theorem finite_square {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {ρ : Measure Y} (hρ : HasMoment ρ) : (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂ρ) < ⊤ := by
  obtain ⟨a,ha,hInt⟩ := hρ
  have hM : AEStronglyMeasurable (fun y : Y => ‖y‖^2) ρ :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hI : Integrable (fun y : Y => ‖y‖^2) ρ := by
    refine (hInt.const_mul a⁻¹).mono' hM (ae_of_all _ fun y => ?_)
    change ‖‖y‖^2‖ ≤ a⁻¹*Real.exp (a*‖y‖^2)
    rw [Real.norm_of_nonneg (sq_nonneg ‖y‖)]
    calc
      ‖y‖^2 = a⁻¹*(a*‖y‖^2) := by rw [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (inv_nonneg.mpr ha.le)
  have hi := (hasFiniteIntegral_iff_norm _).mp hI.2
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hi

/-- Uniform fixed-(s,p) physical phase square bounds imply a joint square
on the actual sampled-length Av measure, not just fibrewise finiteness.
The original old phase supplies the moment; the bound is invariant over
the real precision and the same clipped physical length coefficient. -/
theorem raw_pair (C : Data d) (step : ℕ) (Λ : Measure (X × X)) [IsProbabilityMeasure Λ]
    (hΛ : HasMoment Λ) (ζ : Reduction C.p C.H) :
    MemLp (fun z : Param d × Raw C => (z.1.1.2,z.2)) 2 (joint C step Λ ζ) := by
  let m := joint C step Λ ζ
  let Q : Param d × Raw C → X × Raw C := fun z => (z.1.1.2,z.2)
  let F : Param d × Raw C → ℝ≥0∞ := fun z => ENNReal.ofReal (‖Q z‖^2)
  let G := ((X × X) × X) × Raw C
  let P₀ : Measure G := (Λ.prod (stdGaussian X)).prod (stdGaussian (Raw C))
  let B := 16 * (∫⁻ v : G, ENNReal.ofReal (‖v‖^2) ∂P₀)
  let π := bracketMeasure (C.L : ℝ)
  let ν := VisitLengthDensity.law d step
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  have hQ : Measurable Q := by unfold Q; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  let f : X × Raw C → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z‖^2)
  have hf : Measurable f := by unfold f; fun_prop
  let g : Param d → ℝ≥0∞ := fun h => ∫⁻ y, f (h.1.2,y)
    ∂VisitImpulseNativeTypedCovector.law C (Λ.condKernel h.1.2) ζ (sRead h) (pRead h)
  have hg : Measurable g := by
    have h := hF.lintegral_kernel_prod_right' (κ:=tape C Λ ζ)
    simpa only [F,Q,f,g,tape_apply] using h
  have hG : HasMoment P₀ := prod_hasMoment (prod_hasMoment hΛ (std_hasMoment (E:=X)))
    (std_hasMoment (E:=Raw C))
  have hB : B < ⊤ := ENNReal.mul_lt_top (by norm_num) (finite_square hG)
  have hSwap (s : ℝ) : (∫⁻ x,∫⁻ p, g ((s,x),p) ∂π ∂Λ.fst) =
      ∫⁻ p,∫⁻ x, g ((s,x),p) ∂Λ.fst ∂π :=
    lintegral_lintegral_swap (hg.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  have hP (s p : ℝ) : (∫⁻ x, g ((s,x),p) ∂Λ.fst) ≤ B := by
    let h : Param d := ((s,(0 : X)),p)
    let β := gainRead h
    let e := coeff C ζ h
    change (∫⁻ x,∫⁻ y, f (x,y) ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst) ≤ B
    rw [← VisitImpulseNativePhaseSource.phase_lintegral Λ β e f hf]
    exact phase_square Λ (gain_bounds h).1 (gain_bounds h).2 e (coeff_norm C ζ h)
  have hJ : (∫⁻ z, F z ∂m) ≤ B := by
    have he : (∫⁻ z, F z ∂m) = ∫⁻ h, g h ∂parameters C step Λ :=
      lintegral_joint C step Λ ζ F hF
    rw [he]
    change (∫⁻ h, g h ∂(ν.prod Λ.fst).prod π) ≤ B
    rw [lintegral_prod g hg.aemeasurable, lintegral_prod _ hg.lintegral_prod_right'.aemeasurable]
    simp_rw [hSwap]
    calc
      _ ≤ ∫⁻ s,∫⁻ p, B ∂π ∂ν := lintegral_mono fun s => lintegral_mono (hP s)
      _ = B := by simp [ν]
  change MemLp Q 2 m
  apply (memLp_two_iff_integrable_sq_norm hQ.aestronglyMeasurable).2
  refine ⟨hQ.aestronglyMeasurable.norm.pow 2, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hEq : (fun z => ENNReal.ofReal ‖‖Q z‖^2‖) = F := by
    funext z
    change ENNReal.ofReal ‖‖Q z‖^2‖ = ENNReal.ofReal (‖Q z‖^2)
    rw [Real.norm_of_nonneg (sq_nonneg ‖Q z‖)]
  rw [hEq]
  exact hJ.trans_lt hB

end
end ColdStartV13.VisitImpulseNativeTrueAvSquare
#print axioms ColdStartV13.VisitImpulseNativeTrueAvSquare.raw_pair
