import ColdStartV13.VisitGainTimeInitialDirectPrice

/-! Move the strict native absolute direct price to the actual signed
fibre current, and then take abs exactly where the written clock E_t
takes it: after the actual retained-position, precision and raw averages. -/
namespace ColdStartV13.VisitGainTimeInitialDirectAverage
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields
open ColdStartV13.VisitGainTimeInitialWindowCurvature
open ColdStartV13.VisitGainTimeInitialDirectPrice (remainder)
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open ColdStartV13.VisitInitialEntropyProductParams (Param β e)
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def read (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (t r : ℝ) : ℝ :=
  ∫ x,∫ p,let q : Param d := ((r,x),p)
    ∫ y,remainder C Λ ζ ((t,q),y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
    ∂bracketMeasure C.L ∂Λ.fst

theorem remainder_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (remainder C Λ ζ) := by
  let F := render C Λ ζ
  have hF : Measurable F := render_meas C Λ ζ
  have hEval : Continuous (fun p : (X→L[ℝ]X)×X => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hR : Measurable (fun y=>HessRoot C (F y) (perturbation C (clipped (F y)))) :=
    hEval.measurable.comp (((HessRoot_cont C).measurable.comp hF).prodMk ((perturbation_meas C).comp hF))
  exact continuous_inner.measurable.comp (((score_meas C).comp hF).prodMk hR)

private theorem absIntegral {A : Type*} [MeasurableSpace A] (μ : Measure A) (g : A→ℝ) :
    ENNReal.ofReal |∫ a,g a ∂μ| ≤ ∫⁻ a,ENNReal.ofReal |g a| ∂μ := by
  simpa only [Real.enorm_eq_ofReal_abs] using (enorm_integral_le_lintegral_enorm (μ:=μ) g)

theorem direct (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M)
    (hI : Integrable (remainder C Λ ζ) M) :
    (∫⁻ t in I,∫⁻ r,ENNReal.ofReal |read C Λ ζ t r| ∂law d step)≤
      ENNReal.ofReal (∫ y,|remainder C Λ ζ y| ∂M) := by
  let F := fun y => ENNReal.ofReal |remainder C Λ ζ y|
  have hF : Measurable F := (continuous_abs.measurable.comp (remainder_meas C Λ ζ)).ennreal_ofReal
  have hReal : ENNReal.ofReal (∫ y,|remainder C Λ ζ y| ∂M)=(∫⁻ y,F y ∂M) :=
    ofReal_integral_eq_lintegral_ofReal hI.abs (ae_of_all _ fun y=>abs_nonneg _)
  rw [hReal,hM F hF]
  apply lintegral_mono; intro t
  apply lintegral_mono; intro r
  unfold read
  refine (absIntegral Λ.fst (fun x=>∫ p,let q : Param d := ((r,x),p)
    ∫ y,remainder C Λ ζ ((t,q),y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
    ∂bracketMeasure C.L)).trans ?_
  apply lintegral_mono; intro x
  refine (absIntegral (bracketMeasure C.L) (fun p=>let q : Param d := ((r,x),p)
    ∫ y,remainder C Λ ζ ((t,q),y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst)).trans ?_
  apply lintegral_mono; intro p
  let q : Param d := ((r,x),p)
  let N := (sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst
  change ENNReal.ofReal |∫ y,remainder C Λ ζ ((t,q),y) ∂N|≤∫⁻ y,F ((t,q),y) ∂N
  exact absIntegral N (fun y=>remainder C Λ ζ ((t,q),y))

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
    (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→∀ (ζ : Reduction C.p C.H),
    let T := (budget C step Λ ν Ipos).toReal
    ∃ M : Measure (Tape C), Shared C step Λ ζ M ∧
      let B := ∫⁻ y,lengthSq C (render C Λ ζ y) ∂M
      B≠⊤ ∧ (∫⁻ t in I,∫⁻ r,ENNReal.ofReal |read C Λ ζ t r| ∂law d step)≤
        ENNReal.ofReal (max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+B.toReal)) := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialDirectPrice.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos hIpos ζ T
  obtain ⟨M,hM,hB,hI,hP⟩ := hA C hC i j step u Λ ν hKL Ipos hIpos ζ
  exact ⟨M,hM,hB,(direct C step Λ ζ M hM hI).trans (ENNReal.ofReal_le_ofReal hP)⟩

#print axioms remainder_meas
#print axioms direct
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectAverage
