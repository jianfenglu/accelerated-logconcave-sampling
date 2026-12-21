import ColdStartV13.VisitGainTimeInitialDirectAverage

/-! Genuine joint t and sampled-length Bochner bound for the direct
clock current; no abstract measurable version changes the conditional
retained-position/precision/raw average. -/
namespace ColdStartV13.VisitGainTimeInitialDirectBochner
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialWindowFields (render)
open ColdStartV13.VisitGainTimeInitialWindowCurvature (lengthSq)
open ColdStartV13.VisitGainTimeInitialDirectPrice (remainder)
open ColdStartV13.VisitGainTimeInitialDirectAverage (read remainder_meas)
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open ColdStartV13.VisitInitialEntropyProductParams (Param β e)
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def window (d step : ℕ) : Measure (ℝ×ℝ) := (volume.restrict I).prod (law d step)

theorem measurable_read (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) : Measurable (Function.uncurry (read C Λ ζ)) := by
  let Y := ArraySpace (Total C.p C.H+1) d
  let P := ℝ×Param d
  obtain ⟨J,hJ,hJLaw⟩ := VisitGainTimeInitialRawKernel.actual C Λ ζ
  let : IsMarkovKernel J := hJ
  let K : Kernel P Y := J.comap Prod.snd measurable_snd
  let R : P→ℝ := fun q=>∫ y,remainder C Λ ζ (q,y) ∂K q
  have hR : StronglyMeasurable R :=
    (remainder_meas C Λ ζ).stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  have hS (q : P) : K q=(sourceRetainedJoint (Λ.condKernel q.2.1.2)
      (axis (β q.2) (e C ζ q.2)) (β q.2)).fst := by
    rw [show K q=J q.2 from Kernel.comap_apply _ _ _]
    exact hJLaw q.2
  let T : ((ℝ×ℝ)×X)×ℝ→P := fun q=>(q.1.1.1,((q.1.1.2,q.1.2),q.2))
  have hT : Measurable T :=
    measurable_fst.fst.fst.prodMk ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd)
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure; infer_instance
  have hOut : Measurable (fun q : ℝ×ℝ=>∫ x,∫ p,R (T ((q,x),p))
      ∂bracketMeasure C.L ∂Λ.fst) := ((hR.comp_measurable hT).integral_prod_right'
      (ν:=bracketMeasure C.L)).integral_prod_right'.measurable
  have hEq : Function.uncurry (read C Λ ζ) =
      (fun q : ℝ×ℝ=>∫ x,∫ p,R (T ((q,x),p)) ∂bracketMeasure C.L ∂Λ.fst) := by
    funext q
    unfold VisitGainTimeInitialDirectAverage.read Function.uncurry
    apply integral_congr_ae
    apply ae_of_all; intro x
    apply integral_congr_ae
    apply ae_of_all; intro p
    let a : P := (q.1,((q.2,x),p))
    let N := (sourceRetainedJoint (Λ.condKernel x) (axis (β a.2) (e C ζ a.2)) (β a.2)).fst
    change (∫ y,remainder C Λ ζ (a,y) ∂N)=(∫ y,remainder C Λ ζ (a,y) ∂K a)
    exact congrArg (fun M : Measure Y=>∫ y,remainder C Λ ζ (a,y) ∂M) (hS a).symm
  exact hEq.symm ▸ hOut

theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A →
    ∀ (_i : Root C.p) (_j : Prefix C.p C.H) (step : ℕ)
    (_u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν],
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞),Ipos≠⊤→∀ (ζ : Reduction C.p C.H),
    let T := (budget C step Λ ν Ipos).toReal
    ∃ M : Measure (Tape C), Shared C step Λ ζ M ∧
      let B := ∫⁻ y,lengthSq C (render C Λ ζ y) ∂M
      B≠⊤ ∧
        Integrable (Function.uncurry (read C Λ ζ)) (window d step) ∧
        (∫ q,|read C Λ ζ q.1 q.2| ∂window d step)≤
          max (2*(polynomial C).toReal) 32*Real.sqrt C.a*(T+B.toReal) := by
  obtain ⟨Amin,hA⟩ := VisitGainTimeInitialDirectAverage.actual
  refine ⟨Amin,?_⟩
  intro d C hC i j step u Λ hΛ ν hν hKL Ipos hIpos ζ T
  obtain ⟨M,hM,hB,hPaid⟩ := hA C hC i j step u Λ ν hKL Ipos hIpos ζ
  let E := Function.uncurry (read C Λ ζ)
  let R := max (2*(polynomial C).toReal) 32*Real.sqrt C.a*
    (T+(∫⁻ y,lengthSq C (render C Λ ζ y) ∂M).toReal)
  have hm : Measurable E := measurable_read C Λ ζ
  have hA : Measurable (fun q=>|E q|) := continuous_abs.measurable.comp hm
  have hBnd : (∫⁻ q,ENNReal.ofReal |E q| ∂window d step)≤ENNReal.ofReal R := by
    unfold window
    rw [lintegral_prod _ hA.ennreal_ofReal.aemeasurable]
    exact hPaid
  have hAbs : Integrable (fun q=>|E q|) (window d step) :=
    ⟨hA.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun q=>abs_nonneg (E q)))).2
      (lt_of_le_of_lt hBnd ENNReal.ofReal_lt_top)⟩
  have hE : Integrable E (window d step) :=
    (integrable_norm_iff hm.aestronglyMeasurable).1 (by simpa only [Real.norm_eq_abs] using hAbs)
  refine ⟨M,hM,hB,hE,?_⟩
  have hR : 0≤R := by dsimp [R]; positivity
  have hAbs' := ofReal_integral_eq_lintegral_ofReal hAbs (ae_of_all _ (fun q=>abs_nonneg (E q)))
  exact (ENNReal.ofReal_le_ofReal_iff hR).1 (hAbs'.trans_le hBnd)

#print axioms measurable_read
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialDirectBochner
