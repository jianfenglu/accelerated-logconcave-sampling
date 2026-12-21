import ColdStartV13.VisitGainTimeInitialWindowCurvature
import ColdStartV13.VisitMeanForceScoreBudget

/-! Finiteness of the actual B_* on the original native time
window. It follows from the old finite phase entropy and the
already proved observed score price, not an extra clock premise. -/
namespace ColdStartV13.VisitGainTimeInitialBstarFinite
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitInitialEntropyProductParams
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialL2Window (Shared)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialWindowFields (render render_meas)
open ColdStartV13.VisitGainTimeInitialWindowCurvature
open ColdStartV13.VisitTerminalCharts (clip_mem)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

theorem fin (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (M : Measure (Tape C)) (hM : Shared C step Λ ζ M) :
    (∫⁻ y,lengthSq C (render C Λ ζ y) ∂M)≠⊤ := by
  let G := fun y=>lengthSq C (render C Λ ζ y)
  let A := ENNReal.ofReal C.a
  let P := ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν
  have hA : A≠⊤ := ENNReal.ofReal_ne_top
  have hP : P≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hG : Measurable G :=
    (measurable_snd.fst.fst.mul ((score_meas C).norm.pow_const 2)).ennreal_ofReal.comp (render_meas C Λ ζ)
  have hFin : ENNReal.ofReal (1/2:ℝ)*(A*P)≠⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hA hP)
  refine ne_top_of_le_ne_top hFin ?_
  change (∫⁻ y,G y ∂M)≤_
  rw [hM G hG]
  calc
    _ ≤ ∫⁻ _ in I,A*P := by
      apply lintegral_mono
      intro t
      calc
        _ ≤ ∫⁻ r,A*P ∂law d step := by
          apply lintegral_mono
          intro r
          let r₁ := ColdStartV13.VisitTerminalCharts.clip (1/16) r
          have hr₁ : r₁∈Icc (0:ℝ) (1/16) := clip_mem (by norm_num) r
          calc
            _ ≤ ∫⁻ x,∫⁻ w,A*VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel x) r₁
                  (max 10 w) ∂bracketMeasure C.L ∂Λ.fst := by
              apply lintegral_mono; intro x
              apply lintegral_mono; intro w
              let u : Param d := ((r,x),w)
              let N := (sourceRetainedJoint (Λ.condKernel x) (axis (β u) (e C ζ u)) (β u)).fst
              have hN : VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel x) r₁ (max 10 w)=
                  ∫⁻ y,ENNReal.ofReal (‖z (Λ.condKernel x) (β u) (normalizedRead (β u) (e C ζ u) y)‖^2) ∂N := rfl
              change (∫⁻ y,G ((t,u),y) ∂N) ≤
                A*VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel x) r₁ (max 10 w)
              rw [hN,←lintegral_const_mul' _ _ hA]
              apply lintegral_mono
              intro y
              let q := render C Λ ζ ((t,u),y)
              let v := q.2.2.2
              have hs : q.2.1.1=r₁ := rfl
              obtain ⟨_,hN',_⟩ := VisitGainTimeInitialDirectGeometry.geometry C q
              have hH := VisitGainTimeInitialHessian.actual C
                (VisitInitialEntropyJointTest.clipClock_mem q.1) (centre C (clipped q))
              have hB : ‖score C q‖^2≤C.a*‖v‖^2 := (hN' v).trans_le (hH.2.2 v).2
              change ENNReal.ofReal (q.2.1.1*‖score C q‖^2)≤ENNReal.ofReal C.a*ENNReal.ofReal (‖v‖^2)
              rw [hs,←ENNReal.ofReal_mul C.pars.1.le]
              apply ENNReal.ofReal_le_ofReal
              exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hr₁.2])).trans hB
            _ = A*(∫⁻ x,∫⁻ w,VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel x) r₁
                  (max 10 w) ∂bracketMeasure C.L ∂Λ.fst) := by
              simp_rw [lintegral_const_mul' _ _ hA]
            _ ≤ A*P := mul_le_mul_right (VisitMeanForceScoreBudget.phase C ζ Λ ν hKL hr₁) _
        _ = _ := by simp
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,mul_comm]

#print axioms fin
end
end ColdStartV13.VisitGainTimeInitialBstarFinite
