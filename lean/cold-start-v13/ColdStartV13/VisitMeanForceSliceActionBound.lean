import ColdStartV13.VisitMeanForceScoreBudget
import ColdStartV13.VisitMeanForceTableSliceBudget

/-! Integrate a pointwise native leaf's positive squared gain action
on one true finite-p conditional tape. Absolute scale constants
leave the raw integral, with no Bochner finiteness assumption. -/
namespace ColdStartV13.VisitMeanForceSliceActionBound
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitMeanForcePhysicalWeak (actual_gain_bounds)
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) {s p : ℝ} (_hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (ξ K : ℝ) (hK : 0≤K) (E : ArraySpace (Total C.p C.H+1) d→ℝ) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let R := fun y=>normalizedRead β e y
    let Z := fun y=>z μ β (R y)
    let B := fun y=>∑ k,∑ j : Discrete C.p C.H,
      VisitCoefficientRetainedRows.row C t u x (some j) y (column μ β (R y) k)
    (∀ y,E y≤4*ξ^2*‖Z y‖^2+K*B y) →
    (∫⁻ y,ENNReal.ofReal (E y) ∂rawLaw μ β e) ≤
      ENNReal.ofReal (4*ξ^2)*VisitMeanForceScoreBudget.cost C ζ μ s p+
      ENNReal.ofReal K*VisitMeanForceTableSliceBudget.cost C t u ζ μ x s p := by
  classical
  intro β e R Z B hE
  obtain ⟨_,hβ,_⟩ := actual_gain_bounds hp
  have hZ : Continuous Z := (z_C1 μ hβ).continuous.comp (normalizedRead β e).continuous
  have hB : Continuous B := continuous_finsetSum _ (fun k _=>continuous_finsetSum _ (fun j _=>
    VisitCoefficientSliceBudget.one_cont C ht u x (some j) _ ((column_cont μ hβ k).comp (normalizedRead β e).continuous)))
  have hBn (y : ArraySpace (Total C.p C.H+1) d) : 0≤B y :=
    Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun j _=>
      VisitCoefficientRetainedRows.nonneg C ht u x (some j) y (column μ β (R y) k)))
  have hZm : Measurable (fun y=>ENNReal.ofReal (‖Z y‖^2)) := (hZ.norm.pow 2).measurable.ennreal_ofReal
  have hBm : Measurable (fun y=>ENNReal.ofReal (B y)) := hB.measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻y,ENNReal.ofReal (4*ξ^2)*ENNReal.ofReal (‖Z y‖^2)+
          ENNReal.ofReal K*ENNReal.ofReal (B y) ∂rawLaw μ β e := by
      apply lintegral_mono
      intro y
      refine (ENNReal.ofReal_le_ofReal (hE y)).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hK (hBn y)),
        ENNReal.ofReal_mul (by positivity : 0≤4*ξ^2),ENNReal.ofReal_mul hK]
    _ = (∫⁻y,ENNReal.ofReal (4*ξ^2)*ENNReal.ofReal (‖Z y‖^2) ∂rawLaw μ β e)+
        (∫⁻y,ENNReal.ofReal K*ENNReal.ofReal (B y) ∂rawLaw μ β e) := by
      have hLeft : Measurable (fun y : ArraySpace (Total C.p C.H+1) d =>
          ENNReal.ofReal (4*ξ^2)*ENNReal.ofReal (‖Z y‖^2)) := measurable_const.mul hZm
      exact lintegral_add_left hLeft (fun y=>ENNReal.ofReal K*ENNReal.ofReal (B y))
    _ = _ := congrArg₂ (·+·) (lintegral_const_mul _ hZm) (lintegral_const_mul _ hBm)

end
end ColdStartV13.VisitMeanForceSliceActionBound
#print axioms ColdStartV13.VisitMeanForceSliceActionBound.actual
