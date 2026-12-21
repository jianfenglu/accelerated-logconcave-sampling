import ColdStartV13.VisitSpareEndpointScore
import ColdStartV13.VisitActualWeightedPrecision

/-! Exact original Eq. (priceOU), on the source retained arrays with a
fixed input-position law and every retained-measurable bounded weight frame. -/
namespace ColdStartV13.VisitActualPriceOU
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Set Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualSpareFibreEntropy ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitSpareEndpointScore
open ColdStartV13.VisitActualWeightedPrecision ColdStartV13.OuterTableColumns
open ColdStartV13.VisitPrecisionAverage
open scoped ENNReal
noncomputable section
variable {I Y : Type*} [Fintype I]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

set_option maxHeartbeats 600000 in
theorem actual_priceOU (μ : Measure X) [IsProbabilityMeasure μ]
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r B : ℝ} (hr : r^2≤1/128) (hB : 0≤B) (hKL : klDiv μ γ≠∞)
    {M : Type*} [Fintype M] (u : M→Y→X) (hu : ∀ i, Measurable (u i))
    (hFrame : ∀ A₀ (F : X→L[ℝ]ℝ), (∑ i,‖F (u i A₀)‖^2)≤B*‖F‖^2)
    (L : ℕ) (hL : 1≤L) :
    let c := r^2
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let Q := fun p : ℝ => ∫⁻ A₀,∑ i, directionalCurvaturePrice K c (u i) p A₀ ∂ρ
    let Z := fun p : ℝ => ∫⁻ A₀,∑ i, directionalMarkPrice K c (u i) p A₀ ∂ρ
    let P := endPoint L
    (∫⁻ p, Q p ∂bracketMeasure L) ≤ ENNReal.ofReal (8*(P+2)^2*Real.exp 3)*
      ((∫⁻ p, Z p ∂bracketMeasure L) +
       ENNReal.ofReal (10*B*(P+2)*Real.exp (1-100*(L:ℝ)))*klDiv μ γ) := by
  classical
  intro c ρ K Q Z P
  have hc0 : 0≤c := sq_nonneg r
  have hr1 : r^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hr1
  let : IsProbabilityMeasure ρ := inferInstance
  let C := ENNReal.ofReal (8*(P+2)^2)
  let E := ENNReal.ofReal (5*B*(P+2))*klDiv μ γ
  have hQM : Measurable Q := by
    change Measurable (fun p : ℝ => ∫⁻ A₀,∑ i, directionalCurvaturePrice K c (u i) p A₀ ∂ρ)
    exact (Finset.measurable_sum _ (fun i _ =>
      directionalCurvaturePrice_measurable K hc0 hr (hu i))).lintegral_prod_right'
  have hZM : Measurable Z := by
    change Measurable (fun p : ℝ => ∫⁻ A₀,∑ i, directionalMarkPrice K c (u i) p A₀ ∂ρ)
    exact (Finset.measurable_sum _ (fun i _ =>
      directionalMarkPrice_measurable K hc0 hr (hu i))).lintegral_prod_right'
  have hEnd (v : ℝ) (hv : v ∈ Ioc P (P+2)) : Z v≤E := by
    have hP : 10≤P := by unfold P endPoint; linarith [show (0:ℝ)≤L by positivity]
    have hv0 : 10≤v := hP.trans hv.1.le
    have hK := (actual_retained_conditional_entropy μ J hJ hr1).1
    exact (spare_history_mark_endpoint K ρ _ hKL hK hc0 hr hv0 hB u hFrame).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hv.2 (by positivity))) _)
  have hW (j : ℕ) (hj : j<100*L) (v : ℝ) (hv : v∈Ioc (10+(j:ℝ)+2) (10+(j:ℝ)+3)) :
      (∫⁻ p in Ioc (10+(j:ℝ)) (10+(j:ℝ)+1), Q p) ≤ C*Z v := by
    have hj' : (j:ℝ)+1≤100*(L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
    have hva : (10:ℝ)+j+1<v := by linarith only [hv.1]
    have hvp : v≤P+2 := by unfold P endPoint; linarith only [hv.2,hj']
    rw [restrict_Ioc_eq_restrict_Icc]
    refine (actual_retained_directions_interval μ J hJ rfl hr (by linarith [show (0:ℝ)≤j by positivity]) (by linarith) hva hKL u hu).trans ?_
    change ENNReal.ofReal (8*v^2)*Z v ≤ C*Z v
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have hv0 : 0≤v := by linarith [hv.1,show (0:ℝ)≤j by positivity]
    gcongr
  have h := shifted_precision_bracket_price Q Z hQM hZM L hL C E hW hEnd
  have hCeq : C*ENNReal.ofReal (Real.exp 3) = ENNReal.ofReal (8*(P+2)^2*Real.exp 3) := by
    unfold C
    exact (ENNReal.ofReal_mul (by positivity)).symm
  have hEeq : ENNReal.ofReal (2*Real.exp (1-100*(L:ℝ)))*E =
      ENNReal.ofReal (10*B*(P+2)*Real.exp (1-100*(L:ℝ)))*klDiv μ γ := by
    unfold E
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤2*Real.exp (1-100*(L:ℝ)))]
    congr 2
    ring
  rw [hCeq,hEeq] at h
  exact h

end
end ColdStartV13.VisitActualPriceOU
open ColdStartV13.VisitActualPriceOU
