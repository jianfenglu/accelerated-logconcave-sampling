import ColdStartV13.OuterTableColumns

namespace ColdStartV13.OuterTableColumns
open Set MeasureTheory ProbabilityTheory Finset Filter InnerProductSpace
open ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.GaussianSobolev (V)
open scoped ENNReal InnerProduct
noncomputable section

theorem bracket_as_lintegral {L : ℝ} (hL : 1≤L) (f : ℝ→ℝ) (hf : Measurable f)
    (hf₀ : ∀ x,0≤f x) (hI : IntervalIntegrable (fun p => Real.exp (-p)*f p) volume 10 (endPoint L)) :
    (∫⁻ p,ENNReal.ofReal (f p) ∂bracketMeasure L) = ENNReal.ofReal (VisitPrecisionAverage.average L f) := by
  have hle : (10:ℝ)≤endPoint L := by unfold endPoint; linarith
  have hn := (normalization_pos hL).le
  unfold bracketMeasure VisitPrecisionAverage.average
  rw [intervalIntegral.integral_of_le hle,←integral_div]
  have hm : Measurable (fun p : ℝ => ENNReal.ofReal (Real.exp (-p)/normalization L)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hf.ennreal_ofReal]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hI
  rw [ofReal_integral_eq_lintegral_ofReal (hI.div_const _) (ae_of_all _ fun p =>
    div_nonneg (mul_nonneg (Real.exp_nonneg _) (hf₀ p)) hn)]
  refine lintegral_congr fun p => ?_
  change ENNReal.ofReal (Real.exp (-p)/normalization L)*ENNReal.ofReal (f p) =
    ENNReal.ofReal (Real.exp (-p)*f p/normalization L)
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hn)]
  congr 1
  ring

section Assembly
variable {C I : Type*} [MeasurableSpace C] [Fintype I]
local notation "Ctx" => (ℝ×ℝ)×C

/-- The HS column of the real local residual pairing. The formula uses
the true adjoint of Q: it does not model the retained score columns as
independent. All columns are tested against the same fresh W. -/
theorem local_momentum_column_lift (μ : Measure Ctx) [SFinite μ]
    (M : Ctx×V I→V I) (hM : Measurable M) (Q : Ctx→V I→L[ℝ]V I) (hQ : Measurable Q)
    (H : Ctx→V I→ℝ≥0∞) (hH : Measurable (Function.uncurry H)) (c : ℝ≥0∞)
    (hPrice : ∀ s v, (∫⁻ w,ENNReal.ofReal ((inner ℝ v (M (s,w)))^2) ∂stdGaussian (V I)) ≤ c*H s v) :
    let e := EuclideanSpace.basisFun I ℝ
    (∫⁻ p : Ctx×V I, ENNReal.ofReal (‖Q p.1 (M p)‖^2) ∂μ.prod (stdGaussian (V I))) ≤
      c*(∫⁻ s, ∑ i, H s (((Q s)†) (e i)) ∂μ) := by
  intro e
  let Γ := stdGaussian (V I)
  let test := fun i (p : Ctx×V I) =>
    ENNReal.ofReal ((inner ℝ (((Q p.1)†) (e i)) (M p))^2)
  have hAdj : Measurable (fun A : V I→L[ℝ]V I => A†) :=
    (ContinuousLinearMap.adjoint : (V I→L[ℝ]V I) ≃ₗᵢ[ℝ] (V I→L[ℝ]V I)).continuous.measurable
  have hCol (i : I) : Measurable (fun s => ((Q s)†) (e i)) :=
    (ContinuousLinearMap.apply ℝ (V I) (e i)).continuous.measurable.comp (hAdj.comp hQ)
  have htest (i : I) : Measurable (test i) := by
    unfold test
    have hInner : Measurable (fun p : Ctx×V I => inner ℝ (((Q p.1)†) (e i)) (M p)) :=
      continuous_inner.measurable.comp (((hCol i).comp measurable_fst).prodMk hM)
    exact (hInner.pow_const 2).ennreal_ofReal
  have hhead : Measurable (fun s => ∑ i, H s (((Q s)†) (e i))) :=
    Finset.measurable_sum _ fun i _ => hH.comp (measurable_id.prodMk (hCol i))
  have hEq (p : Ctx×V I) :
      ENNReal.ofReal (‖Q p.1 (M p)‖^2) = ∑ i, test i p := by
    rw [← e.sum_sq_norm_inner_right]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs,sq_abs,← ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hEq]
  rw [lintegral_prod _ (Finset.measurable_sum _ fun i _ => htest i).aemeasurable,
    ← lintegral_const_mul c hhead]
  apply lintegral_mono
  intro s
  change (∫⁻ w,∑ i,test i (s,w) ∂Γ) ≤ c*∑ i,H s (((Q s)†) (e i))
  have hRow (i : I) : Measurable (fun w : V I => test i (s,w)) :=
    (htest i).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum (f:=fun i w => test i (s,w)) _ (fun i _ => hRow i),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hPrice s (((Q s)†) (e i))

end Assembly
end
end ColdStartV13.OuterTableColumns
