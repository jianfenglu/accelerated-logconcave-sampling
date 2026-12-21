import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualFejerDiscrepancy
import ColdStartV13.VisitController
import ColdStartV13.V0808BracketWeakFTC

/-! Fubini for the actual signed Fejér time coefficient. A single
original absolute derivative bill controls the exchange; there is
no separate chosen precision version or pointwise uniform bound. -/
namespace ColdStartV13.V0808FejerBracketSwap
open Set Filter MeasureTheory
open ColdStartV13.VisitPathComparisonScalar
open ColdStartV13.VisitController ColdStartV13.Quadrature
noncomputable section
variable {P : Type*} [MeasurableSpace P]
local notation "τ" => V0808BracketWeakFTC.time (1/2)

def weight (m : ℕ) (t : ℝ) : ℝ :=
  massMismatch (VisitActualFejerDiscrepancy.ν (gridN m)) t

theorem measurable_weight (m : ℕ) : Measurable (weight m) := by
  let c := VisitFejerCumulative.cdf (gridN m)
  have hC : Measurable c := by
    unfold c VisitFejerCumulative.cdf
    apply Finset.measurable_fun_sum
    intro i _
    have h : Measurable ((Ici (node (order (gridN m)) i)).indicator
        (fun _ : ℝ=>fejer (gridN m) i)) :=
      measurable_const.indicator measurableSet_Ici
    convert h using 1
    funext a
    rw [indicator_apply]
    rfl
  have he : weight m=fun t=>c (2*t)/2-t := by
    funext t
    unfold weight massMismatch c
    rw [VisitActualFejerDiscrepancy.cdf_eq]
  rw [he]
  exact (((hC.comp (measurable_const.mul measurable_id)).div_const 2).sub measurable_id)

theorem bounded {m : ℕ} (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2)) :
    ‖weight m t‖≤5/(order (gridN m):ℝ) := by
  simpa only [weight,Real.norm_eq_abs] using VisitActualFejerDiscrepancy.bound (gridN m) t ht

theorem paid (m : ℕ) (π : Measure P) [SFinite π]
    (D : ℝ×P→ℝ) (hD : Integrable D (Measure.prod τ π)) :
    Integrable (fun z=>weight m z.1*D z) (Measure.prod τ π) := by
  have hm' : Measurable (fun z : ℝ×P=>weight m z.1) :=
    (measurable_weight m).comp measurable_fst
  have ht : ∀ᵐ z : ℝ×P ∂(Measure.prod τ π),z.1∈Ioc (0:ℝ) (1/2) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine hD.bdd_mul (c:=5/(order (gridN m):ℝ)) hm'.aestronglyMeasurable ?_
  filter_upwards [ht] with z hz
  exact bounded z.1 ⟨hz.1.le,hz.2⟩

/-- A fixed original length and the common precision average; the
signed integrand is unchanged by switching the two integrals. -/
theorem fixed (m : ℕ) (π : Measure P) [SFinite π] (s : ℝ)
    (D : ℝ×P→ℝ) (hD : Integrable D (Measure.prod τ π)) :
    (∫ p,s*(∫ t in (0:ℝ)..(1/2),weight m t*D (t,p)) ∂π)=
      ∫ t in (0:ℝ)..(1/2),s*weight m t*V0808BracketWeakFTC.rate π D t := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
  rw [integral_const_mul]
  have h := (integral_integral_swap (f:=fun t p=>weight m t*D (t,p)) (paid m π D hD)).symm
  change s*(∫ p,∫ t,weight m t*D (t,p) ∂τ ∂π)=
    ∫ t,s*weight m t*V0808BracketWeakFTC.rate π D t ∂τ
  rw [h,←integral_const_mul]
  apply integral_congr_ae (ae_of_all _ (fun t=>?_))
  unfold V0808BracketWeakFTC.rate
  rw [integral_const_mul,mul_assoc]

/-- Averaged physical derivative in the written half-clock equation.
At the two time endpoints no derivative assertion is required. -/
theorem physical_derivative (m : ℕ) (π : Measure P) [SFinite π] (s : ℝ)
    (F : ℝ→P→ℝ) (D : ℝ×P→ℝ) (h₀ : Integrable (F 0) π)
    (hD : Integrable D (Measure.prod τ π))
    (hF : ∀ᵐ p ∂π,ContinuousOn (fun t=>F t p) (Icc (0:ℝ) (1/2)) ∧
      ∀ t∈Ioo (0:ℝ) (1/2),HasDerivAt (fun r=>F r p) (D (t,p)) t) :
    (∫ p,s*(∫ t in (0:ℝ)..(1/2),weight m t*D (t,p)) ∂π)=
      ∫ t in (0:ℝ)..(1/2),s*weight m t*deriv (V0808BracketWeakFTC.average π F) t := by
  rw [fixed m π s D hD]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2)]
  have hprefix := V0808BracketWeakFTC.fibre_prefix π F D hD hF
  have hder := V0808BracketWeakFTC.derivative π (by norm_num : (0:ℝ)≤1/2) F D h₀ hD hprefix
  apply integral_congr_ae
  filter_upwards [hder] with t ht
  exact congrArg (fun r : ℝ=>s*weight m t*r) ht.deriv.symm

end
end ColdStartV13.V0808FejerBracketSwap
#assert_standard_axioms ColdStartV13.V0808FejerBracketSwap.measurable_weight
#print axioms ColdStartV13.V0808FejerBracketSwap.measurable_weight
#assert_standard_axioms ColdStartV13.V0808FejerBracketSwap.paid
#print axioms ColdStartV13.V0808FejerBracketSwap.paid
#assert_standard_axioms ColdStartV13.V0808FejerBracketSwap.fixed
#print axioms ColdStartV13.V0808FejerBracketSwap.fixed
#assert_standard_axioms ColdStartV13.V0808FejerBracketSwap.physical_derivative
#print axioms ColdStartV13.V0808FejerBracketSwap.physical_derivative
