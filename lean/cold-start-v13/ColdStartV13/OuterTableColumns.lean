import ColdStartV13.VisitLengthOmega
import ColdStartV13.GaussianSobolev
import ColdStartV13.VisitPrecisionAverage
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The literal Ω/bracket weights and Tonelli assembly for all tested
columns on a physical table. Every row has its own exact conditional
history/retained-readout kernel. Fresh W is integrated only after that
history and readout have been fixed. -/
namespace ColdStartV13.OuterTableColumns
open Set MeasureTheory ProbabilityTheory Finset Filter InnerProductSpace
open ColdStartV13.VisitLengthOmega ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.GaussianSobolev (V)
open scoped ENNReal InnerProduct
noncomputable section

def survivalMeasure (d t : ℕ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo 0 hi)).withDensity (fun s => ENNReal.ofReal (timeWeight d t s))

def bracketMeasure (L : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioc 10 (endPoint L))).withDensity
    (fun p => ENNReal.ofReal (Real.exp (-p)/normalization L))

def analysisMeasure (d t : ℕ) (L : ℝ) : Measure (ℝ×ℝ) :=
  (survivalMeasure d t).prod (bracketMeasure L)

instance (d t : ℕ) (L : ℝ) : SFinite (analysisMeasure d t L) := by
  unfold analysisMeasure survivalMeasure bracketMeasure
  infer_instance

theorem omega_as_lintegral (d t : ℕ) (f : ℝ→ℝ) (hf : Measurable f)
    (hf₀ : ∀ x,0≤f x) (hI : IntegrableOn (fun x => timeWeight d t x*f x) (Ioo 0 hi)) :
    (∫⁻ s,ENNReal.ofReal (f s) ∂survivalMeasure d t) = ENNReal.ofReal (omega d t f) := by
  unfold survivalMeasure omega
  rw [lintegral_withDensity_eq_lintegral_mul _ (timeWeight_measurable d t).ennreal_ofReal hf.ennreal_ofReal]
  rw [ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun s => mul_nonneg (timeWeight_nonneg d t s) (hf₀ s))]
  exact lintegral_congr fun s => (ENNReal.ofReal_mul (timeWeight_nonneg d t s)).symm

section Assembly
variable {C J I K : Type*} [MeasurableSpace C] [Fintype J] [Fintype I] [Fintype K]
local notation "Ctx" => (ℝ×ℝ)×C

def rowContext (d t : ℕ) (L : ℝ) (κ : Kernel (ℝ×ℝ) C) : Measure Ctx :=
  (analysisMeasure d t L) ⊗ₘ κ

/-- The full table, with all tested columns at once, across the actual
survival-weighted sampling length and bracket-weighted precision. The
row kernels retain arbitrary history and G, while their spare W is
the genuinely independent standardized row. No finite-moment premise
is imposed: a finite head budget certifies a finite cost. -/
theorem global_conditional_table_price (d t : ℕ) (L : ℝ)
    (κ : J→Kernel (ℝ×ℝ) C) (hκ : ∀ j,IsMarkovKernel (κ j))
    (raw : J→K→Ctx×V I→ℝ≥0∞) (head : J→K→Ctx→ℝ≥0∞) (c : ℝ≥0∞)
    (hRaw : ∀ j i,Measurable (raw j i)) (hHead : ∀ j i,Measurable (head j i))
    (hPrice : ∀ j i (s : Ctx), (∫⁻ w,raw j i (s,w) ∂stdGaussian (V I)) ≤ c*head j i s) :
    (∑ j, ∫⁻ s, ∑ i,raw j i s ∂(rowContext d t L (κ j)).prod (stdGaussian (V I))) ≤
      c*(∑ j, ∫⁻ s, ∑ i,head j i s ∂rowContext d t L (κ j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let : IsMarkovKernel (κ j) := hκ j
  let μ := rowContext d t L (κ j)
  let Γ := stdGaussian (V I)
  let _ : SFinite μ := by unfold μ rowContext; infer_instance
  have hm : Measurable (fun s : Ctx×V I => ∑ i,raw j i s) :=
    Finset.measurable_sum _ fun i _ => hRaw j i
  have hM : Measurable (fun s : Ctx => ∑ i,head j i s) :=
    Finset.measurable_sum _ fun i _ => hHead j i
  change (∫⁻ s : Ctx×V I, ∑ i,raw j i s ∂μ.prod Γ) ≤ c*(∫⁻ s : Ctx, ∑ i,head j i s ∂μ)
  rw [lintegral_prod _ hm.aemeasurable,← lintegral_const_mul c hM]
  apply lintegral_mono
  intro s
  change (∫⁻ w,∑ i,raw j i (s,w) ∂Γ) ≤ c*∑ i,head j i s
  have hRow (i : K) : Measurable (fun w : V I => raw j i (s,w)) :=
    (hRaw j i).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum (f:=fun i w => raw j i (s,w)) _ (fun i _ => hRow i),Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hPrice j i s

end Assembly


/-- Exact bookkeeping of the source table's discrete times and weighted
continuous initial row. The scalar-flow addition is at most twice each
input Hessian mark. This theorem takes the individual OU price, not the
final table-price conclusion. -/
theorem table_budget_from_weighted_rows {R : Type*} [Fintype R]
    (t Z A Q e : R→ℝ) {τ M C Zstar Qstar estar : ℝ}
    (hτ : 0<τ) (hC : 0≤C)
    (ht : ∀ j,τ≤t j) (hZ : ∀ j,0≤Z j) (hM : ∀ j,(t j)^2*Z j≤M)
    (hFlow : ∀ j,A j≤2*Z j)
    (hOU : ∀ j,Q j≤C*(Z j+A j)+e j)
    (hStar : Zstar≤M) (hStarOU : Qstar≤C*Zstar+estar) :
    (∑ j, (Z j+A j+Q j))+Zstar+Qstar ≤
      (1+C)*(3*(Fintype.card R:ℝ)*(M/τ^2)+M)+(∑ j,e j)+estar := by
  have hτ₂ : 0<τ^2 := sq_pos_of_pos hτ
  have hD (j : R) : Z j≤M/τ^2 := by
    apply (le_div_iff₀ hτ₂).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ.le (ht j) 2) (hZ j)).trans (hM j)
  have hRow (j : R) : Z j+A j+Q j≤(1+C)*(3*(M/τ^2))+e j := by
    have hz : Z j+A j≤3*(M/τ^2) := by linarith only [hD j,hFlow j]
    have hC' := mul_le_mul_of_nonneg_left hz hC
    nlinarith only [hz,hOU j,hC']
  have hStar' : Zstar+Qstar≤(1+C)*M+estar := by
    have hC' := mul_le_mul_of_nonneg_left hStar hC
    nlinarith only [hStar,hStarOU,hC']
  calc
    _ = (∑ j,(Z j+A j+Q j))+(Zstar+Qstar) := by ring
    _ ≤ (∑ j,((1+C)*(3*(M/τ^2))+e j))+((1+C)*M+estar) :=
      add_le_add (Finset.sum_le_sum fun j _ => hRow j) hStar'
    _ = _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

end
end ColdStartV13.OuterTableColumns
