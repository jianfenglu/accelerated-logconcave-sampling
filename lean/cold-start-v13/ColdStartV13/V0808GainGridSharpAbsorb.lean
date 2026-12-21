import ColdStartV13.V0808GainGridOptionOmega
import ColdStartV13.VisitCoefficientZeroOriginAbsorption

/-! Absorb exactly the original dyadic fresh error into the original
table budget. Only Ω's sharp estimate is absorbed here; the separate
fixed-length terminal estimate still has its actual conditional entropy. -/
namespace ColdStartV13.V0808GainGridSharpAbsorb
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial excess)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.V0808GainGridOptionOmega (poly)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The bracket table floor, literal original H*/entropy budget. -/
def budget (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos : ℝ≥0∞) :=
  C.maximum step Λ+Ipos+ENNReal.ofReal (Precision.ξ C.A C.k C.κ)*excess Λ ν+
    ENNReal.ofReal (Precision.ε₀ C.A C.k)^2

theorem poly_nonneg (C : Data d) : 0≤poly C := by
  unfold poly
  exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
    (add_nonneg (V0808GainGridOptionOmega.matrix_nonneg C _) (V0808GainGridOptionOmega.matrix_nonneg C _))))

/-- Applied to OptionBookPrice.actual at target=4, this is the original
one original zero-reference or signed local row with no unabsorbed arbitrary small error. -/
theorem actual (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) (Ipos v : ℝ≥0∞)
    (hv : v≤2*ENNReal.ofReal ((base C)⁻¹^4)+
      (4*ENNReal.ofReal (poly C*C.a))*bill C step Λ ν Ipos) :
    v≤(1+4*ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹)*
      (ENNReal.ofReal C.a*budget C step Λ ν Ipos) := by
  let T := budget C step Λ ν Ipos
  let A := ENNReal.ofReal C.a
  have hε₀ : (base C)⁻¹=Precision.ε₀ C.A C.k :=
    (Precision.ε₀_dyadic C.k16 rfl).symm
  have hε : ENNReal.ofReal ((base C)⁻¹^2)=ENNReal.ofReal (Precision.ε₀ C.A C.k)^2 := by
    rw [ENNReal.ofReal_pow (show 0≤(base C)⁻¹ from by unfold base; positivity),hε₀]
  have hT : ENNReal.ofReal ((base C)⁻¹^2)≤T := by
    rw [hε]
    exact le_add_of_nonneg_left zero_le
  have ha : 2*ENNReal.ofReal ((base C)⁻¹^4)≤A*T :=
    VisitCoefficientZeroOriginAbsorption.anchor C T hT
  have hB : bill C step Λ ν Ipos=pricePolynomial C.q⁻¹*T := rfl
  have hP : ENNReal.ofReal (poly C*C.a)=ENNReal.ofReal (poly C)*A :=
    ENNReal.ofReal_mul (poly_nonneg C)
  refine hv.trans ?_
  rw [hB,hP]
  refine (add_le_add ha le_rfl).trans_eq ?_
  ring

end
end ColdStartV13.V0808GainGridSharpAbsorb
