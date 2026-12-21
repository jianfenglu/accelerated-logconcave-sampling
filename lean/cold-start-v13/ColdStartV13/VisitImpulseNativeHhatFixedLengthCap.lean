import ColdStartV13.VisitImpulseNativeHhatFibreWindow
import ColdStartV13.VisitImpulseNativeHhatOriginPrice
import ColdStartV13.VisitImpulseNativeMixedBill
import ColdStartV13.VisitCoefficientOmegaResidual

namespace ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitImpulseNativeMixedBill ColdStartV13.VisitTerminalCrudeBill
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.OuterTableColumns
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def width (C : Data d) : ℝ≥0∞ := ENNReal.ofReal ((base C)⁻¹^4)
def coef (C : Data d) : ℝ≥0∞ := 2*(localCap C .lag+localCap C .vel)
def cap (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) : ℝ≥0∞ :=
  2*width C+coef C*Data.excess Λ ν

/-- A fixed true length has a uniform tail guard after the actual
precision and history average. The underlying pointwise conditional
entropy remains variable; neither coefficient energy need be supplied
as a new jointly measurable function. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (Λ : Measure (Space d × Space d)) [IsProbabilityMeasure Λ]
    (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (_hKL : klDiv Λ (ν.prod (stdGaussian (Space d))) ≠ ⊤)
    {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s : ℝ} (_hs : s ∈ Ioc (0 : ℝ) (1/16)),
    (∫⁻ x,∫⁻ p,cross C u Λ x i a ζ s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst) ≤ cap C Λ ν := by
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatOriginPrice.origin
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ ν _ hKL t ht u i a ζ s hs
  let π := bracketMeasure (C.L:ℝ)
  let : IsProbabilityMeasure π := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
  let F := fun x : Space d => ∫⁻ p,cross C u Λ x i a ζ s (max 10 p) ∂π
  have hD : ∀ x : Space d, klDiv (Λ.condKernel x) (stdGaussian (Space d)) ≠ ⊤ →
      F x≤2*width C+coef C*klDiv (Λ.condKernel x) (stdGaussian (Space d)) := by
    intro x hx
    let K := klDiv (Λ.condKernel x) (stdGaussian (Space d))
    calc
      F x ≤ ∫⁻ _ : ℝ,2*width C+coef C*K ∂π := by
        unfold F
        apply lintegral_mono_ae
        filter_upwards [supportP C] with p hp
        rw [max_eq_right hp.1.le]
        have hE (f : VisitCoefficientLocalBarePoint.Field) : energy C u i a false f Λ ζ 1 s x p≤
            2*width C+4*localCap C f*K :=
          (VisitImpulseNativeHhatFibreWindow.energy C ht u Λ x hx i a ζ hs hp.1.le
            (by linarith only [hp.2]) false f).trans
            (add_le_add (mul_le_mul' le_rfl (HA C hA Λ x ht u i a ζ f hs hp.1.le)) le_rfl)
        calc
          _≤ENNReal.ofReal (1/2)*(energy C u i a false .lag Λ ζ 1 s x p+
              energy C u i a false .vel Λ ζ 1 s x p) := per_fibre C u Λ x i a ζ hs hp.1.le
          _≤ENNReal.ofReal (1/2)*((2*width C+4*localCap C .lag*K)+
              (2*width C+4*localCap C .vel*K)) :=
            mul_le_mul' le_rfl (add_le_add (hE .lag) (hE .vel))
          _=_ := by
            have hk : ENNReal.ofReal (1/2)*4=(2:ℝ≥0∞) := by
              rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
              norm_num
            unfold coef
            calc
              _=(ENNReal.ofReal (1/2)*4)*width C+
                (ENNReal.ofReal (1/2)*4)*(localCap C .lag+localCap C .vel)*K := by ring
              _=_ := by rw [hk]
      _ = _ := by simp [K]
  have h := VisitTerminalPhaseBudget.phase Λ ν hKL F (fun _=>width C) (coef C) (ae_of_all _ hD)
  simpa only [F,π,cap,Data.excess,lintegral_const,measure_univ,mul_one] using h

end
end ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
#print axioms ColdStartV13.VisitImpulseNativeHhatFixedLengthCap.actual
