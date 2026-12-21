import ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
import ColdStartV13.VisitCoefficientLocalOmega

namespace ColdStartV13.VisitImpulseNativeHhatLocalPoint
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.VisitCoefficientLocalPolynomial
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitImpulseNativeMixedBill ColdStartV13.VisitImpulseNativeHhatFixedLengthCap
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def W (C : Data d) (t : ℝ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) (z : (ℝ×X)×ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0:ℝ) 1,billRows C t u (Λ.condKernel z.1.2) z.1.2
    (localChart ζ j θ) (clip (1/16) z.1.1) (max 10 z.2)

theorem W_meas (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) :
    Measurable (W C t u Λ ζ j) :=
  VisitCoefficientLocalOmega.localCharge_meas C ht u Λ ζ j

def mult (C : Data d) : ℝ≥0∞ := 4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)

/-- Original per-fibre charge before the nested averages, on the
physical θ=1 law. The genuine θ=0 cost is already a single uniform
fresh Gaussian fit error, and the majorant derives from the same
measurable billRows as the original Ω price. -/
theorem actual : ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d) (_hA : Amin ≤ C.A)
    (Λ : Measure (Space d × Space d)) [IsProbabilityMeasure Λ] (x : Space d)
    (_hx : klDiv (Λ.condKernel x) (stdGaussian (Space d)) ≠ ⊤)
    {t : ℝ} (_ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) {s p : ℝ}
    (_hs : s∈Ioc (0:ℝ) (1/16)) (_hp : p∈Ioc (10:ℝ) (endPoint C.L)),
    cross C u Λ x i a ζ s p ≤ 2*width C+mult C*W C t u Λ ζ (nodeSlot C i a) ((s,x),p) := by
  obtain ⟨Amin,HA⟩ := VisitImpulseNativeHhatOriginPrice.origin
  refine ⟨Amin,?_⟩
  intro d C hA Λ _ x hx t ht u i a ζ s p hs hp
  let j := nodeSlot C i a
  let P := ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a)
  let W₀ := W C t u Λ ζ j ((s,x),p)
  have hE (f : VisitCoefficientLocalBarePoint.Field) :
      energy C u i a false f Λ ζ 1 s x p≤2*width C+(4*P)*W₀ := by
    have h := VisitCoefficientLocalEndpoint.actual C ht u Λ x hx i a false f ζ hs hp.1.le
    apply h.trans
    apply add_le_add (mul_le_mul' le_rfl (HA C hA Λ x ht u i a ζ f hs hp.1.le))
    dsimp only [W₀,W]
    rw [max_eq_right hp.1.le,mul_assoc,restrict_Ioo_eq_restrict_Ioc,
      ←lintegral_const_mul' P _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (lintegral_mono (fun θ=>mul_le_mul_left
      (VisitCoefficientLocalPolynomial.ceiling C (by linarith [hp.2]) ⟨hs.1.le,hs.2⟩ f) _)) _
  change _≤2*width C+(4*P)*W₀
  calc
    _≤ENNReal.ofReal (1/2)*(energy C u i a false .lag Λ ζ 1 s x p+
        energy C u i a false .vel Λ ζ 1 s x p) := per_fibre C u Λ x i a ζ hs hp.1.le
    _≤ENNReal.ofReal (1/2)*((2*width C+(4*P)*W₀)+(2*width C+(4*P)*W₀)) :=
      mul_le_mul_right (add_le_add (hE .lag) (hE .vel)) _
    _=2*width C+(4*P)*W₀ := by
      have h : ENNReal.ofReal (1/2)*2=1 := by
        rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))]
        norm_num
      rw [show ENNReal.ofReal (1/2)*((2*width C+(4*P)*W₀)+(2*width C+(4*P)*W₀))=
        (ENNReal.ofReal (1/2)*2)*(2*width C+(4*P)*W₀) by ring,h,one_mul]

end
end ColdStartV13.VisitImpulseNativeHhatLocalPoint
#print axioms ColdStartV13.VisitImpulseNativeHhatLocalPoint.actual
