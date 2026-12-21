import ColdStartV13.VisitMeanForceZeroGainFiniteNative
import ColdStartV13.VisitMeanForceZeroGainDepthBudget
import ColdStartV13.VisitMeanForceFinitePlanReceiver

namespace ColdStartV13.VisitMeanForceNativeZeroGainPlan
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.TransportFromLSI
open ColdStartV13.VisitMeanForceZeroGainFiniteNative (fitted)
open ColdStartV13.VisitMeanForceZeroGainReferenceLaws (reference)
open scoped ENNReal
noncomputable section

/-- Actual original static fitted-leaf to ideal posterior plan, at each
fixed position, selected physical path, and true finite precision.
Budget is at most a universal q-polynomial times a ε₀², so the original
T floor absorbs it. No measurable choice of plans over histories. -/
theorem actual (target : ℕ) (ht : 2≤target) : ∃ Amin : ℕ,
    ∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (μ : Measure (V (Fin d))) [IsProbabilityMeasure μ]
        (ζ : Reduction C.p C.H) {p : ℝ}, 10≤p →
      ∀ (i : Root C.p) (l : List (Clock C.p)), l.length≤C.H-1 →
      ∀ x : V (Fin d),
      ∃ π : Measure (V (Fin d)×V (Fin d)), IsProbabilityMeasure π ∧
        π.fst=fitted C μ ζ p i l x ∧ π.snd=reference C i l x ∧
        (∫⁻ z,ENNReal.ofReal (‖z.1-z.2‖^2) ∂π) ≤
          ENNReal.ofReal (16*Real.exp 1*C.q⁻¹^2*C.a*((base C)⁻¹)^2) := by
  obtain ⟨Amin,hFinite⟩ := VisitMeanForceZeroGainFiniteNative.actual target
  refine ⟨Amin,?_⟩
  intro d C hA μ hμ ζ p hp i l hl x
  let ε := (base C)⁻¹
  let η := ((C.H:ℝ)⁻¹)
  let α := 1+η
  let c := 1+(C.H:ℝ)
  let e := (ε^target)^2
  let d₁ : ℝ := (l.length:ℝ)*c
  let price := Real.exp 1*(4*C.q⁻¹^2)*(C.a*ε^2)
  have hq : 0<C.q := C.frame.q_pos
  have ha : 0<C.a := C.pars.1
  have hε : 0<ε := inv_pos.mpr (by unfold base;positivity)
  have hα : 0≤α := by unfold α η;positivity
  have hc : 0≤c := by unfold c;positivity
  have he : 0≤e := sq_nonneg _
  have hd : 0≤d₁ := mul_nonneg (Nat.cast_nonneg _) hc
  have hf := hFinite C hA μ ζ hp i l hl x
  change primalHalfW2Sq (fitted C μ ζ p i l x) (reference C i l x)≤
    (ENNReal.ofReal α)^l.length*(ENNReal.ofReal e+
      (l.length:ℝ≥0∞)*ENNReal.ofReal c*ENNReal.ofReal e) at hf
  have hEq : ENNReal.ofReal (α^l.length*(1+d₁)*e)=
      (ENNReal.ofReal α)^l.length * (ENNReal.ofReal e+
        (l.length:ℝ≥0∞)*ENNReal.ofReal c*ENNReal.ofReal e) := by
    rw [show α^l.length*(1+d₁)*e=α^l.length*(e+d₁*e) by ring]
    rw [ENNReal.ofReal_mul (pow_nonneg hα _),ENNReal.ofReal_pow hα,
      ENNReal.ofReal_add he (mul_nonneg hd he),ENNReal.ofReal_mul hd]
    unfold d₁
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  rw [←hEq] at hf
  have hDep := VisitMeanForceZeroGainDepthBudget.actual C (show l.length≤C.H from hl.trans (Nat.sub_le _ _)) ht
  have hW : primalHalfW2Sq (fitted C μ ζ p i l x) (reference C i l x)≤ENNReal.ofReal price :=
    hf.trans (ENNReal.ofReal_le_ofReal hDep)
  have hPrice : 0<price := by unfold price;positivity
  obtain ⟨π,hπ,h₀,h₁,hCost⟩ := VisitMeanForceFinitePlanReceiver.actual
    (fitted C μ ζ p i l x) (reference C i l x)
    (ENNReal.ofReal_pos.mpr hPrice) ENNReal.ofReal_ne_top hW
  refine ⟨π,hπ,h₀,h₁,hCost.trans_eq ?_⟩
  rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)]
  congr 1
  dsimp only [price,ε]
  ring
end
end ColdStartV13.VisitMeanForceNativeZeroGainPlan
#print axioms ColdStartV13.VisitMeanForceNativeZeroGainPlan.actual
