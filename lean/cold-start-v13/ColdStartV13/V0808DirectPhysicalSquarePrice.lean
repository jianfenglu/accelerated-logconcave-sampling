import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectLeafAverage
import ColdStartV13.VisitCoefficientInitialNativePrice
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitCoefficientZeroMatrix
import ColdStartV13.VisitCoefficientInitialEndpoint
import ColdStartV13.VisitCoefficientOmegaResidual
import ColdStartV13.VisitTerminalMaterialENN
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitCoefficientZeroMatrix

/-! The true sampled-length score and velocity square prices, relative only to their
actual zero-length values. This unconditional price is on Av, not survival Omega.
No assumption is made about a substitute source, square, or zero-length estimate. -/
namespace ColdStartV13.V0808DirectPhysicalSquarePrice
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientInitialBareRows ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitCoefficientScheduledMaterial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientInitialBareMotion
open ColdStartV13.VisitCoefficientWeightedTable ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientActiveBudget ColdStartV13.VisitCoefficientSliceBudget
open ColdStartV13.VisitTerminalSourceTable
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

open ColdStartV13.VisitCoefficientFinitePricing ColdStartV13.VisitCoefficientBlockExtraction

open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientPrecisionCeiling
open ColdStartV13.VisitScheduledInverseScore ColdStartV13.VisitPrecisionAverage

open ColdStartV13.VisitCoefficientInitialNativePrice ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields ColdStartV13.VisitCoefficientArrayCurvature
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientLieDivergence
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitTerminalCharts
open InformationTheory ProbabilityTheory

open ColdStartV13.VisitCoefficientOmegaResidual 
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitPrecisionAverage ColdStartV13.VisitLengthDensity
open ColdStartV13.V0808DirectLeafAverage (actualAvg actual_charge)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)

def poly (C : Data d) := 3*(6*(coeff C)^2+16*(12*priceC C.q)^2*cap C)

theorem poly_nonneg (C : Data d) : 0≤poly C := by
  have hq : 0<C.q := C.frame.q_pos
  unfold poly cap
  positivity

theorem score_le (C : Data d) {p : ℝ} (hp : p≤endPoint C.L+6) :
    scoreCoeff C p≤ENNReal.ofReal (poly C*C.a) := by
  have h₁ : 0≤(coeff C)^2*C.a := mul_nonneg (sq_nonneg _) C.pars.1.le
  have hq : 0<C.q := C.frame.q_pos
  have ha := C.pars.1
  have h₂ : 0≤4*(12*priceC C.q)^2*cap C*(2:ℝ)^2*C.a := by unfold cap;positivity
  have hh := ENNReal.ofReal_le_ofReal (scaled (χ:=2) C hp (12*priceC C.q))
  calc
    _ ≤ 3*(6*ENNReal.ofReal ((coeff C)^2*C.a)+ENNReal.ofReal (4*(12*priceC C.q)^2*cap C*(2:ℝ)^2*C.a)) :=
      mul_le_mul_right (add_le_add le_rfl hh) _
    _ = _ := by
      rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,show (6:ℝ≥0∞)=ENNReal.ofReal (6:ℝ) by norm_num,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤6),←ENNReal.ofReal_add (mul_nonneg (by norm_num) h₁) h₂,
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
      congr 1
      unfold poly
      ring

theorem delta_le (C : Data d) : 3*ENNReal.ofReal ((coeff C)^2*C.a)≤ENNReal.ofReal (poly C*C.a) := by
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal (3:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  apply ENNReal.ofReal_le_ofReal
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ C.pars.1.le
  have hq : 0<C.q := C.frame.q_pos
  have hh : 0≤16*(12*priceC C.q)^2*cap C := by unfold cap;positivity
  unfold poly
  nlinarith [sq_nonneg (coeff C)]

theorem absorb (C : Data d) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (K : ℝ≥0∞)
    (hK : K≤ENNReal.ofReal (poly C*C.a)) (g : ℝ→ℝ≥0∞) :
    ENNReal.ofReal (4*s)*(∫⁻ r in Ioc (0:ℝ) s,K*g r)≤ENNReal.ofReal (poly C*C.a)*(∫⁻ r in Ioo (0:ℝ) s,g r) := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have h₀ : ENNReal.ofReal (4*s)≤1 := by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by linarith [hs.2])
  apply le_trans ((mul_le_mul_left h₀ _).trans_eq (one_mul _))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun r=>mul_le_mul_left hK (g r))

def scoreEnergy (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) (p : ℝ) :=
  energyAt (Λ.condKernel x) (gain p) (full (gain p) (retained C.p C.H ζ s)) (bareScore C t x) (scoreN C t x)

def deltaEnergy (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) (p : ℝ) :=
  energyAt (Λ.condKernel x) (gain p) (full (gain p) (retained C.p C.H ζ s)) (bareDelta C t x) (fun _ _=>0)

private theorem majorant (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
    (F G : ℝ→X→ℝ→ℝ≥0∞) (K : ℝ≥0∞)
    (h : ∀ s∈Icc (0:ℝ) (1/16),∀x,klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      ∀p∈Ioc (10:ℝ) (endPoint C.L),F s x p ≤2*G s x p+K*
      (∫⁻ r in Ioo (0:ℝ) s,billRows C t u (Λ.condKernel x) x ζ (clip (1/16) r) p)) :
    actualAvg C step Λ F≤2*actualAvg C step Λ G+K*bill C step Λ ν Ipos := by
  let : SFinite (bracketMeasure (C.L:ℝ)) := by unfold bracketMeasure;infer_instance
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_right (actual_charge C step ht u Λ ν hKL Ipos ζ) K))
  apply affine _ _ _ _ _ _ (primitive_meas C ht u Λ ζ) K
  filter_upwards [length_support d step] with s hs
  filter_upwards [fibre_finite Λ ν hKL] with x hx
  filter_upwards [supportP C] with p hp
  simpa only [max_eq_right hp.1.le] using h s hs x hx p hp

theorem score (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    actualAvg C step Λ (scoreEnergy C t Λ ζ)≤2*actualAvg C step Λ (fun _=>scoreEnergy C t Λ ζ 0)+
      ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos := by
  apply majorant C step ht u Λ ν hKL Ipos ζ
  intro s hs x hx p hp
  have h := VisitCoefficientInitialEndpoint.score C ht u Λ x hx ζ hs hp.1.le
  exact h.trans (add_le_add le_rfl (absorb C hs _ (score_le C (by linarith [hp.2])) _))

theorem delta (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) :
    actualAvg C step Λ (deltaEnergy C t Λ ζ)≤2*actualAvg C step Λ (fun _=>deltaEnergy C t Λ ζ 0)+
      ENNReal.ofReal (poly C*C.a)*bill C step Λ ν Ipos := by
  apply majorant C step ht u Λ ν hKL Ipos ζ
  intro s hs x hx p hp
  have h := VisitCoefficientInitialEndpoint.delta C ht u Λ x hx ζ hs hp.1.le
  exact h.trans (add_le_add le_rfl (absorb C hs _ (delta_le C) _))
end
end ColdStartV13.V0808DirectPhysicalSquarePrice

#assert_standard_axioms ColdStartV13.V0808DirectPhysicalSquarePrice.score
#print axioms ColdStartV13.V0808DirectPhysicalSquarePrice.score
#assert_standard_axioms ColdStartV13.V0808DirectPhysicalSquarePrice.delta
#print axioms ColdStartV13.V0808DirectPhysicalSquarePrice.delta
