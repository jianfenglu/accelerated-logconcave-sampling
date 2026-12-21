import ColdStartV13.VisitTerminalPhaseBudget
import ColdStartV13.VisitCoefficientVelocityMoment
import ColdStartV13.VisitFullMomentumHeatScore
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalPointMark
open ColdStartV13.VisitCoefficientVelocityMoment ColdStartV13.VisitFullMomentumHeatScore
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitTerminalPhaseBudget ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalPhysicalBudget
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalNativeBudget
open ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalUnitBudget
open ColdStartV13.VisitTerminalFullRows ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalOneCoefficient
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitCoefficientMaterialLaw
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitTerminalScheduledBorel
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.GibbsCurvature ColdStartV13.VisitPositionHessianRoot ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.V13PosteriorForce ColdStartV13.ForceMixing
open scoped Topology
open ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

variable {M : Type*} [Fintype M]

theorem score_source {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X)≠⊤) {p : ℝ} (hp : 10≤p) (e : Fin m→ℝ)
    (he : mass e=(precisionGain p)^2) :
    let β := precisionGain p
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (‖z μ β (normalizedRead β e y)‖^2) ∂law) ≤
      ENNReal.ofReal (3*p)*klDiv μ (stdGaussian X) := by
  intro β law
  have hp0 : 0<p := by linarith
  have hb : 0<β := Real.sqrt_pos.mpr (by positivity)
  have hb' : β^2<1 := by
    have ht : β^2=p/(1+p) := Real.sq_sqrt (by positivity)
    rw [ht,div_lt_iff₀ (by positivity)]; linarith
  have hz : Measurable (fun y=>ENNReal.ofReal (‖z μ β y‖^2)) := ((z_C1 μ hb').continuous.measurable.norm.pow_const 2).ennreal_ofReal
  have hlaw := read_law μ hb e he
  have hnorm (y : X) : ‖z μ β y‖=‖normalizedMomentumScore μ p y‖ := by
    simp only [z,normalizedMomentumScore,norm_smul,LinearIsometryEquiv.norm_map,β]
  have hL := (actual_precision_score_energy μ hp0 hKL).1
  have hA := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  calc
    _ = ∫⁻ y,ENNReal.ofReal (‖z μ β y‖^2) ∂retainedLaw μ β := by
      rw [←hlaw,lintegral_map hz (normalizedRead β e).continuous.measurable]
    _ ≤ _ := by
      simp_rw [hnorm]
      rw [←ofReal_integral_eq_lintegral_ofReal hA (ae_of_all _ (fun _=>sq_nonneg _)),
        ←ENNReal.ofReal_toReal hKL,←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (actual_precision_score_bound μ hp hKL)

/-- Genuine pointwise (not unit-window averaged) Wz-price: *any* selected
family of current physical Hessian roots is allowed to depend on all random
inputs. Only their operator bound is used; no conditional independence. -/
theorem table_mark (C : Data d) {m : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hKL : klDiv μ (stdGaussian X)≠⊤) {p : ℝ} (hp : 10≤p) (hmax : p≤endPoint C.L+6)
    (e : Fin m→ℝ) (he : mass e=(precisionGain p)^2) (B : C.Idx→ArraySpace m d→X→L[ℝ]X)
    (hB : ∀j y,‖B j y‖^2≤C.a) :
    let β := precisionGain p
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let S := fun y=>z μ β (normalizedRead β e y)
    (∫⁻ y,ENNReal.ofReal (∑j,‖B j y (S y)‖^2) ∂law) ≤klDiv μ (stdGaussian X) := by
  intro β law S
  let D := (Fintype.card C.Idx:ℝ)*C.a
  have hD : 0≤D := mul_nonneg (Nat.cast_nonneg _) C.pars.1.le
  have hpt (y : ArraySpace m d) : (∑j,‖B j y (S y)‖^2) ≤D*‖S y‖^2 := by
    calc
      _ ≤ ∑_ : C.Idx,C.a*‖S y‖^2 := Finset.sum_le_sum (fun j _=>by
        calc
          _ ≤ (‖B j y‖*‖S y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ((B j y).le_opNorm _) 2
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hB j y) (sq_nonneg _))
      _ = _ := by simp [D,mul_assoc]
  have hscale : D*(3*p)≤1 := by
    have hs := (card_scale C hp hmax).trans (absorption C)
    have hj : C.a*(3*p) ≤ 5*C.a*(p+2)+40*C.a*(p+2)^3 := by
      have h := mul_nonneg C.pars.1.le (show 0≤2*p+10 by linarith)
      have h' : 0≤40*C.a*(p+2)^3 := by have := C.pars.1; positivity
      nlinarith only [h,h']
    change (Fintype.card C.Idx:ℝ)*C.a*(3*p)≤1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans hs
  calc
    _ ≤ ∫⁻y,ENNReal.ofReal D*ENNReal.ofReal (‖S y‖^2) ∂law := lintegral_mono (fun y=>
      ENNReal.ofReal_mul hD ▸ ENNReal.ofReal_le_ofReal (hpt y))
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal D*(ENNReal.ofReal (3*p)*klDiv μ (stdGaussian X)) := mul_le_mul_right (score_source μ hKL hp e he) _
    _ ≤ 1*klDiv μ (stdGaussian X) := by
      rw [←mul_assoc,←ENNReal.ofReal_mul hD]
      exact mul_le_mul_left (by simpa only [←ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hscale) _
    _ = _ := one_mul _

/-- The term in the parent stack may be arbitrary (e.g. ‖W_v z‖²). Its
pointwise deterministic Hessian test gives a dimension-free p-endpoint,
directly on the original joint x law and under its exact variable kernel. -/
theorem phase_test (C : Data d) {m : ℕ} (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    {p : ℝ} (hp : 10≤p) (hmax : p≤endPoint C.L+6) (e : Fin m→ℝ) (he : mass e=(precisionGain p)^2)
    (B : C.Idx→X→ArraySpace m d→X→L[ℝ]X) (hB : ∀j x y,‖B j x y‖^2≤C.a)
    (k : X→ArraySpace m d→ℝ≥0∞) (D : ℝ≥0∞) (hD : D≠⊤) :
    let β := precisionGain p
    let law := fun x=>(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
    let S := fun x y=>z (Λ.condKernel x) β (normalizedRead β e y)
    (∀ᵐ x ∂Λ.fst,∀ᵐ y ∂law x,k x y≤D*ENNReal.ofReal (∑j,‖B j x y (S x y)‖^2)) →
    (∫⁻x,(∫⁻y,k x y ∂law x) ∂Λ.fst)≤D*ENNReal.ofReal
      ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro β law S hk
  have hh := phase Λ ν hKL (fun x=>∫⁻y,k x y ∂law x) (fun _=>0) D (by
    filter_upwards [hk] with x hx
    intro hc
    simpa only [mul_zero,zero_add] using
      (lintegral_mono_ae hx).trans ((lintegral_const_mul' D _ hD).le.trans
          (mul_le_mul_right (table_mark C (Λ.condKernel x) hc hp hmax e he (fun j=>B j x) (fun j=>hB j x)) D)))
  simpa only [lintegral_zero,mul_zero,zero_add] using hh

end
end ColdStartV13.VisitTerminalPointMark
#print axioms ColdStartV13.VisitTerminalPointMark.table_mark
#print axioms ColdStartV13.VisitTerminalPointMark.phase_test
