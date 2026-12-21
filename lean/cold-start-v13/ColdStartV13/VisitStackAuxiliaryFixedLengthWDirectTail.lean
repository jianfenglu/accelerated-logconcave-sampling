import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
import ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
import ColdStartV13.VisitCoefficientHSContraction
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitTerminalRoughLagPolynomial

namespace ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail
open Set MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

def bound (C : Data d) := 528482304 * (C.q⁻¹)^12 * C.a

theorem arithmetic (C : Data d) {p : ℝ} (hp : 10≤p) (hTop : p≤endPoint C.L+6) :
    (4*bound C^2)*(3*p)≤(C.q⁻¹)^96 := by
  let b := C.q⁻¹
  have hb := VisitTerminalRoughLagPolynomial.qInv_ge_two C
  change 2≤b at hb
  have hb0 : 0≤b := by linarith
  have hB0 : 0≤bound C := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hb0 _)) C.pars.1.le
  have hB : bound C≤b^41 := by
    have ha : C.a≤1 := C.pars.2.1
    have hc : (528482304:ℝ)≤b^29 := (by norm_num : (528482304:ℝ)≤2^29).trans
      (pow_le_pow_left₀ (by norm_num) hb 29)
    change 528482304*b^12*C.a≤_
    calc
      _≤528482304*b^12*1 := mul_le_mul_of_nonneg_left ha (by positivity)
      _≤b^29*b^12 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 _)
      _=_ := by rw [←pow_add]
  have hPrec := VisitCoefficientPrecisionCeiling.ceiling C hTop
  change 1+p+3≤120*b^3 at hPrec
  have hc : (1440:ℝ)≤b^11 := (by norm_num : (1440:ℝ)≤2^11).trans
    (pow_le_pow_left₀ (by norm_num) hb 11)
  have hP : 4*(3*p)≤b^14 := by
    calc
      _≤1440*b^3 := by linarith
      _≤b^11*b^3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 _)
      _=_ := by rw [←pow_add]
  calc
    _=bound C^2*(4*(3*p)) := by ring
    _≤(b^41)^2*b^14 := mul_le_mul (pow_le_pow_left₀ hB0 hB 2) hP (by linarith) (by positivity)
    _=_ := by rw [←pow_mul,←pow_add]

/-- Uniform original rough W bound at each p through p⋆+6 (also when
p is the shifted p+2). This uses the actual first-stack operator norm,
rather than the much sharper original Ω curvature price. -/
theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H) {s p : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hpTop : p≤endPoint C.L+6)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (v : Fin (M C.p h)→ℝ) (hv : (∑ i,(v i)^2)≤4)
    (hGeom : ∀ y (w : ArraySpace (M C.p h) d),‖dArray E y w-w‖≤bound C*‖w‖) :
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let K := ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal)
    (∫⁻ y,cost E v b k p y ∂observed Λ ζ s p H E)≤ENNReal.ofReal ((C.q⁻¹)^96)*K := by
  intro b K
  let B := bound C
  have hq : 0≤C.q⁻¹ := le_trans (by norm_num) (VisitTerminalRoughLagPolynomial.qInv_ge_two C)
  have hB : 0≤B := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq _)) C.pars.1.le
  let Z := fun y=>ENNReal.ofReal (‖observedMark k p b E y‖^2)
  let Q := ENNReal.ofReal (4*B^2)
  have hP : ∀ y,cost E v b k p y≤Q*Z y := by
    intro y
    let z := observedMark k p b E y
    let w := lift v z
    have hGeom' : ‖displacement E v (E.symm y) z‖≤B*‖w‖ := hGeom (E.symm y) w
    change ENNReal.ofReal (‖displacement E v (E.symm y) z‖^2)≤
      ENNReal.ofReal (4*B^2)*ENNReal.ofReal (‖z‖^2)
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _≤(B*‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hGeom' _
      _≤(4*B^2)*‖z‖^2 := by
        change (B*‖lift v z‖)^2≤_
        rw [mul_pow,VisitCoefficientHSContraction.lift_sq v z,←mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hv (sq_nonneg B)).trans_eq (mul_comm _ _)) (sq_nonneg _)
  have hInt : (∫⁻ y,cost E v b k p y ∂observed Λ ζ s p H E)≤Q*
      (∫⁻ y,Z y ∂observed Λ ζ s p H E) := by
    rw [←lintegral_const_mul' Q _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hP
  have hZ : (∫⁻ y,Z y ∂observed Λ ζ s p H E)≤ENNReal.ofReal (3*p)*K :=
    VisitStackAuxiliaryFixedLengthMomentumEnergy.actual Λ ν hKL C.p1 ζ H hs hp E hE hI k hk hkP hLaw
  calc
    _≤Q*(ENNReal.ofReal (3*p)*K) := hInt.trans (mul_le_mul' le_rfl hZ)
    _≤_ := by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity : 0≤4*B^2)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (arithmetic C hp hpTop)) le_rfl

end
end ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail.arithmetic
#print axioms ColdStartV13.VisitStackAuxiliaryFixedLengthWDirectTail.actual
