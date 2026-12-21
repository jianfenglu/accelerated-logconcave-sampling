import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalDisplacementPaid
import ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy
import ColdStartV13.VisitTerminalOriginalCapDyadic
import ColdStartV13.V0808GainStarB2Finite
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.VisitTerminalNativeOrigin

/-! Exact W² on the same original chronological observation at each
admitted precision. The row op-norm cap is confined to the terminal
window; normal bracket costs retain the measured sharp table. -/
namespace ColdStartV13.V0808GainChronologicalDisplacementTail
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take wide_integral)
open VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open VisitCoefficientWeightedTable (weighted weighted_mono)
open VisitCoefficientSplitArray (keep)
open VisitActualPathHessianPrice (pathRead path_potential_regular)
open V0808GainB2Pointwise (Certificate)
open V0808GainStockScoreChronological (Admissible)
open private one_row from ColdStartV13.V0808GainStarB2Finite
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open ClockScheduledTableAddresses (Discrete scheduled_count_and_floor)
open VisitPrecisionAverage (endPoint)
open VisitPhysicalDiagonalMark (scale)
open VisitActualMatrixAdjoint (std)
open VisitActualNativeMomentumEnergy (observedMark rawRead rawRead_meas)
open VisitActualPhaseMomentumL2 (score continuous_score phase_energy)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSparePhysical (precisionGain)
open VisitJointPhaseWhite (Joint)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

private theorem count (C : Data d) :
    (Fintype.card C.Idx:ℝ≥0∞)≤ENNReal.ofReal (C.q⁻¹^6) := by
  let q := C.q⁻¹
  have hq : 2≤q := V0808GainTailNumerics.two_le C
  have hq₀ : 0≤q := by linarith
  have hA : 1≤C.A := by have := C.hA;omega
  have hnc := (scheduled_count_and_floor hA C.k16 (s:=C.s) rfl).1
  rw [←ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have hQ : q=(C.n:ℝ)^C.k := by dsimp [q,Data.q,Precision.q,Data.n];rw [inv_inv]
  have hR : (Fintype.card C.Idx:ℝ)≤4*q^4 := by rw [hQ];exact_mod_cast hnc
  calc
    _≤4*q^4 := hR
    _≤q^2*q^4 := mul_le_mul_of_nonneg_right
      ((by norm_num : (4:ℝ)=2^2).le.trans (pow_le_pow_left₀ (by norm_num) hq 2)) (pow_nonneg hq₀ 4)
    _=_ := by ring

theorem actual (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (hE : ContDiff ℝ 3 E) (hI : Continuous E.symm)
    {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (w : Fin (M C.p h)→ℝ) (hw : ∑i,(w i)^2≤4)
    (hW : ∀ (x z : X) (y : ArraySpace (Total C.p C.H+1) d)
      (b : Fin (M C.p h)→ℝ), (∑i,(b i)^2≤4) →
      ENNReal.ofReal (‖displacement E b (take H (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted t (fun i=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x i y z)))
    (k : ℝ→Joint X→ℝ) (hK : Admissible Λ k) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hpTop : p≤endPoint C.L+2) :
    (∫⁻y,cost E w (column (H ▸ ζ : Reduction C.p (h+1)) s p) (k p) p y
      ∂observed Λ ζ s p H E)≤ENNReal.ofReal (C.q⁻¹^110)*Data.excess Λ ν := by
  have hk := hK p hp
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let P := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let W := cost E w b (k p) p
  let Z := fun y : S C=>ENNReal.ofReal (‖observedMark (k p) p b E y‖^2)
  let Q := weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a)
  have hQ' : Q≤(Fintype.card C.Idx:ℝ≥0∞)*ENNReal.ofReal C.a := by
    unfold Q
    refine (VisitTerminalCrudeBill.weight_le _ ht).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hCard : (Fintype.card C.Idx : ℝ≥0∞) ≠ ⊤ := by
    rw [←ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_ne_top
  have hQ : Q≠⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hCard ENNReal.ofReal_ne_top) hQ'
  have hPQ : P*Q≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
  have mW : Measurable W := measurable_cost E (hE.of_le (by norm_num)) hI w b (k p) hk.1 hk.2.1 p
  have mZ : Measurable Z := ((VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark
    p b E hI (k p) hk.1 hk.2.1).norm.pow 2).measurable.ennreal_ofReal
  have hZpaid : (∫⁻ y,Z y ∂observed Λ ζ s p H E)≤ENNReal.ofReal (3*p)*Data.excess Λ ν :=
    VisitStackAuxiliaryFixedLengthMomentumEnergy.actual Λ ν hKL C.p1 ζ H hs hp E hE.continuous hI
      (k p) hk.1 hk.2.1 hk.2.2
  have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ C.p1 ζ H hs hp E
    (k p) hk.1 hk.2.1 hk.2.2
  have hCompare : (∫⁻ y,W y ∂observed Λ ζ s p H E)≤
      ∫⁻ y,(P*Q)*Z y ∂observed Λ ζ s p H E := by
    have mV : Measurable (fun y : S C => (P*Q)*Z y) := measurable_const.mul mZ
    rw [wide_integral Λ ζ s p H E hE.continuous.measurable W mW,
      wide_integral Λ ζ s p H E hE.continuous.measurable (fun y : S C => (P*Q)*Z y) mV]
    apply lintegral_mono_ae
    filter_upwards [hRead] with x hx
    apply lintegral_mono
    intro y
    have hW₀ : W (E (take H (x,y)))≤P*weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y) := by
      dsimp only [W,cost]
      rw [E.symm_apply_apply,hx y]
      exact hW x _ y w hw
    refine hW₀.trans ?_
    have hZ : Z (E (take H (x,y)))=ENNReal.ofReal (‖readMark C (Λ.condKernel x) ζ s p y‖^2) := by
      change ENNReal.ofReal (‖observedMark (k p) p b E (E (take H (x,y)))‖^2)=_
      rw [show observedMark (k p) p b E (E (take H (x,y)))=readMark C (Λ.condKernel x) ζ s p y from hx y]
    change P*(weighted t (fun j=>markRow C t u (Λ.condKernel x) x ζ s p j y))≤
      (P*Q)*Z (E (take H (x,y)))
    rw [mul_assoc P Q (Z (E (take H (x,y))))]
    refine mul_le_mul' le_rfl ?_
    calc
      _≤weighted t (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y)))) :=
        weighted_mono t (fun j : C.Idx=>markRow C t u (Λ.condKernel x) x ζ s p j y)
          (fun _ : C.Idx=>ENNReal.ofReal C.a*Z (E (take H (x,y))))
          (fun j=>by rw [hZ]; exact one_row C ht u (Λ.condKernel x) x ζ s p j y)
      _=Q*Z (E (take H (x,y))) := by
        unfold Q weighted
        rw [add_mul,Finset.sum_mul,mul_assoc]
  rw [lintegral_const_mul' (P*Q) Z hPQ] at hCompare
  let q := C.q⁻¹
  have hq : 2≤q := V0808GainTailNumerics.two_le C
  have hq₀ : 0≤q := by linarith
  have hq₁ : 1≤q := by linarith
  have hEnd : p≤q :=
    hpTop.trans ((show endPoint C.L+2≤endPoint C.L+4 by linarith).trans
      (VisitTerminalOriginalCapDyadic.schedule (A:=C.A) (K:=C.k) (s:=C.s) rfl
        (by have := C.hA;omega) C.cut).2)
  have h3 : 3*p≤q^3 := by
    calc
      _≤(4:ℝ)*q := by linarith
      _≤q^2*q := mul_le_mul_of_nonneg_right
        ((by norm_num : (4:ℝ)=2^2).le.trans (pow_le_pow_left₀ (by norm_num) hq 2)) hq₀
      _=_ := by ring
  have hPa : P≤ENNReal.ofReal (q^100) :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (pow_nonneg hq₀ _) C.pars.2.1)
  have hQa : Q≤ENNReal.ofReal (q^6) :=
    hQ'.trans ((mul_le_mul' (count C) (ENNReal.ofReal_le_one.mpr C.pars.2.1)).trans_eq (mul_one _))
  calc
    _≤(P*Q)*(ENNReal.ofReal (3*p)*Data.excess Λ ν) := hCompare.trans (mul_le_mul' le_rfl hZpaid)
    _≤(ENNReal.ofReal (q^100)*ENNReal.ofReal (q^6))*(ENNReal.ofReal (q^3)*Data.excess Λ ν) :=
      mul_le_mul' (mul_le_mul' hPa hQa) (mul_le_mul' (ENNReal.ofReal_le_ofReal h3) le_rfl)
    _=ENNReal.ofReal (q^109)*Data.excess Λ ν := by
      have hPow : q^100 * q^6 * q^3 = q^109 := by rw [←pow_add, ←pow_add]
      rw [←mul_assoc, ←ENNReal.ofReal_mul (pow_nonneg hq₀ 100),
        ←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hq₀ 100) (pow_nonneg hq₀ 6)), hPow]
    _≤_ := mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hq₁ (by decide))) le_rfl

end
end ColdStartV13.V0808GainChronologicalDisplacementTail
#assert_standard_axioms ColdStartV13.V0808GainChronologicalDisplacementTail.actual
