import ColdStartV13.ConditionSplitBounds
import ColdStartV13.V13FallbackScalarPolynomial
import ColdStartV13.VisitGaussianSupply

/-!
# Actual dispatch and conditional assembly on normalized potentials

The execution runs exactly one of the two existing programs. The
moderate branch's TV estimate is the one explicitly named premise;
this module does not prove that estimate.
-/

namespace ColdStartV13.ConditionDispatch

open Real Set MeasureTheory InnerProductSpace
open ColdStartV13.Precision ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.VisitRuleArithmetic ColdStartV13.VisitScheduleArithmetic
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitGaussianSupply
open ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
open ColdStartV13.V13LargeConditionFallback ColdStartV13.V13FallbackScalarTape
open ColdStartV13.V13FallbackScalarPolynomial ColdStartV13.FallbackScheduleExecution
open ColdStartV13.ConditionSplitAbsorption ColdStartV13.ConditionSplitBounds
open ColdStartV13.GibbsCurvature
open scoped RealInnerProductSpace NNReal

noncomputable section

def dispatchRun (d : ℕ) (ε κ : ℝ) : Exec Bool :=
  (sizeRun d ε).thenDo fun u =>
    (powRun u thresholdPower).thenDo fun A => ⟨decide (A < κ),[.compare]⟩

theorem dispatchRun_exact (d : ℕ) (ε κ : ℝ) :
    (dispatchRun d ε κ).value = decide (size d ε^thresholdPower < κ) := by
  simp only [dispatchRun,Exec.thenDo,sizeRun_exact,powRun_exact]

theorem dispatchRun_cost (d : ℕ) (ε κ : ℝ) : (dispatchRun d ε κ).tape.length = 132 := by
  simp only [dispatchRun,Exec.thenDo,List.length_append,List.length_cons,List.length_nil,sizeRun_count,
    powRun_cost,thresholdPower]

structure Run (d : ℕ) where
  sample : Vec d
  queries : ℕ
  gradientAdapter : ℕ

def run {d : ℕ} (A : ℕ) (ε κ : ℝ) (g : Vec d → Vec d) (moderate : Supply d)
    (first : Vec d) (draws : List (Vec d)) : Exec (Run d) :=
  (dispatchRun d ε κ).thenDo fun big =>
    if big then
      (⟨first,List.replicate d .gaussian⟩ : Exec (Vec d)).thenDo fun x =>
        (fallbackRun g κ ε x draws).thenDo fun r => Exec.pure ⟨r.2,r.1,0⟩
    else
      (scheduledRun A ε κ 1 0 g moderate).thenDo fun r =>
        Exec.pure ⟨r.1,r.2.gradientCount,3*d*r.2.gradientCount⟩

def combinedCoefficient : ℝ := 4*jointCoefficient+150

theorem combinedCoefficient_ge (x : ℝ) (h : x ≤ 150) : x ≤ combinedCoefficient := by
  have hC : 0 ≤ jointCoefficient := by
    norm_num [jointCoefficient,nCoefficient,scheduleCstep,scheduleC,scheduleK]
  unfold combinedCoefficient
  linarith only [h,hC]


/-- A single C works in the front factor and exponent, as in the source
statement. A is fixed absolutely once the moderate accuracy proof fixes it. -/
def finalConstant (A : ℕ) : ℝ :=
  max (combinedCoefficient*(66*exp (coefficient A*(2*(A:ℝ)^2)^2))) (4*coefficient A)

theorem main_allowance (A : ℕ) (u κ : ℝ) :
    combinedCoefficient*allowance A u κ ≤
      finalConstant A*√κ*exp (finalConstant A*√(log u*log (log u))) := by
  have ha : combinedCoefficient*(66*exp (coefficient A*(2*(A:ℝ)^2)^2)) ≤ finalConstant A :=
    le_max_left _ _
  have hb : 4*coefficient A ≤ finalConstant A := le_max_right _ _
  have hc : 0 ≤ finalConstant A :=
    (by unfold coefficient; positivity : 0 ≤ 4*coefficient A).trans hb
  have hxp := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (log u*log (log u))))
  unfold allowance
  calc
    _ = (combinedCoefficient*(66*exp (coefficient A*(2*(A:ℝ)^2)^2)))*√κ*
      exp (4*coefficient A*√(log u*log (log u))) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg κ)) hxp (by positivity) (by positivity)

section Actual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

local notation "Dim" => Module.finrank ℝ E

omit [MeasurableSpace E] [BorelSpace E] in
theorem fallbackRun_joint_bound {U : E → ℝ} (hD : Differentiable ℝ U) {κ ε : ℝ} (hε : 0 < ε)
    (hd : 1 ≤ Dim) (hbig : size Dim ε^thresholdPower < κ) (first : E) (l : List E)
    (hN : l.length = (fallbackSetup U κ ε).2.steps) :
    let r := fallbackRun (coordinateOracle (gradient U)) κ ε (coords first) (l.map coords)
    (r.value.1 : ℝ) ≤ 4*jointCoefficient*√κ ∧
      (r.tape.length : ℝ) ≤ 4*jointCoefficient*√κ := by
  intro r
  let u := size Dim ε
  have hD' : (1:ℝ) ≤ Dim := by exact_mod_cast hd
  have hdu : (Dim:ℝ) ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have hu : 1 ≤ u := hD'.trans hdu
  have hκ : 1 ≤ κ := (one_le_pow₀ hu : 1 ≤ u^thresholdPower).trans hbig.le
  have hE := large_branch_envelopes hD' hdu hbig
  have hN' : (l.map coords).length = (scalarsRun Dim κ ε).value.p.steps := by
    simpa only [List.length_map,scalarsRun_value,fallbackSetup] using hN
  have hqs := fallbackDrawPath_query_polynomial U hκ hε hd first l hN
  have hq : (r.value.1 : ℝ) ≤ queryEnvelope Dim u κ := by
    rw [show r.value.1 = (fallbackDrawPath U κ ε first l).1 from
      congrArg Prod.fst (fallbackRun_realized hD κ ε first l)]
    exact hqs
  have hs : (r.tape.length : ℝ) ≤ scalarEnvelope Dim u κ :=
    fallbackRun_scalar_polynomial hκ hε hd (coordinateOracle (gradient U)) (coords first) (l.map coords) hN'
  exact ⟨hq.trans hE.1,hs.trans hE.2⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual chosen execution meets the two complexity budgets on every
admissible draw tape. The scalar bound includes the moderate input/output
gradient adapter and the large branch's initial Gaussian draw. -/
theorem run_both_budgets {U : E → ℝ} (hD : Differentiable ℝ U) {κ ε : ℝ}
    (hκ : 1 ≤ κ) (hε : 0 < ε) (hd : 1 ≤ Dim)
    (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A) (moderate : Supply Dim)
    (first : E) (l : List E)
    (hN : size Dim ε^thresholdPower < κ → l.length = (fallbackSetup U κ ε).2.steps) :
    let u := size Dim ε
    let r := run A ε κ (coordinateOracle (gradient U)) moderate (coords first) (l.map coords)
    (r.value.queries : ℝ) ≤ combinedCoefficient*allowance A u κ ∧
      ((r.tape.length+r.value.gradientAdapter:ℕ):ℝ) ≤
          combinedCoefficient*(Dim:ℝ)*allowance A u κ := by
  intro u r
  have hD' : (1:ℝ) ≤ Dim := by exact_mod_cast hd
  have hD0 : (0:ℝ) ≤ Dim := by positivity
  have hS : 1 ≤ √κ := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ
  have hSB : √κ ≤ allowance A u κ := sqrt_le_allowance A
  have hB : 1 ≤ allowance A u κ := hS.trans hSB
  have hC : 0 ≤ jointCoefficient := by
    norm_num [jointCoefficient,nCoefficient,scheduleCstep,scheduleC,scheduleK]
  have hc1 := combinedCoefficient_ge 1 (by norm_num)
  have hc143 := combinedCoefficient_ge 143 (by norm_num)
  have hAS : 90 ≤ A := by unfold thresholdPower at hA; omega
  by_cases hbig : size Dim ε^thresholdPower < κ
  · let s := fallbackRun (coordinateOracle (gradient U)) κ ε (coords first) (l.map coords)
    have hlarge := fallbackRun_joint_bound hD hε hd hbig first l (hN hbig)
    have hlarge' : (s.value.1 : ℝ) ≤ 4*jointCoefficient*√κ ∧
        (s.tape.length : ℝ) ≤ 4*jointCoefficient*√κ := hlarge
    have hlargeQ := mul_le_mul_of_nonneg_left hSB (show 0 ≤ 4*jointCoefficient by positivity)
    have hDallow : allowance A u κ ≤ (Dim:ℝ)*allowance A u κ := by
      have h := mul_le_mul_of_nonneg_right hD' (show 0 ≤ allowance A u κ by linarith)
      simpa only [one_mul] using h
    have hBC := mul_le_mul_of_nonneg_left hDallow (show 0 ≤ 4*jointCoefficient by positivity)
    have hsmall : (132:ℝ)+(Dim:ℝ) ≤ 133*((Dim:ℝ)*allowance A u κ) := by
      have h : (Dim:ℝ) ≤ (Dim:ℝ)*allowance A u κ := by
        have h' := mul_le_mul_of_nonneg_left hB hD0
        simpa only [mul_one] using h'
      linarith only [h,hD']
    simp only [r,run,Exec.thenDo,dispatchRun_exact,decide_eq_true hbig,ite_true,Exec.pure,List.append_nil,
      List.length_append,dispatchRun_cost,List.length_replicate,Nat.add_zero,Nat.cast_add,Nat.cast_ofNat]
    change (s.value.1 : ℝ) ≤ _ ∧ (132+((Dim:ℝ)+(s.tape.length : ℝ))) ≤ _
    constructor
    · unfold combinedCoefficient
      nlinarith only [hlarge'.1,hlargeQ,hB]
    · unfold combinedCoefficient
      nlinarith only [hsmall,hlarge'.2,hlargeQ,hBC,hDallow,hB]
  · let s := scheduledRun A ε κ 1 0 (coordinateOracle (gradient U)) moderate
    have hm := scheduledRun_allowance A ε κ 1 0 (coordinateOracle (gradient U)) moderate hAS hd hκ
    have hm' : (s.value.2.gradientCount : ℝ) ≤ allowance A u κ ∧
        ((s.tape.length+3*Dim*s.value.2.gradientCount:ℕ):ℝ) ≤
          (11*(Dim:ℝ))*allowance A u κ := hm
    have hDallow : 1 ≤ (Dim:ℝ)*allowance A u κ := by nlinarith [mul_nonneg (sub_nonneg.mpr hD') (sub_nonneg.mpr hB)]
    have hFinal := mul_le_mul_of_nonneg_right hc143 (show 0 ≤ (Dim:ℝ)*allowance A u κ by linarith)
    simp only [r,run,Exec.thenDo,dispatchRun_exact,decide_eq_false hbig,Bool.false_eq_true,ite_false,Exec.pure,
      List.append_nil,List.length_append,dispatchRun_cost]
    constructor
    · exact hm'.1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (show 0 ≤ allowance A u κ by linarith))
    · change ((132+s.tape.length+3*Dim*s.value.2.gradientCount:ℕ):ℝ) ≤ _
      rw [Nat.add_assoc,Nat.cast_add,Nat.cast_ofNat]
      nlinarith only [hm'.2,hDallow,hFinal]

/-- Law of the actual normalized moderate driver on its Gaussian supply.
The major outstanding probability estimate is stated on this exact law. -/
def moderateLaw (U : E → ℝ) (A : ℕ) (ε κ : ℝ) : Measure E :=
  (baseMeasure Dim).map (fun ω =>
    fromCoords ((scheduledRun A ε κ 1 0 (coordinateOracle (gradient U)) (source ω)).value.1))

def dispatchLaw (U : E → ℝ) (A : ℕ) (ε κ : ℝ) : Measure E :=
  if size Dim ε^thresholdPower < κ then fallbackLaw U κ ε else moderateLaw U A ε κ

theorem dispatchLaw_tv_given_moderate {U : E → ℝ} (hD : Differentiable ℝ U) (A : ℕ)
    {κ : ℝ≥0} (hκ : 1 ≤ κ) (hU : StrongConvexOn univ (κ:ℝ)⁻¹ U)
    (hG : LipschitzWith 1 (gradient U)) (h0 : U 0 = 0) (hn : ∀ x, 0 ≤ U x)
    (hd : 1 ≤ Dim) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4)
    (moderateAccuracy : (κ:ℝ) ≤ size Dim ε^thresholdPower →
      TVTransfer.eventTV (moderateLaw U A ε κ) (gibbs U) ≤ ε) :
    TVTransfer.eventTV (dispatchLaw U A ε κ) (gibbs U) ≤ ε := by
  unfold dispatchLaw
  split
  · exact fallbackLaw_tv hD hκ hU hG h0 hn hd hε hε'
  · rename_i h
    exact moderateAccuracy (le_of_not_gt h)

end Actual
end
end ColdStartV13.ConditionDispatch
