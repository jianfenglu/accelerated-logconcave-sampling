import ColdStartV13.VisitCoefficientLocalBareReadback
import ColdStartV13.VisitCoefficientLocalBarePrice

namespace ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonTableBounds
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientLocalBareDirection ColdStartV13.VisitCoefficientLocalBareReadback
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.VisitLocalLagTableEnergy ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.LocalResidualNodes ColdStartV13.LocalZeroGainBlock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.VisitShift
open ColdStartV13.VisitClockMarkPolynomial
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def localCharge (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :=
  (∑ k,row C t u x (grid C i a k) y v)+row C t u x (output C i a) y v

theorem localCharge_nonneg (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    0≤localCharge C t u i a x y v :=
  add_nonneg (Finset.sum_nonneg fun _ _=>VisitCoefficientRetainedRows.nonneg C ht u x _ y v)
    (VisitCoefficientRetainedRows.nonneg C ht u x _ y v)

theorem row_smul (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (n : C.Idx)
    (y : ArraySpace (Total C.p C.H+1) d) (k : ℝ) (v : X) :
    row C t u x n y (k • v)=k^2*row C t u x n y v := by
  dsimp only [row, smoothHessian]
  simp only [map_smul,smul_apply,smul_eq_mul]
  ring

theorem localCharge_smul (C : Data d) (t : ℝ) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (k : ℝ) (v : X) :
    localCharge C t u i a x y (k • v)=k^2*localCharge C t u i a x y v := by
  simp only [localCharge,row_smul,Finset.mul_sum,mul_add]

/-- The three actual frozen bare mark derivatives admit one deterministic
bound, with a common Hessian exactly from the physical selected bank. -/
theorem frozen_three (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (terminal : Bool) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let W := marksCLM d (T y)
    let x' := center C.frame x i.val l y
    let c := 10000*(C.q⁻¹)^8
    let G := localCharge C t u i a x y
    ∀ v : Marks X,
      let R := c*Real.sqrt (C.a*(G v.fst+G v.snd))
      ‖fderiv ℝ (lagB terminal C.frame hr.1 hr.2 x' (u i a)) W v‖≤R ∧
      ‖fderiv ℝ (fun B : Marks X=>deriv (fun h=>localClock terminal C.frame hr.1 hr.2 x' h B) (u i a)) W v‖≤R ∧
      ‖fderiv ℝ (fun B : Marks X=>localResidual C.frame hr.1 hr.2 (u i a) (x',WithLp.ofLp B)) W v‖≤R := by
  intro l r hr j T W x' c G v R
  have hA : 90≤C.A := by have := C.hA; omega
  have hlag := scheduled_lagB_first_energy hA C.k16 (s:=C.s) rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode terminal x' (u i a).property W
  have hclock := scheduled_localClock_velocity_first_energy hA C.k16 (s:=C.s) rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode terminal x' (u i a).property W
  have hres := scheduled_fitted_residual_first_energy hA C.k16 (s:=C.s) rfl C.cut C.hk hr.1 hr.2
    C.hU C.hsc C.hlip C.x₀ C.hmode x' (u i a).property W
  let μ := gibbs (scaledPotential C.U C.a)
  let H₀ := tableEnergy μ C.frame hr.1 hr.2 x' W
  let H₁ := outputEnergy μ C.frame hr.1 hr.2 x' (u i a) W
  have hsum (z : X) : H₀ z+H₁ z=G z := by
    change tableEnergy μ C.frame hr.1 hr.2 x' W z+outputEnergy μ C.frame hr.1 hr.2 x' (u i a) W z=_
    rw [(local_readbacks C t u i a x y z).1,(local_readbacks C t u i a x y z).2]
    rfl
  have hOut (z : X) : 0≤H₁ z := by
    rw [show H₁ z=row C t u x (output C i a) y z from (local_readbacks C t u i a x y z).2]
    exact VisitCoefficientRetainedRows.nonneg C ht u x _ y z
  have hL (z : X) : lagEnergy terminal μ C.frame hr.1 hr.2 x' (u i a) W z ≤ G z := by
    change H₀ z+(if terminal then H₁ z else 0)≤G z
    rw [←hsum]
    cases terminal <;> simp [hOut z]
  have hV (z : X) : H₀ z≤G z := by rw [←hsum]; exact le_add_of_nonneg_right (hOut z)
  have ha : 0≤C.a := C.pars.1.le
  have hc : 0≤c := by dsimp [c]; positivity
  have hq := C.frame.q_pos
  have hq1 : C.q≤1 := (scheduled_row_inputs hA C.k16 (s:=C.s) rfl C.cut).2.2.1.trans (by norm_num)
  obtain ⟨hiq,_,hrow⟩ := actual_velocity_prefactors hA C.k16 (s:=C.s) rfl C.cut
  have h5 : C.q⁻¹^5≤C.q⁻¹^8 := pow_le_pow_right₀ hiq (by decide)
  have h1 : C.q⁻¹ ≤ C.q⁻¹^8 := by simpa only [pow_one] using pow_le_pow_right₀ (show 1≤C.q⁻¹ from hiq) (show 1≤8 by decide)
  have h8 : 1≤C.q⁻¹^8 := one_le_pow₀ hiq
  have hc₀ : 8*rowBound C.p C.q+4*r≤c := by
    have hv := mul_le_mul_of_nonneg_left (hrow.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))) (by norm_num : (0:ℝ)≤8)
    change 8*rowBound C.p C.q+4*r≤10000*C.q⁻¹^8
    change 8*rowBound C.p C.q ≤ 8*(896*C.q⁻¹^8) at hv
    have hr' : r≤1 := hr.2
    linarith only [hv,h8,hr']
  have hc₁ : 1024*r*C.q⁻¹^8≤c := by
    calc
      _ ≤ 1024*C.q⁻¹^8 := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ)≤1024)) (by positivity)
      _ ≤ _ := by dsimp [c]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hc₂ : 257*r*C.q⁻¹≤c := by
    calc
      _ ≤ 257*C.q⁻¹^8 := by
        simpa only [mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ)≤257)) h1 (by positivity) (by norm_num)
      _ ≤ _ := by dsimp [c]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨(hlag.2.1 v).trans ?_,(hclock.2.1 v).trans ?_,(hres.2.1 v).trans ?_⟩
  · exact mul_le_mul hc₀ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add (hL _) (hL _)) ha)) (Real.sqrt_nonneg _) hc
  · exact mul_le_mul hc₁ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (add_le_add (hV _) (hV _)) ha)) (Real.sqrt_nonneg _) hc
  · change 257*r*C.q⁻¹*Real.sqrt
        (C.a*((H₀ v.fst+H₁ v.fst)+(H₀ v.snd+H₁ v.snd))) ≤ R
    rw [hsum,hsum]
    exact mul_le_mul_of_nonneg_right hc₂ (Real.sqrt_nonneg _)

#print axioms frozen_three
end
end ColdStartV13.VisitCoefficientLocalBareFrozenPrice
