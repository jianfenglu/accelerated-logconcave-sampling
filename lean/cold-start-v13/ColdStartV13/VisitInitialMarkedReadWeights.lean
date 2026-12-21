import ColdStartV13.ClockScheduledPathRenderer
namespace ColdStartV13.VisitInitialMarkedReadWeights
open Set Finset MeasureTheory
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature
open ColdStartV13.QuadratureFit ColdStartV13.QuadratureFitTransfer ColdStartV13.QuadratureError
open ColdStartV13.ComparisonTableBounds
open scoped BigOperators
noncomputable section
variable {p : ℕ} {q L : ℝ}

def rate (p : ℕ) (t : ℝ) (j : Clock p) : ℝ :=
  if h : j.val < order (gridN p)+1 then
    -((weightedFit (gridN p) (2^p) (Pi.single ⟨j.val,h⟩ 1)).eval (2*t))
  else 0

theorem initialWeight_time_derivative (p : ℕ) (t : ℝ) (j : Clock p) :
    HasDerivAt (fun t=>initialWeight p (2*t) j) (rate p t j) t := by
  unfold initialWeight rate
  split
  next hj =>
    let P := weightedFit (gridN p) (2^p) (Pi.single ⟨j.val,hj⟩ (1:ℝ))
    have hc : Continuous (fun x : ℝ => P.eval x) := P.continuous
    have hf := intervalIntegral.integral_hasDerivAt_right (a:=0)
      (hc.intervalIntegrable (0:ℝ) (2*t)) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have hg := (hasDerivAt_id t).const_mul 2
    have h := (hf.comp t hg).const_mul (-(1/2:ℝ))
    change HasDerivAt _ (-(1/2:ℝ)*(P.eval (2*t)*(2*1))) t at h
    rw [show -(1/2:ℝ)*(P.eval (2*t)*(2*1)) = -(P.eval (2*t)) by ring] at h
    exact h
  next _ => exact hasDerivAt_const t 0

def weights (p : ℕ) (t : ℝ) : Bool→Clock p→ℝ
  | false => initialWeight p (2*t)
  | true => rate p t

open private sampleEnergy_le from ColdStartV13.QuadratureFitTransfer in
theorem weights_row (hp : 1≤p) {q t : ℝ} (hq : 0<q) (hq1 : q≤1)
    (ht : t∈Icc (0:ℝ) (1/2)) (b : Bool) :
    ∑ j,|weights p t b j|≤rowBound p q := by
  let M := (2^p:ℕ)
  have hM : 2≤M := by simpa only [M,pow_one] using Nat.pow_le_pow_right (by decide : 0<2) hp
  have huv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hB (j : Clock p) : |weights p t b j| ≤ 8*(M:ℝ)^2 := by
    have hj : j.val < order (gridN p)+1 := by rw [order_gridN p hp]; exact j.isLt
    let i : Grid (gridN p) := ⟨j.val,hj⟩
    let e : Grid (gridN p)→ℝ := Pi.single i 1
    have he (k) : |e k|≤1 := by by_cases h : k=i <;> simp [e,h]
    cases b with
    | false =>
      have hE : sampleEnergy (gridN p) e ≤ (1:ℝ)^2 := sampleEnergy_le e (by norm_num) he
      have hI := weightedFit_primitive_stability e hM (order_gridN p hp) huv.1 huv.2
      have hi := hI.trans (Real.sqrt_le_iff.mpr ⟨by norm_num,hE⟩)
      simp only [weights,initialWeight,dite_eq_left hj,abs_mul,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      have hm : (2:ℝ)≤M := by exact_mod_cast hM
      exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤1/2)).trans (by nlinarith [sq_nonneg ((M:ℝ)-2)])
    | true =>
      simpa only [weights,rate,dite_eq_left hj,abs_neg,mul_one] using
        (scalar_fit_value_slope_norm e hM (order_gridN p hp) (by norm_num : (0:ℝ)≤1) he huv).1
  have hcard : (Fintype.card (Clock p):ℝ)*(M:ℝ)^2≤(Fintype.card (Cube p):ℝ) := by
    simp only [Clock,Cube,Axis,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    dsimp [M]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [show 0≤(2:ℝ)^p by positivity]
  have hc0 : 8≤112/q^4 := (le_div_iff₀ (by positivity)).2 (by
    linarith [pow_le_one₀ (n:=4) hq.le hq1])
  calc
    _ ≤ ∑ _ : Clock p,8*(M:ℝ)^2 := Finset.sum_le_sum (fun j _=>hB j)
    _ = 8*((Fintype.card (Clock p):ℝ)*(M:ℝ)^2) := by simp; ring
    _ ≤ 8*(Fintype.card (Cube p):ℝ) := mul_le_mul_of_nonneg_left hcard (by norm_num)
    _ ≤ _ := by unfold rowBound; rw [mul_comm 8]; gcongr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
def identityReads (p : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Reads p E E :=
  ⟨ContinuousLinearMap.id ℝ E,fun _=>0,fun _=>0⟩

theorem initialB_time_derivative (F : Frame p q L E) (x z : E) (t : ℝ) :
    HasDerivAt (fun u=>initialB F (identityReads p E) (2*u) (x,z))
      (∑ j, rate p t j • F.force (rootRadius p j) (F.rootSolve x z j)) t := by
  let f := fun j : Clock p=>F.force (rootRadius p j) (F.rootSolve x z j)
  have hj (j : Clock p) : HasDerivAt (fun t=>initialWeight p (2*t) j • f j)
      (rate p t j • f j) t := (initialWeight_time_derivative p t j).smul_const (f j)
  have h := (hasDerivAt_const t z).add (HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>hj j))
  rw [zero_add] at h
  exact h

end
end ColdStartV13.VisitInitialMarkedReadWeights
#print axioms ColdStartV13.VisitInitialMarkedReadWeights.weights_row
#print axioms ColdStartV13.VisitInitialMarkedReadWeights.initialB_time_derivative
