import ColdStartV13.VisitCoefficients
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Eq. (grade), including the all-order relative derivative factor
and the literal scheduled minimum physical observation radius. -/
namespace ColdStartV13.VisitGradeAll
open Set Real
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitValidity ColdStartV13.Precision ColdStartV13.VisitScales
noncomputable section

private theorem affine_power_iteratedDeriv (M j : ℕ) (α v : ℝ) :
    iteratedDeriv j (fun x : ℝ => (1-α*x)^M) v =
      α^j*((-1:ℝ)^j*((M.descFactorial j:ℕ):ℝ)*(1-α*v)^(M-j)) := by
  let f := fun x : ℝ => (1-x)^M
  have hF : ContDiff ℝ (j:WithTop ℕ∞) f := (contDiff_const.sub contDiff_id).pow M
  have hS := congrFun (iteratedDeriv_comp_const_mul hF α) v
  have hR := congrFun (iteratedDeriv_comp_const_sub
      (f:=fun x : ℝ => x^M) (n:=j) (s:=(1:ℝ))) (α*v)
  change iteratedDeriv j (fun x : ℝ => (1-α*x)^M) v =
    α^j * iteratedDeriv j (fun x : ℝ => (1-x)^M) (α*v) at hS
  rw [hS,show iteratedDeriv j (fun x : ℝ => (1-x)^M) (α*v) =
      (-1:ℝ)^j • iteratedDeriv j (fun x : ℝ => x^M) (1-α*v) from hR,
      iteratedDeriv_pow,smul_eq_mul]
  ring

/-- Exact all-order estimate, including degrees past the polynomial
cutoff, where the derivative vanishes. -/
theorem grade_iterated_bound {p j : ℕ} {R L v : ℝ}
    (hj : 0<j) (hv : v∈Icc (0:ℝ) 1)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p R≤L) (hαhalf : alpha p R≤1/2) :
    |iteratedDeriv j (time p R) v|≤(2*L)^j*(1-time p R v) := by
  let M : ℕ := 2^p
  let α := alpha p R
  let y := 1-α*v
  have hα0 : 0≤α := (alpha_bounds p R).1
  have hy : (1/2:ℝ)≤y := by
    unfold y
    linarith [mul_le_of_le_one_right hα0 hv.2]
  have hy0 : 0≤y := by linarith
  have hL : 0≤L := (mul_nonneg (by positivity) hα0).trans hα
  have hOne : 1-time p R v=y^M := by unfold time y M α; ring
  have hD : |iteratedDeriv j (time p R) v|=α^j*(↑(M.descFactorial j):ℝ)*y^(M-j) := by
    change |iteratedDeriv j (fun x : ℝ => 1-(1-α*x)^M) v|=_
    rw [iteratedDeriv_const_sub hj,iteratedDeriv_neg,abs_neg,affine_power_iteratedDeriv]
    have hyEq : 1-α*v=y := rfl
    simp only [hyEq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg hα0,abs_of_nonneg (show 0≤(↑(M.descFactorial j):ℝ) by positivity),
      abs_of_nonneg hy0]
    ring
  rw [hD,hOne]
  by_cases hm : j≤M
  · have hDesc : (↑(M.descFactorial j):ℝ) ≤ (M:ℝ)^j := by exact_mod_cast M.descFactorial_le_pow j
    have hProd : α^j*(↑(M.descFactorial j):ℝ) ≤ L^j := by
      calc
        _ ≤ α^j*(M:ℝ)^j := mul_le_mul_of_nonneg_left hDesc (pow_nonneg hα0 _)
        _ = ((M:ℝ)*α)^j := by rw [mul_pow,mul_comm]
        _ ≤ L^j := pow_le_pow_left₀ (mul_nonneg (by positivity) hα0) hα _
    have hLY : L≤2*L*y := by nlinarith [mul_nonneg hL (sub_nonneg.mpr hy)]
    calc
      _ ≤ L^j*y^(M-j) := mul_le_mul_of_nonneg_right hProd (pow_nonneg hy0 _)
      _ ≤ ((2*L)*y)^j*y^(M-j) := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hL hLY _) (pow_nonneg hy0 _)
      _ = (2*L)^j*y^M := by rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hm),Nat.cast_zero,mul_zero,zero_mul]
    positivity

/-- Bounds for a genuine source-scheduled row, including the
gap used for the first derivative and the unrelaxed physical
radius rR/√2 over the entire closed chart. -/
theorem scheduled_grade_all {A K s k : ℕ} {row : Row}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hcut : A^2≤K)
    (live : Actual A K s k row) (hd : k<K/2) :
    let p := s*A
    let L : ℝ := bits A K s
    let q := Precision.q A K
    let R := row.ρ q
    1/2≤row.δ ∧ q^2≤R ∧ R≤1/2 ∧
      ((2:ℝ)^(bits A K s))⁻¹≤q^4/2 ∧ q^4/2≤1-endpoint R ∧
      (↑(2^p:ℕ):ℝ)*alpha p R≤L ∧
      (∀ j : ℕ, 0<j → ∀ v∈Icc (0:ℝ) 1,
        |iteratedDeriv j (time p R) v|≤(2*L)^j*(1-time p R v)) ∧
      ∀ v∈Icc (0:ℝ) 1, ∀ z∈Icc (0:ℝ) 1,
        row.r*R/Real.sqrt 2≤row.r*radial (time p R v) (tilt R L z) := by
  intro p L q R
  let P := fixed_parameters hA hK hdy hcut
  obtain ⟨hRgood,_,hδ,_,hR,hR1⟩ := (live.made P (by omega) hd).sizes P hd
  obtain ⟨hα,hprec⟩ := scheduled_precision P (by omega) hR hR1
  have hq : 0<q ∧ q≤1/2 := P.q_range
  have hr : 0<row.r := (pow_pos hq.1 _).trans_le hRgood
  have hR0 : 0<R := (pow_pos hq.1 _).trans_le hR
  have hL : 2≤L := by
    have hk' : (16:ℝ)≤K := by exact_mod_cast hK
    nlinarith [P.bits_sq]
  let M : ℝ := ↑(2^p:ℕ)
  have hM1 : 1≤M := by
    change (1:ℝ)≤(↑(2^p:ℕ):ℝ)
    exact_mod_cast (show 1≤(2^p:ℕ) from Nat.one_le_pow _ _ (by decide))
  have hL0 : 0≤L := by linarith
  have hL2 : 0≤L^2-2 := by nlinarith [sq_nonneg (L-2)]
  have hL3 : 2*L≤L^3 := by nlinarith [mul_nonneg hL0 hL2]
  have hMtwo : 2*L≤M := hL3.trans (hprec.trans ((Real.sqrt_le_self_iff.mpr (Or.inr hM1))))
  have ha' : alpha p R≤1/2 := by
    have hM : 0<M := by linarith
    have hLhalf : L≤M/2 := by linarith
    have hMa : M*alpha p R≤M/2 := (show M*alpha p R≤L from hα).trans hLhalf
    apply (mul_le_mul_iff_of_pos_left hM).mp
    linarith only [hMa]
  have hGap : q^4/2≤1-endpoint R := by
    have hRsq : R^2≤1/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR1) (by positivity : 0≤1/2+R)]
    have hs : (endpoint R)^2=1-R^2 := sq_sqrt (by linarith)
    have hQsq : q^4≤R^2 := by
      rw [show q^4=(q^2)^2 by ring]
      exact pow_le_pow_left₀ (by positivity) hR _
    nlinarith [sq_nonneg (1-endpoint R)]
  have hExp : ((2:ℝ)^(bits A K s))⁻¹≤q^4/2 := by
    have hK' : 32≤K := by
      have hN : (32:ℝ)≤K := by linarith [P.upper]
      exact_mod_cast hN
    rw [← ε₀_dyadic hK hdy]
    change q^(K/4)≤q^4/2
    refine (pow_le_pow_of_le_one hq.1.le (by linarith [hq.2]) (show 5≤K/4 by omega)).trans ?_
    rw [show (5:ℕ)=4+1 by decide,pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hq.2 (pow_nonneg hq.1.le 4)]
  refine ⟨hδ,hR,hR1,hExp,hGap,hα,fun j hj v hv => grade_iterated_bound hj hv hα ha',?_⟩
  intro v hv z hz
  obtain ⟨ht0,ht1⟩ := time_bounds p R hv.1 hv.2
  have hAngle : |tilt R L z|≤R^2/L := tilt_abs (by linarith) hz.1 hz.2
  have hGeom : Geometry R L (time p R v) (tilt R L z) :=
    ⟨hR0,hR1,hL,ht0,ht1,hAngle⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hGeom.radial_bounds.2.1 hr.le

end
end ColdStartV13.VisitGradeAll

#print axioms ColdStartV13.VisitGradeAll.grade_iterated_bound
#print axioms ColdStartV13.VisitGradeAll.scheduled_grade_all
