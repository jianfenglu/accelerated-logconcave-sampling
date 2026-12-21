import ColdStartV13.FreshClockPrecision

/-! Local fresh certificate on the exact controller coefficients. The
remaining analytic input is the residual of the exact ideal nodal
centers in the fitted affine equation, plus the pure derivative
bound for their output-clock force. -/
namespace ColdStartV13.FreshLocalCertificate

open ColdStartV13.Precision ColdStartV13.QuadratureTensor ColdStartV13.Quadrature
open ColdStartV13.FreshClockPrecision ColdStartV13.VisitClockFit ColdStartV13.VisitClockCancellation
open ColdStartV13.InitialClockResidual ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitController
open scoped NNReal BigOperators
open Set
noncomputable section

variable {A K s C d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Exact source table map and clock output. Neither an error bound for
already-fitted force samples nor vanishing fitted start error is assumed.
The former follows from half contraction of the actual row system;
the latter is the exact zero-gain controller row. -/
theorem scheduled_local_center_and_clock {B : ℝ}
    (hk : 84≤K) (hkdy : K=2^s) (hKA : A^2≤K)
    (hA : 1+2*(3+3*C+9)≤A) (hd : (d:ℝ)≤W K)
    (hB : 0≤B) (hB' : B≤√(d:ℝ)*(bits A K s:ℝ)^(C*bits A K s))
    (x W₀ G Qzero : V) (r δ R : ℝ) (hδ : 0≤δ)
    (force : Cube (s*A)→V→V) {a m : NNReal} (ha : (a:ℝ)≤1)
    (hf : ∀ j, LipschitzWith a (force j))
    (hrow : ∀ i, ∑ j, |coefficient (s*A) r δ R (bits A K s) i j|≤(m:ℝ))
    (hc : (a:ℝ)*(m:ℝ)≤1/2)
    (Ystar : Cube (s*A)→V) (Gstar : ℝ→V) (hG : Gstar 0=G)
    {f : ℝ→V} (cert : SliceCertificate (bits A K s-4) f B)
    (hdG : ∀ u∈Icc (0:ℝ) 1, HasDerivAt Gstar (δ • (Qzero-f u)) u)
    (hZeroForce : ∀ i : Clock (s*A), force (startIndex i) x=Qzero)
    (hSamples : ∀ i : Clock (s*A), f (node ((2^(s*A))^2) i)=
      force (outIndex i) (Ystar (outIndex i))) :
    let T := coefficient (s*A) r δ R (bits A K s)
    let rhs := fun i : Cube (s*A) => x+(r*tAt (s*A) R i) • W₀+
      (r*θAt (s*A) R (bits A K s) i) • G
    let hcn : a*m<1 := by exact_mod_cast (show (a:ℝ)*(m:ℝ)<1 by linarith)
    let Y := solve T force hf hrow hcn rhs
    let Q := fun j => force j (Y j)
    (∀ i, ‖rhs i-(residual T force Ystar) i‖≤ε₀ A K^9) →
    (∀ j, ‖Y j-Ystar j‖≤ε₀ A K^8) ∧
    (∀ j, ‖Q j-force j (Ystar j)‖≤ε₀ A K^8) ∧
    ‖(G+δ • (∑ j, gRow (s*A) 1 j • Q j))-Gstar 1‖ ≤ δ*ε₀ A K^8 := by
  intro T rhs hcn Y Q hres
  let e := ε₀ A K
  have hs : 4≤s := exponent_ge_four (by omega) hkdy
  have hp : 1≤s*A := Nat.mul_pos (by omega) (by omega)
  obtain ⟨he,he4⟩ := precision_positive_small (by omega) hkdy (show 1≤A by omega)
  have he' : 3*e^9≤e^8 := by
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_right (show 3*e≤1 by linarith only [he4]) (pow_nonneg he.le 8)
    linarith only [h]
  have hEq : (2:ℕ)^(s*A)=M₀ A K := (M₀_dyadic hkdy).symm
  have hM : M₀ A K≤(2^(s*A))^2+1 := by
    rw [← hEq]
    exact (Nat.le_self_pow (by norm_num : (2:ℕ)≠0) _).trans (Nat.le_succ _)
  have hg : 2*((bits A K s-4)+4)≤M₀ A K :=
    bits_freq (by omega) hkdy hKA (by omega)
  have hD : ‖rhs-residual T force Ystar‖≤e^9 :=
    (pi_norm_le_iff_of_nonneg (pow_nonneg he.le 9)).mpr hres
  have hHalf : 1/2≤1-(a:ℝ)*(m:ℝ) := by linarith
  have hY : ‖Y-Ystar‖≤2*e^9 := by
    have hh := row_residual_bound T force hf hrow hcn rhs Ystar
    change ‖Y-Ystar‖≤_ at hh
    refine hh.trans ((div_le_div_of_nonneg_right hD (by linarith)).trans ?_)
    exact (div_le_div_of_nonneg_left (pow_nonneg he.le 9) (by norm_num) hHalf).trans_eq (by ring)
  have hYi (j : Cube (s*A)) : ‖Y j-Ystar j‖≤2*e^9 :=
    (norm_le_pi_norm (Y-Ystar) j).trans hY
  have hQ (j : Cube (s*A)) : ‖Q j-force j (Ystar j)‖≤2*e^9 := by
    refine ((hf j).norm_sub_le (Y j) (Ystar j)).trans ?_
    exact (mul_le_mul_of_nonneg_left (hYi j) (NNReal.coe_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity) ha)
  have hzero (i : Clock (s*A)) : Q (startIndex i)=Qzero := by
    obtain ⟨hgain,hangle,_⟩ := start_geometry hp R (bits A K s) i
    have hY₀ := congrFun (solve_eq T force hf hrow hcn rhs) (startIndex i)
    change Y (startIndex i) = rhs (startIndex i)+feedback T force Y (startIndex i) at hY₀
    have hRight : rhs (startIndex i)=x := by dsimp [rhs]; simp [hgain,hangle]
    have hRow (j : Cube (s*A)) : T (startIndex i) j=0 := by
      dsimp only [T,VisitCoefficients.coefficient]
      simp only [hgain,hangle,mul_zero,zero_smul,Pi.zero_apply,add_zero]
    have hx : Y (startIndex i)=x := by
      rw [hY₀,hRight]
      simp [feedback,hRow]
    change force (startIndex i) (Y (startIndex i))=Qzero
    rw [hx,hZeroForce]
  have hquad := (common_fit_budget hk hkdy hKA hA hd hB hB').2.2
  have hquad' : (1+valueNorm ((2^(s*A))^2))*baseError (M₀ A K) (bits A K s-4) B≤e^9 := by
    rw [hEq]
    exact hquad
  have hOut (i : Clock (s*A)) : ‖Q (outIndex i)-f (node ((2^(s*A))^2) i)‖≤2*e^9 := by
    rw [hSamples i]
    exact hQ _
  have hClock := clock_fit_of_exact_gain hp hM hg Gstar Qzero δ Q hzero hB cert hdG hOut
  rw [hG,abs_of_nonneg hδ] at hClock
  have ht : 2*e^9≤e^8 := by linarith only [he',pow_nonneg he.le 9]
  refine ⟨fun j => (hYi j).trans ht,fun j => (hQ j).trans ht,hClock.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hδ
  linarith only [hquad',he']

end
end ColdStartV13.FreshLocalCertificate

#print axioms ColdStartV13.FreshLocalCertificate.scheduled_local_center_and_clock
