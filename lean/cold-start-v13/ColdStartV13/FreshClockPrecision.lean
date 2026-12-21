import ColdStartV13.PrecisionTail
import ColdStartV13.InitialClockResidual
import ColdStartV13.VisitClockFit

/-! Explicit source precision for initial and local clock fits.
All algebraic losses are paid by the existing dyadic exponent; the
only analytic input is the actual Banach-valued derivative certificate. -/
namespace ColdStartV13.FreshClockPrecision
open ColdStartV13.Precision ColdStartV13.QuadratureTensor ColdStartV13.Quadrature
open ColdStartV13.QuadratureError ColdStartV13.QuadratureFitTransfer
open ColdStartV13.VisitClockFit ColdStartV13.InitialClockResidual
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ImplicitRowMap ColdStartV13.VisitClockCancellation
open scoped NNReal BigOperators
open Set

noncomputable section

variable {A K s C b d : ℕ}

theorem precision_positive_small (hk : 16≤K) (h : K=2^s) (hA : 1≤A) :
    0<ε₀ A K ∧ ε₀ A K≤1/4 := by
  rw [ε₀_dyadic hk h]
  have hp : 2 ≤ bits A K s := by
    have hh := (bits_lower hk h hA).1
    nlinarith only [hh,hk]
  have hh : (4:ℝ)≤(2:ℝ)^bits A K s := by
    exact (show (4:ℝ)=(2:ℝ)^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp)
  exact ⟨by positivity,by simpa using inv_anti₀ (by norm_num : (0:ℝ)<4) hh⟩

/-- The common coefficient budget available simultaneously to the
normalized initial fit, its first slope, and the local time primitive. -/
theorem common_fit_budget {B : ℝ}
    (hk : 84≤K) (hkdy : K=2^s) (hKA : A^2≤K)
    (hA : 1+2*(3+3*C+b)≤A) (hd : (d:ℝ)≤W K)
    (hB : 0≤B) (hB' : B≤√(d:ℝ)*(bits A K s:ℝ)^(C*bits A K s)) :
    let M := M₀ A K
    let k := bits A K s-4
    (1+8*(M:ℝ)^2)*baseError M k B≤ε₀ A K^b ∧
    (2+32*(M:ℝ)^5)*baseError M k B≤ε₀ A K^b ∧
    (1+valueNorm (M^2))*baseError M k B≤ε₀ A K^b := by
  intro M k
  let L := bits A K s
  have hA1 : 1≤A := by omega
  have hM : 1≤M := Nat.pow_pos (by omega)
  have hm : (1:ℝ)≤M := by exact_mod_cast hM
  have hL : 4≤L := by
    have ht := (bits_lower (by omega : 16≤K) hkdy hA1).1
    nlinarith only [ht,hk]
  let E := baseError M k B
  have hE : 0≤E := by unfold E baseError; positivity
  have hcommon : (42:ℝ)*(M:ℝ)^8*E≤ε₀ A K^b := by
    apply le_trans _ (tensor_decay hk hkdy hKA hA hd)
    dsimp only [E,baseError,k]
    rw [Nat.cast_sub hM,Nat.cast_one,show bits A K s-4+1=bits A K s-3 by omega]
    calc
      _ ≤ (42:ℝ)*(M:ℝ)^8*(2*(√(d:ℝ)*(L:ℝ)^(C*L))/((M:ℝ)-1)^(L-3)) := by
        gcongr
      _ = _ := by dsimp only [M,L]; ring
  have h8 : (1:ℝ)≤(M:ℝ)^8 := one_le_pow₀ hm
  have h82 : (M:ℝ)^2≤(M:ℝ)^8 := pow_le_pow_right₀ hm (by decide)
  have h85 : (M:ℝ)^5≤(M:ℝ)^8 := pow_le_pow_right₀ hm (by decide)
  refine ⟨(mul_le_mul_of_nonneg_right (by linarith only [h8,h82]) hE).trans hcommon,
    (mul_le_mul_of_nonneg_right (by linarith only [h8,h85]) hE).trans hcommon,?_⟩
  unfold valueNorm
  rw [Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right (by linarith only [h8,h82]) hE).trans hcommon

/-- Explicit reserve for a constant and a q-polynomial read/normalizing
loss. Since ε₀≤q, a power of q⁻¹ never costs more than the same
power of ε₀⁻¹. -/
theorem absorb_readout {q e x P : ℝ} {m b : ℕ}
    (he : 0<e) (heq : e≤q)
    (hP : 0≤P) (hP' : P≤(q^m)⁻¹) (hx : x≤e^(b+m)) :
    P*x≤e^b := by
  have hqep : (q^m)⁻¹≤(e^m)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ he.le heq _)
  calc
    _ ≤ P*e^(b+m) := mul_le_mul_of_nonneg_left hx hP
    _ ≤ (e^m)⁻¹*e^(b+m) := mul_le_mul_of_nonneg_right (hP'.trans hqep) (by positivity)
    _ = _ := by rw [pow_add,mul_left_comm (e^m)⁻¹,inv_mul_cancel₀ (pow_ne_zero _ he.ne'),mul_one]

section Banach
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Scheduled initial center error on the real Fejér table in a Banach
space. At half contraction the residual factor is ≤1 after the
source c²=1/4, so there is no additional precision loss. -/
theorem scheduled_initial_center {B : ℝ}
    (hk : 84≤K) (hkdy : K=2^s) (hKA : A^2≤K)
    (hA : 1+2*(3+3*C+b)≤A) (hd : (d:ℝ)≤W K)
    (hB : 0≤B) (hB' : B≤√(d:ℝ)*(bits A K s:ℝ)^(C*bits A K s))
    (X Z : V) {f : ℝ→V} (cert : SliceCertificate (bits A K s-4) f B)
    (force : Clock (s*A)→V→V) {a m : NNReal}
    (hf : ∀ j, LipschitzWith a (force j))
    (hrow : ∀ i, ∑ j, |rootMatrix (s*A) i j|≤(m:ℝ))
    (hc : (a:ℝ)*(m:ℝ)≤1/2)
    (hSamples : ∀ i : Clock (s*A), f (node ((2^(s*A))^2) i)=
      force i (idealRoot X Z f (node ((2^(s*A))^2) i))) :
    let hcn : a*m<1 := by exact_mod_cast (show (a:ℝ)*(m:ℝ)<1 by linarith)
    let rhs := fun i : Clock (s*A) => X+(node ((2^(s*A))^2) i/2) • Z
    let Y := fun i : Clock (s*A) => idealRoot X Z f (node ((2^(s*A))^2) i)
    ‖solve (rootMatrix (s*A)) force hf hrow hcn rhs-Y‖≤ε₀ A K^b := by
  intro hcn rhs Y
  have hs : 4≤s := exponent_ge_four (by omega) hkdy
  have hp : 1≤s*A := Nat.mul_pos (by omega) (by omega)
  have hEq : (2:ℕ)^(s*A)=M₀ A K := (M₀_dyadic hkdy).symm
  have hg : 2*((bits A K s-4)+4)≤2^(s*A) := by
    rw [hEq]
    exact bits_freq (by omega) hkdy hKA (by omega)
  have hFit := initial_clock_fit_bound hp hg X Z hB cert force hf hrow hcn hSamples
  have hBudget := (common_fit_budget hk hkdy hKA hA hd hB hB').1
  let T := (1+8*((M₀ A K:ℕ):ℝ)^2)*baseError (M₀ A K) (bits A K s-4) B
  have hNum : 0≤T := by unfold T baseError; positivity
  refine hFit.trans ?_
  simp only [hEq]
  change T/4/(1-(a:ℝ)*(m:ℝ)) ≤ _
  refine (show T/4/(1-(a:ℝ)*(m:ℝ))≤T from ?_).trans hBudget
  apply (div_le_iff₀ (by linarith : 0<1-(a:ℝ)*(m:ℝ))).2
  calc
    T/4 ≤ T*(1/2) := by linarith
    _ ≤ T*(1-(a:ℝ)*(m:ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hNum

end Banach
end
end ColdStartV13.FreshClockPrecision

#print axioms ColdStartV13.FreshClockPrecision.common_fit_budget
#print axioms ColdStartV13.FreshClockPrecision.scheduled_initial_center
