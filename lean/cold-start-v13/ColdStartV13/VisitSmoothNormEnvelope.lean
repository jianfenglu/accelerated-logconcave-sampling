import ColdStartV13.VisitFiniteNorming
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth pointwise majorization of a norm on a compact range,
retaining derivative norm at most one. This supplies admissible
operator-norm denominator tests for the Appendix B Gram bootstrap. -/
namespace ColdStartV13.VisitSmoothNormEnvelope

open Real Finset Set ContinuousLinearMap
open ColdStartV13.VisitFiniteNorming
open scoped ContDiff
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def normSum (s : Finset (F →L[ℝ] ℝ)) (k : ℝ) (x : F) := ∑ l ∈ s, exp (k*l x)

def softNorm (s : Finset (F →L[ℝ] ℝ)) (k : ℝ) (x : F) := k⁻¹*log (normSum s k x)

theorem normSum_pos {s : Finset (F →L[ℝ] ℝ)} (hs : s.Nonempty) (k : ℝ) (x : F) :
    0 < normSum s k x := by
  obtain ⟨l,hl⟩ := hs
  exact (exp_pos _).trans_le (single_le_sum (fun g _ => (exp_pos (k*g x)).le) hl)

theorem softNorm_contDiff {s : Finset (F →L[ℝ] ℝ)} (hs : s.Nonempty) (k : ℝ) :
    ContDiff ℝ ∞ (softNorm s k) := by
  have hZ : ContDiff ℝ ∞ (normSum s k) :=
    ContDiff.sum (s:=s) fun (l : F →L[ℝ] ℝ) _ => (contDiff_const.mul l.contDiff).exp
  exact contDiff_const.mul (hZ.log (fun x => (normSum_pos hs k x).ne'))

theorem softNorm_member_le {s : Finset (F →L[ℝ] ℝ)} {k : ℝ} (hk : 0 < k)
    (x : F) {l : F →L[ℝ] ℝ} (hl : l ∈ s) : l x ≤ softNorm s k x := by
  have ht : exp (k*l x) ≤ normSum s k x :=
    single_le_sum (fun l _ => (exp_pos (k*l x)).le) hl
  have h := log_le_log (exp_pos _) ht
  rw [log_exp] at h
  unfold softNorm
  calc
    _ = k⁻¹*(k*l x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hk.le)

theorem softNorm_upper {s : Finset (F →L[ℝ] ℝ)} (hs : s.Nonempty) {k : ℝ} (hk : 0 < k)
    (hL : ∀ l ∈ s, ‖l‖ ≤ 1) (x : F) :
    softNorm s k x ≤ ‖x‖+(log (s.card:ℝ))/k := by
  have hN : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have hU : normSum s k x ≤ (s.card:ℝ)*exp (k*‖x‖) := by
    unfold normSum
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro l hl
    apply exp_le_exp_of_le
    have hA := (le_abs_self (l x)).trans (l.le_opNorm x)
    exact mul_le_mul_of_nonneg_left (hA.trans
      ((mul_le_mul_of_nonneg_right (hL l hl) (norm_nonneg x)).trans_eq (one_mul _))) hk.le
  have hf := log_le_log (normSum_pos hs k x) hU
  rw [log_mul hN.ne' (exp_pos _).ne',log_exp] at hf
  exact (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hk.le)).trans_eq (by field_simp [hk.ne']; ring)

set_option maxHeartbeats 200000 in
theorem softNorm_derivative (s : Finset (F →L[ℝ] ℝ)) (hs : s.Nonempty) {k : ℝ} (hk : 0 < k)
    (hL : ∀ l ∈ s, ‖l‖ ≤ 1) (x : F) : ‖fderiv ℝ (softNorm s k) x‖ ≤ 1 := by
  let Z := normSum s k x
  have hZ : 0 < Z := normSum_pos hs k x
  let L : F →L[ℝ] ℝ := ∑ l ∈ s, exp (k*l x) • (k • l)
  have hA : HasFDerivAt (normSum s k) L x := by
    unfold normSum L
    exact HasFDerivAt.fun_sum (u:=s) fun (l : F →L[ℝ] ℝ) _ => (l.hasFDerivAt.const_mul k).exp
  have hLog := (hA.log hZ.ne').const_mul k⁻¹
  have hDiff : fderiv ℝ (softNorm s k) x = k⁻¹ • (Z⁻¹ • L) := hLog.fderiv
  have hSL : ‖L‖ ≤ k*Z := by
    unfold L
    refine (norm_sum_le _ _).trans ?_
    have hE (l : F →L[ℝ] ℝ) (hl : l ∈ s) :
        ‖exp (k*l x) • (k • l)‖ ≤ k*exp (k*l x) := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg hk.le]
      have hB := mul_le_mul_of_nonneg_left (hL l hl) hk.le
      have hC := mul_le_mul_of_nonneg_left hB (exp_pos (k*l x)).le
      nlinarith only [hC]
    apply (sum_le_sum hE).trans_eq
    simp only [←mul_sum]
    rfl
  rw [hDiff,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),
    Real.norm_of_nonneg (inv_nonneg.mpr hZ.le)]
  calc
    _ ≤ k⁻¹*(Z⁻¹*(k*Z)) := by gcongr
    _ = 1 := by field_simp

theorem smooth_norm_envelope {K : Set F} (hC : IsCompact K) {e : ℝ} (he : 0 < e) :
    ∃ r : F → ℝ, ContDiff ℝ ∞ r ∧ (∀ x, ‖fderiv ℝ r x‖ ≤ 1) ∧
      ∀ x ∈ K, ‖x‖ < r x ∧ r x ≤ ‖x‖+e := by
  let a := e/3
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨s,hs,hL,hK⟩ := finite_norming_family hC ha
  let n : ℝ := s.card
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hs.card_pos
  have hlog : 0 ≤ log n := log_nonneg hn
  let k := (1+log n)/a
  have hk : 0 < k := by dsimp [k]; positivity
  have hU : log n/k ≤ a := by
    apply (div_le_iff₀ hk).mpr
    have hh : a*k = 1+log n := by dsimp [k]; field_simp
    rw [hh]
    linarith
  let r := fun x => softNorm s k x+2*a
  refine ⟨r,(softNorm_contDiff hs k).add contDiff_const,?_,?_⟩
  · intro x
    have hD := ((softNorm_contDiff hs k).differentiable (by decide) x).hasFDerivAt.add_const (2*a)
    change ‖fderiv ℝ (fun x => softNorm s k x+2*a) x‖ ≤ 1
    rw [hD.fderiv]
    exact softNorm_derivative s hs hk hL x
  · intro x hx
    obtain ⟨l,hl,hxL⟩ := hK x hx
    have hLo := softNorm_member_le hk x hl
    have hHi := softNorm_upper hs hk hL x
    dsimp [r]
    change softNorm s k x ≤ ‖x‖+log n/k at hHi
    have he' : e = 3*a := by dsimp [a]; ring
    constructor <;> linarith

theorem smooth_norm_majorant_for_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E → F) (hR : ContDiff ℝ 2 R) {K : Set F} (hC : IsCompact K) (hK : range R ⊆ K)
    {e : ℝ} (he : 0 < e) :
    ∃ r : E → ℝ, ContDiff ℝ 2 r ∧ (∀ x, ‖R x‖ < r x ∧ r x ≤ ‖R x‖+e) ∧
      ∀ x z, ‖fderiv ℝ r x z‖ ≤ ‖fderiv ℝ R x z‖ := by
  obtain ⟨r,hSmooth,hDer,hB⟩ := smooth_norm_envelope hC he
  refine ⟨r ∘ R,(hSmooth.of_le (by norm_num)).comp hR,fun x => hB (R x) (hK (mem_range_self x)),?_⟩
  intro x z
  have hf := ((hSmooth.differentiable (by decide) (R x)).hasFDerivAt.comp x
    (hR.differentiable (by decide) x).hasFDerivAt).fderiv
  rw [hf,comp_apply]
  exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hDer _))

end
end ColdStartV13.VisitSmoothNormEnvelope

open ColdStartV13.VisitSmoothNormEnvelope
#print axioms softNorm_derivative
#print axioms smooth_norm_envelope
#print axioms smooth_norm_majorant_for_field
