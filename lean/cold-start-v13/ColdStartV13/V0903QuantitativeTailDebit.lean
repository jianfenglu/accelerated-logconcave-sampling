import ColdStartV13.V0903QuantitativeTail
import ColdStartV13.VisitLengthEnds

/-! Explicit tail-to-regularizer payment in the final projection estimate.
The rough price q⁻⁵⁷⁷ is paid by the literal length-density tail, not
left as a factor multiplying the physical entropy or path maximum. -/
namespace ColdStartV13.V0903QuantitativeTailDebit
open MeasureTheory Real ClockScheduledHstarPrice VisitLengthEnds
noncomputable section

theorem dyadic {d:ℕ} (D:Data d) :
    (2:ℝ)^(-4*(D.L:ℝ))=(Precision.ε₀ D.A D.k)^4 := by
  have e : Precision.ε₀ D.A D.k=((2:ℝ)^D.L)⁻¹ := Precision.ε₀_dyadic D.k16 (show D.k=2^D.s from rfl)
  rw [e,inv_pow,←Real.rpow_natCast (2:ℝ),←Real.rpow_natCast ((2:ℝ)^(D.L:ℝ))]
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  congr 1
  push_cast
  ring

/-- Direct extraction of the needed step-size inequality from the actual
selected original schedule; no restriction on the size of the history. -/
theorem scale {d:ℕ} (D:Data d) :
    let e:=Precision.ε₀ D.A D.k
    let ξ:=Precision.ξ D.A D.k D.κ
    0<e ∧ e≤1 ∧ e^2≤ξ := by
  intro e ξ
  let N:=Precision.steps D.A D.k D.s D.κ
  have hκ:0≤D.κ:=zero_le_one.trans D.hk
  have hk:1≤D.k:=(by decide : 1≤16).trans D.k16
  have he:0<e:=Precision.ε₀_pos hk
  have ee:e=((2:ℝ)^D.L)⁻¹:=Precision.ε₀_dyadic D.k16 rfl
  have h₁:e≤1:=by rw [ee,inv_le_one₀ (by positivity)];exact one_le_pow₀ (by norm_num)
  have hx:0<ξ:=mul_pos (by norm_num) (sqrt_pos.mpr (Precision.m_pos hk hκ))
  have g:= (Precision.selected_small_growth (d:=d) D.hA hκ D.hku).2.2.2.2.2.2
  change (N:ℝ)+sqrt ((d:ℝ)*(D.L:ℝ)/Precision.m D.A D.k D.κ)≤e^(-(1/16:ℝ)) at g
  have n:(N:ℝ)≤e^(-(1/16:ℝ)) := (le_add_of_nonneg_right (sqrt_nonneg _)).trans g
  have t:(D.A:ℝ)*(D.L:ℝ)≤(N:ℝ)*ξ:=(div_le_iff₀ hx).mp (Nat.le_ceil _)
  have a:(1:ℝ)≤D.A:=by exact_mod_cast (show 1≤D.A by have h:=D.hA;omega)
  have b:(1:ℝ)≤D.L:=by exact_mod_cast D.pars.2.2
  have hi:ξ⁻¹≤(N:ℝ):=by
    rw [←one_div,div_le_iff₀ hx]
    exact (one_le_mul_of_one_le_of_one_le a b).trans t
  have c:e^(-(1/16:ℝ))≤(e^2)⁻¹:=by
    rw [←Real.rpow_natCast e,←Real.rpow_neg he.le]
    apply rpow_le_rpow_of_exponent_ge he h₁
    norm_num
  exact ⟨he,h₁,(inv_le_inv₀ hx (sq_pos_of_pos he)).mp ((hi.trans n).trans c)⟩

theorem ends {d:ℕ} (D:Data d) {I K:ℝ}(i:0≤I)(k:0≤K) :
    let e:=Precision.ε₀ D.A D.k
    let ξ:=Precision.ξ D.A D.k D.κ
    let R:=(1/32:ℝ)^2/128*I+ξ*K
    (2:ℝ)^(-4*(D.L:ℝ))*(1+I+K)≤e^2+131072*R := by
  intro e ξ R
  obtain ⟨he,h₁,hs⟩:=scale D
  change e^2≤ξ at hs
  have small:e^2≤1:=pow_le_one₀ he.le h₁
  have sq:e^4≤e^2:=by
    rw [show (4:ℕ)=2+2 by decide,pow_add]
    exact mul_le_of_le_one_right (sq_nonneg _) small
  rw [dyadic D]
  change e^4*(1+I+K)≤_
  have i₀:=mul_le_of_le_one_left i (sq.trans small)
  have k₀:=mul_le_mul_of_nonneg_right (sq.trans hs) k
  have kk:0≤ξ*K:=mul_nonneg ((sq_nonneg e).trans hs) k
  dsimp only [R]; nlinarith only [sq,i₀,k₀,kk]

theorem rough {d:ℕ} (D:Data d) {I K:ℝ}(i:0≤I)(k:0≤K) :
    tailConstant D.L*(D.q⁻¹^577*(1+K)+I)≤
      (5529600*exp 1)*((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K)) := by
  let l:ℝ:=D.L
  have hl:0≤l:=by dsimp [l];positivity
  have hq:D.q⁻¹^577≤(2:ℝ)^l:=by
    simpa only [l,Real.rpow_natCast] using V0903QuantitativeTail.qbound D
  have z:(1:ℝ)≤(2:ℝ)^l:=Real.one_le_rpow (by norm_num) hl
  have b:D.q⁻¹^577*(1+K)+I≤(2:ℝ)^l*(1+I+K):=by
    nlinarith only [mul_le_mul_of_nonneg_right hq (show 0≤1+K by linarith),
      le_mul_of_one_le_left i z]
  have p: (2:ℝ)^(-30*l)*(2:ℝ)^l≤(2:ℝ)^(-4*l):=by
    rw [←rpow_add (by norm_num : (0:ℝ)<2)]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  unfold tailConstant
  change 5529600*exp 1*(2:ℝ)^(-30*l)*_≤_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ (2:ℝ)^(-30*l)*((2:ℝ)^l*(1+I+K)):=mul_le_mul_of_nonneg_left b (by positivity)
    _ ≤ _:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right p (by linarith)
end
end ColdStartV13.V0903QuantitativeTailDebit
#assert_standard_axioms ColdStartV13.V0903QuantitativeTailDebit.dyadic
#assert_standard_axioms ColdStartV13.V0903QuantitativeTailDebit.scale
#assert_standard_axioms ColdStartV13.V0903QuantitativeTailDebit.ends
#assert_standard_axioms ColdStartV13.V0903QuantitativeTailDebit.rough
