import ColdStartV13.VisitGaussianOperatorJet
namespace ColdStartV13.VisitGaussianFactorialBudget
open MeasureTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible
open ColdStartV13.VisitGaussianSplitRule ColdStartV13.VisitGaussianOperator ColdStartV13.VisitGaussianOperatorAlgebra ColdStartV13.VisitGaussianOperatorJet
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι

theorem mono_price {ρ Λ C D:ℝ} (hΛ:0≤Λ) (hC:0≤C) (hCD:C≤D)
    {s m:ℕ} {T:α→β→E→ℝ} (H:Operator ρ Λ s m C T):Operator ρ Λ s m D T:=by
  intro V hV M hM HB n hn
  apply (H V hV M hM HB n hn).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hC (hC.trans hCD)).2 hCD) hM) (pow_nonneg hΛ _)

theorem allocations_factorial {X:Type*} {j:ℕ} (w:Fin j→X):
    (∑ b:Fin j→Bool,((picks w b true).length.factorial:ℝ)*((picks w b false).length.factorial:ℝ))=((j+1).factorial:ℝ):=by
  induction j with
  | zero=>simp [picks]
  | succ j ih=>
    obtain ⟨a,w,rfl⟩:=Fin.exists_cons w
    rw [sum_heads]
    simp only [Fintype.sum_bool,pick_cons,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,
      List.length_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [←sum_add_distrib]
    have H (b:Fin j→Bool):(picks w b true).length+(picks w b false).length=j:=by simpa using (perm w b).length_eq
    have h (b:Fin j→Bool):
        (((picks w b true).length:ℝ)+1)*((picks w b true).length.factorial:ℝ)*((picks w b false).length.factorial:ℝ)+
        ((picks w b true).length.factorial:ℝ)*((((picks w b false).length:ℝ)+1)*((picks w b false).length.factorial:ℝ))=
        ((j:ℝ)+2)*(((picks w b true).length.factorial:ℝ)*((picks w b false).length.factorial:ℝ)):=by
      have he:((picks w b true).length:ℝ)+((picks w b false).length:ℝ)=(j:ℝ):=by exact_mod_cast H b
      linear_combination (((picks w b true).length.factorial:ℝ)*((picks w b false).length.factorial:ℝ))*he
    rw [sum_congr rfl (fun b _=>h b),←mul_sum,ih]
    rw [Nat.factorial_succ,Nat.cast_mul];push_cast;ring

/-- The printed L·Λ² charge for ∇δ, with the factorial derivative
weight restored at *every* derivative index j and every carried
layout. All three operator charges on T are lower-induction data.
The Gaussian divergence of T is not an input assumption. -/
theorem divergence_factorial {ρ Λ K:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hK:0<K)
    (T:α→β→ι→E→ℝ) (hT:∀ i j k,Good (T i j k))
    {j:ℕ} (d:α→β→Fin (j+1)→ι) (s m L:ℕ) (hs:(s:ℝ)≤Λ) (hj:j+1≤2*L)
    (hOut:Operator ρ Λ (s+1) m (K*((j+1).factorial:ℝ)*Λ^(j+1)) (out (diffK ρ T d)))
    (hIn:Operator ρ Λ s m (K*((j+1).factorial:ℝ)*Λ^(j+1)) (inn (diffK ρ T d)))
    (hR:∀ p,Operator ρ Λ s m (K*(j.factorial:ℝ)*Λ^j) (remainderK ρ T d p)):
    Operator ρ Λ s (m+1) ((22*(L:ℝ)*Λ^2*K)*(j.factorial:ℝ)*Λ^j) (divJet ρ T d):=by
  have Λp:0<Λ:=by linarith
  let a:=K*((j+1).factorial:ℝ)*Λ^(j+1)
  let b:=K*(j.factorial:ℝ)*Λ^j
  let u:ℝ:=(j+1:ℕ)
  have ha:0<a:=by dsimp [a];positivity
  have hb:0<b:=by dsimp [b];positivity
  have hu:0≤u:=Nat.cast_nonneg _
  have huL:u≤2*(L:ℝ):=by dsimp [u];exact_mod_cast hj
  have hstep:=step hρ hΛ ha ha hb T hT d s m hOut hIn hR
  have c0:0≤2*(2*(Λ+(s:ℝ)/Λ)*a+Λ*a)+u*b:=by positivity
  apply mono_price Λp.le c0 _ hstep
  have he:a=u*Λ*b:=by dsimp [a,u,b];rw [Nat.factorial_succ,Nat.cast_mul,pow_succ];ring
  have hprop:(s:ℝ)/Λ≤Λ:=((div_le_one Λp).2 hs).trans hΛ
  have hp:0≤(s:ℝ)/Λ:=div_nonneg (Nat.cast_nonneg _) Λp.le
  have hOne:1≤Λ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hΛ) (add_nonneg Λp.le zero_le_one)]
  have hcap:2*(2*(Λ+(s:ℝ)/Λ)*a+Λ*a)+u*b≤11*Λ^2*u*b:=by
    have H:=mul_le_mul_of_nonneg_right hprop ha.le
    have G:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOne hu) hb.le
    rw [he] at H ⊢;nlinarith only [H,G]
  apply hcap.trans
  have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left huL (mul_nonneg (by norm_num:0≤(11:ℝ)) (sq_nonneg Λ))) hb.le
  apply H.trans_eq;dsimp [b];ring
end
end ColdStartV13.VisitGaussianFactorialBudget
#print axioms ColdStartV13.VisitGaussianFactorialBudget.allocations_factorial
#print axioms ColdStartV13.VisitGaussianFactorialBudget.divergence_factorial
