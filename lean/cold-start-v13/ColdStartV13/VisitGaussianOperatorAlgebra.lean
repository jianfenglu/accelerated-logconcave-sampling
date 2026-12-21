import ColdStartV13.VisitGaussianOperator
namespace ColdStartV13.VisitGaussianOperatorAlgebra
open MeasureTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianRandomTest ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOperator
open private ColdStartV13.VisitGaussianCutAction.d_sum from ColdStartV13.VisitGaussianCutAction
open private ColdStartV13.GaussianSobolevGrowth.partial_const_mul from ColdStartV13.GaussianSobolevGrowth
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β γ τ:Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype τ]
local notation "E"=>V ι
/-- Base of the random-test operator induction. -/
theorem base {ρ C D Λ:ℝ} (hC:0<C) (hD:0<D) (hΛ:0<Λ) (A:α→β→E→ℝ) (hA:∀ i j,Good (A i j))
    (s:ℕ) (hs:2*(s:ℝ)*D≤Λ) (hK:∀ p≤s,∀ z,KernelBound ρ A p z (C*D^p)):
    Operator ρ Λ s 0 (2*C) A:=by
  intro V hV M hM HB n hn
  have H:=base_multiplier hC hD hΛ hM A V (fun i j=>(hA i j).smooth) (fun i=>(hV i).smooth) s hs hK
    (fun _ _ v i=>((hV i).scaleDer ρ (List.ofFn v)).memSq) HB n hn
  exact H.2.trans_eq (by ring)

def compose (A:β→γ→E→ℝ) (B:α→β→E→ℝ) (i:α) (k:γ) (z:E):ℝ:=∑ j,A j k z*B i j z
omit [DecidableEq ι] [Fintype γ] in
theorem act_compose (A:β→γ→E→ℝ) (B:α→β→E→ℝ) (V:α→E→ℝ) :
    act (compose A B) V=act A (act B V):=by
  funext k z;unfold act compose
  simp_rw [sum_mul,mul_sum];rw [sum_comm];apply sum_congr rfl;intro j _;apply sum_congr rfl;intro i _;ring

/-- A joined spatial slot is composed, even when both sides are
unbounded coefficient operators rather than bounded pointwise fields. -/
theorem compose_op {ρ Λ C D:ℝ} (A:β→γ→E→ℝ) (B:α→β→E→ℝ) (hB:∀ i j,Good (B i j))
    {s m₁ m₂:ℕ} (hA:Operator ρ Λ s m₁ C A) (h:Operator ρ Λ (s+m₁) m₂ D B):
    Operator ρ Λ s (m₁+m₂) (C*D) (compose A B):=by
  intro V hV M hM HB n hn
  have H:=h V hV M hM (fun k hk=>HB k (by omega))
  rw [act_compose]
  have cap:=hA _ (Good.contraction hB hV) _ (mul_nonneg (sq_nonneg _) hM) H n hn
  exact cap.trans_eq (by ring)

private theorem scaled (ρ c:ℝ) (I:List ι) (f:E→ℝ) (hf:Good f):
    scaledDerivatives ρ I (fun z=>c*f z)=fun z=>c*scaledDerivatives ρ I f z:=by
  induction I with
  | nil=>rfl
  | cons i I ih=>
    funext z
    change ρ*partialD i (scaledDerivatives ρ I _) z=_
    rw [ih,ColdStartV13.GaussianSobolevGrowth.partial_const_mul i z ((hf.scaleDer ρ I).smooth.differentiable (by simp) z) c]
    change ρ*(c*_)=c*(ρ*_);ring

def mix (c:τ→ℝ) (A:τ→α→β→E→ℝ) (i:α) (j:β) (z:E):ℝ:=∑ l,c l*A l i j z
omit [DecidableEq ι] [Fintype β] in
theorem act_mix (c:τ→ℝ) (A:τ→α→β→E→ℝ) (V:α→E→ℝ) (j:β):
    act (mix c A) V j=fun z=>∑ l,c l*act (A l) V j z:=by
  funext z;unfold act mix
  simp_rw [sum_mul,mul_sum];rw [sum_comm];apply sum_congr rfl;intro _ _;apply sum_congr rfl;intro _ _;ring

/-- Finite additions use the sum of the norm prices and permit
zero and signed coefficients with absolute value at most one. -/
theorem mix_op {ρ Λ:ℝ} (hΛ:0≤Λ) (c:τ→ℝ) (hc:∀ l,|c l|≤1) (A:τ→α→β→E→ℝ)
    (hA:∀ l i j,Good (A l i j)) (C:τ→ℝ) (hC:∀ l,0<C l) {s m:ℕ} (H:∀ l,Operator ρ Λ s m (C l) (A l)):
    Operator ρ Λ s m (∑ l,C l) (mix c A):=by
  intro V hV M hM HB n hn
  let K:=fun (l:τ) (a:(Fin n→ι)×β)=>scaledDerivatives ρ (List.ofFn a.1) (act (A l) V a.2)
  let F:=fun l (a:(Fin n→ι)×β) z=>c l*K l a z
  have hK (l:τ) (a:(Fin n→ι)×β):Good (K l a):=(Good.contraction (hA l) hV a.2).scaleDer ρ _
  have hi (l:τ) (a:(Fin n→ι)×β):MemLp (F l a) 2 (gaussian ι):=((good_const (c l)).times (hK l a)).memSq
  let R:=Λ^(2*n)*M
  have hR:0≤R:=mul_nonneg (pow_nonneg hΛ _) hM
  have hsum (l): (∑ a,price (F l a))≤(C l)^2*R:=by
    have eq (a):price (F l a)=(c l)^2*price (K l a):=by
      unfold price;change (∫ z,(c l*K l a z)^2 ∂gaussian ι)=_
      simp only [mul_pow,integral_const_mul]
    rw [sum_congr rfl (fun a _=>eq a),←mul_sum]
    have hh:=H l V hV M hM HB n hn
    have he:(∑ a,price (K l a))=familyEnergy ρ n (act (A l) V):=by simp only [K,familyEnergy,Fintype.sum_prod_type]
    have hc' :(c l)^2≤1:=by simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hc l)
    rw [he]
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans
    have hc0:0≤(C l)^2*R:=mul_nonneg (sq_nonneg _) hR
    calc _ = (c l)^2*((C l)^2*R):=by dsimp [R];ring
         _ ≤ _:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' hc0
  have Hsum:=sum_price F hi C hC R hsum
  have hf (a:(Fin n→ι)×β):scaledDerivatives ρ (List.ofFn a.1) (act (mix c A) V a.2)=
      fun z=>∑ l,F l a z:=by
    rw [act_mix,ColdStartV13.VisitGaussianCutAction.d_sum ρ _ _ (fun l=>((good_const (c l)).times (Good.contraction (hA l) hV a.2)).smooth)]
    funext z
    apply sum_congr rfl
    intro l _;rw [scaled ρ (c l) _ _ (Good.contraction (hA l) hV a.2)]
  change familyEnergy ρ n (act (mix c A) V)≤_
  have e:familyEnergy ρ n (act (mix c A) V)=∑ a:(Fin n→ι)×β,price (fun z=>∑ l,F l a z):=by
    rw [Fintype.sum_prod_type];apply sum_congr rfl;intro w _;apply sum_congr rfl;intro j _;exact congrArg price (hf (w,j))
  rw [e];exact Hsum.trans_eq (by dsimp [R];ring)
end
end ColdStartV13.VisitGaussianOperatorAlgebra
#print axioms ColdStartV13.VisitGaussianOperatorAlgebra.compose_op
#print axioms ColdStartV13.VisitGaussianOperatorAlgebra.mix_op
