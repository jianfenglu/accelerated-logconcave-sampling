import ColdStartV13.VisitGaussianRandomTest
namespace ColdStartV13.VisitGaussianMultiplier
open Finset Set MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianCutAction ColdStartV13.VisitGaussianRandomTest
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {α β:Type} [Fintype α] [Fintype β]
local notation "E"=>V ι

theorem weight {X:Type*} {n:ℕ} (v:Fin n→X) (D Λ:ℝ):
    (∑ b:Fin n→Bool,D^(picks v b true).length*Λ^(picks v b false).length)=(D+Λ)^n:=by
  induction n with
  | zero=>simp [picks]
  | succ n ih=>
    obtain ⟨x,v,rfl⟩:=Fin.exists_cons v
    rw [sum_heads]
    simp only [Fintype.sum_bool,pick_cons,ite_true,Bool.false_eq_true,ite_false,Bool.true_eq_false,List.length_cons,pow_succ']
    simp_rw [mul_assoc,show ∀ a c:ℝ,a*(Λ*c)=Λ*(a*c) from fun _ _=>by ring]
    rw [←mul_sum,←mul_sum,ih]
    ring

private theorem exponent_cost {D Λ:ℝ} (hD:0≤D) (hΛ:0<Λ) (N:ℕ) (hN:2*(N:ℝ)*D≤Λ)
    (n:ℕ) (hn:n≤N):(D+Λ)^n≤2*Λ^n:=by
  let x:=D/Λ
  have hx:0≤x:=div_nonneg hD hΛ.le
  have hh:2*(N:ℝ)*x≤1:=by dsimp [x];rw [←mul_div_assoc,div_le_one hΛ];exact hN
  have h (k:ℕ) (hk:k≤N):(1+x)^k≤1+2*(k:ℝ)*x:=by
    induction k with
    | zero=>simp
    | succ k ih=>
      have hke:2*(k:ℝ)*x≤1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_succ_le hk : (k:ℝ)≤(N:ℝ)) (by norm_num)) hx).trans hh
      have hz:0≤1+x:=by linarith
      have H:=mul_le_mul_of_nonneg_right (ih (by omega)) hz
      rw [pow_succ];push_cast
      nlinarith only [H,mul_nonneg (sub_nonneg.mpr hke) hx]
  have hn' : 2*(n:ℝ)*x≤1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hn : (n:ℝ)≤(N:ℝ)) (by norm_num)) hx).trans hh
  have hsum:D+Λ=(1+x)*Λ:=by dsimp [x];field_simp;ring
  rw [hsum,mul_pow]
  exact mul_le_mul_of_nonneg_right ((h n hn).trans (by linarith)) (pow_nonneg hΛ.le _)

def familyEnergy (ρ:ℝ) (n:ℕ) (V:α→E→ℝ):ℝ:=∑ w:Fin n→ι,∑ i,price (scaledDerivatives ρ (List.ofFn w) (V i))

/-- True random-test multiplication in every finite derivative degree,
not a bound for products of deterministic test rows. If Λ exceeds
2N times the deterministic derivative base D, then multiplication by
the field costs the same 2C at *all* orders through N. This supplies
the base operator estimate in the manuscript's Sobolev induction. -/
theorem base_multiplier {ρ C D Λ M:ℝ} (hC:0<C) (hD:0<D) (hΛ:0<Λ) (hM:0≤M)
    (A:α→β→E→ℝ) (V:α→E→ℝ) (hA:∀ i j,ContDiff ℝ ∞ (A i j)) (hV:∀ i,ContDiff ℝ ∞ (V i))
    (N:ℕ) (hN:2*(N:ℝ)*D≤Λ)
    (hK:∀ p≤N,∀ z,KernelBound ρ A p z (C*D^p))
    (hI:∀ q≤N,∀ (v:Fin q→ι) i,MemLp (scaledDerivatives ρ (List.ofFn v) (V i)) 2 (gaussian ι))
    (hB:∀ q≤N,familyEnergy ρ q V≤Λ^(2*q)*M) (n:ℕ) (hn:n≤N):
    (∀ (w:Fin n→ι) j,MemLp (scaledDerivatives ρ (List.ofFn w) (act A V j)) 2 (gaussian ι)) ∧
    familyEnergy ρ n (act A V)≤(2*C)^2*Λ^(2*n)*M:=by
  let X:=Fin n→Bool
  let W:=fun b:X=>C*D^(picks id b true).length*Λ^(picks id b false).length
  let H:=fun (b:X) (a:(Fin n→ι)×β)=>cutTerm ρ A V b a.1 a.2
  have len (b:X):(picks id b true).length+(picks id b false).length=n:=by simpa using (perm (id:Fin n→Fin n) b).length_eq
  have hP (b:X):0<W b:=mul_pos (mul_pos hC (pow_pos hD _)) (pow_pos hΛ _)
  have hC' (b:X): (∀ a,MemLp (H b a) 2 (gaussian ι)) ∧ (∑ a,price (H b a))≤(W b)^2*M:=by
    have h:=cut_integral (ρ:=ρ) A V hA hV b (hK _ (by have:=len b;omega)) (hI _ (by have:=len b;omega))
    refine ⟨fun a=>h.1 a.1 a.2,?_⟩
    rw [Fintype.sum_prod_type]
    apply h.2.trans
    change (C*D^_)^2*familyEnergy ρ (picks id b false).length V≤_
    apply (mul_le_mul_of_nonneg_left (hB _ (by have:=len b;omega)) (sq_nonneg _)).trans_eq
    dsimp [W];ring
  have hf (a:(Fin n→ι)×β):(scaledDerivatives ρ (List.ofFn a.1) (act A V a.2))=fun z=>∑ b:X,H b a z:=
    funext (fun z=>act_cuts ρ A V hA hV a.1 a.2 z)
  have HSum:=sum_price H (fun b=>(hC' b).1) W hP M (fun b=>(hC' b).2)
  have hw:(∑ b,W b)=C*(D+Λ)^n:=by
    simp only [W,mul_assoc,←mul_sum];exact congrArg (C * ·) (weight (id:Fin n→Fin n) D Λ)
  have cost:=exponent_cost hD.le hΛ N hN n hn
  have hfin:((∑ b,W b)^2)*M≤(2*C)^2*Λ^(2*n)*M:=by
    rw [hw];apply mul_le_mul_of_nonneg_right _ hM
    have hi:=mul_le_mul_of_nonneg_left cost hC.le
    have hnn:0≤C*(D+Λ)^n:=mul_nonneg hC.le (pow_nonneg (add_nonneg hD.le hΛ.le) _)
    have hsq:=(sq_le_sq₀ hnn (hnn.trans hi)).2 hi
    exact hsq.trans_eq (by ring)
  refine ⟨fun w j=>?_,?_⟩
  · rw [hf (w,j)]
    exact memLp_finsetSum _ (fun b _=>(hC' b).1 (w,j))
  · rw [show familyEnergy ρ n (act A V)=∑ a:(Fin n→ι)×β,price (fun z=>∑ b:X,H b a z) by
      rw [Fintype.sum_prod_type];apply sum_congr rfl;intro w _;apply sum_congr rfl;intro j _;exact congrArg price (hf (w,j))]
    exact HSum.trans hfin
end
end ColdStartV13.VisitGaussianMultiplier
#print axioms ColdStartV13.VisitGaussianMultiplier.base_multiplier
