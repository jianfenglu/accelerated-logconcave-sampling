import ColdStartV13.VisitGaussianMultiplier
import ColdStartV13.VisitGaussianSobolevBudget
namespace ColdStartV13.VisitGaussianCarriedDivergence
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open ColdStartV13.VisitGaussianLeibniz ColdStartV13.VisitGaussianMultiplier ColdStartV13.VisitGaussianSobolevBudget
open private ColdStartV13.VisitGaussianSobolevBudget.coefficient from ColdStartV13.VisitGaussianSobolevBudget
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι] {β:Type} [Fintype β]
local notation "E"=>V ι

private theorem budget {ρ Λ E₀:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hE:0≤E₀)
    (F G:ℕ→ℝ) (hzero:F 0≤G 0+G 1) (hstep:∀ k,F (k+1)≤2*(G (k+1)+G (k+1+1))+2*ρ^4*((k+1:ℕ):ℝ)^2*G k)
    (s:ℕ) (h:∀ n≤s+1,G n≤Λ^(2*n)*E₀) (n:ℕ) (hn:n≤s):
    F n≤(4*(Λ+(s:ℝ)/Λ)^2)*Λ^(2*n)*E₀:=by
  have Λp:0<Λ:=by linarith
  cases n with
  | zero=>
    have A:=h 0 (by omega);have B:=h 1 (by omega)
    have H:=hzero.trans (add_le_add A B)
    simp only [Nat.mul_zero,pow_zero,one_mul,mul_one] at H ⊢
    have hs:0≤(s:ℝ)/Λ:=div_nonneg (Nat.cast_nonneg _) Λp.le
    have hcf:1+Λ^2≤4*(Λ+(s:ℝ)/Λ)^2:=by
      have hle:1≤Λ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hΛ) (add_nonneg Λp.le zero_le_one)]
      exact le_trans (by nlinarith only [hle,sq_nonneg Λ]:1+Λ^2≤4*Λ^2)
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ Λp.le (add_nonneg Λp.le hs)).2 (le_add_of_nonneg_right hs)) (by norm_num))
    exact H.trans (by simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hcf hE)
  | succ k=>
    let m:ℝ:=(k+1:ℕ)
    have hm:0≤m:=Nat.cast_nonneg _
    have hms:m≤(s:ℝ):=by dsimp only [m];exact_mod_cast hn
    let D:=Λ^(2*k)*E₀
    have hD:0≤D:=mul_nonneg (pow_nonneg Λp.le _) hE
    have A:G (k+1)≤Λ^2*D:=by convert h (k+1) (by omega) using 1; dsimp [D];ring
    have B:G (k+1+1)≤Λ^4*D:=by convert h (k+1+1) (by omega) using 1; dsimp [D];ring
    have C:G k≤D:=h k (by omega)
    have H:=hstep k
    have hp:0≤2*ρ^4*m^2:=by positivity
    calc _ ≤ 2*(G (k+1)+G (k+1+1))+2*ρ^4*m^2*G k:=H
         _ ≤ 2*(Λ^2*D+Λ^4*D)+2*ρ^4*m^2*D:=
           add_le_add (mul_le_mul_of_nonneg_left (add_le_add A B) (by norm_num)) (mul_le_mul_of_nonneg_left C hp)
         _ = (2*(Λ^2+Λ^4)+2*ρ^4*m^2)*D:=by ring
         _ ≤ ((4*(Λ+(s:ℝ)/Λ)^2)*Λ^2)*D:=mul_le_mul_of_nonneg_right (ColdStartV13.VisitGaussianSobolevBudget.coefficient hρ hΛ hm hms) hD
         _ = _:=by dsimp [D];ring

def divField (ρ:ℝ) (U:(β×ι)→E→ℝ) (j:β) (z:E):ℝ:=ρ*divergence (fun k=>U (j,k)) z

private theorem sum_row (ρ:ℝ) (U:(β×ι)→E→ℝ) (n:ℕ):
    (∑ j:β,fieldEnergy ρ n (fun i=>U (j,i)))=familyEnergy ρ n U:=by
  unfold fieldEnergy familyEnergy
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
private theorem sum_scalar (ρ:ℝ) (V:β→E→ℝ) (n:ℕ):
    (∑ j:β,scalarEnergy ρ n (V j))=familyEnergy ρ n V:=by
  unfold scalarEnergy familyEnergy
  exact sum_comm

/-- Gaussian divergence with arbitrarily many carried tensor slots.
Take the energy sum *before* applying the frozen budget; the result
does not even pay the cardinality of the family of rows. -/
theorem carried_budget {ρ Λ M:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hM:0≤M)
    (U:(β×ι)→E→ℝ) (hU:∀ j,ContDiff ℝ ∞ (U j))
    (hG:∀ j I,GrowthTwo (scaledDerivatives ρ I (U j))) (s:ℕ)
    (h:∀ n≤s+1,familyEnergy ρ n U≤Λ^(2*n)*M) (n:ℕ) (hn:n≤s):
    familyEnergy ρ n (divField ρ U)≤(4*(Λ+(s:ℝ)/Λ)^2)*Λ^(2*n)*M:=by
  let G:=fun k=>familyEnergy ρ k U
  let F:=fun k=>familyEnergy ρ k (divField ρ U)
  apply budget hρ hΛ hM F G _ _ s h n hn
  · have H:=sum_le_sum (s:=univ) (fun (j:β) _=>zero_energy hρ (fun i=>U (j,i)) (fun i=>hU (j,i)) (fun i=>hG (j,i)))
    rw [sum_add_distrib,sum_row,sum_row] at H
    exact (sum_scalar ρ (divField ρ U) 0).symm.trans_le H
  · intro k
    have H:=sum_le_sum (s:=univ) (fun (j:β) _=>all_order_energy hρ (fun i=>U (j,i)) (fun i=>hU (j,i)) (fun i=>hG (j,i)) k)
    rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_row,sum_row,sum_row] at H
    exact (sum_scalar ρ (divField ρ U) (k+1)).symm.trans_le H
end
end ColdStartV13.VisitGaussianCarriedDivergence
#print axioms ColdStartV13.VisitGaussianCarriedDivergence.carried_budget
