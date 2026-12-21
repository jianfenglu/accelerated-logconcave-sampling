import ColdStartV13.VisitAllGaussianEnergy
namespace ColdStartV13.VisitGaussianSobolevBudget
open MeasureTheory ProbabilityTheory Finset Set
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.VisitAllGaussianEnergy
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι

theorem zero_energy {ρ:ℝ} (hρ:ρ^2≤1) (U:ι→E→ℝ)
    (hU:∀ i,ContDiff ℝ ∞ (U i)) (hG:∀ i I,GrowthTwo (scaledDerivatives ρ I (U i))):
    scalarEnergy ρ 0 (fun z=>ρ*divergence U z) ≤ fieldEnergy ρ 0 U+fieldEnergy ρ 1 U:=by
  have H:=ColdStartV13.GaussianSobolevGrowth.divergence_scaled_energy_le U (fun i=>(hU i).of_le (by simp)) (fun i=>hG i []) hρ
  rw [←next_energy ρ U 0]
  simpa [scalarEnergy,fieldEnergy,scaledDerivatives,price] using H

omit [Fintype ι] [DecidableEq ι] in
private theorem coefficient {ρ Λ s m:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hm:0≤m) (hms:m≤s):
    2*(Λ^2+Λ^4)+2*ρ^4*m^2 ≤ (4*(Λ+s/Λ)^2)*Λ^2:=by
  have Λp:0<Λ:=by linarith
  have hle:1≤Λ^2:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hΛ) (add_nonneg Λp.le zero_le_one)]
  have hpow:Λ^2≤Λ^4:=by nlinarith only [mul_nonneg (sq_nonneg Λ) (sub_nonneg.mpr hle)]
  have hρ4:ρ^4≤1:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hρ) (add_nonneg (sq_nonneg ρ) zero_le_one)]
  have hs:0≤s:=hm.trans hms
  have he:(4*(Λ+s/Λ)^2)*Λ^2=4*(Λ^2+s)^2:=by field_simp
  rw [he]
  nlinarith only [hpow,mul_nonneg (sq_nonneg Λ) hs,(sq_le_sq₀ hm hs).2 hms,
    mul_le_mul_of_nonneg_right hρ4 (sq_nonneg m),sq_nonneg s]

/-- In the Gaussian Sobolev norm of the manuscript the true scaled
divergence loses just one derivative and costs at most 2(Λ+s/Λ).
The input energy budget is squared and may already include all
tensor row factors; the price here does not depend on dimension. -/
theorem sobolev_budget {ρ Λ E₀:ℝ} (hρ:ρ^2≤1) (hΛ:1≤Λ) (hE:0≤E₀)
    (U:ι→E→ℝ) (hU:∀ i,ContDiff ℝ ∞ (U i))
    (hG:∀ i I,GrowthTwo (scaledDerivatives ρ I (U i)))
    (s:ℕ) (h:∀ n≤s+1,fieldEnergy ρ n U≤Λ^(2*n)*E₀) (n:ℕ) (hn:n≤s):
    scalarEnergy ρ n (fun z=>ρ*divergence U z)≤(4*(Λ+(s:ℝ)/Λ)^2)*Λ^(2*n)*E₀:=by
  have Λp:0<Λ:=by linarith
  cases n with
  | zero=>
    have A:=h 0 (by omega);have B:=h 1 (by omega)
    have H:=(zero_energy hρ U hU hG).trans (add_le_add A B)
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
    have A:fieldEnergy ρ (k+1) U≤Λ^2*D:=by convert h (k+1) (by omega) using 1; dsimp [D];ring
    have B:fieldEnergy ρ (k+1+1) U≤Λ^4*D:=by convert h (k+1+1) (by omega) using 1; dsimp [D];ring
    have C:fieldEnergy ρ k U≤D:=h k (by omega)
    have H:=all_order_energy hρ U hU hG k
    have hp:0≤2*ρ^4*m^2:=by positivity
    calc _ ≤ 2*(fieldEnergy ρ (k+1) U+fieldEnergy ρ (k+1+1) U)+2*ρ^4*m^2*fieldEnergy ρ k U:=H
         _ ≤ 2*(Λ^2*D+Λ^4*D)+2*ρ^4*m^2*D:=
           add_le_add (mul_le_mul_of_nonneg_left (add_le_add A B) (by norm_num)) (mul_le_mul_of_nonneg_left C hp)
         _ = (2*(Λ^2+Λ^4)+2*ρ^4*m^2)*D:=by ring
         _ ≤ ((4*(Λ+(s:ℝ)/Λ)^2)*Λ^2)*D:=mul_le_mul_of_nonneg_right (coefficient hρ hΛ hm hms) hD
         _ = _:=by dsimp [D];ring
end
end ColdStartV13.VisitGaussianSobolevBudget
#print axioms ColdStartV13.VisitGaussianSobolevBudget.sobolev_budget
