import ColdStartV13.ClockDivergenceSobolev
open Set Filter Finset MeasureTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.ClockDivergenceSobolev
namespace ColdStartV13.SignedAngularWeightedJets
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

/-- The weighted Gaussian divergence loses exactly one spatial
derivative. The order range is chosen lam≥√s, so the projection
commutators cost no dimension and no additional derivative. -/
theorem weighted_divergence (U:ι→W→ℝ)
    (hU:∀i,ContDiff ℝ ((⊤:ENat):WithTop ENat) (U i))
    {ρ lam R:ℝ} (hρ:ρ^2≤1) (hlam:1≤lam) (hR:0≤R) (s:ℕ)
    (hs:(s:ℝ)≤lam^2)
    (hGrow:∀ n (d:Fin n→ι) i,GrowthTwo (scaledDerivatives ρ (List.ofFn d) (U i)))
    (hRow:∀ n≤s+1,rowEnergy ρ n U≤lam^(2*n)*R) :
    ∀ n≤s,scalarEnergy ρ n (fun x=>ρ*divergence U x)≤6*lam^2*lam^(2*n)*R:=by
  have hp:0≤lam:=(zero_le_one.trans hlam)
  intro n hn
  cases n with
  | zero =>
    have hb:=divergence_zero_energy U (fun i=>(hU i).of_le (by simp)) hρ
      (fun i=>by simpa [scaledDerivatives] using hGrow 0 (fun j=>Fin.elim0 j) i)
    have hr₀:=hRow 0 (by omega)
    have hr₁:=hRow 1 (by omega)
    simp at hr₀ hr₁ ⊢
    have hv:1≤lam^2:=one_le_pow₀ hlam
    calc
      _ ≤ rowEnergy ρ 0 U+rowEnergy ρ 1 U:=hb
      _ ≤ R+lam^2*R:=add_le_add hr₀ hr₁
      _ ≤ 6*lam^2*R:=by
        nlinarith [mul_nonneg (sub_nonneg.mpr hv) hR,mul_nonneg (sq_nonneg lam) hR]
  | succ k =>
    have hb:=divergence_succ_energy U hU hρ k (hGrow (k+1)) (fun d i=>(hGrow k d i).value)
    have hr₀:=hRow k (by omega)
    have hr₁:=hRow (k+1) (by omega)
    have hr₂:=hRow (k+2) (by omega)
    have hv:1≤lam^2:=one_le_pow₀ hlam
    have hk:(k+1:ℕ)≤s:=hn
    have hks:((k+1:ℕ):ℝ)≤lam^2:=(Nat.cast_le.mpr hk).trans hs
    have hksq:((k+1:ℕ):ℝ)^2≤(lam^2)^2:=pow_le_pow_left₀ (by positivity) hks 2
    have hρ₄:ρ^4≤1:=by
      rw [show (4:ℕ)=2*2 by decide,pow_mul]
      exact pow_le_one₀ (sq_nonneg _) hρ
    have hc:ρ^4*((k+1:ℕ):ℝ)^2≤(lam^2)^2:=
      (mul_le_of_le_one_left (by positivity) hρ₄).trans hksq
    have hB₁:lam^(2*(k+1))*R≤lam^2*lam^(2*(k+1))*R:=by
      simpa only [mul_assoc,one_mul] using
        mul_le_mul_of_nonneg_right hv (show 0≤lam^(2*(k+1))*R by positivity)
    have hB₂:lam^(2*(k+2))*R=lam^2*lam^(2*(k+1))*R:=by
      rw [show (2*(k+2):ℕ)=2+2*(k+1) by omega,pow_add]
    have hB₀:ρ^4*((k+1:ℕ):ℝ)^2*(lam^(2*k)*R)≤lam^2*lam^(2*(k+1))*R:=by
      have hh:=mul_le_mul_of_nonneg_right hc (show 0≤lam^(2*k)*R by positivity)
      refine hh.trans_eq ?_
      rw [show (2*(k+1):ℕ)=2+2*k by omega,pow_add]
      ring
    refine hb.trans ?_
    calc
      _ ≤ 2*(lam^(2*(k+1))*R+lam^(2*(k+2))*R) +
        2*(ρ^4*((k+1:ℕ):ℝ)^2*(lam^(2*k)*R)) :=by
        have hterm:=mul_le_mul_of_nonneg_left hr₀ (show 0≤ρ^4*((k+1:ℕ):ℝ)^2 by positivity)
        have h₂:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add hr₁ hr₂) (show (0:ℝ)≤2 by norm_num))
          (mul_le_mul_of_nonneg_left hterm (show (0:ℝ)≤2 by norm_num))
        (convert h₂ using 1; ring)
      _ ≤ _ :=by
        rw [hB₂]
        linarith [hB₁,hB₀]
end
end ColdStartV13.SignedAngularWeightedJets
#print axioms ColdStartV13.SignedAngularWeightedJets.weighted_divergence

