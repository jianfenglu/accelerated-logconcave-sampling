import ColdStartV13.V13SignedAngularIterationCommute
import ColdStartV13.V13SignedAngularWeightedJets
open Set Filter Finset MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.SignedAngularSkewRule ColdStartV13.SignedAngularMixedPartial
open ColdStartV13.SignedAngularIterationCommute ColdStartV13.ClockDivergenceSobolev
namespace ColdStartV13.SignedAngularTerminalPrice
noncomputable section
variable {ι o:Type*} [Fintype ι] [DecidableEq ι] [Fintype o]
local notation "W"=>V ι

/-- Once the actual kth coefficient has the two needed weighted
row energies, the exact (k+1)st angular derivative costs only the
number of force outputs. The squared estimate charges no power of
the number of noise slots. ρ is frozen at the endpoint. -/
theorem lift_coefficient_energy (U:o→ι→ℝ×W→ℝ) (Q:o→ℝ×W→ℝ)
    (S:Set (ℝ×W)) (hS:IsOpen S) (k:ℕ) (z:ℝ) {ρ C₀ C₁:ℝ} (hρ:ρ^2≤1)
    (hz:∀p:W,(z,p)∈S)
    (hU:∀(j:o)(i:ι)(p:ℝ×W),p∈S→ContDiffAt ℝ (k+1:ℕ) (U j i) p)
    (hEq:∀(j:o)(t:ℝ)(p:W),(t,p)∈S→
      deriv (fun s=>Q j (s,p)) t=ρ^2*noiseDiv univ (fun i w=>U j i (t,w)) p)
    (hK:∀j i,ContDiff ℝ 2 (fun p:W=>zj k (U j i) (z,p)))
    (hG:∀j i,GrowthTwo (fun p:W=>zj k (U j i) (z,p)))
    (h0:∀j,rowEnergy ρ 0 (fun i p=>zj k (U j i) (z,p))≤C₀)
    (h1:∀j,rowEnergy ρ 1 (fun i p=>zj k (U j i) (z,p))≤C₁):
    (∑ j:o,∫p,(iteratedDeriv (k+1) (fun t=>Q j (t,p)) z)^2 ∂gaussian ι)≤
      (Fintype.card o:ℝ)*ρ^2*(C₀+C₁):=by
  let G:=fun j (i:ι) (p:W)=>zj k (U j i) (z,p)
  have he(j:o)(p:W):iteratedDeriv (k+1) (fun t=>Q j (t,p)) z=ρ*(ρ*divergence (G j) p):=by
    have hc:ContinuousAt (fun t:ℝ=>(t,p)) z:=continuousAt_id.prodMk continuousAt_const
    have hEv:(deriv (fun t=>Q j (t,p)))=ᶠ[𝓝 z](fun t=>ρ^2*noiseDiv univ (fun i w=>U j i (t,w)) p):=
      (hc.eventually (hS.mem_nhds (hz p))).mono (fun t ht=>hEq j t p ht)
    rw [iteratedDeriv_succ',hEv.iteratedDeriv_eq k,iteratedDeriv_const_mul_field,
      iterated_angular_divergence (U j) S hS k z p (hz p) (hU j)]
    change ρ^2*divergence (G j) p=ρ*(ρ*divergence (G j) p)
    ring
  have hprice(j:o):(∫p,(iteratedDeriv (k+1) (fun t=>Q j (t,p)) z)^2 ∂gaussian ι)≤ρ^2*(C₀+C₁):=by
    have hh(p:W):(iteratedDeriv (k+1) (fun t=>Q j (t,p)) z)^2=
        ρ^2*(ρ*divergence (G j) p)^2:=by rw [he j,mul_pow]
    simp_rw [hh]
    rw [integral_const_mul,←scalarEnergy_zero ρ]
    exact mul_le_mul_of_nonneg_left
      ((divergence_zero_energy (G j) (hK j) hρ (hG j)).trans (add_le_add (h0 j) (h1 j))) (sq_nonneg ρ)
  calc
    _ ≤ ∑ _j:o,ρ^2*(C₀+C₁):=sum_le_sum fun j _=>hprice j
    _ = _:=by simp only [sum_const,card_univ,nsmul_eq_mul];ring
end
end ColdStartV13.SignedAngularTerminalPrice
#print axioms ColdStartV13.SignedAngularTerminalPrice.lift_coefficient_energy

