import ColdStartV13.VisitTimeComparisonBounds
namespace ColdStartV13.VisitPathMainBudget
open Set Filter MeasureTheory
open scoped Interval
open ColdStartV13.VisitPathComparisonScalar ColdStartV13.VisitTimeComparisonBounds
noncomputable section
set_option maxHeartbeats 850000
/-- Exact downstream consumer of the manuscript path estimates. ρ is the
single common absolute-q factor times √a. The two residual prices are
combined with their exact factors and no asymptotic notation. -/
theorem consume (μ ν : Measure ℝ) (c α : ℝ) (K E : ℝ→ℝ→ℝ) (M T θ ρ D eps : ℝ)
    (hc : 0≤c) (hα : 0≤α) (hM₀ : 0≤M) (hT : 0≤T)
    (hρ₀ : 0≤ρ) (hρ : ρ≤1/4) (hθρ : θ+ρ≤1/2)
    (hS : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,|s*massMismatch ν t|≤α/4)
    (hpos : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,0≤s*K t s)
    (hk : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*K t s) volume 0 c)
    (hm : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*massMismatch ν t*(s*K t s)) volume 0 c)
    (he : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*massMismatch ν t*E t s) volume 0 c)
    (hi : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>|E t s|) volume 0 c)
    (hk' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*K t s) μ)
    (hm' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s)) μ)
    (he' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s) μ)
    (hi' : Integrable (fun s=>∫ t in (0:ℝ)..c,|E t s|) μ)
    (hD : D=timeAvg μ c (fun t s=>s*K t s)+eps)
    (hPath : M≤timeAvg μ c (fun t s=>s*K t s)/2+θ*M+ρ*(T+timeAvg μ c (fun t s=>s*K t s)))
    (herr : |eps|+timeAvg μ c (fun t s=>|E t s|)/4 ≤ ρ*(T+timeAvg μ c (fun t s=>s*K t s))) :
    M≤timeAvg μ c (fun t s=>s*K t s)+2*ρ*T ∧
    α*D-timeAvg μ c (fun t s=>s*massMismatch ν t*(s*K t s+E t s)) ≥ α*M/2-2*α*ρ*T := by
  let B := timeAvg μ c (fun t s=>s*K t s)
  let G := α*D-timeAvg μ c (fun t s=>s*massMismatch ν t*(s*K t s+E t s))
  have hB : 0≤B := by
    unfold B timeAvg
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with s hs
    exact intervalIntegral.integral_nonneg hc hs
  have hcoeff : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,3*α/4≤mainCoeff ν α t s := by
    filter_upwards [hS] with s hs
    intro t ht
    have hh := (abs_le.mp (hs t ht)).2
    dsimp [mainCoeff]; linarith
  have hkm : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>mainCoeff ν α t s*(s*K t s)) volume 0 c := by
    filter_upwards [hk,hm] with s hs ht
    change IntervalIntegrable (fun t=>(α-s*massMismatch ν t)*(s*K t s)) volume 0 c
    simp only [sub_mul]; exact (hs.const_mul α).sub ht
  have hkm' : Integrable (fun s=>∫ t in (0:ℝ)..c,mainCoeff ν α t s*(s*K t s)) μ := by
    refine ((hk'.const_mul α).sub hm').congr ?_
    filter_upwards [hk,hm] with s hs ht
    change α*(∫ t in (0:ℝ)..c,s*K t s)-(∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s)) =
      ∫ t in (0:ℝ)..c,(α-s*massMismatch ν t)*(s*K t s)
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (hs.const_mul α) ht]
    exact congrArg (fun w : ℝ=>w-(∫t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s)))
      (intervalIntegral.integral_const_mul (r:=α) (f:=fun t=>s*K t s)).symm
  have hLead := positive_part μ c α ν K hc hpos hcoeff hk hkm hk' hkm'
  have hErr := error μ hc ν E hS he hi he' hi'
  have hG : G≥(3*α/4)*B-α*ρ*(T+B) := by
    rw [show G=_ from cancellation μ c α ν K E D eps hD hk hm he hk' hm' he']
    have hE := mul_le_mul_of_nonneg_left herr hα
    have hE' := mul_le_mul_of_nonneg_left (neg_abs_le eps) hα
    linarith only [hLead,hE,hE',hErr,le_abs_self (timeAvg μ c (fun t s=>s*massMismatch ν t*E t s))]
  exact absorb hM₀ hB hT hα hρ₀ hρ hθρ hPath hG
end
end ColdStartV13.VisitPathMainBudget
#print axioms ColdStartV13.VisitPathMainBudget.consume
