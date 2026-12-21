import ColdStartV13.VisitPathLengthFTC
namespace ColdStartV13.VisitPathComparisonScalar
open Set Filter MeasureTheory
open scoped Interval
noncomputable section
set_option maxHeartbeats 800000
def timeAvg (μ : Measure ℝ) (c : ℝ) (f : ℝ→ℝ→ℝ) :=
  ∫ s,(∫ t in (0:ℝ)..c,f t s) ∂μ
def massMismatch (ν : Measure ℝ) (t : ℝ) := ν.real (Icc 0 t)-t
def mainCoeff (ν : Measure ℝ) (α t s : ℝ) := α-s*massMismatch ν t
theorem range {ν : Measure ℝ} {S c α δ : ℝ} (hS : 0≤S) (hδα : S*δ≤α/4)
    (hν : ∀t∈Icc (0:ℝ) c, |massMismatch ν t|≤δ) (t s : ℝ) (ht : t∈Icc (0:ℝ) c) (hs : s∈Icc (0:ℝ) S) :
    3*α/4≤mainCoeff ν α t s ∧ mainCoeff ν α t s≤5*α/4 := by
  have hh := (mul_le_mul (show |s|≤S by rw [abs_of_nonneg hs.1]; exact hs.2) (hν t ht) (abs_nonneg _) hS).trans hδα
  rw [← abs_mul,abs_le] at hh
  dsimp [mainCoeff]; constructor <;> linarith [hh.1,hh.2]

/-- Exactly the Fubini/telescoping algebra as printed in §6.3. It reserves
all analytic work for the time-derivative price and fresh terminal anchor. -/
theorem cancellation (μ : Measure ℝ) (c α : ℝ) (ν : Measure ℝ) (K E : ℝ→ℝ→ℝ) (D e : ℝ)
    (hD : D=timeAvg μ c (fun t s=>s*K t s)+e)
    (hk : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*K t s) volume 0 c)
    (hm : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*massMismatch ν t*(s*K t s)) volume 0 c)
    (he : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*massMismatch ν t*E t s) volume 0 c)
    (hk' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*K t s) μ)
    (hm' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s)) μ)
    (he' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s) μ) :
    α*D-timeAvg μ c (fun t s=>s*massMismatch ν t*(s*K t s+E t s)) =
      timeAvg μ c (fun t s=>mainCoeff ν α t s*(s*K t s))+
        (α*e-timeAvg μ c (fun t s=>s*massMismatch ν t*E t s)) := by
  have L : (fun s=>∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s+E t s)) =ᵐ[μ]
      fun s=>(∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s))+(∫ t in (0:ℝ)..c,s*massMismatch ν t*E t s) := by
    filter_upwards [hm,he] with s hs hE
    simp only [mul_add]
    exact intervalIntegral.integral_add hs hE
  have R : (fun s=>∫ t in (0:ℝ)..c,mainCoeff ν α t s*(s*K t s)) =ᵐ[μ]
      fun s=>α*(∫ t in (0:ℝ)..c,s*K t s)-(∫ t in (0:ℝ)..c,s*massMismatch ν t*(s*K t s)) := by
    filter_upwards [hk,hm] with s hs hM
    change ∫ t in (0:ℝ)..c,(α-s*massMismatch ν t)*(s*K t s) = _
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (hs.const_mul α) hM,intervalIntegral.integral_const_mul]
  rw [hD,timeAvg,timeAvg,timeAvg,integral_congr_ae L,integral_congr_ae R,
    integral_add hm' he',integral_sub (hk'.const_mul α) hm',integral_const_mul]
  dsimp only [timeAvg]; ring

theorem positive_part (μ : Measure ℝ) (c α : ℝ) (ν : Measure ℝ) (K : ℝ→ℝ→ℝ)
    (hc : 0≤c) (hpos : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,0≤s*K t s)
    (hcoeff : ∀ᵐ s ∂μ,∀t∈Icc (0:ℝ) c,3*α/4≤mainCoeff ν α t s)
    (hk : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>s*K t s) volume 0 c)
    (hmain : ∀ᵐ s ∂μ,IntervalIntegrable (fun t=>mainCoeff ν α t s*(s*K t s)) volume 0 c)
    (hk' : Integrable (fun s=>∫ t in (0:ℝ)..c,s*K t s) μ)
    (hmain' : Integrable (fun s=>∫ t in (0:ℝ)..c,mainCoeff ν α t s*(s*K t s)) μ) :
    (3*α/4)*timeAvg μ c (fun t s=>s*K t s)≤timeAvg μ c (fun t s=>mainCoeff ν α t s*(s*K t s)) := by
  unfold timeAvg
  rw [← integral_const_mul]
  apply integral_mono_ae (hk'.const_mul _) hmain'
  filter_upwards [hpos,hcoeff,hk,hmain] with s hs hp hki hm
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hc (hki.const_mul _) hm (fun t ht=>mul_le_mul_of_nonneg_right (hp t ht) (hs t ht))

/-- The two absorptions in the manuscript, not replacing either assembled
bound by a stronger score estimate. ρ denotes the explicit O_q(√a) factor. -/
theorem absorb {M B T α θ ρ G : ℝ} (hM₀ : 0≤M) (hB₀ : 0≤B) (hT₀ : 0≤T) (hα : 0≤α)
    (hρ₀ : 0≤ρ) (hρ : ρ≤1/4) (hθρ : θ+ρ≤1/2)
    (hM : M≤B/2+θ*M+ρ*(T+B))
    (hG : G≥(3*α/4)*B-α*ρ*(T+B)) :
    M≤B+2*ρ*T ∧ G≥α*M/2-2*α*ρ*T := by
  have hh : M≤B+2*ρ*T := by
    by_contra! h
    have hBM : B<M := by nlinarith [mul_nonneg hρ₀ hT₀]
    have H₁ : (1-θ)*M ≤ (1/2+ρ)*B+ρ*T := by linarith only [hM]
    have H₂ : (1/2+ρ)*M ≤ (1-θ)*M := mul_le_mul_of_nonneg_right (by linarith only [hθρ]) hM₀
    have H₃ : (1/2+ρ)*(M-B) ≤ ρ*T := by linarith only [H₁,H₂]
    have H₄ : (1/2)*(M-B)≤(1/2+ρ)*(M-B) := mul_le_mul_of_nonneg_right (by linarith only [hρ₀]) (sub_nonneg.mpr hBM.le)
    linarith only [H₃,H₄,h]
  refine ⟨hh,?_⟩
  have H₁ : (α/2)*B-α*ρ*T≤(3*α/4)*B-α*ρ*(T+B) := by
    have hp := mul_nonneg (mul_nonneg hα hB₀) (sub_nonneg.mpr hρ)
    nlinarith only [hp]
  have H₂ := mul_le_mul_of_nonneg_left hh (show 0≤α/2 by positivity)
  linarith only [hG,H₁,H₂]
end
end ColdStartV13.VisitPathComparisonScalar
#print axioms ColdStartV13.VisitPathComparisonScalar.cancellation
#print axioms ColdStartV13.VisitPathComparisonScalar.positive_part
#print axioms ColdStartV13.VisitPathComparisonScalar.absorb
