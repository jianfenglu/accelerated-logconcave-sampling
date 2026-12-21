import ColdStartV13.VisitTimeComparisonBounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
namespace ColdStartV13.VisitDerivativePriceAssembly
open Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 900000
/-- A single weighted Cauchy--Schwarz closes each mixed or direct error.
The averaging measure can be the physical product/kernel law, its
survival reweighting, or the precision bracket. -/
theorem dominate {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g A B : X→ℝ) (hg : AEStronglyMeasurable g μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hA₀ : ∀ᵐ x ∂μ,0≤A x) (hB₀ : ∀ᵐ x ∂μ,0≤B x)
    (h : ∀ᵐ x ∂μ,|g x|≤A x*B x) :
    Integrable g μ ∧ ∫x,|g x|∂μ ≤ Real.sqrt (∫x,(A x)^2 ∂μ)*Real.sqrt (∫x,(B x)^2 ∂μ) := by
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hAI := (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA
  have hBI := (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  have hP : Integrable (fun x=>A x*B x) μ := by
    refine ((hAI.add hBI).div_const 2).mono' (hA.aestronglyMeasurable.mul hB.aestronglyMeasurable) ?_
    filter_upwards [hA₀,hB₀] with x hx hy
    rw [Real.norm_of_nonneg (mul_nonneg hx hy)]
    change A x*B x≤((A x)^2+(B x)^2)/2
    nlinarith [sq_nonneg (A x-B x)]
  have hG := hP.mono' hg h
  refine ⟨hG,(integral_mono_ae hG.abs hP h).trans ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) h₂ hA₀ hB₀ (by simpa using hA) (by simpa using hB)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow] using hh

theorem sqrt_cost {a T B C : ℝ} (ha : 0≤a) (hT : 0≤T) (hB : 0≤B) (hC : 0≤C) :
    Real.sqrt (a*C*T)*Real.sqrt (C*(T+B)) ≤ C*Real.sqrt a*(T+B) := by
  rw [mul_assoc a C T,Real.sqrt_mul ha,Real.sqrt_mul hC,Real.sqrt_mul hC]
  have h : Real.sqrt T ≤ Real.sqrt (T+B) := Real.sqrt_le_sqrt (by linarith)
  calc
    _ ≤ Real.sqrt a*(Real.sqrt C*Real.sqrt (T+B))*(Real.sqrt C*Real.sqrt (T+B)) := by gcongr
    _ = _ := by
      have h₁ := Real.sq_sqrt hC
      have h₂ := Real.sq_sqrt (show 0≤T+B by positivity)
      calc
        _ = Real.sqrt a*(Real.sqrt C)^2*(Real.sqrt (T+B))^2 := by ring
        _ = _ := by rw [h₁,h₂]; ring

theorem scaled_Cauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (g A B : X→ℝ) (hg : AEStronglyMeasurable g μ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hA₀ : ∀ᵐ x ∂μ,0≤A x) (hB₀ : ∀ᵐ x ∂μ,0≤B x) (h : ∀ᵐ x ∂μ,|g x|≤A x*B x)
    {a C T R : ℝ} (ha : 0≤a) (hC : 0≤C) (hT : 0≤T) (hR : 0≤R)
    (hEA : (∫x,(A x)^2 ∂μ)≤a*C*T) (hEB : (∫x,(B x)^2 ∂μ)≤C*(T+R)) :
    ∫x,|g x|∂μ ≤ C*Real.sqrt a*(T+R) := by
  refine (dominate μ g A B hg hA hB hA₀ hB₀ h).2.trans ?_
  exact (mul_le_mul (Real.sqrt_le_sqrt hEA) (Real.sqrt_le_sqrt hEB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
    (sqrt_cost ha hT hR hC)
end
end ColdStartV13.VisitDerivativePriceAssembly
#print axioms ColdStartV13.VisitDerivativePriceAssembly.scaled_Cauchy
