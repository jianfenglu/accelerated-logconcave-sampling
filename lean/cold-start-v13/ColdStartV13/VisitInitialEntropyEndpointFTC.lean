import ColdStartV13.VisitFixedMomentDCT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace ColdStartV13.VisitInitialEntropyEndpointFTC
open MeasureTheory Filter Set
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitFixedMomentDCT
open ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitTranslatedPolyIntegral
open ColdStartV13.ExponentialSquareMoment
open scoped Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] in
/-- Mean-value anchor valid at the endpoint even though derivatives
have been given only inside the physical interval. -/
theorem closed_majorant (F W : ℝ→E→ℝ)
    (h₀ : ∀x,F 0 x=0) (hC : ∀x,ContinuousOn (fun t=>F t x) (Icc (0:ℝ) (1/2)))
    (hD : ∀t∈Ioo (0:ℝ) (1/2),∀x,HasDerivAt (fun s=>F s x) (W t x) t)
    (B : E→ℝ) (hB₀ : ∀x,0≤B x)
    (hB : ∀t∈Ioo (0:ℝ) (1/2),∀x,‖W t x‖≤B x) :
    ∀t∈Icc (0:ℝ) (1/2),∀x,‖F t x‖≤B x := by
  intro t ht x
  rcases ht.1.eq_or_lt with h | h
  · rw [←h,h₀,norm_zero]
    exact hB₀ x
  · obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun s=>F s x) (fun s=>W s x) h
      ((hC x).mono (Icc_subset_Icc_right ht.2))
      (fun r hr=>hD r ⟨hr.1,hr.2.trans_le ht.2⟩ x)
    have h' := hB r ⟨hr.1,hr.2.trans_le ht.2⟩ x
    rw [h₀ x,sub_zero,sub_zero] at he
    have he' : F t x=W r x*t := ((eq_div_iff h.ne').mp he).symm
    rw [he',norm_mul,Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (by linarith only [ht.2] : t≤1)
      (norm_nonneg (W r x))).trans (by simpa using h')

/-- Recover original endpoint E[j] from its exact interior entropy
derivative. Uniform polynomial domination is for the fixed actual raw law;
no endpoint derivative or continuity of the differentiated expression. -/
theorem integrate (μ : Measure E) [IsFiniteMeasure μ] (hm : HasMoment μ)
    (F W : ℝ→E→ℝ) (K : ℝ→ℝ)
    (h₀ : ∀x,F 0 x=0)
    (hC : ∀x,ContinuousOn (fun t=>F t x) (Icc (0:ℝ) (1/2)))
    (hF : ∀t∈Icc (0:ℝ) (1/2),Continuous (F t))
    (hD : ∀t∈Ioo (0:ℝ) (1/2),∀x,HasDerivAt (fun s=>F s x) (W t x) t)
    (hW : Family (fun i : Ioo (0:ℝ) (1/2)=>W i.val))
    (hMean : ∀t∈Ioo (0:ℝ) (1/2),HasDerivAt (fun s=>∫ y,F s y ∂μ) (K t) t)
    (B₁ : ℝ) (hB₁ : ∀t∈Ioo (0:ℝ) (1/2),‖K t‖≤B₁) :
    IntervalIntegrable K volume (0:ℝ) (1/2) ∧
      (∫ y,F (1/2) y ∂μ)=∫ t in (0:ℝ)..(1/2),K t := by
  obtain ⟨c,hc,k,hp⟩ := hW.bound
  let B := fun x : E=>c*(1+‖x‖)^k
  have hB₀ (x : E) : 0≤B x := by dsimp [B];positivity
  have hB : ∀t∈Ioo (0:ℝ) (1/2),∀x,‖W t x‖≤B x := fun t ht x=>hp ⟨t,ht⟩ x
  have hBi : Integrable B μ := poly_int hm ⟨c,hc,k,fun x=>by rw [Real.norm_of_nonneg (hB₀ x)]⟩ (by dsimp [B];fun_prop)
  have hF' := closed_majorant F W h₀ hC hD B hB₀ hB
  let J := fun t=>∫ y,F t y ∂μ
  have hJC : ContinuousOn J (Icc (0:ℝ) (1/2)) :=
    continuousOn_of_dominated (fun t ht=>(hF t ht).aestronglyMeasurable)
      (fun t ht=>ae_of_all _ (hF' t ht)) hBi (ae_of_all _ hC)
  let σ := (volume : Measure ℝ).restrict (Ioo (0:ℝ) (1/2))
  let : IsFiniteMeasure σ := by
    constructor
    dsimp [σ]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have he : K=ᵐ[σ] deriv J := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hMean t ht).deriv.symm
  have hM : AEStronglyMeasurable K σ := (measurable_deriv J).aestronglyMeasurable.congr he.symm
  have hK : IntervalIntegrable K volume (0:ℝ) (1/2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ)≤1/2)]
    exact Integrable.of_bound hM _ ((ae_restrict_mem measurableSet_Ioo).mono hB₁)
  have hJ₀ : J 0=0 := by simp only [J,h₀,integral_zero]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0:ℝ)≤1/2) hJC hMean hK
  change (∫ t in (0:ℝ)..(1/2),K t)=J (1/2)-J 0 at h
  rw [hJ₀,sub_zero] at h
  exact ⟨hK,h.symm⟩

#print axioms closed_majorant
#print axioms integrate
end
end ColdStartV13.VisitInitialEntropyEndpointFTC
