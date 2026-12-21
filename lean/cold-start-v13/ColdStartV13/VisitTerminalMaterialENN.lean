import ColdStartV13.VisitTerminalMaterialNative
/-! Native extended-nonnegative material endpoint. Infinite intermediate
slices are permitted; pointwise prices are required only on the finite
part, and an infinite total price makes the bound automatic. -/
namespace ColdStartV13.VisitTerminalMaterialENN
open MeasureTheory ProbabilityTheory Filter Set Finset InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientLieDivergence ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitTerminalMaterialNative ColdStartV13.VisitCoefficientResidualMotion
open scoped Topology ENNReal
noncomputable section
variable {m d : ℕ} {M : Type*} [Fintype M]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X

theorem priced (μ : Measure X) [IsProbabilityMeasure μ] {β a b : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hkl : klDiv μ γ≠⊤) (hab : a≤b)
    (e h : ℝ→Fin m→ℝ) {J : Set ℝ} (hc : IsCompact J) (hJ : ∀t∈Icc a b,J∈𝓝 t)
    (he : ∀s∈J,∀k,HasDerivAt (fun r=>e r k) (h s k) s)
    (hh : ∀k,ContinuousOn (fun s=>h s k) J) (hlen : ∀s∈J,(∑k,e s k^2)=β^2)
    (B : M→Y→ℝ) (hB : ∀i,ContDiff ℝ 1 (B i)) (N : M→Y→Y) (hN : ∀i,ContDiff ℝ 2 (N i))
    (C : ℝ→ℝ≥0∞) (hC : AEMeasurable C (volume.restrict (Ioc a b))) :
    let ρ := volume.restrict (Ioc a b)
    let law := fun s=>(sourceRetainedJoint μ (axis β (e s)) β).fst
    let E := fun i s=>residual μ β (e s) (B i) (N i)
    let w := fun s=>velocity μ β (e s) (h s)
    let U := fun i s y=>fderiv ℝ (B i) y (w s y) - rowAdjoint (arrayV μ β (e s))
      (correctedRow μ β (e s) (h s) (N i)) y
    let G := fun s=>∫⁻ y,ENNReal.ofReal (∑i,(E i s y)^2) ∂law s
    (∀ᵐ s ∂ρ,C s≠⊤ → Integrable (fun y=>∑i,(U i s y)^2) (law s) ∧
       ENNReal.ofReal (∫ y,∑i,(U i s y)^2 ∂law s) ≤ C s) →
    G b ≤ 2*G a+ENNReal.ofReal (4*(b-a))*(∫⁻ s,C s ∂ρ) := by
  intro ρ law E w U G hU
  have hn (s) (y : Y) : 0≤∑i,(E i s y)^2 := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  by_cases hAB : a=b
  · subst b
    calc
      _ ≤ 2*G a := by simpa only [one_mul] using (mul_le_mul_left (show (1:ℝ≥0∞)≤2 by norm_num) (G a))
      _ ≤ _ := self_le_add_right _ _
  have hlt : a<b := lt_of_le_of_ne hab hAB
  by_cases hGa : G a=⊤
  · simp [hGa]
  by_cases hi : ∫⁻ s,C s ∂ρ=⊤
  · rw [hi,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (by positivity : 0<4*(b-a))),add_top]
    exact le_top
  have hfin := ae_lt_top' hC hi
  let H := fun s=>(C s).toReal
  have ht : Integrable H ρ := integrable_toReal_of_lintegral_ne_top hC hi
  have hm0 : Measurable (fun y=>∑i,(E i a y)^2) :=
    Finset.measurable_sum _ (fun i _=>((smooth μ hβ (e a) (B i) (hB i) (N i) (hN i)).continuous.pow 2).measurable)
  have h0 : Integrable (fun y=>∑i,(E i a y)^2) (law a) := by
    refine ⟨hm0.aestronglyMeasurable,?_⟩
    change (∫⁻ y,‖∑ i,(E i a y)^2‖ₑ ∂law a)<∞
    simpa only [Real.enorm_eq_ofReal (hn a _)] using (lt_top_iff_ne_top.mpr hGa)
  have hUB : ∀ᵐ s ∂ρ,Integrable (fun y=>∑i,(U i s y)^2) (law s) ∧
      (∫ y,∑i,(U i s y)^2 ∂law s)≤H s := by
    filter_upwards [hfin,hU] with s hs hU'
    obtain ⟨hh,hP⟩ := hU' hs.ne
    refine ⟨hh,?_⟩
    have hnU : 0≤∫ y,∑i,(U i s y)^2 ∂law s := integral_nonneg fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hi' := ENNReal.toReal_mono hs.ne hP
    rwa [ENNReal.toReal_ofReal hnU] at hi'
  obtain ⟨hEnd,hVal⟩ := native_sum μ hb hβ hkl hab e h hc hJ he hh hlen B hB N hN H ht h0 hUB
  have h0eq := ofReal_integral_eq_lintegral_ofReal h0 (ae_of_all _ (hn a))
  have hbEq := ofReal_integral_eq_lintegral_ofReal hEnd (ae_of_all _ (hn b))
  have hiEq : ENNReal.ofReal (∫ s,H s ∂ρ) = ∫⁻ s,C s ∂ρ := by
    rw [ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun _=>ENNReal.toReal_nonneg)]
    exact lintegral_congr_ae (hfin.mono (fun s hs=>ENNReal.ofReal_toReal hs.ne))
  change G b ≤ 2*G a+_
  have h := ENNReal.ofReal_le_ofReal hVal
  have hn0 : 0≤2*(∫ y,∑i,(E i a y)^2 ∂law a) := mul_nonneg (by norm_num) (integral_nonneg (hn a))
  rw [hbEq,ENNReal.ofReal_add hn0 (by
    exact mul_nonneg (by positivity) (integral_nonneg (fun _=>ENNReal.toReal_nonneg))),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul (by positivity : 0≤4*(b-a)),h0eq,hiEq] at h
  norm_num at h ⊢
  exact h
end
end ColdStartV13.VisitTerminalMaterialENN
#print axioms ColdStartV13.VisitTerminalMaterialENN.priced
