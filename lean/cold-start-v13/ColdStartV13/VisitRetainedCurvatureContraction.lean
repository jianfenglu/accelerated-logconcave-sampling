import ColdStartV13.VisitMomentumCurvatureContraction
import ColdStartV13.VisitRetainedKernelLaw

/-! Across retained positions, integrate the genuine lower/upper
curvature score contraction with exactly the same position law. -/
namespace ColdStartV13.VisitRetainedCurvatureContraction
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumCurvatureContraction
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.OUGradientBudget (observedPair)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw)
noncomputable section

variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "Γ" => stdGaussian X

theorem actual_retained_curvature_score_contraction (ν : Measure X) [IsProbabilityMeasure ν]
    (κ κhi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel κhi]
    {t β : ℝ} (ht : 0<t) (hβ₀ : 0<β) (hβ : β^2<1)
    (hHi : ∀ x, κhi x = retainedLaw (κ x) β)
    (M : X→X →L[ℝ] X) :
    let hi := ν ⊗ₘ κhi
    let lo := retainedLower hi t
    let wh := fun z : X×X => weightedScore (κ z.1) (M z.1) β z.2
    let wl := fun z : X×X => weightedScore (κ z.1) (M z.1) (Real.exp (-t)*β) z.2
    StronglyMeasurable wh → StronglyMeasurable wl → MemLp wh 2 hi →
    MemLp wl 2 lo ∧ (∫ z, ‖wl z‖^2 ∂lo) ≤ ∫ z, ‖wh z‖^2 ∂hi := by
  intro hi lo wh wl hMh hMl hLp
  let κlo := lowerMomentumKernel κhi t
  have hObs : Measurable (observedPair (E:=X) t) := by unfold observedPair; fun_prop
  have hkl (x : X) : IsProbabilityMeasure (κlo x) := by
    exact (lowerMomentumKernel_apply κhi t x) ▸
      (Measure.isProbabilityMeasure_map_iff hObs.aemeasurable).2 inferInstance
  let _ : IsMarkovKernel κlo := ⟨hkl⟩
  have hMap : lo = ν ⊗ₘ κlo := retained_lower_measure_disintegration ν κhi t
  have hKl (x : X) : κlo x = retainedLaw (κ x) (Real.exp (-t)*β) := by
    unfold κlo
    rw [lowerMomentumKernel_apply,hHi x,lower_law_same_ou (κ x) ht hβ₀ hβ]
  have hIntH : Integrable (fun z => ‖wh z‖^2) hi := hLp.integrable_norm_pow (p:=2) (by norm_num)
  have hHiF := (Measure.integrable_compProd_iff hIntH.aestronglyMeasurable).mp hIntH
  have hB : ∀ᵐ x ∂ν, MemLp (fun y => wl (x,y)) 2 (κlo x) ∧
      (∫ y, ‖wl (x,y)‖^2 ∂κlo x) ≤ ∫ y, ‖wh (x,y)‖^2 ∂κhi x := by
    filter_upwards [hHiF.1] with x hx
    have hm : StronglyMeasurable (fun y => wh (x,y)) :=
      hMh.comp_measurable (measurable_const.prodMk measurable_id)
    have hp : MemLp (fun y => wh (x,y)) 2 (κhi x) :=
      (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hx
    rw [hHi] at hp
    rw [hKl,hHi]
    exact actual_fibre_curvature_score_contraction (κ x) ht hβ₀ hβ (M x) hp
  have hIntLo : Integrable (fun z => ‖wl z‖^2) (ν ⊗ₘ κlo) := by
    apply (Measure.integrable_compProd_iff (hMl.norm.pow 2).aestronglyMeasurable :
      Integrable (fun z => ‖wl z‖^2) (ν ⊗ₘ κlo) ↔ _).mpr
    refine ⟨hB.mono fun x hx => hx.1.integrable_norm_pow (p:=2) (by norm_num),?_⟩
    have hBorel : StronglyMeasurable (fun x => ∫ y, ‖wl (x,y)‖^2 ∂κlo x) :=
      (hMl.norm.pow 2).integral_kernel_prod_right
    simp only [Real.norm_of_nonneg (sq_nonneg _)] at hHiF ⊢
    refine hHiF.2.mono' hBorel.aestronglyMeasurable (hB.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun y => sq_nonneg ‖wl (x,y)‖)]
    exact hx.2
  rw [hMap]
  refine ⟨(memLp_two_iff_integrable_sq_norm hMl.aestronglyMeasurable).mpr hIntLo,?_⟩
  rw [Measure.integral_compProd hIntLo,Measure.integral_compProd hIntH]
  have hLi := (Measure.integrable_compProd_iff hIntLo.aestronglyMeasurable).mp hIntLo
  simp only [Real.norm_of_nonneg (sq_nonneg _)] at hLi hHiF
  exact integral_mono_ae hLi.2 hHiF.2 (hB.mono fun _ hx => hx.2)

end
end ColdStartV13.VisitRetainedCurvatureContraction
