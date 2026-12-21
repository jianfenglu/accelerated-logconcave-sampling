import ColdStartV13.RelativeDeBruijn
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace ColdStartV13.VisitTerminalBetaWeakDiffBridge
open Filter MeasureTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped Topology ENNReal
noncomputable section

variable {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]

/-- Uniqueness of the derivative of the very same tested law: one
calculation differentiates the actual old Gaussian tape read and the
other differentiates its normalized Haar density. No continuity
equation or matched score is assumed in this bridge. -/
theorem actual (μ : Measure A) (ν : Measure Z) (T : ℝ→A→Z)
    (f f' : ℝ→Z→ℝ) (φ : Z→ℝ) (hφ : Measurable φ) {K : ℝ} (hK : 0≤K)
    (hφK : ∀z,‖φ z‖≤K) {b L : ℝ} {D : Set ℝ} (hD : D∈𝓝 b)
    (hT : ∀t∈D,Measurable (T t)) (hf : ∀ t∈D,Measurable (f t))
    (hf₀ : ∀ t∈D,∀z,0≤f t z)
    (hLaw : ∀t∈D,μ.map (T t)=densityLaw ν (f t))
    (hDer : ∀ z t,t∈D → HasDerivAt (fun u=>f u z) (f' t z) t)
    (hI : Integrable (f b) ν) (hm : Measurable (f' b))
    (B : Z→ℝ) (hB : Integrable B ν) (hBd : ∀ᵐ z ∂ν,∀ t∈D,‖f' t z‖≤B z)
    (hRaw : HasDerivAt (fun t=>∫ x,φ (T t x) ∂μ) L b) :
    (∫ z,φ z*f' b z ∂ν)=L := by
  let F := fun t z=>φ z*f t z
  let G := fun t z=>φ z*f' t z
  have hM : ∀ᶠ t in 𝓝 b,AEStronglyMeasurable (F t) ν := by
    filter_upwards [hD] with t ht
    exact (hφ.mul (hf t ht)).aestronglyMeasurable
  have hMb : AEStronglyMeasurable (G b) ν := (hφ.mul hm).aestronglyMeasurable
  have hDom : ∀ᵐ z ∂ν,∀ t∈D,‖G t z‖≤K*B z := by
    filter_upwards [hBd] with z hz
    intro t ht
    exact (norm_mul _ _).le.trans (mul_le_mul (hφK z) (hz t ht) (norm_nonneg _) hK)
  have hRate : ∀ᵐ z ∂ν,∀t∈D,HasDerivAt (fun t=>F t z) (G t z) t :=
    ae_of_all _ (fun z t ht=>(hDer z t ht).const_mul (φ z))
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (F:=F) (F':=G)
    hD hM (hI.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hφK))
    hMb hDom (hB.const_mul K) hRate).2
  have hE : (fun t=>∫ x,φ (T t x) ∂μ)=ᶠ[𝓝 b](fun t=>∫ z,F t z ∂ν) := by
    filter_upwards [hD] with t ht
    rw [←integral_map (hT t ht).aemeasurable hφ.aestronglyMeasurable,hLaw t ht]
    unfold densityLaw
    rw [integral_withDensity_eq_integral_toReal_smul (hf t ht).ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by simp only [ENNReal.toReal_ofReal (hf₀ t ht z),smul_eq_mul,F,mul_comm])
  exact (H.congr_of_eventuallyEq hE).unique hRaw

end
end ColdStartV13.VisitTerminalBetaWeakDiffBridge
#print axioms ColdStartV13.VisitTerminalBetaWeakDiffBridge.actual
