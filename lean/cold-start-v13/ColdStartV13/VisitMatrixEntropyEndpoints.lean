import ColdStartV13.VisitMatrixEntropyBudget
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The actual ridge entropy is bounded by the scalar projection chord
and the entropy tangent at the expected trace divided by dimension. -/
namespace ColdStartV13.VisitMatrixEntropyEndpoints
open MeasureTheory ProbabilityTheory Finset Real Filter Set InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitMatrixCoordinates ColdStartV13.VisitMatrixPosterior
open ColdStartV13.VisitRegularizedKlein ColdStartV13.VisitRidgeContinuity
open ColdStartV13.VisitSpectralContinuity ColdStartV13.VisitMatrixKlein
open ColdStartV13.VisitMatrixEntropyBudget ColdStartV13.VisitMatrixBounds ColdStartV13.VisitMatrixOUDrop
open ColdStartV13.OUJointMark ColdStartV13.OUIntegratedMark ColdStartV13.HeatMarkCoupling
open scoped MeasureTheory ENNReal RealInnerProductSpace Topology ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Ops" I:max => ((Vec I) →L[ℝ] (Vec I))

def hφ (x : ℝ) := x*log x
def ridgeUpper (d m η : ℝ) := (d-m)*hφ η+m*hφ (1+η)
def ridgeLower (d m η : ℝ) := d*hφ (m/d+η)
def dimension (I : Type*) [Fintype I] : ℝ := Fintype.card I

theorem scalar_ridge_chord {η x : ℝ} (hη : 0 ≤ η) (hx : η ≤ x) (hX : x ≤ η+1) :
    hφ x ≤ (1-(x-η))*hφ η+(x-η)*hφ (1+η) := by
  have h0 : η ∈ Ici (0:ℝ) := hη
  have h1 : 1+η ∈ Ici (0:ℝ) := by simp; linarith
  have h := Real.convexOn_mul_log.2 h0 h1 (show 0 ≤ 1-(x-η) by linarith)
    (sub_nonneg.mpr hx) (show 1-(x-η)+(x-η)=1 by ring)
  have hX' : (1-(x-η))*η+(x-η)*(1+η)=x := by ring
  simp only [smul_eq_mul,hX'] at h
  exact h

theorem spectral_trace_sum (A : Ops I) (hA : A.IsSymmetric) :
    (∑ i : Fin (Module.finrank ℝ (Vec I)), hA.eigenvalues rfl i) = tr A := by
  rw [trace_on_orthonormal (hA.eigenvectorBasis rfl)]
  apply sum_congr rfl
  intro i _
  have h : A (hA.eigenvectorBasis rfl i) = hA.eigenvalues rfl i • hA.eigenvectorBasis rfl i :=
    hA.apply_eigenvectorBasis rfl i
  rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,
    (hA.eigenvectorBasis rfl).orthonormal.norm_eq_one,one_pow,mul_one]

theorem ridge_trace_add (η : ℝ) (A : Mat I) :
    tr (addRidge η A) = tr (toOperator A)+dimension I * η := by
  change LinearMap.trace ℝ (Vec I) ((toOperator A).toLinearMap + η • (1 : (Vec I) →ₗ[ℝ] (Vec I))) = _
  simp only [tr,map_add,map_smul,LinearMap.trace_one,finrank_euclideanSpace,dimension,smul_eq_mul,mul_comm]

theorem ridge_eigen_interval (η : ℝ) (A : Mat I) (hA : isPSDContraction A)
    (i : Fin (Module.finrank ℝ (Vec I))) :
    η ≤ (ridge_symmetric η A hA.1).eigenvalues rfl i ∧
      (ridge_symmetric η A hA.1).eigenvalues rfl i ≤ η+1 := by
  let B := addRidge η A
  let hB := ridge_symmetric η A hA.1
  let x := hB.eigenvectorBasis rfl i
  have h₁ : η ≤ hB.eigenvalues rfl i :=
    eigen_lower_of_form B hB η (ridge_gap η A (fun x => (hA.2 x).1)) i
  have h₂ := (hA.2 x).2
  have he : B x = hB.eigenvalues rfl i • x := hB.apply_eigenvectorBasis rfl _
  have hx : ‖x‖ = 1 := (hB.eigenvectorBasis rfl).orthonormal.norm_eq_one _
  have hxx : ⟪x,B x⟫ = η*‖x‖^2+⟪x,toOperator A x⟫ := by
    change ⟪x,toOperator A x+η • x⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,add_comm]
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at hxx
  rw [hx,one_pow] at h₂
  exact ⟨h₁,by linarith⟩

theorem ridge_pointwise_upper {η : ℝ} (hη : 0 ≤ η) (A : Mat I) (hA : isPSDContraction A) :
    ridgeEntropy η A ≤ ridgeUpper (dimension I) (tr (toOperator A)) η := by
  rw [ridgeEntropy_at η A hA.1]
  unfold matrixEntropy
  let x := (ridge_symmetric η A hA.1).eigenvalues rfl
  have h (i : Fin (Module.finrank ℝ (Vec I))) :
      hφ (x i) ≤ (1-(x i-η))*hφ η +(x i-η)*hφ (1+η) :=
    scalar_ridge_chord hη (ridge_eigen_interval η A hA i).1 (ridge_eigen_interval η A hA i).2
  refine (sum_le_sum (fun i _ => h i)).trans_eq ?_
  simp only [sum_add_distrib,←sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,finrank_euclideanSpace]
  have hs : ∑ i, x i = tr (toOperator A)+dimension I * η := by
    rw [spectral_trace_sum,ridge_trace_add]
  rw [hs]
  unfold ridgeUpper dimension
  ring

theorem ridge_pointwise_lower {η : ℝ} (hη : 0 ≤ η) {y : ℝ} (hy : 0 < y)
    (A : Mat I) (hA : isPSDContraction A) :
    dimension I*hφ y + (1+log y)*(tr (toOperator A)+dimension I*η-dimension I*y)
      ≤ ridgeEntropy η A := by
  rw [ridgeEntropy_at η A hA.1]
  unfold matrixEntropy
  let x := (ridge_symmetric η A hA.1).eigenvalues rfl
  have hh := sum_le_sum (s := (univ : Finset (Fin (Module.finrank ℝ (Vec I))))) (fun i _ =>
    ColdStartV13.SpectralEntropy.entropy_tangent (hη.trans (ridge_eigen_interval η A hA i).1) hy)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_fin,finrank_euclideanSpace] at hh
  change y*(dimension I*log y) + (1+log y)*((∑ i,x i)-dimension I*y) ≤ _ at hh
  rw [show y*(dimension I*log y) = dimension I*hφ y by unfold hφ; ring] at hh
  have hs : (∑ i,x i) = tr (toOperator A)+dimension I*η :=
    (spectral_trace_sum (addRidge η A) (ridge_symmetric η A hA.1)).trans (ridge_trace_add η A)
  rwa [hs] at hh

theorem ridge_range_limit {d m : ℝ} (hd : 0 < d) (hm : 0 < m) :
    Tendsto (fun η => ridgeUpper d m η-ridgeLower d m η)
      (𝓝 (0:ℝ)) (𝓝 (m*log (d/m))) := by
  have h0 : Tendsto hφ (𝓝 (0:ℝ)) (𝓝 (hφ 0)) := Real.continuous_mul_log.continuousAt
  have hc : Continuous hφ := Real.continuous_mul_log
  have h1 : ContinuousAt (fun η => hφ (1+η)) (0:ℝ) := hc.comp (continuous_const.add continuous_id) |>.continuousAt
  have hM : ContinuousAt (fun η => hφ (m/d+η)) (0:ℝ) := hc.comp (continuous_const.add continuous_id) |>.continuousAt
  have h := ((h0.const_mul (d-m)).add (h1.tendsto.const_mul m)).sub (hM.tendsto.const_mul d)
  simp only [hφ,add_zero,Real.log_one,mul_zero,add_zero,zero_sub,zero_mul] at h
  have hRat : -(d*(m/d*log (m/d))) = m*log (d/m) := by
    rw [←mul_assoc,mul_div_cancel₀ m hd.ne',log_div hm.ne' hd.ne',log_div hd.ne' hm.ne']
    ring
  exact hRat ▸ h

/-- Pass to the unregularized spectral price using only scalar limits.
No convergence assumption on unregularized matrix root derivatives is
needed in this step. -/
theorem ridge_price_limit {d m k b c : ℝ} (hd : 0 < d) (hm : 0 < m)
    (h : ∀ η : ℝ, 0 < η →
      b*m ≤ m+c*η+k*(ridgeUpper d m η-ridgeLower d m η)) :
    b*m ≤ m+k*m*log (d/m) := by
  have hD := (ridge_range_limit hd hm).const_mul k
  have hC : Tendsto (fun η : ℝ => m+c*η) (𝓝 0) (𝓝 (m+c*0)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
  have hL := (hC.add hD).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp' : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), η ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hp : ∀ᶠ η : ℝ in 𝓝[>] (0:ℝ), b*m ≤ m+c*η+k*(ridgeUpper d m η-ridgeLower d m η) :=
    hp'.mono (fun η hη => h η hη)
  have hout := le_of_tendsto_of_tendsto tendsto_const_nhds hL hp
  simpa only [mul_zero,add_zero,mul_assoc] using hout

end
end ColdStartV13.VisitMatrixEntropyEndpoints
