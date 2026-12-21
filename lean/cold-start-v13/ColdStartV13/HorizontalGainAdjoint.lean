import ColdStartV13.GainSkewScalar
import ColdStartV13.GainClockPointwiseColumn
import ColdStartV13.GainClockNativeMark
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Remove the ancillary row from a compact differentiated
Gaussian adjunction and obtain the pointwise scalar divergence.
Only the ordinary joint C¹ force regularity and weak time identity
are required; no pointwise adjunction is assumed. -/
namespace ColdStartV13.HorizontalGainAdjoint

open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev ColdStartV13.GainClockPointwiseColumn
open scoped Topology ContDiff

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι
local notation "γ" => stdGaussian E

open private positive_gaussian_bump from ColdStartV13.GainSkewScalar

omit [DecidableEq ι] in
/-- For a horizontal field, the second Gaussian derivative vanishes exactly.
A compact positive mask removes the second row without enlarging the test class. -/
theorem forget_ancillary_test_derivative (Q : ℝ→E→ℝ) (T : E→E) (v : ℝ)
    (hWeak : ∀ φ : E×E→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      HasDerivAt (fun t=>∫ p, φ p * Q t p.1 ∂(Measure.prod γ γ))
        (∫ p, fderiv ℝ φ p (T p.1,0) ∂(Measure.prod γ γ)) v)
    (ψ : E→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    HasDerivAt (fun t=>∫ w, ψ w * Q t w ∂γ)
      (∫ w, fderiv ℝ ψ w (T w) ∂γ) v := by
  have hBump : ∃ χ : E→ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      0 < ∫ z, χ z ∂γ := positive_gaussian_bump
  obtain ⟨χ,hχ,hχs,hχpos⟩ := hBump
  let C := ∫ y, χ y ∂γ
  have hC : C≠0 := hχpos.ne'
  have hχ₁ : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  let φ := fun p : E×E=>ψ p.1*χ p.2
  have hφ : ContDiff ℝ 1 φ := (hψ.comp contDiff_fst).mul (hχ₁.comp contDiff_snd)
  have hφs : HasCompactSupport φ := by
    refine HasCompactSupport.intro (hψs.prod hχs) (fun p hp=>?_ )
    by_cases h₁ : p.1∈tsupport ψ
    · have h₂ : p.2∉tsupport χ := fun h₂=>hp ⟨h₁,h₂⟩
      simp [φ,image_eq_zero_of_notMem_tsupport h₂]
    · simp [φ,image_eq_zero_of_notMem_tsupport h₁]
  have hD (p : E×E) :
      fderiv ℝ φ p (T p.1,0) = (fderiv ℝ ψ p.1 (T p.1))*χ p.2 := by
    have h₁ := ((hψ.differentiable one_ne_zero p.1).hasFDerivAt).comp p
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have h₂ := ((hχ₁.differentiable one_ne_zero p.2).hasFDerivAt).comp p
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have he : fderiv ℝ φ p = _ := (h₁.mul h₂).fderiv
    rw [he]
    simp [mul_comm]
  have hValue (t : ℝ) : (∫ p, φ p * Q t p.1 ∂(Measure.prod γ γ)) =
      (∫ w, ψ w * Q t w ∂γ)*C := by
    calc
      _ = ∫ p : E×E, (ψ p.1*Q t p.1)*χ p.2 ∂(Measure.prod γ γ) :=
        integral_congr_ae (ae_of_all _ (fun p=>by dsimp [φ]; ring))
      _ = _ := integral_prod_mul (μ:=γ) (ν:=γ) (fun w : E=>ψ w*Q t w) χ
  have hSlope : (∫ p, fderiv ℝ φ p (T p.1,0) ∂(Measure.prod γ γ)) =
      (∫ w, fderiv ℝ ψ w (T w) ∂γ)*C := by
    simp_rw [hD]
    exact integral_prod_mul (μ:=γ) (ν:=γ) (fun w : E=>fderiv ℝ ψ w (T w)) χ
  have h := hWeak φ hφ hφs
  simp_rw [hValue,hSlope] at h
  have h' := h.div_const C
  simpa only [mul_div_cancel_right₀ _ hC] using h'

omit [DecidableEq ι] in
private theorem compact_slice_integral_derivative
    {S : Set ℝ} (hS : IsOpen S) {v : ℝ} (hv : v ∈ S)
    (Q D : ℝ→E→ℝ)
    (hQ : ContinuousOn (Function.uncurry Q) (S×ˢ(Set.univ:Set E)))
    (hD : ContinuousOn (Function.uncurry D) (S×ˢ(Set.univ:Set E)))
    (hd : ∀ t∈S,∀ w,HasDerivAt (fun s=>Q s w) (D t w) t)
    (ψ : E→ℝ) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    HasDerivAt (fun t=>∫ w, ψ w*Q t w ∂γ) (∫ w,ψ w*D v w ∂γ) v := by
  obtain ⟨ε,hε,hεS⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds hv)
  let K := Metric.closedBall v (ε/2)
  have hKS : K⊆S := (Metric.closedBall_subset_ball (by linarith)).trans hεS
  have hKN : K∈𝓝 v := Metric.closedBall_mem_nhds v (by linarith)
  let q := fun t w=>ψ w*Q t w
  let d := fun t w=>ψ w*D t w
  have hQC (t : ℝ) (ht : t∈S) : Continuous (q t) :=
    hψ.mul (continuousOn_univ.mp
      (hQ.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w _=>⟨ht,mem_univ _⟩)))
  have hDC (t : ℝ) (ht : t∈S) : Continuous (d t) :=
    hψ.mul (continuousOn_univ.mp
      (hD.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun w _=>⟨ht,mem_univ _⟩)))
  have hKp : IsCompact (K×ˢtsupport ψ) := (isCompact_closedBall _ _).prod hψs
  have hDC' : ContinuousOn (Function.uncurry d) (K×ˢtsupport ψ) :=
    (hψ.comp continuous_snd).continuousOn.mul
      (hD.mono (fun _ h=>⟨hKS h.1,mem_univ _⟩))
  obtain ⟨C,hC⟩ := hKp.exists_bound_of_continuousOn hDC'
  have hDb (t : ℝ) (ht : t∈K) (w : E) : ‖d t w‖≤max C 0 := by
    by_cases hw : w∈tsupport ψ
    · exact (hC (t,w) ⟨ht,hw⟩).trans (le_max_left _ _)
    · simp only [d,image_eq_zero_of_notMem_tsupport hw,zero_mul,norm_zero,le_max_right]
  have hdiff (t : ℝ) (ht : t∈K) (w : E) : HasDerivAt (fun s=>q s w) (d t w) t :=
    (hd t (hKS ht) w).const_mul _
  have hMeas : ∀ᶠ t in 𝓝 v,AEStronglyMeasurable (q t) γ :=
    (hS.eventually_mem hv).mono (fun t ht=>(hQC t ht).stronglyMeasurable.aestronglyMeasurable)
  have hInt : Integrable (q v) γ :=
    (hQC v hv).integrable_of_hasCompactSupport hψs.mul_right
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hKN hMeas hInt
    ((hDC v hv).stronglyMeasurable.aestronglyMeasurable)
    (ae_of_all _ (fun w t ht=>hDb t ht w)) (integrable_const (max C 0))
    (ae_of_all _ (fun w t ht=>hdiff t ht w))).2

omit [DecidableEq ι] in
private theorem derivative_at_slice (Q : ℝ→E→ℝ) {S : Set ℝ} (hS : IsOpen S)
    (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) (S×ˢ(Set.univ:Set E)))
    {t : ℝ} (ht : t∈S) (w : E) :
    HasDerivAt (fun s=>Q s w) (fderiv ℝ (Function.uncurry Q) (t,w) ((1:ℝ),(0:E))) t := by
  have hp : (t,w) ∈ S×ˢ(Set.univ:Set E) := ⟨ht,mem_univ _⟩
  have hP : IsOpen (S×ˢ(Set.univ:Set E)) := hS.prod isOpen_univ
  have hh := ((hQ (t,w) hp).contDiffAt (hP.mem_nhds hp)).differentiableAt one_ne_zero
  exact (hh.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜:=ℝ) t w)).hasDerivAt

/-- Closed formula for the pointwise horizontal force derivative; the input weak
statement is precisely the differentiated compact Gaussian adjunction on the
scalar specialization of the two-row law. -/
theorem horizontal_pointwise_from_weak {S : Set ℝ} (hS : IsOpen S) {v : ℝ} (hv : v∈S)
    (Q : ℝ→E→ℝ) (T : E→E)
    (hQ : ContDiffOn ℝ 1 (Function.uncurry Q) (S×ˢ(Set.univ:Set E)))
    (hT : ContDiff ℝ 1 T)
    (hWeak : ∀ φ : E×E→ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      HasDerivAt (fun t=>∫ p, φ p * Q t p.1 ∂(Measure.prod γ γ))
        (∫ p, fderiv ℝ φ p (T p.1,0) ∂(Measure.prod γ γ)) v) :
    ∀ w, HasDerivAt (fun s=>Q s w) (divergence (fun i z=>T z i) w) v := by
  let P := S×ˢ(Set.univ:Set E)
  let D := fun t w=>fderiv ℝ (Function.uncurry Q) (t,w) ((1:ℝ),(0:E))
  have hP : IsOpen P := hS.prod isOpen_univ
  have hDC : ContinuousOn (Function.uncurry D) P :=
    (hQ.continuousOn_fderiv_of_isOpen hP le_rfl).clm_apply continuousOn_const
  have hvD : Continuous (D v) := continuousOn_univ.mp
    (hDC.comp (continuous_const.prodMk continuous_id).continuousOn (fun w _=>⟨hv,mem_univ _⟩))
  have hEq : D v = divergence (fun i z=>T z i) := by
    apply column_pointwise_of_weak _ _ (fun i=>(EuclideanSpace.proj i).contDiff.comp hT) hvD
    intro ψ hψ hψs
    have hD₁ := compact_slice_integral_derivative hS hv Q D hQ.continuousOn hDC
      (fun t ht w=>derivative_at_slice Q hS hQ ht w) ψ hψ.continuous hψs
    have hD₂ := forget_ancillary_test_derivative Q T v hWeak ψ hψ hψs
    rw [hD₁.unique hD₂]
    apply integral_congr_ae
    refine ae_of_all _ (fun w=>?_ )
    change fderiv ℝ ψ w (T w) = ∑ i,T w i*partialD i ψ w
    nth_rw 1 [← ColdStartV13.GainClockNativeMark.basisDir_sum (T w)]
    simp only [map_sum,map_smul,smul_eq_mul,partialD]
  intro w
  rw [← hEq]
  exact derivative_at_slice Q hS hQ hv w

end
end ColdStartV13.HorizontalGainAdjoint

#print axioms ColdStartV13.HorizontalGainAdjoint.forget_ancillary_test_derivative
#print axioms ColdStartV13.HorizontalGainAdjoint.horizontal_pointwise_from_weak
