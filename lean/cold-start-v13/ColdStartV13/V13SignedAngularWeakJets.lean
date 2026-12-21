import ColdStartV13.GainCenterLaw
import ColdStartV13.V13SignedAngularMixedPartial

/-! Compact weak Gaussian angular jets on the full open signed disk.
Derivatives are taken locally in the angle, where compact tests make
domination automatic, with no unproved Gaussian derivative moment. -/

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.SignedAngularMixedPartial

namespace ColdStartV13.SignedAngularWeakJets

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]

omit [NormedSpace ℝ W] in
theorem integral_deriv_local {I : Set ℝ} (hI : IsOpen I)
    (Γ : Measure W) [IsFiniteMeasure Γ] (T D : ℝ×W→ℝ)
    (hTC : ContinuousOn T (I ×ˢ univ)) (hDC : ContinuousOn D (I ×ˢ univ))
    (K : Set W) (hK : IsCompact K)
    (hT₀ : ∀ u ∈ I, ∀ w ∉ K, T (u,w)=0)
    (hD₀ : ∀ u ∈ I, ∀ w ∉ K, D (u,w)=0)
    (hTd : ∀ u∈I,∀ w,HasDerivAt (fun v=>T (v,w)) (D (u,w)) u)
    (u : ℝ) (hu : u ∈ I) :
    HasDerivAt (fun v=>∫ w,T (v,w) ∂Γ) (∫ w,D (u,w) ∂Γ) u := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hu)
  let S := Metric.closedBall u (ε/2)
  have hS : S ∈ 𝓝 u := Metric.closedBall_mem_nhds u (half_pos hε)
  have hSI : S ⊆ I := fun v hv => hb
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hε)))
  have hboundC : IsCompact ((fun p=>‖D p‖) '' (S ×ˢ K)) :=
    ((isCompact_closedBall u (ε/2)).prod hK).image_of_continuousOn
      (hDC.norm.mono (fun p hp=>⟨hSI hp.1,mem_univ _⟩))
  obtain ⟨C,hC⟩ := hboundC.bddAbove
  have hbound (w : W) (v : ℝ) (hv : v ∈ S) : ‖D (v,w)‖≤max 0 C := by
    by_cases hw:w∈K
    · exact (hC (mem_image_of_mem _ ⟨hv,hw⟩)).trans (le_max_right ..)
    · rw [hD₀ v (hSI hv) w hw,norm_zero]; exact le_max_left .. 
  have hTs (v:ℝ) (hv:v∈I) : Continuous (fun w=>T (v,w)) :=
    continuousOn_univ.mp (hTC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _=>⟨hv,mem_univ _⟩))
  have hDs : Continuous (fun w=>D (u,w)) :=
    continuousOn_univ.mp (hDC.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _=>⟨hu,mem_univ _⟩))
  have hF : Integrable (fun w=>T (u,w)) Γ :=
    (hTs u hu).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hT₀ u hu))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=Γ)
    (F:=fun v w=>T (v,w)) (F':=fun v w=>D (v,w)) (bound:=fun _=>max 0 C)
    hS ((show ∀ᶠ v in 𝓝 u, v∈S from hS).mono (fun v hv=>(hTs v (hSI hv)).stronglyMeasurable.aestronglyMeasurable))
    hF hDs.stronglyMeasurable.aestronglyMeasurable
    (Eventually.of_forall hbound) (integrable_const _)
    (Eventually.of_forall fun w v hv=>hTd v (hSI hv) w)).2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any compact Gaussian test can be held fixed throughout every
finite angular differentiation. Consequently the divergence identity
survives exactly in every angular order on the signed disk. -/
theorem weak_adjoints_all_orders {I : Set ℝ} (hI : IsOpen I)
    (Γ : Measure W) [IsFiniteMeasure Γ] (Q : ℕ→ℝ×W→E) (M : ℕ→ℝ×W→W)
    (hQC : ∀ n,ContinuousOn (Q n) (I ×ˢ univ))
    (hMC : ∀ n,ContinuousOn (M n) (I ×ˢ univ))
    (hQd : ∀ n u,u∈I→∀w,HasDerivAt (fun v=>Q n (v,w)) (Q (n+1) (u,w)) u)
    (hMd : ∀ n u,u∈I→∀w,HasDerivAt (fun v=>M n (v,w)) (M (n+1) (u,w)) u)
    (φ : W→ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : E)
    (h₀ : ∀ u∈I,(∫ w,φ w*inner ℝ (Q 0 (u,w)) v ∂Γ)=
      ∫ w,fderiv ℝ φ w (M 0 (u,w)) ∂Γ) :
    ∀ n u,u∈I → (∫ w,φ w*inner ℝ (Q n (u,w)) v ∂Γ)=
      ∫ w,fderiv ℝ φ w (M n (u,w)) ∂Γ := by
  let T := fun n (p:ℝ×W)=>φ p.2*inner ℝ (Q n p) v
  let D := fun n (p:ℝ×W)=>fderiv ℝ φ p.2 (M n p)
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hTC(n:ℕ) : ContinuousOn (T n) (I ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul ((hQC n).inner continuousOn_const)
  have hDC(n:ℕ) : ContinuousOn (D n) (I ×ˢ univ) :=
    (((contDiff_one_iff_fderiv.mp hφ).2).comp continuous_snd).continuousOn.clm_apply (hMC n)
  have hT₀ (n:ℕ) (u:ℝ) (_:u∈I) (w:W) (hw:w∉K) : T n (u,w)=0 := by
    simp only [T,image_eq_zero_of_notMem_tsupport hw,zero_mul]
  have hD₀ (n:ℕ) (u:ℝ) (_:u∈I) (w:W) (hw:w∉K) : D n (u,w)=0 := by
    simp only [D,fderiv_of_notMem_tsupport ℝ hw,zero_apply]
  have hTd (n:ℕ) (u:ℝ) (hu:u∈I) (w:W) :
      HasDerivAt (fun t=>T n (t,w)) (T (n+1) (u,w)) u := by
    let L : E→L[ℝ]ℝ := innerSL ℝ v
    have h:= L.hasFDerivAt.comp_hasDerivAt u (hQd n u hu w)
    simpa only [L,T,Function.comp_def,innerSL_apply_apply,real_inner_comm] using h.const_mul (φ w)
  have hDd (n:ℕ) (u:ℝ) (hu:u∈I) (w:W) :
      HasDerivAt (fun t=>D n (t,w)) (D (n+1) (u,w)) u :=
    (fderiv ℝ φ w).hasFDerivAt.comp_hasDerivAt u (hMd n u hu w)
  intro n
  induction n with
  | zero => exact h₀
  | succ n hn =>
    intro u hu
    have hT := integral_deriv_local hI Γ (T n) (T (n+1)) (hTC n) (hTC (n+1))
      K hK (hT₀ n) (hT₀ (n+1)) (hTd n) u hu
    have hD := integral_deriv_local hI Γ (D n) (D (n+1)) (hDC n) (hDC (n+1))
      K hK (hD₀ n) (hD₀ (n+1)) (hDd n) u hu
    have he : (fun t=>∫ w,D n (t,w) ∂Γ) =ᶠ[𝓝 u] (fun t=>∫ w,T n (t,w) ∂Γ) :=
      (show ∀ᶠ t in 𝓝 u,t∈I from hI.mem_nhds hu).mono (fun t ht=>(hn t ht).symm)
    exact hT.unique (hD.congr_of_eventuallyEq he.symm)

end
end ColdStartV13.SignedAngularWeakJets
#print axioms ColdStartV13.SignedAngularWeakJets.integral_deriv_local
#print axioms ColdStartV13.SignedAngularWeakJets.weak_adjoints_all_orders
