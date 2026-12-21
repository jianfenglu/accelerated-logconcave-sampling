import ColdStartV13.V13SignedAngularWeakJets
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.SignedAngularWeakJets
namespace ColdStartV13.SignedAngularFiniteAdjoint
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem bounded_weak (N:ℕ) {I : Set ℝ} (hI : IsOpen I)
    (Γ : Measure W) [IsFiniteMeasure Γ] (Q : ℕ→ℝ×W→E) (M : ℕ→ℝ×W→W)
    (hQC : ∀ n,n≤N→ContinuousOn (Q n) (I ×ˢ univ))
    (hMC : ∀ n,n≤N→ContinuousOn (M n) (I ×ˢ univ))
    (hQd : ∀ n,n<N→∀ u,u∈I→∀w,HasDerivAt (fun v=>Q n (v,w)) (Q (n+1) (u,w)) u)
    (hMd : ∀ n,n<N→∀ u,u∈I→∀w,HasDerivAt (fun v=>M n (v,w)) (M (n+1) (u,w)) u)
    (φ : W→ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : E)
    (h₀ : ∀ u∈I,(∫ w,φ w*inner ℝ (Q 0 (u,w)) v ∂Γ)=
      ∫ w,fderiv ℝ φ w (M 0 (u,w)) ∂Γ) :
    ∀ n,n≤N→∀ u,u∈I → (∫ w,φ w*inner ℝ (Q n (u,w)) v ∂Γ)=
      ∫ w,fderiv ℝ φ w (M n (u,w)) ∂Γ := by
  let T := fun n (p:ℝ×W)=>φ p.2*inner ℝ (Q n p) v
  let D := fun n (p:ℝ×W)=>fderiv ℝ φ p.2 (M n p)
  let K := tsupport φ
  have hK : IsCompact K := hφc
  have hTC(n:ℕ) (hn:n≤N) : ContinuousOn (T n) (I ×ˢ univ) :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul ((hQC n hn).inner continuousOn_const)
  have hDC(n:ℕ) (hn:n≤N) : ContinuousOn (D n) (I ×ˢ univ) :=
    (((contDiff_one_iff_fderiv.mp hφ).2).comp continuous_snd).continuousOn.clm_apply (hMC n hn)
  have hT₀ (n:ℕ) (u:ℝ) (_:u∈I) (w:W) (hw:w∉K) : T n (u,w)=0 := by
    simp only [T,image_eq_zero_of_notMem_tsupport hw,zero_mul]
  have hD₀ (n:ℕ) (u:ℝ) (_:u∈I) (w:W) (hw:w∉K) : D n (u,w)=0 := by
    simp only [D,fderiv_of_notMem_tsupport ℝ hw,zero_apply]
  have hTd (n:ℕ) (hn:n<N) (u:ℝ) (hu:u∈I) (w:W) :
      HasDerivAt (fun t=>T n (t,w)) (T (n+1) (u,w)) u := by
    let L : E→L[ℝ]ℝ := innerSL ℝ v
    have h:= L.hasFDerivAt.comp_hasDerivAt u (hQd n hn u hu w)
    simpa only [L,T,Function.comp_def,innerSL_apply_apply,real_inner_comm] using h.const_mul (φ w)
  have hDd (n:ℕ) (hn:n<N) (u:ℝ) (hu:u∈I) (w:W) :
      HasDerivAt (fun t=>D n (t,w)) (D (n+1) (u,w)) u :=
    (fderiv ℝ φ w).hasFDerivAt.comp_hasDerivAt u (hMd n hn u hu w)
  intro n
  induction n with
  | zero => exact fun _=>h₀
  | succ n hn =>
    intro hs u hu
    have hl:n<N:=by omega
    have hT := integral_deriv_local hI Γ (T n) (T (n+1)) (hTC n hl.le) (hTC (n+1) hs)
      K hK (hT₀ n) (hT₀ (n+1)) (hTd n hl) u hu
    have hD := integral_deriv_local hI Γ (D n) (D (n+1)) (hDC n hl.le) (hDC (n+1) hs)
      K hK (hD₀ n) (hD₀ (n+1)) (hDd n hl) u hu
    have he : (fun t=>∫ w,D n (t,w) ∂Γ) =ᶠ[𝓝 u] (fun t=>∫ w,T n (t,w) ∂Γ) :=
      (show ∀ᶠ t in 𝓝 u,t∈I from hI.mem_nhds hu).mono (fun t ht=>(hn hl.le t ht).symm)
    exact hT.unique (hD.congr_of_eventuallyEq he.symm)


omit [MeasurableSpace W] [BorelSpace W] in
private theorem cont_zj_on {I:Set ℝ} {N:ℕ} {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F:ℝ×W→Y)
      (hF:∀p,p.1∈I→ContDiffAt ℝ N F p) (n:ℕ) (hn:n≤N) :
      ContinuousOn (zj n F) (I ×ˢ univ) := fun p hp=>by
    apply ContinuousAt.continuousWithinAt
    apply (joint_zj_smooth n 0 _).continuousAt
    exact (hF p hp.1).of_le (by exact_mod_cast (show n+0≤N by omega))

omit [MeasurableSpace W] [BorelSpace W] in
private theorem deriv_zj_on {I:Set ℝ} {N:ℕ} {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F:ℝ×W→Y)
      (hF:∀p,p.1∈I→ContDiffAt ℝ N F p) (n:ℕ) (hn:n<N) (u:ℝ) (hu:u∈I) (w:W) :
      HasDerivAt (fun t=>zj n F (t,w)) (zj (n+1) F (u,w)) u := by
    have hC:=joint_zj_smooth n 1 ((hF (u,w) hu).of_le (by exact_mod_cast (show n+1≤N by omega)))
    have hP:HasDerivAt (fun t:ℝ=>(t,w)) (1,(0:W)) u:=(hasDerivAt_id u).prodMk (hasDerivAt_const u w)
    exact (hC.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u hP

/-- Any finite-order smooth compact weak adjoint differentiates through
to that exact order, without assuming any higher differentiability or
global integrability in the Gaussian seeds. -/
theorem compact_jet (N:ℕ) {I:Set ℝ} (hI:IsOpen I) (Γ:Measure W) [IsFiniteMeasure Γ]
    (Q:ℝ×W→E) (M:ℝ×W→W)
    (hQ:∀p,p.1∈I→ContDiffAt ℝ N Q p) (hM:∀p,p.1∈I→ContDiffAt ℝ N M p)
    (φ:W→ℝ) (hφ:ContDiff ℝ 1 φ) (hs:HasCompactSupport φ) (v:E)
    (he:∀u∈I,(∫w,φ w*inner ℝ (Q (u,w)) v ∂Γ)=∫w,fderiv ℝ φ w (M (u,w)) ∂Γ) :
    ∀u∈I,(∫w,φ w*inner ℝ (iteratedDeriv N (fun t=>Q (t,w)) u) v ∂Γ)=
      ∫w,fderiv ℝ φ w (iteratedDeriv N (fun t=>M (t,w)) u) ∂Γ := by
  intro u hu
  have hh:=bounded_weak N hI Γ (fun n=>zj n Q) (fun n=>zj n M) (cont_zj_on Q hQ) (cont_zj_on M hM)
    (deriv_zj_on Q hQ) (deriv_zj_on M hM) φ hφ hs v he N le_rfl u hu
  simpa only [fun w:W => zj_slice N (p:=(u,w)) (hQ (u,w) hu),
    fun w:W=>zj_slice N (p:=(u,w)) (hM (u,w) hu)] using hh
end
end ColdStartV13.SignedAngularFiniteAdjoint
#print axioms ColdStartV13.SignedAngularFiniteAdjoint.compact_jet

