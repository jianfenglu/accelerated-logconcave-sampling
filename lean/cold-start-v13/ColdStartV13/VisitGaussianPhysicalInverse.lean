import ColdStartV13.VisitGaussianInverseBound
import ColdStartV13.ClockAxisInverseSmooth
import ColdStartV13.GainAxisInverseOperator
namespace ColdStartV13.VisitGaussianPhysicalInverse
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth ColdStartV13.ClockMatrixInverse
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ClockFittedAllSlots
open ColdStartV13.ClockAllSlotMatrixProduct ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots ColdStartV13.ImplicitRowStars
open ColdStartV13.ClockActualAxisWeightedEndpoints (units)
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.ClockAxisEndpoint ColdStartV13.ClockActualAxisReadout
open ColdStartV13.VisitGaussianInverseSlots ColdStartV13.VisitGaussianInverseBound
open private ColdStartV13.ClockFittedAllSlots.flow_inverse_witness from ColdStartV13.ClockFittedAllSlots
open private ColdStartV13.VisitGaussianPhysicalMultiplier.factorial_cap from ColdStartV13.VisitGaussianPhysicalMultiplier
open private ColdStartV13.VisitGaussianSplitRule.append_sd from ColdStartV13.VisitGaussianSplitRule
open scoped ContDiff
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "Op"=>E→L[ℝ]E

def entries (M:E→Op):Mat ι:=fun i j z=>entry (M z) i j
private theorem entries_smooth (M:E→Op) (h:ContDiff ℝ ∞ M):Smooth (entries M):=by
  intro i j
  exact (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp (h.clm_apply (contDiff_const (c:=basisDir j)))

private theorem prod_id (A B:E→Op) (h:∀ z,(A z).comp (B z)=ContinuousLinearMap.id ℝ E):
    matProduct (entries A) (entries B)=ClockMatrixInverse.Id:=by
  funext i j z
  change (∑ k,entry (A z) i k*entry (B z) k j)=if i=j then 1 else 0
  rw [←entry_comp,h];simp [entry,basisDir,EuclideanSpace.single]

private theorem split_zero (ρ:ℝ) (M:E→Op) (x:E) (c:ℝ) (h:‖M x‖≤c):Split (jetMatrix ρ x (entries M) 0) c:=by
  have H:Split (b0 M x) c:=b0_allSplits_op M x c h
  have H':=split_relabel (Equiv.equivOfIsEmpty PEmpty (Fin 0)) H
  have he:jetMatrix ρ x (entries M) 0=reindex (Equiv.equivOfIsEmpty PEmpty (Fin 0)) (b0 M x):=by
    funext d i j;simp [jetMatrix,ColdStartV13.ClockProductRows.jet,scaledDerivatives,entries,reindex,b0]
  rw [he];exact H'

private theorem pos_sub (ρ:ℝ) (f:E→ℝ) (hf:ContDiff ℝ ∞ f) (c:ℝ) (I:List ι) (hI:I≠[]):
    scaledDerivatives ρ I (fun z=>f z-c)=scaledDerivatives ρ I f:=by
  induction I using List.reverseRecOn with
  | nil=>exact False.elim (hI rfl)
  | append_singleton I i _=>
    rw [ColdStartV13.VisitGaussianSplitRule.append_sd,ColdStartV13.VisitGaussianSplitRule.append_sd]
    congr 1;funext z
    change ρ*(fderiv ℝ (fun y=>f y-c) z (basisDir i))=ρ*(fderiv ℝ f z (basisDir i))
    rw [fderiv_fun_sub (hf.differentiable (by simp) z) (differentiableAt_const _),fderiv_fun_const,Pi.zero_apply,sub_zero]

/-- All-slot, all-spatial-order bound for the ACTUAL inverse Gaussian-source Jacobian
of the physical endpoint diffeomorphism. No inverse-jet estimate or linear solve is
postulated. This is the J leaf used in the frozen gain/clock Gaussian estimates. -/
theorem actual_inverse_banks {U:E→ℝ} {κ a r s:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hs:0<s) (hs1:s<1) (hSmall:a*(r*s)^2≤1/8)
    (S:(E×E)→ℝ→E) (hS:∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (x:E) (φ:E≃E) (hφ:∀ w,φ w=S (x,w) s) (N:ℕ):
    let ρ:=Real.sqrt (1-s^2)/2
    let B:=fun w=>fderiv ℝ φ.symm (φ w)
    let g:=Real.exp (a*r^2*s)
    let M:=16*a*r^2*s
    Smooth (entries B) ∧ ∀ w n,n≤N→Split (jetMatrix ρ w (entries B) n)
      (g*(16*((N:ℝ)+1)^2*(1+g*M))^n):=by
  intro ρ B g M
  let T:=fun p:E×E=>S p s
  let G:=fun x w=>S (x,w) s-w
  let A:=fderiv ℝ φ
  have ht:ContDiff ℝ ω T:=actual_axis_solution_endpoint_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS
  have hEq:(fun w=>T (x,w))=φ:=funext fun w=>(hφ w).symm
  have hSφ:ContDiff ℝ ∞ φ:=by rw [←hEq];exact (ht.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have hSψ:=ColdStartV13.ClockAxisInverseSmooth.actual_axis_inverse_smooth hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S hS x φ hφ hSφ
  have hAsm:ContDiff ℝ ∞ A:=hSφ.fderiv_right (by simp)
  have hBsm:ContDiff ℝ ∞ B:=(hSψ.fderiv_right (m:=∞) (by simp)).comp hSφ
  obtain ⟨_,_,hAB,hBA⟩:=ColdStartV13.ClockFittedAllSlots.flow_inverse_witness φ (hSφ.of_le (by simp)) (hSψ.of_le (by simp))
  have hA:=entries_smooth A hAsm
  have hB:=entries_smooth B hBsm
  have hb:=ColdStartV13.GainAxisInverseOperator.actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x S hS φ hφ
  have hMat (i j:ι):jacMat G (some ()) x i j =fun w=>entries A i j w-entry (ContinuousLinearMap.id ℝ E) i j:=by
    funext w
    have H:ColdStartV13.GainAxisNativeJacobian.nativeJac G (some ()) x w=A w-ContinuousLinearMap.id ℝ E:=by
      have h:=(axis_residual_native_read T (ht.of_le (by simp)) x w).2
      rw [hEq] at h;exact h
    change ColdStartV13.GainAxisNativeJacobian.nativeJac G (some ()) x w (basisDir j) i=_
    rw [H];rfl
  have hM:0≤M:=by dsimp [M];positivity
  have hG:0≤g:=(Real.exp_pos _).le
  let u:=8*((N:ℝ)+1)
  have hu:0<u:=by dsimp [u];positivity
  refine ⟨hB,fun w n hn=>?_⟩
  have hPos (j:ℕ) (hj:0<j) (hjt:j≤N):Split (jetMatrix ρ w (entries A) j) (M*u^j):=by
    have hh:=actual_axis_solution_canonical_banks hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall S hS x w (some ()) j
    have hR:Split (jetMatrix ρ w (jacMat G (some ()) x) j) (M*((j+1).factorial:ℝ)*8^j):=by
      simpa only [Split,ρ,G,M,units,Option.some_ne_none,ite_false,one_mul] using hh.1
    have he:jetMatrix ρ w (jacMat G (some ()) x) j=jetMatrix ρ w (entries A) j:=by
      funext d i k
      change scaledDerivatives ρ (List.ofFn d) (jacMat G (some ()) x i k) w=_
      rw [hMat,pos_sub ρ (entries A i k) (hA i k) _ _ (by intro he;have:=congrArg List.length he;simp at this;omega)]
      rfl
    rw [he] at hR
    have hf:((j+1).factorial:ℝ)≤((N:ℝ)+1)^j:=by exact_mod_cast ColdStartV13.VisitGaussianPhysicalMultiplier.factorial_cap N j hjt
    have hcap:M*((j+1).factorial:ℝ)*8^j≤M*u^j:=by
      dsimp [u];rw [mul_pow];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hM) (pow_nonneg (by norm_num:0≤(8:ℝ)) j)]
    intro p hp hh a' b';exact (hR p hp hh a' b').trans (by gcongr)
  have H:=inverse_all_splits ρ w (entries A) (entries B) hA hB (prod_id A B hAB) (prod_id B A hBA) N hM hG hu (split_zero ρ B w g (hb w)) hPos n hn
  convert H using 2;dsimp [u];ring

end
end ColdStartV13.VisitGaussianPhysicalInverse
#print axioms ColdStartV13.VisitGaussianPhysicalInverse.actual_inverse_banks
