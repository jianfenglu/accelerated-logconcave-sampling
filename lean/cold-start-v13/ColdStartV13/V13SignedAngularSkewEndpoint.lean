import ColdStartV13.V13SignedAngularIntervalDivergence
import ColdStartV13.V13SignedAngularFiberContinuity
open Set Filter Finset MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularSkewReinsert ColdStartV13.SignedAngularCalibratedIntegral
open ColdStartV13.SignedAngularIntervalDivergence ColdStartV13.SignedAngularFiberContinuity
namespace ColdStartV13.SignedAngularSkewEndpoint
noncomputable section
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "W" => V ι
local notation "E" => V κ
local notation "R" => W→L[ℝ]W

theorem vector_skew_push (P:W→E) (K:W→R) (w:W) (hP:ContDiffAt ℝ 2 P w)
    (hK:DifferentiableAt ℝ K w) (hSkew:(K w).adjoint= -K w) :
    vectorDiv univ (fun i p=>fderiv ℝ P p (K p (basisDir i))) w =
      fderiv ℝ P w (skewD K w):=by
  have hs(j i:ι):DifferentiableAt ℝ (entries K j i) w:=
    (EuclideanSpace.proj j:W→L[ℝ]ℝ).differentiableAt.comp w (hK.clm_apply (differentiableAt_const _))
  have hsk(j i:ι):entries K j i w= -entries K i j w:=skew_entries (K w) hSkew j i
  have h:=vectorDiv_skew_pullback univ (entries K) P w hP
    (fun j _ i _=>hs j i) (fun j _ i _=>hsk j i)
  simpa only [exact_column,vec_of_rows K w hK,skewD] using h

theorem vector_interval (l b:ℝ) (U:ι→ℝ→W→E) (w:W)
    (hU:∀i,FiberC1 (U i)) :
    vectorDiv univ (fun i p=>∫t in l..b,U i t p) w =
      ∫t in l..b,vectorDiv univ (fun i=>U i t) w :=by
  have hV(i:ι):Continuous (fun t=>U i t w):=(hU i).value.comp (continuous_id.prodMk continuous_const)
  have hD(i:ι):Continuous (fun t=>fderiv ℝ (U i t) w (basisDir i)):=
    ((hU i).first.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hd(i:ι):fderiv ℝ (fun p=>∫t in l..b,U i t p) w (basisDir i)=
      ∫t in l..b,fderiv ℝ (U i t) w (basisDir i):=by
    rw [(c1_interval (l:=l) (b:=b) (U i) (hU i).value (hU i).first (hU i).smooth w).fderiv]
    let Ev: (W→L[ℝ]E)→L[ℝ]E:=ContinuousLinearMap.apply ℝ E (basisDir i)
    have hi:IntervalIntegrable (fun t=>fderiv ℝ (U i t) w) volume l b:=
      ((hU i).first.comp (continuous_id.prodMk continuous_const)).intervalIntegrable l b
    exact (Ev.intervalIntegral_comp_comm hi).symm
  unfold vectorDiv
  simp_rw [hd]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [←intervalIntegral.integral_smul]
    exact (intervalIntegral.integral_sub (f:=fun t=>w i • U i t w)
      (g:=fun t=>fderiv ℝ (U i t) w (basisDir i))
      (((hV i).const_smul (w i)).intervalIntegrable l b) ((hD i).intervalIntegrable l b)).symm
  · intro i _
    exact (((hV i).const_smul (w i)).sub (hD i)).intervalIntegrable l b

theorem skew_div_continuous (K:ℝ→W→R) (hK:FiberC1 K) (w:W):
    Continuous (fun t=>skewD (K t) w):=by
  unfold skewD vectorDiv
  refine continuous_finsetSum _ fun i _=>?_
  let A:R→L[ℝ]W:=ContinuousLinearMap.apply ℝ W (basisDir i)
  have he(t:ℝ):fderiv ℝ (fun p=>K t p (basisDir i)) w (basisDir i)=
      (fderiv ℝ (K t) w (basisDir i)) (basisDir i):=by
    have eq : fderiv ℝ (fun p:W=>K t p (basisDir i)) w = A.comp (fderiv ℝ (K t) w):=
      ((A.hasFDerivAt.comp w (hK.smooth t w).hasFDerivAt).fderiv)
    rw [eq]
    rfl
  simp_rw [he]
  have hh:Continuous (fun t=>K t w (basisDir i)):=
    ((hK.value.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)
  have hj:Continuous (fun t=>fderiv ℝ (K t) w (basisDir i) (basisDir i)):=
    (((hK.first.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).clm_apply continuous_const)
  exact (hh.const_smul (w i)).sub hj

/-- Integrate the signed skew push through the actual endpoint
spatial derivative, keeping the coefficient in the Gaussian adjoint. -/
theorem integral_skew_push (P:W→E) (K:ℝ→W→R) (w:W) (l b:ℝ)
    (hP:ContDiff ℝ 2 P) (hK:FiberC1 K) (hSkew:∀t,(K t w).adjoint= -K t w) :
    fderiv ℝ P w (∫t in l..b,skewD (K t) w)=
      vectorDiv univ (fun i p=>∫t in l..b,fderiv ℝ P p (K t p (basisDir i))) w :=by
  have hI:IntervalIntegrable (fun t=>skewD (K t) w) volume l b:=
    (skew_div_continuous K hK w).intervalIntegrable l b
  rw [←(fderiv ℝ P w).intervalIntegral_comp_comm hI]
  have hU(i:ι):FiberC1 (fun t p=>fderiv ℝ P p (K t p (basisDir i))) :=by
    let A:R→L[ℝ]W:=ContinuousLinearMap.apply ℝ W (basisDir i)
    have hF:FiberC1 (fun (_:ℝ) p=>fderiv ℝ P p):=FiberC1.spatialOnly _
      (hP.fderiv_right (m:=1) (by norm_num))
    let C:((W→L[ℝ]E)×W)→E:=fun p=>p.1 p.2
    have hC:ContDiff ℝ 1 C:=contDiff_fst.clm_apply contDiff_snd
    exact (hF.prodMk (hK.post A)).comp (FiberC1.spatialOnly C hC)
  rw [vector_interval l b _ w hU]
  apply intervalIntegral.integral_congr
  intro t _
  exact (vector_skew_push P (K t) w hP.contDiffAt (hK.smooth t w) (hSkew t)).symm
theorem material_vec [DecidableEq κ] (H:W→E→L[ℝ]E) (J:W→R) (h:E→L[ℝ]W) (M:W→E) (r:ℝ) (p:W)
    (hH:Differentiable ℝ H) (hJ:Differentiable ℝ J)
    (hSym:∀w,(H w).adjoint=H w)
    (hM:∀v:E,inner ℝ (M p) v=r*noiseDiv univ (fun i w=>J w (h (H w v)) i) p) :
    M p=r • vectorDiv univ (fun i w=>((H w).comp (h.adjoint.comp (J w).adjoint)) (basisDir i)) p:=by
  let A:(W→L[ℝ]W)→L[ℝ](W→L[ℝ]W):=
    (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let K:=fun w=>(H w).comp (h.adjoint.comp (J w).adjoint)
  have hD:Differentiable ℝ K:=hH.clm_comp ((differentiable_const _).clm_comp (A.differentiable.comp hJ))
  have hE(i:ι)(j:κ)(w:W):K w (basisDir i) j=J w (h (H w (basisDir j))) i:=by
    have hK: (K w).adjoint=(J w).comp (h.comp (H w)):=by
      simp [K,hSym,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_assoc]
    have he:=ContinuousLinearMap.adjoint_inner_left (K w) (basisDir i) (basisDir j)
    rw [hK,real_inner_comm (K w (basisDir i)) (basisDir j)] at he
    simpa [basisDir,EuclideanSpace.inner_single_right] using he.symm
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply]
  change M p j=r*vectorDiv univ (fun i w=>K w (basisDir i)) p j
  rw [vectorDiv_coord univ _ p (fun i _=>(hD p).clm_apply (differentiableAt_const _))]
  have he:(fun i w=>K w (basisDir i) j)=(fun i w=>J w (h (H w (basisDir j))) i):=
    funext fun i=>funext fun w=>hE i j w
  rw [he]
  simpa [basisDir,EuclideanSpace.inner_single_right] using hM (basisDir j)

end
end ColdStartV13.SignedAngularSkewEndpoint
#print axioms ColdStartV13.SignedAngularSkewEndpoint.material_vec
#print axioms ColdStartV13.SignedAngularSkewEndpoint.vector_interval
#print axioms ColdStartV13.SignedAngularSkewEndpoint.integral_skew_push

