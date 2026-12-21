import ColdStartV13.V13SignedAngularExactPrefix
import ColdStartV13.V13SignedAngularCenterFactor
open Set Filter Finset MeasureTheory InnerProductSpace
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.SignedAngularSkewRule
open ColdStartV13.SignedAngularIntervalDivergence ColdStartV13.SignedAngularFiberContinuity
namespace ColdStartV13.SignedAngularSingleCoefficient
noncomputable section
variable {ι κ:Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
local notation "W" => V ι
local notation "E" => V κ
local notation "R" => W→L[ℝ]W

theorem vectorDiv_linear (U V:ι→W→E) (w:W) (a b:ℝ)
    (hU:∀i,DifferentiableAt ℝ (U i) w) (hV:∀i,DifferentiableAt ℝ (V i) w):
    vectorDiv univ (fun i p=>a • U i p+b • V i p) w =
      a • vectorDiv univ U w + b • vectorDiv univ V w :=by
  unfold vectorDiv
  rw [smul_sum,smul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hD:fderiv ℝ (fun p=>a • U i p+b • V i p) w=
      a • fderiv ℝ (U i) w+b • fderiv ℝ (V i) w:=
    (((hU i).hasFDerivAt.const_smul a).add ((hV i).hasFDerivAt.const_smul b)).fderiv
  rw [hD]
  simp only [add_apply,_root_.smul_apply,smul_add,smul_sub,smul_smul,mul_comm (w i)]
  abel

theorem checked_time_column (B:W→W→L[ℝ]E)
    (K:ℝ→W→R) (hB:ContDiff ℝ 1 B) (hK:FiberC1 K) (l b:ℝ) (i:ι):
    Differentiable ℝ (fun w=>∫t in l..b,B w (K t w (basisDir i))) :=by
  let F:=fun t p=>B p (K t p (basisDir i))
  let L:R→L[ℝ]W:=ContinuousLinearMap.apply ℝ W (basisDir i)
  let M:((W→L[ℝ]E)×W)→E:=fun p=>p.1 p.2
  have hM:ContDiff ℝ 1 M:=contDiff_fst.clm_apply contDiff_snd
  have hF:FiberC1 F:=
    ((FiberC1.spatialOnly B hB).prodMk (hK.post L)).comp (FiberC1.spatialOnly M hM)
  intro w
  exact (c1_interval (l:=l) (b:=b) F hF.value hF.first hF.smooth w).differentiableAt

theorem time_column_factor (B:W→W→L[ℝ]E) (K:ℝ→W→R) (hK:FiberC1 K) (l b:ℝ) (i:ι) (p:W):
    B p ((∫t in l..b,K t p) (basisDir i))=∫t in l..b,B p (K t p (basisDir i)):=by
  let L:R→L[ℝ]E:=(B p).comp (ContinuousLinearMap.apply ℝ W (basisDir i))
  have hI:IntervalIntegrable (fun t=>K t p) volume l b:=
    (hK.value.comp (continuous_id.prodMk continuous_const)).intervalIntegrable l b
  exact (L.intervalIntegral_comp_comm hI).symm

/-- Algebraic combination of the three exact divergences into the
single manuscript BC coefficient. The actual center column is
supplied by its already-checked full canonical inverse identity. -/
theorem recombine_BC {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B₀:W→X→L[ℝ]E) (B:W→W→L[ℝ]E) (ιZ:W→L[ℝ]X)
    (J:W→R) (C₀:W→W→L[ℝ]X) (H:W→E→L[ℝ]E) (G:E→L[ℝ]W)
    (K₀ K₁:ℝ→W→R) (hK₀:FiberC1 K₀) (hK₁:FiberC1 K₁) (hB:ContDiff ℝ 1 B)
    (hH:Differentiable ℝ H) (hJ:Differentiable ℝ J)
    (r l m b:ℝ) (p:W)
    (h₀:∀w,(B₀ w).comp (C₀ w)=r • ((H w).comp (G.adjoint.comp (J w).adjoint)))
    (hZ:∀w,B w=(B₀ w).comp ιZ) :
    let C:=fun w=>C₀ w+r^2 • (ιZ.comp ((∫t in l..m,K₀ t w)+(∫t in m..b,K₁ t w)))
    vectorDiv univ (fun i w=>B₀ w (C w (basisDir i))) p=
      r • vectorDiv univ (fun i w=>H w (G.adjoint ((J w).adjoint (basisDir i)))) p +
      r^2 • (vectorDiv univ (fun i w=>∫t in l..m,B w (K₀ t w (basisDir i))) p+
        vectorDiv univ (fun i w=>∫t in m..b,B w (K₁ t w (basisDir i))) p):=by
  intro C
  let A:=fun i w=>H w (G.adjoint ((J w).adjoint (basisDir i)))
  let V₀:=fun i w=>∫t in l..m,B w (K₀ t w (basisDir i))
  let V₁:=fun i w=>∫t in m..b,B w (K₁ t w (basisDir i))
  have hA(i:ι):Differentiable ℝ (A i):=by
    let L:R→L[ℝ]R:=(ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
    exact hH.clm_apply (G.adjoint.differentiable.comp ((L.differentiable.comp hJ).clm_apply (differentiable_const _)))
  have d₀(i:ι):Differentiable ℝ (V₀ i):=checked_time_column B K₀ hB hK₀ l m i
  have d₁(i:ι):Differentiable ℝ (V₁ i):=checked_time_column B K₁ hB hK₁ m b i
  have he(i:ι)(w:W): B₀ w (C w (basisDir i))=r • A i w+r^2 • (V₀ i w+V₁ i w):=by
    have hm:=congrArg (fun L:W→L[ℝ]E=>L (basisDir i)) (h₀ w)
    change B₀ w (C₀ w (basisDir i))=r • A i w at hm
    simp only [C,add_apply,_root_.smul_apply,map_add,map_smul,ContinuousLinearMap.comp_apply,hm]
    have hn(v:W):B₀ w (ιZ v)=B w v:=(congrArg (fun L:W→L[ℝ]E=>L v) (hZ w)).symm
    rw [hn,hn,time_column_factor B K₀ hK₀,time_column_factor B K₁ hK₁]
  rw [show (fun i w=>B₀ w (C w (basisDir i))) =
    (fun i w=>r • A i w+r^2 • (V₀ i w+V₁ i w)) from funext fun i=>funext (he i)]
  rw [vectorDiv_linear A (fun i w=>V₀ i w+V₁ i w) p r (r^2)
    (fun i=>hA i p) (fun i=>(d₀ i p).add (d₁ i p))]
  have heq := vectorDiv_linear V₀ V₁ p 1 1 (fun i=>d₀ i p) (fun i=>d₁ i p)
  simp only [one_smul] at heq
  rw [heq]
end
end ColdStartV13.SignedAngularSingleCoefficient
#print axioms ColdStartV13.SignedAngularSingleCoefficient.recombine_BC

