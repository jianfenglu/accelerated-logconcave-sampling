import ColdStartV13.V13GainCActualFirstGaussian
import ColdStartV13.V13GainBoundedInverse
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The next exact C derivative, not a dimensional bound

The real ordered mixed derivative rules retain both crossed
products. The second true Gaussian column reads the actual two
noise slots and the actual input Gaussian matrix column.
-/
namespace ColdStartV13.V13GainCSecondDifferential

open ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.V13GainBoundedInverse
open ColdStartV13.V13GainCFirstTensor ColdStartV13.V13GainCFirstCalculus
open ColdStartV13.V13GainCFirstActualColumns
open ColdStartV13.V13GainCOrderedPhysical ColdStartV13.V13ScheduledAngularC
open ColdStartV13.V13GainProductSobolev ColdStartV13.V13GainPhysicalC
open scoped ContDiff

noncomputable section

section Algebra
variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing A] [NormedAlgebra ℝ A]

def d₁ (F : E→A) (x v : E) := fderiv ℝ F x v
def d₂ (F : E→A) (x v w : E) := fderiv ℝ (fun z=>d₁ F z w) x v

theorem d₂_eq_iterated (F : E→A) (hF : ContDiff ℝ ω F) (x v w : E) :
    d₂ F x v w=iteratedFDeriv ℝ 2 F x (Fin.snoc (fun _ : Fin 1=>v) w) := by
  let P := ContinuousLinearMap.apply ℝ A w
  have hD := (hF.fderiv_right (m:=ω) (by simp)).differentiable (by simp)
  have he : fderiv ℝ (fun z=>d₁ F z w) x=(P.comp (fderiv ℝ (fderiv ℝ F) x)) :=
    ((P.hasFDerivAt.comp x (hD x).hasFDerivAt)).fderiv
  simp only [d₂,he,iteratedFDeriv_succ_apply_right (n:=1),Fin.init_snoc,Fin.snoc_last,
    iteratedFDeriv_one_apply,P,comp_apply,ContinuousLinearMap.apply_apply]

theorem d₁_mul {F G : E→A} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (x v : E) :
    d₁ (fun y=>F y*G y) x v=F x*d₁ G x v+d₁ F x v*G x := by
  rw [d₁,fderiv_fun_mul' (hF x) (hG x)]
  rfl

private theorem d₁_smooth {F : E→A} (hF : ContDiff ℝ ω F) (v : E) :
    ContDiff ℝ ω (fun y=>d₁ F y v) :=
  (hF.fderiv_right (m:=ω) (by simp)).clm_apply contDiff_const

/-- True second Leibniz rule for noncommuting source operators. -/
theorem d₂_mul {F G : E→A} (hF : ContDiff ℝ ω F) (hG : ContDiff ℝ ω G)
    (x v w : E) :
    d₂ (fun y=>F y*G y) x v w=
      d₂ F x v w*G x+d₁ F x w*d₁ G x v+
      d₁ F x v*d₁ G x w+F x*d₂ G x v w := by
  have hFd := hF.differentiable (by simp)
  have hGd := hG.differentiable (by simp)
  have hF₁ := (d₁_smooth hF w).differentiable (by simp)
  have hG₁ := (d₁_smooth hG w).differentiable (by simp)
  let U := fun y=>F y*d₁ G y w
  let V := fun y=>d₁ F y w*G y
  have hU : Differentiable ℝ U := hFd.mul hG₁
  have hV : Differentiable ℝ V := hF₁.mul hGd
  have he : (fun y=>d₁ (fun z=>F z*G z) y w)=U+V :=
    funext fun y=>d₁_mul hFd hGd y w
  rw [d₂,he,fderiv_add (hU x) (hV x),add_apply]
  change d₁ U x v+d₁ V x v=_
  rw [show d₁ U x v=F x*d₂ G x v w+d₁ F x v*d₁ G x w from d₁_mul hFd hG₁ x v,
    show d₁ V x v=d₁ F x w*d₁ G x v+d₂ F x v w*G x from d₁_mul hF₁ hGd x v]
  abel

/-- Second actual inverse derivative; both orderings survive. -/
theorem d₂_prefixInverse [HasSummableGeomSeries A]
    (U : E→A) (hU : ContDiff ℝ ω U) (hu : ∀ x,‖U x‖<1) (x v w : E) :
    d₂ (J U) x v w=J U x*d₂ U x v w*J U x+
      J U x*d₁ U x v*J U x*d₁ U x w*J U x+
      J U x*d₁ U x w*J U x*d₁ U x v*J U x := by
  rw [d₂_eq_iterated (J U) (J_contDiff U hU hu),d₂_eq_iterated U hU]
  exact J_second U hU hu x w v

end Algebra

section ExactSandwich
variable {I : Type*} [Fintype I]

theorem d₁_adjoint {F : V I→Endo I} (hF : Differentiable ℝ F) (x v : V I) :
    d₁ (fun y=>(F y).adjoint) x v=(d₁ F x v).adjoint := by
  have h := ((realAdjoint (I:=I)).hasFDerivAt.comp x (hF x).hasFDerivAt).fderiv
  exact congrArg (fun D : V I→L[ℝ]Endo I=>D v) h

theorem d₂_adjoint {F : V I→Endo I} (hF : ContDiff ℝ ω F) (x v w : V I) :
    d₂ (fun y=>(F y).adjoint) x v w=(d₂ F x v w).adjoint := by
  have hD := hF.differentiable (by simp)
  have hDw := (d₁_smooth hF w).differentiable (by simp)
  have he : (fun y=>d₁ (fun z=>(F z).adjoint) y w) =
      fun y=>(d₁ F y w).adjoint := funext fun y=>d₁_adjoint hD y w
  rw [d₂,he]
  exact d₁_adjoint hDw x v

/-- The actual signed sandwich uses the same mixed product rule.
Writing the expression as two matrix products exposes every term
without any directionwise-to-Hilbert–Schmidt inference. -/
theorem d₂_skewRead {J S : V I→Endo I} (hJ : ContDiff ℝ ω J) (hS : ContDiff ℝ ω S)
    (x v w : V I) :
    d₂ (fun y=>skewRead (J y) (S y)) x v w =
      d₂ J x v w*(S x*(J x).adjoint) +
      d₁ J x w*(d₁ S x v*(J x).adjoint+S x*(d₁ J x v).adjoint) +
      d₁ J x v*(d₁ S x w*(J x).adjoint+S x*(d₁ J x w).adjoint) +
      J x*(d₂ S x v w*(J x).adjoint+d₁ S x w*(d₁ J x v).adjoint+
        d₁ S x v*(d₁ J x w).adjoint+S x*(d₂ J x v w).adjoint) := by
  let Ja := fun y=>(J y).adjoint
  have hJa : ContDiff ℝ ω Ja := (realAdjoint (I:=I)).contDiff.comp hJ
  have hJd := hJ.differentiable (by simp)
  have hJad := hJa.differentiable (by simp)
  have hSd := hS.differentiable (by simp)
  change d₂ (fun y=>J y*(S y*Ja y)) x v w=_
  rw [d₂_mul hJ (hS.mul hJa),d₂_mul hS hJa,
    d₁_mul hSd hJad x v,d₁_mul hSd hJad x w]
  rw [show d₂ Ja x v w=(d₂ J x v w).adjoint from d₂_adjoint hJ x v w,
    show d₁ Ja x v=(d₁ J x v).adjoint from d₁_adjoint hJd x v,
    show d₁ Ja x w=(d₁ J x w).adjoint from d₁_adjoint hJd x w]
  dsimp only [Ja]
  noncomm_ring

end ExactSandwich

section ActualGaussian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exact ordering and scaling of the second Gaussian column test,
as consumed by the checked first gain-product Sobolev estimate. -/
theorem sourceCField_D₂ (C : Joint (ι:=ι)→Endo (Option Bool×ι))
    (hC : ContDiff ℝ ω C) (x : Joint (ι:=ι)) (y : Noise (ι:=ι))
    (ρ : ℝ) (p : Option Bool×ι) (j k l : Bool×ι) :
    D ρ l (D ρ k (sourceCField C x p j)) y =
      ρ^2*(d₂ C (x+gaussianInclusion y) (basisDir (gaussianIndex l))
        (basisDir (gaussianIndex k)) (basisDir (gaussianIndex j))) p := by
  let Z := Noise (ι:=ι)
  let V₀ := Joint (ι:=ι)
  let S := gaussianInclusion (ι:=ι)
  let P : Endo (Option Bool×ι)→L[ℝ]ℝ :=
    (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Option Bool×ι=>ℝ) p).comp
      (ContinuousLinearMap.apply ℝ V₀ (basisDir (gaussianIndex j)))
  let T := fun z=>d₁ C z (basisDir (gaussianIndex k))
  let A := fun z : Z=>x+S z
  have hT : Differentiable ℝ T := (d₁_smooth hC _).differentiable (by simp)
  have he : D ρ k (sourceCField C x p j)=fun z=>ρ*P (T (A z)) := by
    funext z
    rw [sourceCField_D C x z (hC.differentiable (by simp) _)]
    simp only [jacobianCoeff,P,T,A,S,d₁,smul_apply,PiLp.smul_apply,smul_eq_mul,
      comp_apply,ContinuousLinearMap.apply_apply,PiLp.proj_apply]
  have hA : HasFDerivAt A S y := by
    change HasFDerivAt ((fun _ : Z=>x)+(S : Z→V₀)) S y
    simpa only [zero_add] using (hasFDerivAt_const x y).add (S.hasFDerivAt (x:=y))
  have h := ((P.hasFDerivAt.comp y ((hT (A y)).hasFDerivAt.comp y hA)).const_smul ρ).fderiv
  rw [he]
  unfold D partialD
  rw [show fderiv ℝ (fun z=>ρ*P (T (A z))) y =
    ρ • P.comp ((fderiv ℝ T (A y)).comp S) from h]
  simp only [P,T,A,S,d₂,smul_apply,smul_eq_mul,comp_apply,
    ContinuousLinearMap.apply_apply,PiLp.proj_apply,gaussianInclusion_basis]
  ring

/-- The actual target C₂ cut follows from a full rank-four cut
by compressing both derivative indices and the matrix column. -/
theorem actual_sourceCField_second_cut (C : Joint (ι:=ι)→Endo (Option Bool×ι))
    (hC : ContDiff ℝ ω C) (x : Joint (ι:=ι)) (y : Noise (ι:=ι))
    {ρ c : ℝ}
    (h : splitBound (fun p (q : ((Option Bool×ι)×(Option Bool×ι))×(Option Bool×ι))=>
      ρ^2*(d₂ C (x+gaussianInclusion y) (basisDir q.1.2) (basisDir q.1.1)
        (basisDir q.2)) p) c) :
    splitBound (fun p (q : ((Bool×ι)×(Bool×ι))×(Bool×ι))=>
      D ρ q.1.2 (D ρ q.1.1 (sourceCField C x p q.2)) y) c := by
  simp_rw [sourceCField_D₂ C hC x y]
  exact ColdStartV13.ForceCumulantPullback.splitBound_compress h
    (Function.Embedding.refl _)
    (Function.Embedding.prodMap (Function.Embedding.prodMap gaussianIndex gaussianIndex) gaussianIndex)

end ActualGaussian
end
end ColdStartV13.V13GainCSecondDifferential
