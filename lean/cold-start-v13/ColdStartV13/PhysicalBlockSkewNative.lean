import ColdStartV13.PhysicalBlockSkew

/-! The Gaussian weighted divergence of the actual off-diagonal
tensor is exactly the native source vector clock, coordinate for
coordinate. The scalar column divergence is the proved Stein identity. -/
namespace ColdStartV13.PhysicalBlockSkewNative
open InnerProductSpace Finset
open ColdStartV13.GaussianSobolev
open ColdStartV13.ClockWeightedSkew ColdStartV13.WarmOffDiagonalSkew
open ColdStartV13.LocalZeroGainLag ColdStartV13.WarmClockFibre
open ColdStartV13.GainClockNativeMark ColdStartV13.GainClockSecondEnergy
open ColdStartV13.PhysicalBlockSkew
open scoped InnerProduct ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem vector_clock_agrees (δ : ℝ) (M : V ι→V ι→L[ℝ]V ι) (S : V ι→V ι)
    (hM : Differentiable ℝ M) (hK : Differentiable ℝ (blockField δ M))
    (hS : ∀ W j,S W j=skewColDivergence (mCoord M) j W) (a : V ι×V ι) :
    skewVelocity (blockBasis ι) referencePotential (blockField δ M) a =
      ColdStartV13.GainClockSecond.skewVelocity δ M (fun W => -S W) a := by
  let K := blockField δ M
  let B := blockBasis ι
  let P := ContinuousLinearMap.fst ℝ (V ι) (V ι)
  let T := ContinuousLinearMap.snd ℝ (V ι) (V ι)
  have hEval (p : (V ι×V ι)→L[ℝ](V ι)) (b d : V ι×V ι) :
      fderiv ℝ (fun A => p (K A b)) a d = p (fderiv ℝ K a d b) := by
    have hh := (p.comp (ContinuousLinearMap.apply ℝ (V ι×V ι) b)).hasFDerivAt.comp a
      (hK a).hasFDerivAt
    exact DFunLike.congr_fun hh.fderiv d
  have hEval₂ (j : ι) (b d : V ι×V ι) :
      fderiv ℝ (fun A => (K A b).2 j) a d = (fderiv ℝ K a d b).2 j := by
    let p := (EuclideanSpace.proj (𝕜:=ℝ) j).comp T
    have hh := (p.comp (ContinuousLinearMap.apply ℝ (V ι×V ι) b)).hasFDerivAt.comp a
      (hK a).hasFDerivAt
    exact DFunLike.congr_fun hh.fderiv d
  have hP₁ (i : ι) : (fderiv ℝ K a (basisDir i,0) (basisDir i,0)).1=0 := by
    change P (fderiv ℝ K a (basisDir i,0) (basisDir i,0))=0
    rw [← hEval P]
    have hf : (fun A => P (K A (basisDir i,0))) = fun _ => 0 := by
      funext A
      change δ • M A.1 0=0
      rw [map_zero,smul_zero]
    rw [hf]
    simp
  have hP₂ (i : ι) : (fderiv ℝ K a (0,basisDir i) (0,basisDir i)).1=0 := by
    change P (fderiv ℝ K a (0,basisDir i) (0,basisDir i))=0
    rw [← hEval P]
    have hf : (fun A => P (K A (0,basisDir i))) = fun A => δ • M A.1 (basisDir i) := rfl
    rw [hf]
    have h := (((ContinuousLinearMap.apply ℝ (V ι) (basisDir i)).hasFDerivAt.comp a.1
      (hM a.1).hasFDerivAt).const_smul δ).comp a P.hasFDerivAt
    let L := δ • (ContinuousLinearMap.apply ℝ (V ι) (basisDir i)).comp (fderiv ℝ M a.1)
    have hd : HasFDerivAt (fun A : V ι×V ι => δ • M A.1 (basisDir i)) (L.comp P) a := h
    rw [hd.fderiv,ContinuousLinearMap.comp_apply]
    change L 0=0
    exact map_zero _
  have hT₁ (i j : ι) : (fderiv ℝ K a (basisDir i,0) (basisDir i,0)).2 j=
      -δ*partialD i (mCoord M i j) a.1 := by
    rw [← hEval₂]
    have hf : (fun A => (K A (basisDir i,0)).2 j) = fun A => -δ*mCoord M i j A.1 := by
      funext A
      rw [show K A (basisDir i,0)=blockOperator δ (M A.1) (basisDir i,0) from rfl,
        blockOperator_apply]
      change (-δ • ((M A.1)†) (basisDir i)) j=_
      rw [PiLp.smul_apply,smul_eq_mul,adjoint_coord]
      rfl
    rw [hf]
    have hm : DifferentiableAt ℝ (mCoord M i j) a.1 := by
      change DifferentiableAt ℝ ((EuclideanSpace.proj (𝕜:=ℝ) i) ∘
        ContinuousLinearMap.apply ℝ (V ι) (basisDir j) ∘ M) a.1
      exact ((EuclideanSpace.proj (𝕜:=ℝ) i).differentiableAt).comp a.1
        (((ContinuousLinearMap.apply ℝ (V ι) (basisDir j)).differentiableAt).comp a.1 (hM a.1))
    have hm' := (hm.hasFDerivAt.comp a P.hasFDerivAt).const_mul (-δ)
    have hh := DFunLike.congr_fun hm'.fderiv (basisDir i,0)
    exact hh
  have hT₂ (i j : ι) : (fderiv ℝ K a (0,basisDir i) (0,basisDir i)).2 j=0 := by
    rw [← hEval₂]
    have hf : (fun A => (K A (0,basisDir i)).2 j) = fun _ => 0 := by
      funext A
      change (-δ • ((M A.1)†) (0:V ι)) j=0
      rw [map_zero,smul_zero]
      rfl
    rw [hf]
    simp
  have hScoreW (i : ι) : fderiv ℝ referencePotential a (basisDir i,0)=a.1 i := by
    rw [(refPotential_derivative a).fderiv]
    simp [referenceCovector,basisDir,EuclideanSpace.inner_single_right]
  have hScoreG (i : ι) : fderiv ℝ referencePotential a (0,basisDir i)=a.2 i := by
    rw [(refPotential_derivative a).fderiv]
    simp [referenceCovector,basisDir,EuclideanSpace.inner_single_right]
  change skewVelocity B referencePotential K a = δ • (M a.1 a.2,-S a.1)
  unfold skewVelocity
  rw [Fintype.sum_sum_type]
  have bW (i : ι) : B (Sum.inl i)=(basisDir i,0) := blockBasis_inl i
  have bG (i : ι) : B (Sum.inr i)=(0,basisDir i) := blockBasis_inr i
  simp only [bW,bG,hScoreW,hScoreG]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,Prod.fst_sub,hP₁,hP₂,sub_zero]
    change (∑ i, a.1 i • (K a (basisDir i,0)).1)+(∑ i, a.2 i • (K a (0,basisDir i)).1) =
      δ • M a.1 a.2
    have hW (i : ι) : (K a (basisDir i,0)).1=0 := by change δ • M a.1 0=0; rw [map_zero,smul_zero]
    have hG (i : ι) : (K a (0,basisDir i)).1=δ • M a.1 (basisDir i) := rfl
    simp only [hW,hG,smul_zero,Finset.sum_const_zero,zero_add]
    have he := congrArg (fun Z => δ • M a.1 Z) (basisDir_sum a.2)
    simpa only [map_sum,map_smul,Finset.smul_sum,smul_smul,mul_comm] using he
  · apply PiLp.ext
    intro j
    have hsum (f : ι→V ι) : (∑ i, f i) j=∑ i, f i j := map_sum (EuclideanSpace.proj (𝕜:=ℝ) j) _ _
    simp only [Prod.snd_add,Prod.snd_sum,Prod.snd_sub,
      PiLp.add_apply,hsum,PiLp.sub_apply,hT₁,hT₂,sub_zero]
    change ((∑ i, (a.1 i*(K a (basisDir i,0)).2 j - -δ*partialD i (mCoord M i j) a.1)) +
      ∑ i, a.2 i*(K a (0,basisDir i)).2 j) = δ*(-S a.1 j)
    have hW (i : ι) : (K a (basisDir i,0)).2 j= -δ*mCoord M i j a.1 := by
      change (-δ • ((M a.1)†) (basisDir i)) j=_
      rw [PiLp.smul_apply,smul_eq_mul,adjoint_coord]
      rfl
    have hG (i : ι) : (K a (0,basisDir i)).2 j=0 := by
      change (-δ • ((M a.1)†) (0:V ι)) j=0
      rw [map_zero,smul_zero]
      rfl
    simp only [hW,hG,mul_zero,Finset.sum_const_zero,add_zero]
    rw [hS]
    unfold skewColDivergence divergence adjoint
    simp only [mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)

end
end ColdStartV13.PhysicalBlockSkewNative
