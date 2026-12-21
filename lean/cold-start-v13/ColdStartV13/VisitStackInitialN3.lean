import ColdStartV13.VisitStackInitialInverseOperator
import ColdStartV13.VisitStackInitialWeightConnector
import ColdStartV13.VisitStackActualFixedProbe
import ColdStartV13.VisitStackPureGlobalFirst

namespace ColdStartV13.VisitStackInitialN3
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitScheduledInverseScore
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitInitialFejerSupport ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ForceMixing
open ColdStartV13.VisitInverseScoreBanks ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackNativeLeaves
open ColdStartV13.VisitStackInitialOnlyAdjoint ColdStartV13.VisitStackInitialFibreInverse
open ColdStartV13.VisitStackActualRootJacobian ColdStartV13.VisitStackNativeInitialJoint
open ColdStartV13.VisitStackInitialInverseOperator ColdStartV13.VisitStackInitialInverseWeighted
open ColdStartV13.VisitStackInitialWeightConnector ColdStartV13.VisitStackPureGlobalFirst
open ColdStartV13.VisitStackPureInitialRowPrice ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitFreshPhysicalSplit ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitPositionFixedStackChart
open scoped ContDiff NNReal
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => Array E n
local notation "W" => V (Bool×Fin d)
local notation "Z" => V (Idx n×Fin d)

set_option maxHeartbeats 650000

/-- The original inverse-transpose test on a root-only input: the
native fixed-observation position derivative and displacement have
the weighted initial curvature cost, independent of all later
branches of the chronological chart. -/
theorem native_root_price {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s)
    (hCut : B^2≤K) {U : E→ℝ} {κ : ℝ} (hk : 1≤κ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (R : Radii n) (P : Program E n) (hS : smooth 1 P)
    (hP : Realized (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      (scheduled_row_inputs hB hK hdy hCut).1 R P)
    (h : E×A≃E×A) (hp : ∀ y,(h y).1=y.1)
    (he : ContDiff ℝ 1 h) (hi : ContDiff ℝ 1 h.symm) (hObs : ∀ y,(h y).2=observedArray P y)
    {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E)
    (α : E→A) (x : E) (hα : DifferentiableAt ℝ α x) (hα' : ‖fderiv ℝ α x‖≤1) (v : E) :
    let q₀ := Precision.q B K
    let a := Precision.a B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let j := fun y=>fullJacobian h hp he hi y (α y)
    let Q := projectBlock (ι:=Fin d) (rootIdx n)
    let N := fun y=>(j y).symm.toContinuousLinearMap.adjoint (Q.adjoint v)-Q.adjoint v
    let H := initialGram F μ (x,read (rootIdx n) (α x)) v v
    ‖N x‖^2≤(12*priceC q₀)^2*a*H ∧
      hsSq e (fderiv ℝ N x)≤4*(12*priceC q₀)^2*a*H := by
  classical
  intro q₀ a F μ j Q N H
  have ha : 0<a := Precision.a_pos (by omega)
  have hH : 0≤H := init_nonneg hk ha (hU.differentiable one_ne_zero) hsc hLip x₀ hmode F _ _
  obtain ⟨t,ht,hread⟩ := realized_root F (scheduled_row_inputs hB hK hdy hCut).1 hP
  obtain ⟨hpad,hD,hsmall⟩ := scheduled_initial_small hB hK hdy hCut hk hU hsc hLip x₀ hmode ht
  let D := fderiv ℝ (paddedCorrection F t)
  let Right := includeBlock (ι:=Fin d) true
  let ρ := fun y : E=>(y,read (rootIdx n) (α y))
  let β := fun y=>twoBlock (ρ y)
  let j₀ := fun y=>rootJacobian P hS h hp he hi hObs y (α y)
  let jW := fun y=>jointEquiv D hD hsmall (β y)
  let S := fun y=>(jW y).symm.toContinuousLinearMap.adjoint (Right v)-Right v
  have hQ (y : E) (w : Z) : Q (j y w)=j₀ y (Q w) :=
    root_commutes P hS h hp he hi hObs y (α y) w
  have hJ (y z : E) : jW y (Right z)=Right (j₀ y z) :=
    joint_insertion F t hpad hS hread y (read (rootIdx n) (α y)) z
  have hI : ∀ z,Right.adjoint (Right z)=z := block_isometry_adjoint true
  obtain ⟨hN,hN'⟩ := weighted_initial_only e Q Right hI j j₀ jW hQ hJ v x
  have hβ : DifferentiableAt ℝ β x := by
    let p : A→L[ℝ]E := read (rootIdx n)
    have hρ : DifferentiableAt ℝ ρ x := differentiableAt_id.prodMk (p.differentiableAt.comp x hα)
    exact twoBlock.differentiableAt.comp x hρ
  have hβ' : ‖fderiv ℝ β x‖≤2 := root_path_norm α x hα hα'
  let M := score D 1
  have eS : S=(fun y=>M (β y) (Right v)) := funext fun y=>(score_joint_eq D hD hsmall (β y) (Right v)).symm
  have hM : DifferentiableAt ℝ M (β x) := (score_reg D hD hsmall).differentiable (by norm_num) _
  have hSd : DifferentiableAt ℝ S x := by
    rw [eS]
    exact ((ContinuousLinearMap.apply ℝ W (Right v)).differentiableAt.comp (β x) hM).comp x hβ
  have hSd' : fderiv ℝ S x=
      ((ContinuousLinearMap.apply ℝ W (Right v)).comp (fderiv ℝ M (β x))).comp (fderiv ℝ β x) := by
    rw [eS]
    exact (((ContinuousLinearMap.apply ℝ W (Right v)).hasFDerivAt.comp (β x) hM.hasFDerivAt).comp x
      hβ.hasFDerivAt).fderiv
  have hbank := physical_initial_inverse_weighted hB hK hdy hCut hk hU hsc hLip x₀ hmode ht (β x)
  have hv := hbank.1 (Right v)
  have hder := hbank.2 e (fderiv ℝ β x) (Right v)
  let Bv := fun w : Fin d→ℝ => initialGram F μ (ρ x) (WithLp.toLp 2 w) (WithLp.toLp 2 w)/a
  let wt := blockReference Bv (fun k=>Right v k)
  have hwt : wt=H/a := by
    have ht' := root_weight F μ a (ρ x) v
    simpa only [twoBlock_fst,twoBlock_snd,←initialGram_read] using ht'
  have hpos : 0≤wt := hwt.symm ▸ div_nonneg hH ha.le
  have hv' : ‖S x‖^2≤(12*priceC q₀*a)^2*(Real.sqrt wt)^2 := by
    rw [eS]
    simp only [β,twoBlock_fst,twoBlock_snd,←initialGram_read] at hv
    change ‖M (β x) (Right v)‖^2≤(12*priceC q₀*a)^2*(Real.sqrt wt)^2 at hv
    exact hv
  have hder' : hsSq e (fderiv ℝ S x)≤‖fderiv ℝ β x‖^2*(12*priceC q₀*a)^2*(Real.sqrt wt)^2 := by
    rw [hSd']
    simp only [β,twoBlock_fst,twoBlock_snd,←initialGram_read] at hder
    change hsSq e (((ContinuousLinearMap.apply ℝ W (Right v)).comp (fderiv ℝ M (β x))).comp
      (fderiv ℝ β x))≤‖fderiv ℝ β x‖^2*(12*priceC q₀*a)^2*(Real.sqrt wt)^2 at hder
    exact hder
  have hQ' : ‖Q.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    exact projection_norm (rootIdx n)
  have hI' : ‖Right.adjoint‖≤1 := by
    rw [adjoint.norm_map]
    exact include_norm_le true
  let C := Q.adjoint.comp Right.adjoint
  have hC : ‖C‖≤1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hQ' hI' (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
  have hU' : ‖N x‖≤‖S x‖ := by
    have hEq : N x=C (S x) := hN x
    rw [hEq]
    exact (C.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans_eq (one_mul _))
  have hNN : hsSq e (fderiv ℝ N x)≤‖C‖^2*hsSq e (fderiv ℝ S x) := hN' hSd
  have hSN : 0≤hsSq e (fderiv ℝ S x) := Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hC₂ : ‖C‖^2≤1 := (pow_le_pow_left₀ (norm_nonneg _) hC 2).trans_eq (one_pow _)
  have hD' : hsSq e (fderiv ℝ N x)≤hsSq e (fderiv ℝ S x) :=
    hNN.trans (mul_le_of_le_one_left hSN hC₂)
  rw [Real.sq_sqrt hpos,hwt] at hv' hder'
  have hAlg : (12*priceC q₀*a)^2*(H/a)=(12*priceC q₀)^2*a*H := by field_simp [ha.ne']
  refine ⟨(pow_le_pow_left₀ (norm_nonneg _) hU' 2).trans (hv'.trans_eq hAlg),?_⟩
  have hnder := hD'.trans hder'
  rw [mul_assoc,hAlg] at hnder
  exact hnder.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hβ' 2)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ha.le) hH)).trans_eq (by ring))

#print axioms native_root_price
end
end ColdStartV13.VisitStackInitialN3
