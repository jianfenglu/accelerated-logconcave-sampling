import ColdStartV13.VisitStackPureInitialRowPrice
import ColdStartV13.VisitStackInitialOnlyAdjoint

namespace ColdStartV13.VisitStackInitialWeightConnector
open Set MeasureTheory Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitStackPureInitialRowPrice ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackInitialOnlyAdjoint
open ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
noncomputable section
variable {d p n : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)
local notation "W" => V (Bool×Fin d)

theorem block_isometry_adjoint {B : Type} [Fintype B] [DecidableEq B] (b : B) (z : E) :
    (includeBlock (ι:=Fin d) b).adjoint (includeBlock b z)=z := by
  have h := ((includeBlock (ι:=Fin d) b).norm_map_iff_adjoint_comp_self).1 (includeBlock_norm b)
  exact DFunLike.congr_fun h z

theorem projection_norm {B : Type} [Fintype B] (b : B) :
    ‖projectBlock (ι:=Fin d) b‖≤1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq w, Fintype.sum_prod_type]
  simp only [projectBlock_apply]
  exact single_le_sum (f:=fun j : B=>∑ i : Fin d,(w (j,i))^2)
    (fun j _=>sum_nonneg fun i _=>sq_nonneg _) (mem_univ b)

theorem include_norm_le {B : Type} [Fintype B] [DecidableEq B] (b : B) :
    ‖includeBlock (ι:=Fin d) b‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [includeBlock_norm,one_mul]

/-- Testing the joint initial bank on the literal root momentum
direction charges exactly the active initial table, not a bigger
ambient Hessian weight. -/
theorem root_weight (F : Frame p q L E) (μ : Measure E) (a : ℝ) (x : E×E) (z : E) :
    blockReference (fun w=> (∑ j ∈ activeRoots p,
      smoothHessian μ (rootRadius p j)
        (F.rootSolve (projectBlock false (twoBlock x)) (projectBlock true (twoBlock x)) j)
        (WithLp.toLp 2 w) (WithLp.toLp 2 w))/a) (fun k=>includeBlock true z k)
      =initialGram F μ x z z/a := by
  let H := initialGram F μ x
  simp only [twoBlock_fst,twoBlock_snd,←initialGram_read]
  have he : twoBlock ((0:ℝ)•z,(1:ℝ)•z)=includeBlock true z := by
    change includeBlock false ((0:ℝ)•z)+includeBlock true ((1:ℝ)•z)=includeBlock true z
    simp
  have hh : blockReference (fun w=>H (WithLp.toLp 2 w) (WithLp.toLp 2 w)/a)
      (fun k=>includeBlock true z k)=H z z/a := by
    unfold blockReference
    rw [←sum_div]
    change (∑ b : Bool,H (WithLp.toLp 2 (fun i=>includeBlock true z (b,i)))
      (WithLp.toLp 2 (fun i=>includeBlock true z (b,i))))/a=H z z/a
    have h := initialBlockGram H (0,1) z
    rw [he] at h
    norm_num at h
    unfold blockReference at h
    rw [h]
  exact hh

/-- The original fixed-observed root joint read has path
derivative at most two when the full raw array derivative is at
most one, with no spatial dimension cost. -/
theorem root_path_norm (α : E→Array E n) (x : E) (hd : DifferentiableAt ℝ α x)
    (hα : ‖fderiv ℝ α x‖≤1) :
    ‖fderiv ℝ (fun y=>twoBlock (y,read (rootIdx n) (α y))) x‖≤2 := by
  let R : Array E n→L[ℝ]E := read (rootIdx n)
  have hR : ‖R‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    exact read_le _ _
  have hD : ‖R.comp (fderiv ℝ α x)‖≤1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hR hα (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  let J := (ContinuousLinearMap.id ℝ E).prod (R.comp (fderiv ℝ α x))
  have hJ : ‖J‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    change ‖(v,(R.comp (fderiv ℝ α x)) v)‖≤‖v‖
    exact max_le le_rfl (((R.comp (fderiv ℝ α x)).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right hD (norm_nonneg _)).trans_eq (one_mul _)))
  have hF := (twoBlock (ι:=Fin d)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (R.hasFDerivAt.comp x hd.hasFDerivAt))
  have hFD := hF.fderiv
  change fderiv ℝ (fun y=>twoBlock (y,R (α y))) x=(twoBlock (ι:=Fin d)).comp J at hFD
  change ‖fderiv ℝ (fun y=>twoBlock (y,R (α y))) x‖≤2
  rw [hFD]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul twoBlock_norm hJ (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))

#print axioms root_weight
#print axioms root_path_norm
end
end ColdStartV13.VisitStackInitialWeightConnector
