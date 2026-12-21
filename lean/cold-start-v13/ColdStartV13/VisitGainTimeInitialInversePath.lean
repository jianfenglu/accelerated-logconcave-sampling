import ColdStartV13.VisitInitialEntropyScoreDot
import ColdStartV13.VisitFreshOutputEnergy
import ColdStartV13.VisitStackInitialWeightConnector

/-! The exact inverse path at a held observed root: no other history
coordinate is moved. This is the path differentiating the root-only
tested inverse matrix in the native initial mixed term. -/
namespace ColdStartV13.VisitGainTimeInitialInversePath
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitFreshPiola (jac lift_right)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_apply norm_liftMap)
open ColdStartV13.VisitChartDivergence (pointwise_inverse)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock twoBlock_norm)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "W" => ColdStartV13.GaussianSobolev.V (Bool×Fin d)

def pair (D : X→X≃X) : S≃S where
  toFun y := (y.1,D y.1 y.2)
  invFun y := (y.1,(D y.1).symm y.2)
  left_inv y := Prod.ext rfl ((D y.1).symm_apply_apply y.2)
  right_inv y := Prod.ext rfl ((D y.1).apply_symm_apply y.2)

theorem inverse (D : X→X≃X)
    (hS : Differentiable ℝ (fun y : S=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : S=>(D y.1).symm y.2))
    (x z : X) (hJ : (jac (fun y : S=>D y.1 y.2) (x,z)).det≠0) :
    fderiv ℝ (pair D).symm (x,D x z)=liftMap (fun y : S=>D y.1 y.2) (x,z) := by
  let E := pair D
  let ψ : S→X := fun y=>D y.1 y.2
  let p : S := (x,z)
  have hE : Differentiable ℝ E := differentiable_fst.prodMk hS
  have hiE : Differentiable ℝ E.symm := differentiable_fst.prodMk hI
  have hD : fderiv ℝ E p=(fst ℝ X X).prod (fderiv ℝ ψ p) :=
    ((fst ℝ X X).hasFDerivAt.prodMk (hS p).hasFDerivAt).fderiv
  apply ContinuousLinearMap.ext
  intro v
  have hv : fderiv ℝ E p (liftMap ψ p v)=v := by
    rw [hD]
    refine Prod.ext rfl ?_
    change fderiv ℝ ψ p (liftMap ψ p v)=v.2
    rw [liftMap_apply]
    exact lift_right ψ p v hJ
  have he := DFunLike.congr_fun (pointwise_inverse E hE hiE p).2 (liftMap ψ p v)
  change fderiv ℝ E.symm (E p) (fderiv ℝ E p (liftMap ψ p v))=liftMap ψ p v at he
  rwa [hv] at he

theorem weighted_path (D : X→X≃X)
    (hS : Differentiable ℝ (fun y : S=>D y.1 y.2))
    (hI : Differentiable ℝ (fun y : S=>(D y.1).symm y.2))
    (hChart : ∀z : S,0<(jac (fun y : S=>D y.1 y.2) z).det ∧
      ‖Ring.inverse (jac (fun y : S=>D y.1 y.2) z)‖≤2 ∧ ‖fderiv ℝ (fun y : S=>D y.1 y.2) z‖≤3)
    (x w : X) :
    let β : X→W := fun y=>twoBlock (y,(D y).symm w)
    DifferentiableAt ℝ β x ∧ ‖fderiv ℝ β x‖≤16 := by
  intro β
  let E := pair D
  let p : S := (x,(D x).symm w)
  have hI' : Differentiable ℝ E.symm := differentiable_fst.prodMk hI
  have hJ := hChart p
  have h := inverse D hS hI x ((D x).symm w) hJ.1.ne'
  rw [Equiv.apply_symm_apply] at h
  have hN : ‖fderiv ℝ E.symm (x,w)‖≤8 :=
    h.symm ▸ norm_liftMap (fun y : S=>D y.1 y.2) p hJ.2.2 hJ.2.1
  let ins : X→S := fun y=>(y,w)
  have hins : HasFDerivAt ins (inl ℝ X X) x := hasFDerivAt_prodMk_left (𝕜:=ℝ) x w
  have hF : HasFDerivAt β (twoBlock.comp ((fderiv ℝ E.symm (x,w)).comp (inl ℝ X X))) x :=
    twoBlock.hasFDerivAt.comp x ((hI' (x,w)).hasFDerivAt.comp x hins)
  refine ⟨hF.differentiableAt,?_⟩
  rw [hF.fderiv]
  refine (opNorm_comp_le _ _).trans ?_
  have hC : ‖(fderiv ℝ E.symm (x,w)).comp (inl ℝ X X)‖≤8 :=
    (opNorm_comp_le _ _).trans ((mul_le_mul hN (norm_inl_le_one ℝ X X) (norm_nonneg _) (by norm_num)).trans_eq (mul_one _))
  exact (mul_le_mul twoBlock_norm hC (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

#print axioms inverse
#print axioms weighted_path
end
end ColdStartV13.VisitGainTimeInitialInversePath
