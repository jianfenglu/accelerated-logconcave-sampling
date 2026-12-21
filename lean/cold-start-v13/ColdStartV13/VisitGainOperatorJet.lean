import ColdStartV13.VisitMovingGainScore
namespace ColdStartV13.VisitGainOperatorJet
open WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitMovingGainScore ColdStartV13.VisitJointPhaseWhite
noncomputable section
set_option maxHeartbeats 550000
/-- Linear dependence of the actual observed adjoint on the smaller gain vector. -/
def adjCoeffs {n d : ℕ} : (Fin n→ℝ)→L[ℝ](ArraySpace n d→L[ℝ]Space d) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun c=>(lift c).adjoint
    map_add' := by
      intro c e; ext w i
      change (lift (c+e)).adjoint w i=(lift c).adjoint w i+(lift e).adjoint w i
      simp only [adjoint_apply_coord,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro a c; ext w i
      change (lift (a • c)).adjoint w i=a*((lift c).adjoint w i)
      simp only [adjoint_apply_coord,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc] }
/-- Constant position read plus a linear function of the gain coefficients,
as an identity of continuous *operators* in the native array space. -/
def velCoeffs {n d : ℕ} : (Fin n→ℝ) →L[ℝ] ((Space d×ArraySpace n d)→L[ℝ]Joint (Space d)) :=
  LinearMap.toContinuousLinearMap {
    toFun := velL
    map_add' := by
      intro c e
      apply ContinuousLinearMap.ext; intro z
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).injective
      rw [add_apply,map_add]
      change ((0:Space d),(lift (c+e)).adjoint z.2)=(0,(lift c).adjoint z.2)+(0,(lift e).adjoint z.2)
      apply Prod.ext
      · simp
      · exact DFunLike.congr_fun (adjCoeffs (n:=n) (d:=d) |>.map_add c e) z.2
    map_smul' := by
      intro a c
      apply ContinuousLinearMap.ext; intro z
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).injective
      simp only [RingHom.id_apply,smul_apply,map_smul]
      change ((0:Space d),(lift (a • c)).adjoint z.2)=a • ((0:Space d),(lift c).adjoint z.2)
      apply Prod.ext
      · simp
      · exact DFunLike.congr_fun (adjCoeffs (n:=n) (d:=d) |>.map_smul a c) z.2 }
theorem read_split {n d : ℕ} (c : Fin n→ℝ) :
    readL (d:=d) c = readL 0+velCoeffs c := by
  apply ContinuousLinearMap.ext; intro z
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).injective
  change (z.1,(lift c).adjoint z.2)=(z.1,(lift (0:Fin n→ℝ)).adjoint z.2)+(0,(lift c).adjoint z.2)
  have hz : (lift (0:Fin n→ℝ)).adjoint z.2=0 :=
    DFunLike.congr_fun (adjCoeffs (n:=n) (d:=d) |>.map_zero) z.2
  rw [hz]; simp
theorem operator_derivative {n d : ℕ} (c : ℝ→Fin n→ℝ) (v : Fin n→ℝ) (t : ℝ)
    (hv : ∀ i,HasDerivAt (fun s=>c s i) (v i) t) :
    HasDerivAt (fun s=>readL (d:=d) (c s)) (velL v) t := by
  have h : HasDerivAt c v t := hasDerivAt_pi.mpr hv
  rw [show (fun s=>readL (d:=d) (c s))=fun s=>readL (d:=d) 0+velCoeffs (c s) from funext (fun s=>read_split (c s))]
  exact ((velCoeffs (n:=n) (d:=d)).hasFDerivAt.comp_hasDerivAt t h).const_add (readL (d:=d) 0)
end
end ColdStartV13.VisitGainOperatorJet
#print axioms ColdStartV13.VisitGainOperatorJet.operator_derivative
