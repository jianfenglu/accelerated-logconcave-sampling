import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectPositiveCompression
import ColdStartV13.V0808DirectPhysicalSquarePrice
import ColdStartV13.V0808InitialThinFalsePrice
import ColdStartV13.V0808InitialHEBRootProduct

/-! Replace the wide historical position-lag loader by the already checked
arbitrary packed row compression. The literal paid false block is priced by
the full actual both-sign square in the original compact retained law. -/
namespace ColdStartV13.V0808DirectHeldFalseSquare
open Set Finset MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ImplicitRowBlockLift (includeBlock projectBlock includeBlock_apply)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT)
open ColdStartV13.VisitCoefficientBlockExtraction (initialP initial_actual)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientInitialBareRows (zslot)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.V0808InitialThinFalsePrice (paid)
open ColdStartV13.V0808DirectPositiveCompression (phi)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem row (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H) (s : ℝ)
    {p : ℝ} (hp : 10≤p) (y : ArraySpace (Total C.p C.H+1) d) (i : Fin d) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let w := zslot C y
    let Z := z μ β (normalizedRead β e y)
    residual μ β e (bareScore C t x (false,i)) (scoreN C t x (false,i)) y =
      paid C t s x w Z i := by
  intro β e w Z
  let T := initialT C.p C.H d x
  let P := initialP C.p C.H d
  let F := VisitCoefficientConcreteInitial.matrix C t
  let k := (false,i)
  have hD : fderiv ℝ T y=P := (P.hasFDerivAt.const_add _).fderiv
  have hF := (VisitCoefficientConcreteInitial.native C ht).1
  have h := V0808DirectPositiveCompression.actual μ (physical_gain hp).2.2 e
    (bareScore C t x k) T P F k y (P.differentiableAt.const_add _) (hF.of_le (by simp))
    (by rw [hD])
  change residual μ β e (bareScore C t x k) (VisitCoefficientNativeTwoFields.Nrow T P F k) y=_
  refine h.trans ?_
  change bareScore C t x k y - V0808DirectPositiveCompression.gauss F P k (T y) (P y) +
    inner ℝ (P (lift e Z)) (phi F k (T y)) = paid C t s x w Z i
  have hP : P (lift e Z)=s • includeBlock true Z := (initial_actual ζ β s Z).1
  rw [hP,real_inner_smul_left,←(includeBlock (ι:=Fin d) true).adjoint_inner_right,
    V0808DirectPiolaCompression.inc_adj]
  rfl

theorem fibre (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) (x : X) {p : ℝ} (hp : 10≤p) :
    let μ := Λ.condKernel x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let W := fun y : ArraySpace (Total C.p C.H+1) d=>zslot C y
    let Z := fun y=>z μ β (normalizedRead β e y)
    let ρ := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y,ENNReal.ofReal (‖paid C t s x (W y) (Z y)‖^2) ∂ρ) ≤
      scoreEnergy C t Λ ζ s x p := by
  intro μ β e W Z ρ
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  change ‖paid C t s x (W y) (Z y)‖^2 ≤
    ∑ k : Bool×Fin d,(residual μ β e (bareScore C t x k) (scoreN C t x k) y)^2
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
  have hr (i : Fin d) : paid C t s x (W y) (Z y) i =
    residual μ β e (bareScore C t x (false,i)) (scoreN C t x (false,i)) y :=
    (row C ht μ x ζ s hp y i).symm
  simp only [hr]
  exact le_add_of_nonneg_left (by positivity)

theorem fixed (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (s : ℝ) {p : ℝ} (hp : 10≤p) :
    pricedRead (grid:=C.p) C.H Λ s p
      (fun a=>ENNReal.ofReal (‖paid C t s a.1 a.2.1 a.2.2‖^2)) ≤
      ∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst := by
  unfold pricedRead
  dsimp only
  apply lintegral_mono
  intro x
  have hslot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)
  simpa only [zslot,hslot,VisitSparePhysical.precisionGain,gain] using fibre C ht Λ (zeroLocal C.p C.H) s x hp
end
end ColdStartV13.V0808DirectHeldFalseSquare
#assert_standard_axioms ColdStartV13.V0808DirectHeldFalseSquare.row
#print axioms ColdStartV13.V0808DirectHeldFalseSquare.row
#assert_standard_axioms ColdStartV13.V0808DirectHeldFalseSquare.fixed
#print axioms ColdStartV13.V0808DirectHeldFalseSquare.fixed
