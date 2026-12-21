import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitInitialSupportedLag
import ColdStartV13.VisitInitialEndpointSupport
namespace ColdStartV13.VisitCoefficientInitialBareRows
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureFit
open ColdStartV13.QuadratureError ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.ClockScheduledPathWords ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitInitialFibreMarkedEnergy ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.VisitInitialSupportedOutput ColdStartV13.VisitInitialLagMarkedEnergy
open ColdStartV13.VisitInitialSupportedLag ColdStartV13.VisitInitialEndpointSupport ColdStartV13.InitialBlockCoordinates
open ColdStartV13.VisitCoefficientSliceBudget ColdStartV13.VisitCoefficientConcreteInitial
open ColdStartV13.ForceMixing ColdStartV13.GibbsCurvature ColdStartV13.VisitCoefficients
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d
theorem last_weight (hp : 1≤p) (j : Clock p) :
    initialWeight p 1 j= -(1/2:ℝ)*fejer (gridN p) j := by
  have hj : j.val<order (gridN p)+1 := by rw [order_gridN p hp];exact j.isLt
  have hM : 2≤2^p := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hp
  simp only [initialWeight,hj,dite_true,weightedFit_integral_mean _ hM (order_gridN p hp)]
  simp [Pi.single_apply]

theorem end_block (F : Frame p q L X) (hp : 1≤p) (x z : X) :
    initialBlock F (x,z)=B F (1/2) x z := by
  change z-(1/2:ℝ) • ∑ j : Clock p,fejer (gridN p) j • _ = z+∑ j : Clock p,initialWeight p (2*(1/2:ℝ)) j • _
  rw [show (2:ℝ)*(1/2)=1 by norm_num]
  simp only [last_weight hp,smul_sum,smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rfl

def zslot (C : Data d) := readBlock (d:=d) ((0:Fin (Total C.p C.H)).castSucc)
def hrow (C : Data d) := VisitCoefficientRetainedRows.row C

theorem cont_row (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    hrow C t u x none y v=smoothHessian (gibbs (scaledPotential C.U C.a)) (Real.sqrt (1-t^2))
      (x+t • B C.frame t x (zslot C y)) v v := by
  let R := reads C.p C.H d
  have hR : pathRadius (C.w t u none).d=Real.sqrt (1-t^2) := congrArg Real.sqrt (one_rem (Y:=C.Y) t (Slot.initial (p:=C.p) (E:=X) (2*t)))
  have hZ : (reads C.p C.H d).Z (keep y)=zslot C y := rfl
  have he := one_read C.frame R t (.initial (2*t)) (x,keep y)
  change pathRead x (C.w t u none).d (C.obs t u none x) (keep y)=x+t • B C.frame t x (zslot C y) at he
  dsimp only [hrow,VisitCoefficientRetainedRows.row]
  rw [hR,he]

theorem end_row (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    hrow C t u x (some none) y v=smoothHessian (gibbs (scaledPotential C.U C.a)) (Real.sqrt (1-(1/2:ℝ)^2))
      (x+(1/2:ℝ) • B C.frame (1/2) x (zslot C y)) v v := by
  let R := reads C.p C.H d
  have hR : pathRadius (C.w t u (some none)).d=Real.sqrt (1-(1/2:ℝ)^2) :=
    congrArg Real.sqrt (one_rem (Y:=C.Y) (1/2:ℝ) (Slot.endpoint (p:=C.p) (E:=X)))
  have he := one_read C.frame R (1/2:ℝ) .endpoint (x,keep y)
  change pathRead x (C.w t u (some none)).d (C.obs t u (some none) x) (keep y)=x+(1/2:ℝ) • initialBlock C.frame (x,zslot C y) at he
  dsimp only [hrow,VisitCoefficientRetainedRows.row]
  rw [hR,he,end_block C.frame C.p1]

theorem price_exact (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    supportedPrice (gibbs (scaledPotential C.U C.a)) C.frame t x (zslot C y) v =
    (∑ i : Root C.p,hrow C t u x (root C i) y v)+hrow C t u x (some none) y v+t^2*hrow C t u x none y v := by
  rw [supportedPrice,supportedE_eq_active_and_Bc,end_row,cont_row,hrow,←initial_energy C t u x y v]
  have h := states C.p C.H d x y
  simp only [energy,h.1,h.2,zslot]
end
end ColdStartV13.VisitCoefficientInitialBareRows
#print axioms ColdStartV13.VisitCoefficientInitialBareRows.price_exact
