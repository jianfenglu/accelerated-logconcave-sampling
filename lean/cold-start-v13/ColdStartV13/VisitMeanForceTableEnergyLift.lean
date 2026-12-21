import ColdStartV13.VisitMeanForceTablePointPrice
import ColdStartV13.VisitMeanForceActionConstants
import ColdStartV13.VisitMeanForceSliceActionBound

/-! The actual physical ancestral stack and its own final leaf
use only columns already paid by the fixed original table. -/
namespace ColdStartV13.VisitMeanForceTableEnergyLift
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitMeanForceDiscreteReadback
open ColdStartV13.VisitMeanForceRoutedPrice (leafPrice)
open ColdStartV13.VisitMeanForceTablePointPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def columns (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) (V : Option (Fin (Module.finrank ℝ X))→X) : ℝ :=
  ∑k,∑j : Discrete C.p C.H, VisitCoefficientRetainedRows.row C t u x (some j) y (V k)

theorem z_le_columns (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (V : Option (Fin (Module.finrank ℝ X))→X) :
    allRows C t u x y (V none)≤columns C t u x y V := by
  unfold allRows columns
  exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun j _=>
    VisitCoefficientRetainedRows.nonneg C ht u x (some j) y (V k))) (Finset.mem_univ none)

theorem columns_nonneg (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (V : Option (Fin (Module.finrank ℝ X))→X) :
    0≤columns C t u x y V :=
  Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun j _=>
    VisitCoefficientRetainedRows.nonneg C ht u x (some j) y (V k)))

theorem rows (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (l : List (Clock C.p)) (hl : l.length≤C.H-1) (j : Discrete C.p C.H)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (w : X)
    (hLeaf : smoothHessian (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l)
        (center C.frame x i.val l y) w w=VisitCoefficientRetainedRows.row C t u x (some j) y w) :
    tapeGram C.frame (gibbs (scaledPotential C.U C.a)) i x y w l+
      smoothHessian (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l)
        (center C.frame x i.val l y) w w ≤ ((l.length:ℝ)+2)*allRows C t u x y w := by
  let R := allRows C t u x y w
  have hLast : VisitCoefficientRetainedRows.row C t u x (some j) y w≤R :=
    Finset.single_le_sum (fun a _=>VisitCoefficientRetainedRows.nonneg C ht u x (some a) y w)
      (Finset.mem_univ j)
  calc
    _ ≤ ((l.length:ℝ)+1)*R+R :=
      add_le_add (ancestral C ht u i l hl x y w) (hLeaf.trans_le hLast)
    _ = _ := by change _ = ((l.length:ℝ)+2)*R; ring

theorem scalar_cap (C : Data d) {n : ℕ} (hN : n≤C.k) (ξ z₂ B W E : ℝ)
    (hW : 0≤W) (hB : B≤((n:ℝ)+2)*W)
    (hE : E≤4*(ξ^2*z₂+(1+2*leafPrice C.q n)*C.a*B)) :
    E≤4*ξ^2*z₂+((2:ℝ)^86*(C.q⁻¹)^24*C.a)*W := by
  have ha := C.pars.1.le
  have hK : 0≤(1+2*leafPrice C.q n)*C.a := by
    unfold leafPrice VisitStackWholeNativeDerivative.firstC
    positivity
  have hCap := VisitMeanForceActionConstants.table_multiplier C hN
  calc
    _ ≤ 4*(ξ^2*z₂+(1+2*leafPrice C.q n)*C.a*B) := hE
    _ ≤ 4*(ξ^2*z₂+(1+2*leafPrice C.q n)*C.a*(((n:ℝ)+2)*W)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hB hK)) (by norm_num)
    _ = 4*ξ^2*z₂+(4*(1+2*leafPrice C.q n)*((n:ℝ)+2))*C.a*W := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCap ha) hW)

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (ζ : Reduction C.p C.H) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (i : Root C.p) (l : List (Clock C.p)) (hl : l.length≤C.H-1)
    (j : Discrete C.p C.H) (ξ : ℝ) (V : ArraySpace (Total C.p C.H+1) d→ℝ)
    (hLeaf : ∀ y w,
      smoothHessian (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l)
        (center C.frame x i.val l y) w w = VisitCoefficientRetainedRows.row C t u x (some j) y w) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let Z := fun y=>z μ β (normalizedRead β e y)
    let B := fun y=>tapeGram C.frame (gibbs (scaledPotential C.U C.a)) i x y (Z y) l+
      smoothHessian (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l)
        (center C.frame x i.val l y) (Z y) (Z y)
    (∀ y,V y≤4*(ξ^2*‖Z y‖^2+(1+2*leafPrice C.q l.length)*C.a*B y)) →
    (∫⁻y,ENNReal.ofReal (V y) ∂rawLaw μ β e) ≤
      ENNReal.ofReal (4*ξ^2)*VisitMeanForceScoreBudget.cost C ζ μ s p+
      ENNReal.ofReal ((2:ℝ)^86*(C.q⁻¹)^24*C.a)*VisitMeanForceTableSliceBudget.cost C t u ζ μ x s p := by
  intro β e Z B hV
  have hN : l.length≤C.k := by unfold Data.H at hl; omega
  have ha := C.pars.1.le
  have hk : 0≤(2:ℝ)^86*(C.q⁻¹)^24*C.a := by positivity
  refine VisitMeanForceSliceActionBound.actual C ht u ζ μ x hs hp ξ _ hk V ?_
  intro y
  let col := column μ β (normalizedRead β e y)
  let H := columns C t u x y col
  have hBn : B y≤((l.length:ℝ)+2)*H :=
    (rows C ht u i l hl j x y (Z y) (hLeaf y (Z y))).trans
      (mul_le_mul_of_nonneg_left (z_le_columns C ht u x y col) (by positivity))
  exact scalar_cap C hN ξ (‖Z y‖^2) (B y) H (V y) (columns_nonneg C ht u x y col) hBn (hV y)

end
end ColdStartV13.VisitMeanForceTableEnergyLift
#print axioms ColdStartV13.VisitMeanForceTableEnergyLift.actual
