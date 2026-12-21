import ColdStartV13.V0806NativeRootResidual
import ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors

/-! The two actual continuous initial defect ports and the selected terminal and interior rows on one original wide array. The final equality is the native score-energy decomposition at this precision, before integrating over clocks. -/
namespace ColdStartV13.V0806ActualResidualBank
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOriginalErrors (rootPay deltaPay localPay)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (wide)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientPhysicalPath (retained full)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d


def initial (C : Data d) (t : ℝ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) (y : X×(A C)) : ℝ≥0∞ :=
  let μ := Λ.condKernel y.1
  let b := gain p
  let e := full b (retained C.p C.H ζ s)
  let u := readBlock ((0:Fin (Total C.p C.H)).castSucc) y.2
  let v := z μ b (normalizedRead b e y.2)
  ENNReal.ofReal (‖V0806NativeRootResidual.side C t y.1 s u v false‖^2+‖V0806NativeRootResidual.side C t y.1 s u v true‖^2)

theorem initial_eq (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (s : ℝ) {p : ℝ} (hp : 10≤p) (y : X×(A C)) :
    initial C t Λ ζ s p y=rootPay C t Λ ζ s p y := by
  let μ := Λ.condKernel y.1
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let u := readBlock ((0:Fin (Total C.p C.H)).castSucc) y.2
  let v := z μ β (normalizedRead β e y.2)
  let E := fun (k : Bool×Fin d)=>residual μ β e (bareScore C t y.1 k) (scoreN C t y.1 k) y.2
  have h₁ (i : Fin d) : E (false,i)=V0806NativeRootResidual.side C t y.1 s u v false i :=
    V0806NativeRootResidual.row C ht μ y.1 ζ s hp y.2 false i
  have h₂ (i : Fin d) : E (true,i)=V0806NativeRootResidual.side C t y.1 s u v true i :=
    V0806NativeRootResidual.row C ht μ y.1 ζ s hp y.2 true i
  apply congrArg ENNReal.ofReal
  change ‖V0806NativeRootResidual.side C t y.1 s u v false‖^2+‖V0806NativeRootResidual.side C t y.1 s u v true‖^2=∑k,(E k)^2
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [h₁,h₂]
  exact add_comm _ _

def localCost (C : Data d) (height : C.H=h+1) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (flag : N C.p h→Bool) (s p : ℝ) (y : X×(A C)) (w : N C.p h) : ℝ≥0∞ :=
  let L := fun f=>localPay C height u Λ ζ s p w (flag w) f y
  L .lag+L .vel+L .residual

def cost (C : Data d) (height : C.H=h+1) (t : ℝ) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (rows : Finset (N C.p h)) (flag : N C.p h→Bool) (s p : ℝ) :=
  ∫⁻ y,initial C t Λ ζ s p y+deltaPay C t Λ ζ s p y+
    ∑w∈rows,localCost C height u Λ ζ flag s p y w ∂wide Λ ζ s p

theorem raw_at_precision (C : Data d) (height : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (rows : Finset (N C.p h)) (flag : N C.p h→Bool) (s : ℝ) {p : ℝ} (hp : 10≤p) :
    let M := fun (w : N C.p h) (f : Field)=>∫⁻x,energy C u (root C w) (branch C height w) (flag w) f Λ ζ 1 s x p ∂Λ.fst
    cost C height t u Λ ζ rows flag s p ≤
      (∫⁻x,scoreEnergy C t Λ ζ s x p ∂Λ.fst)+(∫⁻x,deltaEnergy C t Λ ζ s x p ∂Λ.fst)+
        ∑w,(M w .lag+M w .vel+M w .residual) := by
  intro M
  let L := localCost C height u Λ ζ flag s p
  let B := fun y=>rootPay C t Λ ζ s p y+deltaPay C t Λ ζ s p y+(∑w,L y w)
  have h₁ : cost C height t u Λ ζ rows flag s p≤∫⁻y,B y ∂wide Λ ζ s p := by
    apply lintegral_mono
    intro y
    change initial C t Λ ζ s p y+_+_≤rootPay C t Λ ζ s p y+_+(∑w,L y w)
    rw [initial_eq C ht Λ ζ s hp]
    have hsum : (∑w∈rows,L y w)≤∑w,L y w :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ rows)
    exact add_le_add (le_refl _) hsum
  exact h₁.trans_eq (VisitStackAuxiliaryFixedLengthOriginalErrors.actual C height ht u Λ ζ s hp flag)

#print axioms raw_at_precision
end
end ColdStartV13.V0806ActualResidualBank

#assert_standard_axioms ColdStartV13.V0806ActualResidualBank.initial_eq
#assert_standard_axioms ColdStartV13.V0806ActualResidualBank.raw_at_precision
