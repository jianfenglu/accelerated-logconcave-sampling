import ColdStartV13.VisitCoefficientNativeOmegaTonelli
import ColdStartV13.VisitCoefficientLocalJointBorel
import ColdStartV13.VisitCoefficientInitialJointBorel
import ColdStartV13.VisitCoefficientInitialOmega

namespace ColdStartV13.VisitCoefficientOriginalOmegaMeas
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.VisitCoefficientInitialNativePrice (bareScore bareDelta)
open ColdStartV13.VisitCoefficientInitialEndpoint (scoreN energyAt)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy localN)
open ColdStartV13.VisitCoefficientLocalBarePoint (Field nativeBare)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientPhysicalPath (localRetained retained)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "T" => ℝ×(X×ℝ)
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

/-- Exact measured original initial score and tested delta, on the
same fixed Ω coefficient-one family through arbitrary t≤1/2. -/
theorem initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    Measurable (fun z : T=>scoreEnergy C t Λ ζ (clipLen z.1) z.2.1 (max 10 z.2.2)) ∧
    Measurable (fun z : T=>deltaEnergy C t Λ ζ (clipLen z.1) z.2.1 (max 10 z.2.2)) := by
  have h := VisitCoefficientInitialJointBorel.actual C ht
  refine ⟨?_,?_⟩
  · let B := fun (j : Bool×Fin d) x y=>bareScore C t x j y
    let N := fun (j : Bool×Fin d) x y=>scoreN C t x j y
    exact VisitCoefficientNativeOmegaTonelli.energy_meas C Λ ζ B N
      (fun j=>(h.1 j).measurable) h.2.1
  · let B := fun (j : Fin d) x y=>bareDelta C t x j y
    let N := fun (_ : Fin d) (_ : X) (_ : A C)=>(0 : A C)
    exact VisitCoefficientNativeOmegaTonelli.energy_meas C Λ ζ B N
      (fun j=>(h.2.2 j).measurable) (fun _=>continuous_const)

/-- Every local θ=1 original signed field is measured on the same
retained coordinate, with the exact physical native row unchanged. -/
theorem local_energy (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (f : Field) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    Measurable (fun z : T=>energy C u i a term f Λ ζ 1 (clipLen z.1) z.2.1 (max 10 z.2.2)) := by
  let B := fun (j : Option Bool×Fin d) x y=>nativeBare C u i a term f x j y
  let N := fun (j : Option Bool×Fin d) x y=>localN C u x i a term f j y
  have h (j) := VisitCoefficientLocalJointBorel.actual C u i a term f j
  have hM := VisitCoefficientNativeOmegaTonelli.energy_meas C Λ ζ B N
    (fun j=>(h j).1.measurable) (fun j=>(h j).2)
  have hOne (s : ℝ) : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext j
    simp only [localRetained,one_mul,ite_self]
  simpa only [energy,hOne,B,N] using hM

end
end ColdStartV13.VisitCoefficientOriginalOmegaMeas
#print axioms ColdStartV13.VisitCoefficientOriginalOmegaMeas.initial
#print axioms ColdStartV13.VisitCoefficientOriginalOmegaMeas.local_energy
