import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitGainTimeInitialWeightedSide

/-! Same-law payment for the initial Gram part of the augmented
curvature. The native table bill contains the true score column at
index none and the nonnegative Q columns; discard the latter without
changing the retained array, precision, or original root centers. -/
namespace ColdStartV13.VisitGainTimeInitialGramTable
open Set Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT states)
open ColdStartV13.VisitCoefficientConcreteInitial (energy energy_nonneg)
open ColdStartV13.VisitCoefficientActiveBudget (initial)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem form (C : Data d) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    initialGram C.frame (prior C) (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v =
      energy C (initialT C.p C.H d x y) v := by
  obtain ⟨hx,hy⟩ := states C.p C.H d x y
  simp only [initialGram_read,energy,hx,hy,prior]

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y, let v := z μ β (normalizedRead β e y)
      ENNReal.ofReal (initialGram C.frame (prior C)
        (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v) ∂law) ≤
      ∑ k,rowCost C t u μ x ζ s p (root C k) := by
  intro β e law
  let W := fun y : ArraySpace (Total C.p C.H+1) d=>∑ k : Option (Fin (Module.finrank ℝ X)),
    energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) k)
  have hW : (∫⁻ y,ENNReal.ofReal (W y) ∂law) =
      ∑ k,rowCost C t u μ x ζ s p (root C k) :=
    (initial C ht u μ x ζ hs hp).2.2
  rw [←hW]
  apply lintegral_mono
  intro y
  let v := z μ β (normalizedRead β e y)
  change ENNReal.ofReal (initialGram C.frame (prior C)
    (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v)≤ENNReal.ofReal (W y)
  rw [form]
  apply ENNReal.ofReal_le_ofReal
  change energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) none)≤W y
  exact Finset.single_le_sum (fun k _=>energy_nonneg C (initialT C.p C.H d x y)
    (column μ β (normalizedRead β e y) k)) (Finset.mem_univ (none : Option (Fin (Module.finrank ℝ X))))

#print axioms form
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialGramTable

