import ColdStartV13.V0806InitialTransposeSlice
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitCoefficientSliceBudget

/-! Charge the exact initial transpose slice to the original discrete
table. The true score is its none column on the same retained law; the
other columns are nonnegative and the active roots are a subset of the
discrete addresses. No extra observation law is introduced. -/
namespace ColdStartV13.V0806InitialTransposeTable
open Set MeasureTheory ProbabilityTheory Module
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.ClockScheduledTableAddresses (Root Discrete)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT states)
open ColdStartV13.VisitCoefficientConcreteInitial (energy energy_nonneg)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

private theorem inclusion (C : Data d) (f : Discrete C.p C.H→ℝ≥0∞) :
    (∑ i : Root C.p,f (some (i,none)))≤∑ j,f j := by
  classical
  let e : Root C.p ↪ Discrete C.p C.H :=
    ⟨fun i=>some (i,none),fun _ _ h=>congrArg Prod.fst (Option.some.inj h)⟩
  change (∑ i,f (e i))≤∑j,f j
  calc
    _ = ∑ j ∈ (Finset.univ.map e), f j := (Finset.sum_map Finset.univ e f).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem charge (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Icc 0 (1/16)) (hp : 10≤p) :
    V0806InitialTransposeSlice.charge C ζ μ x s p≤
      ∑j : Discrete C.p C.H,rowCost C t u μ x ζ s p (some j) := by
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let W := fun y : A C=>∑ k : Option (Fin (finrank ℝ X)),
    energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) k)
  have hW : (∫⁻ y,ENNReal.ofReal (W y) ∂rawLaw μ β e) =
      ∑ k,rowCost C t u μ x ζ s p (root C k) :=
    (VisitCoefficientActiveBudget.initial C ht u μ x ζ hs hp).2.2
  refine (show V0806InitialTransposeSlice.charge C ζ μ x s p≤
      ∫⁻ y,ENNReal.ofReal (W y) ∂rawLaw μ β e from ?_).trans (hW.trans_le ?_)
  · apply lintegral_mono
    intro y
    let v := z μ β (normalizedRead β e y)
    have hy : V0806InitialActiveTranspose.active C x (readBlock (V0806InitialTransposeSlice.root C) y) v =
        energy C (initialT C.p C.H d x y) v := by
      obtain ⟨hx,hz⟩ := states C.p C.H d x y
      simp only [V0806InitialActiveTranspose.active,V0806InitialTransposeSlice.root,energy,hx,hz]
    change ENNReal.ofReal (V0806InitialActiveTranspose.active C x
      (readBlock (V0806InitialTransposeSlice.root C) y) v)≤ENNReal.ofReal (W y)
    rw [hy]
    apply ENNReal.ofReal_le_ofReal
    change energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) none)≤W y
    exact Finset.single_le_sum (fun k _=>energy_nonneg C (initialT C.p C.H d x y)
      (column μ β (normalizedRead β e y) k)) (Finset.mem_univ (none : Option (Fin (finrank ℝ X))))
  · exact inclusion C (fun j=>rowCost C t u μ x ζ s p (some j))

#print axioms charge
end
end ColdStartV13.V0806InitialTransposeTable

#assert_standard_axioms ColdStartV13.V0806InitialTransposeTable.charge
