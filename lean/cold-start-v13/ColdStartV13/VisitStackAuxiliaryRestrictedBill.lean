import ColdStartV13.VisitCoefficientLocalBareBill
import ColdStartV13.VisitTerminalUnitBudget

namespace ColdStartV13.VisitStackAuxiliaryRestrictedBill
open Set Finset MeasureTheory InformationTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientLocalBareBill
open ColdStartV13.VisitCoefficientLocalBareFrozenPrice
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientWeightedTable
open ColdStartV13.VisitCoefficientSliceBudget ColdStartV13.VisitCoefficientScheduledBank
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientJointFramePrice
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

def localSlice (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :=
  ∑ j,rowCost C t u μ x ζ s p (some (localIndex C i a j))

/-- The native z column's actual selected cube-and-output energy is
covered by the scheduled all-row bill. It uses the same attenuated
coefficient and measure, not an independent Gaussian comparison. -/
theorem local_energy_lintegral_restricted (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Z := fun y=>z μ β (normalizedRead β e y)
    let ζ' := atReduction ζ j θ
    (∫⁻ y,ENNReal.ofReal (localCharge C t u i a x y (Z y)) ∂law)≤localSlice C t u μ x i a ζ' s p := by
  intro j β e law Z ζ'
  let n := fun k : Option (Cube C.p)=>some (localIndex C i a k)
  let Vb := fun (y : ArraySpace (Total C.p C.H+1) d) k=>column μ β (normalizedRead β e y) k
  have hFam := VisitCoefficientSliceBudget.family C ht u μ x ζ' hs hp n
  simp only [ζ',←local_is_reduction ζ j θ s] at hFam
  have he (y : ArraySpace (Total C.p C.H+1) d) :
      localCharge C t u i a x y (Z y)=∑ k,row C t u x (n k) y (Vb y (none : Option N)) := by
    rw [Fintype.sum_option]
    change _=row C t u x (output C i a) y (Z y)+∑ k,row C t u x (grid C i a k) y (Z y)
    exact add_comm _ _
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (∑ k : Option N,∑ i,row C t u x (n i) y (Vb y k)) ∂law := by
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (localCharge C t u i a x y (Z y)) ≤ ENNReal.ofReal (∑ k : Option N,∑ i,row C t u x (n i) y (Vb y k))
      rw [he]
      apply ENNReal.ofReal_le_ofReal
      exact Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun i _=>
        VisitCoefficientRetainedRows.nonneg C ht u x (n i) y (Vb y k))) (Finset.mem_univ _)
    _ = _ := hFam



theorem le_weighted (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :
    localSlice C t u μ x i a ζ s p ≤ billRows C t u μ x ζ s p :=
  local_subset_bill C t u μ x i a ζ s p

theorem grid_le_slice (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :
    (∑ k,rowCost C t u μ x ζ s p (grid C i a k))≤localSlice C t u μ x i a ζ s p := by
  rw [localSlice,Fintype.sum_option]
  exact le_add_of_nonneg_left zero_le

theorem le_unweighted (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :
    localSlice C t u μ x i a ζ s p ≤ ∑ j : C.Idx,rowCost C t u μ x ζ s p j := by
  classical
  let F := fun j : C.Idx=>rowCost C t u μ x ζ s p j
  let J := fun j : Option (Cube C.p)=>some (localIndex C i a j)
  have hJ : Function.Injective J := by
    intro j k hjk
    exact (localIndex_inj C i a) (Option.some.inj hjk)
  calc
    _ = ∑ j ∈ Finset.univ.image J,F j := (Finset.sum_image hJ.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _=>zero_le)

theorem window (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s : ℝ)
    (hs : s∈Icc (0:ℝ) (1/16)) {p : ℝ} (hp : 10≤p) (hmax : p≤endPoint C.L+6) :
    (∫⁻ v in Icc p (p+1),localSlice C t u μ x i a ζ s v)≤klDiv μ (stdGaussian X) :=
  (lintegral_mono (fun v=>le_unweighted C t u μ x i a ζ s v)).trans
    (VisitTerminalUnitBudget.true_sum C ht u μ hKL x ζ s hs hp hmax)
end
end ColdStartV13.VisitStackAuxiliaryRestrictedBill
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedBill.local_energy_lintegral_restricted
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedBill.le_weighted
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedBill.grid_le_slice
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedBill.le_unweighted
#print axioms ColdStartV13.VisitStackAuxiliaryRestrictedBill.window
