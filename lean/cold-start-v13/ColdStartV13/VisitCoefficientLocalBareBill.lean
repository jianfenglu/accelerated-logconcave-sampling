import ColdStartV13.VisitCoefficientLocalBarePoint
import ColdStartV13.VisitCoefficientWeightedTable

namespace ColdStartV13.VisitCoefficientLocalBareBill
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalBareFrozenPrice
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

def localIndex (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) (j : Option (Cube C.p)) :
    Discrete C.p C.H := some (i,some (a,some j))

theorem localIndex_inj (C : Data d) (i : Root C.p) (a : Prefix C.p C.H) :
    Function.Injective (localIndex C i a) := by
  intro j k h
  simpa [localIndex] using h

theorem local_subset_bill (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X)
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) :
    (∑ j,rowCost C t u μ x ζ s p (some (localIndex C i a j)))≤billRows C t u μ x ζ s p := by
  classical
  let F := fun j : Discrete C.p C.H=>rowCost C t u μ x ζ s p (some j)
  calc
    _ = ∑ j ∈ Finset.univ.image (localIndex C i a),F j :=
      (Finset.sum_image (localIndex_inj C i a).injOn).symm
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _=>zero_le)
    _ ≤ _ := le_add_of_nonneg_right zero_le

/-- The native z column's actual selected cube-and-output energy is
covered by the scheduled all-row bill. It uses the same attenuated
coefficient and measure, not an independent Gaussian comparison. -/
theorem local_energy_lintegral (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Z := fun y=>z μ β (normalizedRead β e y)
    let ζ' := atReduction ζ j θ
    (∫⁻ y,ENNReal.ofReal (localCharge C t u i a x y (Z y)) ∂law)≤billRows C t u μ x ζ' s p := by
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
    _ ≤ _ := local_subset_bill C t u μ x i a ζ' s p

/-- The complete normalized local bare-B directional charge for any
of the three literal original marks, integrated on the actual moving
retained-array law. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (i : Root C.p) (a : Prefix C.p C.H)
    (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1) {s p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16))
    (hp : 10≤p) (terminal : Bool) (kind : Field) :
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let c := 10000*C.q⁻¹^8
    let B := nativeBare C u i a terminal kind x
    (∀k,ContDiff ℝ 1 (B k)) ∧
      (∫⁻ y,ENNReal.ofReal (∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) ∂law)≤
        ENNReal.ofReal (c^2*C.a*(2*s)^2)*billRows C t u μ x (atReduction ζ j θ) s p := by
  intro j β e h law c B
  obtain ⟨hB,hpoint⟩ := VisitCoefficientLocalBarePoint.actual C ht u μ x i a ζ θ hs hp terminal kind
  refine ⟨hB,?_⟩
  let G := fun y=>localCharge C t u i a x y (z μ β (normalizedRead β e y))
  let R := c^2*C.a*(2*s)^2
  have hR : 0≤R := mul_nonneg (mul_nonneg (sq_nonneg _) C.pars.1.le) (sq_nonneg _)
  calc
    _ ≤ ∫⁻ y,ENNReal.ofReal (R*G y) ∂law :=
      lintegral_mono fun y=>ENNReal.ofReal_le_ofReal (hpoint y)
    _ = ENNReal.ofReal R*(∫⁻ y,ENNReal.ofReal (G y) ∂law) := by
      simp_rw [ENNReal.ofReal_mul hR]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      gcongr
      exact local_energy_lintegral C ht u μ x i a ζ θ ⟨hs.1.le,hs.2⟩ hp

#print axioms actual
end
end ColdStartV13.VisitCoefficientLocalBareBill
