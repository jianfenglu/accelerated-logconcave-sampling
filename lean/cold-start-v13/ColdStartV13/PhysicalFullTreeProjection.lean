import ColdStartV13.FullTreeEntropyProjection
import ColdStartV13.ComparisonLengthContinuous
import ColdStartV13.ComparisonPhysicalDraws

/-! Match the full-tree reference projection to the exact stored
coefficient vector and root coordinate of the physical sampler. -/
namespace ColdStartV13.PhysicalFullTreeProjection
open MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitOuterArithmetic ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.HeatTail
open ColdStartV13.FullTreeEntropyProjection
open scoped ENNReal BigOperators
noncomputable section

def rootColumn (p H : ℕ) : Fin (actualCount p H) → ℝ :=
  fun i => if i=rootSlot p H then 1 else 0

theorem rootColumn_unit (p H : ℕ) :
    (∑ i, rootColumn p H i ^ 2)=1 := by
  classical
  simp [rootColumn]

theorem rootColumn_read {p H d : ℕ} :
    (lift (rootColumn p H) : Space d →L[ℝ] ArraySpace (actualCount p H) d).adjoint =
      readBlock (rootSlot p H) := by
  ext z i
  rw [adjoint_apply_coord,readBlock_apply]
  simp [rootColumn,ite_mul]

theorem actualDirection_root (p H : ℕ) (g₁ g₂ : ℝ) :
    actualDirection p H g₁ g₂ (rootSlot p H) = sampleLength (1/16) g₁ g₂ := rfl

theorem actualDirection_cross (p H d : ℕ) (g₁ g₂ : ℝ) :
    (lift (d:=d) (rootColumn p H)).adjoint.comp (lift (actualDirection p H g₁ g₂)) =
      sampleLength (1/16) g₁ g₂ • ContinuousLinearMap.id ℝ (Space d) := by
  ext x i
  rw [ContinuousLinearMap.comp_apply,rootColumn_read,readBlock_apply,lift_apply,actualDirection_root]
  rfl

def fullTreeRead (p H d : ℕ) (g₁ g₂ : ℝ) (z : Space d×ArraySpace (actualCount p H) d) :
    Space d×Space d :=
  treeRead (lift (actualDirection p H g₁ g₂)) (lift (rootColumn p H)) (1/2)
    (sampleLength (1/16) g₁ g₂) z

theorem fullTreeRead_from_position (p H d : ℕ) (g₁ g₂ : ℝ) (x : Space d)
    (a : ArraySpace (actualCount p H) d) :
    fullTreeRead p H d g₁ g₂ (x+(1/2:ℝ) • readBlock (rootSlot p H) a,a) =
      (x+length g₁ g₂ • (lift (actualDirection p H g₁ g₂)).adjoint a,
        (lift (actualDirection p H g₁ g₂)).adjoint a) := by
  unfold fullTreeRead treeRead residualRead length
  rw [rootColumn_read]
  simp only [sub_apply,smul_apply,smul_sub,smul_smul]
  congr 1
  abel

set_option maxHeartbeats 800000 in
theorem fullTreeRead_reference {p H d : ℕ} (π : Measure (Space d)) [IsProbabilityMeasure π] (hp : 1 ≤ p) (g₁ g₂ : ℝ) :
    ((heatLaw π (3/4)).prod (stdGaussian (ArraySpace (actualCount p H) d))).map
      (fullTreeRead p H d g₁ g₂) =
        (heatLaw π (1-(length g₁ g₂)^2)).prod (stdGaussian (Space d)) := by
  let J := lift (d:=d) (actualDirection p H g₁ g₂)
  let K := lift (d:=d) (rootColumn p H)
  have hJ := lift_isometry (d:=d) (actualDirection p H g₁ g₂) (actualDirection_unit_sum hp H g₁ g₂)
  have hK := lift_isometry (d:=d) (rootColumn p H) (rootColumn_unit p H)
  have hC := actualDirection_cross p H d g₁ g₂
  obtain ⟨hs0,hSmall⟩ := sampleLength_small g₁ g₂
  have hS : sampleLength (1/16) g₁ g₂ ^2 ≤ 1 :=
    (pow_le_pow_left₀ hs0 hSmall 2).trans (by norm_num)
  have he := treeRead_reference π J K (c:=1/2) (by norm_num) (by norm_num) hS hJ hK hC
  rw [show (1:ℝ)-(1/2)^2 = 3/4 by norm_num] at he
  exact he

theorem physical_pair_entropy_le_tree {p H d : ℕ} (π : Measure (Space d)) [IsProbabilityMeasure π] (hp : 1 ≤ p) (g₁ g₂ : ℝ)
    (β : Measure (Space d×ArraySpace (actualCount p H) d)) [IsProbabilityMeasure β] :
    klDiv (β.map (fullTreeRead p H d g₁ g₂))
      ((heatLaw π (1-(length g₁ g₂)^2)).prod (stdGaussian (Space d))) ≤
    klDiv β ((heatLaw π (3/4)).prod (stdGaussian (ArraySpace (actualCount p H) d))) := by
  let : IsProbabilityMeasure (heatLaw π (3/4)) :=
    ColdStartV13.HeatEndpoint.isProbabilityMeasure_heatLaw π _
  rw [← fullTreeRead_reference π hp g₁ g₂]
  exact klDiv_map_le _ _ (treeRead_measurable _ _ _ _)

end
end ColdStartV13.PhysicalFullTreeProjection

