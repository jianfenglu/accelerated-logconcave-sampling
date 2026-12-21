import ColdStartV13.VisitSpareSource
import ColdStartV13.VisitSourceSpareFibreLaw

/-! The retained contraction and the spare scalar in Appendix B are
the actual controller's labeled projected Gaussian array, with the
same index, gain, and fresh analysis-only Gaussian. -/
namespace ColdStartV13.VisitControllerSpareDictionary
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp Real Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareSource ColdStartV13.VisitSpareReadNormalization
open ColdStartV13.VisitSourceSpareFibreLaw ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
noncomputable section

def retainedRows {m d : ℕ} (j : Fin m) : ArraySpace m d →L[ℝ] ArraySpace m d :=
  remainder (lift (basis j))

def sparePart {m d : ℕ} (j : Fin m) (Z : ArraySpace m d) : Space d :=
  (lift (basis j)).adjoint Z

theorem basis_transfer {m d : ℕ} (e : Fin m → ℝ) (j : Fin m) (x : Space d) :
    (lift e).adjoint (lift (basis j) x) = e j • x := by
  ext i
  rw [adjoint_apply_coord]
  simp only [lift_apply, basis, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, PiLp.smul_apply, smul_eq_mul]

theorem retained_rows_apply {m d : ℕ} (j : Fin m) (Z : ArraySpace m d) (i : Fin m × Fin d) :
    retainedRows j Z i = if i.1=j then 0 else Z i := by
  change Z i - lift (basis j) ((lift (basis j)).adjoint Z) i = _
  rw [lift_apply,basis_adjoint,basis]
  split_ifs with h
  · have hi : Z (j,i.2) = Z i := congrArg Z (Prod.ext h.symm rfl)
    rw [hi,one_mul,sub_self]
  · rw [zero_mul,sub_zero]

theorem retained_read_add_spare {m d : ℕ} (e : Fin m → ℝ) (j : Fin m)
    (Z : ArraySpace m d) :
    (lift e).adjoint (retainedRows j Z)+e j • sparePart j Z = (lift e).adjoint Z := by
  change (lift e).adjoint (Z-lift (basis j) ((lift (basis j)).adjoint Z))+
    e j • (lift (basis j)).adjoint Z = _
  rw [map_sub,basis_transfer,sub_add_cancel]

def spareCurvature (p H : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  1-(spareSize p H g₁ g₂)^2

theorem spareCurvature_budget {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    0 ≤ spareCurvature p H g₁ g₂ ∧ spareCurvature p H g₁ g₂ ≤ 1/128 ∧
    √(1-spareCurvature p H g₁ g₂) = spareSize p H g₁ g₂ := by
  obtain ⟨hR,hLo,hHi⟩ := spareSize_budget hp H g₁ g₂
  unfold spareCurvature
  refine ⟨by linarith,by linarith,?_⟩
  rw [sub_sub_cancel,Real.sqrt_sq hR.le]

theorem spareGain_is_retainedGain {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ v : ℝ)
    (hv : 10 ≤ v) :
    spareGain (actualDirection p H g₁ g₂) (spareID p H) (precisionGain v) =
      retainedGain (spareCurvature p H g₁ g₂) v := by
  have hβ : 0 ≤ v/(1+v) := by positivity
  have hR := (spareCurvature_budget hp H g₁ g₂).2.2
  unfold spareGain precisionGain retainedGain spareVariance
  rw [sq_sqrt hβ,hR]
  rfl

theorem actual_full_spare_row {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ)
    (g₁ g₂ : ℝ) (P : Vec d) (ω : Realization d) :
    let e := actualDirection p H g₁ g₂
    let j := spareID p H
    let Z := conditionedPhysicalArray p H t g₁ g₂ P ω
    let m := (lift e).adjoint (retainedRows j Z)
    sparePart j Z = retainedResidual (spareCurvature p H g₁ g₂) m (toLp 2 P) := by
  dsimp only
  let j := spareID p H
  let e := actualDirection p H g₁ g₂
  let Z := conditionedPhysicalArray p H t g₁ g₂ P ω
  have hRead : (lift e).adjoint Z = toLp 2 P :=
    read_replacement _ (lift_isometry _ (actualDirection_unit_sum hp H g₁ g₂)) _ _
  have hC := spareCurvature_budget hp H g₁ g₂
  refine full_spare_eq_residual (hC.2.1.trans_lt (by norm_num))
    ((lift e).adjoint (retainedRows j Z)) (toLp 2 P) (sparePart j Z) ?_
  rw [hC.2.2]
  exact (retained_read_add_spare e j Z).trans hRead

theorem actual_controller_spare_source_read {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ)
    (g₁ g₂ : ℝ) {v : ℝ} (hv : 10 ≤ v) (P : Vec d) (ω : Realization d) (G : Space d) :
    let e := actualDirection p H g₁ g₂
    let j := spareID p H
    let Z := conditionedPhysicalArray p H t g₁ g₂ P ω
    let m := (lift e).adjoint (retainedRows j Z)
    sparePart j (physicalSpareReveal p H t g₁ g₂ v P (ω,G)) =
      sourceSpareRow (spareCurvature p H g₁ g₂) v m (toLp 2 P,G) := by
  dsimp only
  let e := actualDirection p H g₁ g₂
  let j := spareID p H
  let Z := conditionedPhysicalArray p H t g₁ g₂ P ω
  let a := spareGain e j (precisionGain v)
  have hRow :
      sparePart j (physicalSpareReveal p H t g₁ g₂ v P (ω,G)) =
        a • sparePart j Z+√(1-a^2) • G := by
    ext i
    unfold sparePart
    rw [basis_adjoint]
    change physicalSpareReveal p H t g₁ g₂ v P (ω,G) (j,i) =
      a * (lift (basis j)).adjoint Z i + √(1-a^2)*G i
    rw [basis_adjoint,physicalSpareReveal,attenuation_changes_only_spare,ite_eq_left rfl]
    rfl
  rw [hRow,show a = retainedGain (spareCurvature p H g₁ g₂) v from spareGain_is_retainedGain hp H g₁ g₂ v hv,
    actual_full_spare_row hp H t g₁ g₂ P ω,retainedResidual,smul_smul,
    normalized_gain_coefficient ((spareCurvature_budget hp H g₁ g₂).2.1.trans_lt (by norm_num))]
  rfl

theorem spare_reveal_retains_actual_rows {p d : ℕ} (H t : ℕ) (g₁ g₂ v : ℝ)
    (P : Vec d) (ω : Realization d) (G : Space d) :
    retainedRows (spareID p H) (physicalSpareReveal p H t g₁ g₂ v P (ω,G)) =
      retainedRows (spareID p H) (conditionedPhysicalArray p H t g₁ g₂ P ω) := by
  ext i
  rw [retained_rows_apply,retained_rows_apply,physicalSpareReveal,attenuation_changes_only_spare]
  split_ifs <;> rfl

end
end ColdStartV13.VisitControllerSpareDictionary
open ColdStartV13.VisitControllerSpareDictionary
#print axioms actual_full_spare_row
#print axioms actual_controller_spare_source_read
#print axioms spare_reveal_retains_actual_rows
