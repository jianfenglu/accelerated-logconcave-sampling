import ColdStartV13.VisitMeanForceZeroGainRawMarginal
import ColdStartV13.VisitSparePhysical

namespace ColdStartV13.VisitMeanForceActivePrecision
open Set MeasureTheory ProbabilityTheory Finset ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientPhysicalPath
open scoped ENNReal
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (m+1) d
local notation "Z" => ArraySpace m d

/-- The same genuine momentum and all genuine active coordinates at
finite precision and at unit precision. The only analytical extra
noise is inserted in the original last spare coordinate, which is
removed here before any physical force read. -/
theorem conditional (η : Fin m→ℝ) (hη : mass η<1) {β : ℝ}
    (hβ : 0<β) (hηβ : mass η≤β^2) (hβ₁ : β^2≤1) (P : X) :
    let Γ := stdGaussian Y
    let γ := stdGaussian X
    let J := axis (d:=d) 1 (full 1 η)
    let Q := axis (d:=d) β (full β η)
    let σ := Real.sqrt (1-β^2)
    ((Γ.prod γ).map (fun z=>keep (canonicalGainSample Q β σ P z))) =
      Γ.map (fun z=>keep (replaceProjection J P z)) := by
  intro Γ γ J Q σ
  let K := lift (d:=d) (basis (Fin.last m))
  let r₁ := Real.sqrt (1-mass η)
  let rβ := Real.sqrt (β^2-mass η)
  let a := rβ/r₁
  let b := Real.sqrt (1-a^2)
  have hr₁ : 0<r₁ := Real.sqrt_pos.mpr (sub_pos.mpr hη)
  have hra : rβ≤r₁ := Real.sqrt_le_sqrt (sub_le_sub_right hβ₁ _)
  have ha₀ : 0≤a := div_nonneg (Real.sqrt_nonneg _) hr₁.le
  have ha₁ : a≤1 := (div_le_one hr₁).mpr hra
  have hab : a^2+b^2=1 := by
    rw [show b^2=1-a^2 from Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ ha₀ ha₁))]
    ring
  have hβσ : β^2+σ^2=1 := by
    rw [show σ^2=1-β^2 from Real.sq_sqrt (sub_nonneg.mpr hβ₁)]
    ring
  have hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X :=
    axis_unit (by norm_num) (full 1 η) (fixed_norm _ _ (by simpa using hη.le))
  have hK : K.adjoint.comp K=ContinuousLinearMap.id ℝ X :=
    lift_isometry _ (basis_unit _)
  have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
    axis_unit hβ _ (fixed_norm _ _ hηβ)
  have he : J=lift (full 1 η) := by unfold J axis; simp only [div_one]
  have hCol : (shrink K a).comp J=β • Q := by
    ext u ij
    rcases ij with ⟨j,k⟩
    rw [comp_apply,he,show K=lift (basis (Fin.last m)) from rfl,shrink_spare_apply,
      show Q=lift (fun j=>full β η j/β) from rfl,smul_apply]
    change (if j=Fin.last m then a else 1)*(lift (full 1 η) u) (j,k)=
      β*(lift (fun j=>full β η j/β) u) (j,k)
    rw [lift_apply,lift_apply]
    induction j using Fin.lastCases with
    | last =>
      simp only [ite_true,full,Fin.lastCases_last,one_pow]
      change (rβ/r₁)*(r₁*u k)=β*(rβ/β*u k)
      field_simp [hr₁.ne',hβ.ne']
    | cast j =>
      simp only [Fin.castSucc_ne_last,ite_false,one_mul,full,Fin.lastCases_castSucc]
      field_simp [hβ.ne']
  have hA : Measurable (attenuateSample J K a b P) := by
    unfold attenuateSample replaceProjection
    fun_prop
  have hC : Measurable (canonicalGainSample Q β σ P) := by
    unfold canonicalGainSample
    fun_prop
  have hR : Measurable (fun z : Y=>keep (replaceProjection J P z)) := by
    unfold replaceProjection
    fun_prop
  have hk : Measurable (keep : Y→Z) := keep.continuous.measurable
  have hKeep (z : Y×X) :
      keep (attenuateSample J K a b P z)=keep (replaceProjection J P z.1) := by
    rw [he]
    ext ij
    rcases ij with ⟨i,j⟩
    simp only [keep_read,show K=lift (basis (Fin.last m)) from rfl,
      attenuation_changes_only_spare,Fin.castSucc_ne_last,ite_false]
  calc
    _ = (((Γ.prod γ).map (canonicalGainSample Q β σ P)).map keep) :=
      (Measure.map_map hk hC).symm
    _ = (((Γ.prod γ).map (attenuateSample J K a b P)).map keep) :=
      congrArg (fun M : Measure Y=>M.map keep)
        (spare_attenuation_law J K Q hJ hK hQ hab hβσ hCol P).symm
    _ = (Γ.prod γ).map ((fun z : Y=>keep (replaceProjection J P z)) ∘ Prod.fst) := by
      rw [Measure.map_map hk hA]
      exact congrArg (fun f : Y×X→Z=>(Γ.prod γ).map f) (funext hKeep)
    _ = _ := by
      rw [←Measure.map_map hR measurable_fst,measurePreserving_fst.map_eq]

#print axioms conditional
end
end ColdStartV13.VisitMeanForceActivePrecision
