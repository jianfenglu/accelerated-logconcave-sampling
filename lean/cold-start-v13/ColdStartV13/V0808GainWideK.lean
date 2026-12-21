import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGainTimeScoreOnlyFrame
import ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff

/-! The retained quadratic gain score is C.Z, on the original wide
Γ. This is the corresponding all-address identity for the existing
continuous-initial-only `VisitGainTimeInitialTableScoreRead.point`.
No derivative charge or mixed Q slot is used here. -/
namespace ColdStartV13.V0808GainWideK
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockActualSurvivalRows
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitActualSpareFibreEntropy (standardizedBayes)
open ColdStartV13.ClockScheduledPathRenderer (render_continuous amplitude amplitude_bound)
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientJointHessianPrice (gain vector)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientScheduledBank (physical_vector)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.OuterTableColumns
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

theorem mark_frame (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (μ : Measure X) (x : X) (ζ : Reduction C.p C.H) (s p : ℝ) (j : C.Idx)
    (y : Y C) :
    let B := pathFrame C.U C.a (C.w t u j).d (C.reg ht u j) x (C.obs t u j x)
    markRow C t u μ x ζ s p j y=ENNReal.ofReal (‖B (keep y) (readMark C μ ζ s p y)‖^2) := by
  intro B
  let w := (C.w t u j).d
  let V := pathPotential C.U C.a w
  let z := readMark C μ ζ s p y
  have hPSD (b v : X) : 0≤fderiv ℝ (fderiv ℝ V) b v v :=
    ((path_potential_regular C.hk C.pars.1 (C.gain ht u j)
      C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 b v).1
  have h := hessianRoot_inner V (C.reg ht u j) hPSD
    (pathRead x w (C.obs t u j x) (keep y)) z z
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
  exact congrArg ENNReal.ofReal h.symm

theorem point (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (j : C.Idx) :
    (∫⁻ x,∫⁻ p,let q := max 10 p
      let β := gain q
      let e := full β (retained C.p C.H ζ s)
      ∫⁻ y,markRow C t u (Λ.condKernel x) x ζ s q j y
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
      ∂bracketMeasure C.L ∂Λ.fst)=C.Z ht u Λ ζ j s := by
  unfold Data.Z phasePrices
  apply lintegral_congr; intro x
  let μ := Λ.condKernel x
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) s
  let F : ArraySpace (Total C.p C.H) d→Fin (C.w t u j).size→X := C.obs t u j x
  let w := (C.w t u j).d
  let H : ArraySpace (Total C.p C.H) d→(X→L[ℝ]X) := pathFrame C.U C.a w (C.reg ht u j) x F
  let J := embedding (d:=d) C.p C.H ζ
  let K := standardizedBayes μ J b
  let ρ := (sourceRetainedJoint μ J b).fst
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  have hF (i : Fin (C.w t u j).size) : Measurable (fun y=>F y i) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hH : Measurable H := (path_frame_actual_facts C.hk C.pars.1 (C.gain ht u j)
    C.hU C.hsc C.hlip C.x₀ C.hmode x F hF).1
  change _ = ∫⁻ p,∫⁻ A,∑ i,directionalMarkPrice K (b^2) (adjointFrame H i) p A ∂ρ ∂bracketMeasure C.L
  apply lintegral_congr; intro p
  let q := max 10 p
  let β := gain q
  let e := full β (retained C.p C.H ζ s)
  let N := (sourceRetainedJoint μ (axis β e) β).fst
  have hq : 10≤q := le_max_left _ _
  have hq₀ : 0<q := lt_of_lt_of_le (by norm_num) hq
  have hq₁ : 0<1+q := add_pos zero_lt_one hq₀
  have hβ : 0<β := Real.sqrt_pos.mpr (div_pos hq₀ hq₁)
  have hβ₂ : β^2=q/(1+q) := Real.sq_sqrt (div_nonneg hq₀.le hq₁.le)
  have hVec : vector v b q=e := physical_vector C.p1 ζ hs hq
  have hRead :=
    VisitGainTimeScoreOnlyFrame.actual μ v (normalized_unit C.p1 _ ζ)
      (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s) hq hβ hβ₂ H hH
  have hRoute : (∫⁻ y,ENNReal.ofReal (‖H (keep y) (z μ β (normalizedRead β (vector v b q) y))‖^2)
      ∂(sourceRetainedJoint μ (axis β (vector v b q)) β).fst)=
        ∫⁻ A,∑ i,directionalMarkPrice K (b^2) (adjointFrame H i) q A ∂ρ := hRead
  rw [hVec] at hRoute
  change (∫⁻ y,markRow C t u μ x ζ s q j y ∂N)= _
  calc
    _ = ∫⁻ y,ENNReal.ofReal (‖H (keep y) (z μ β (normalizedRead β e y))‖^2) ∂N :=
      lintegral_congr (fun y=>mark_frame C ht u μ x ζ s q j y)
    _ = _ := hRoute.trans (lintegral_congr (fun A=>by
      simp only [directionalMarkPrice,q,← max_assoc,max_self]))

#print axioms mark_frame
#assert_standard_axioms ColdStartV13.V0808GainWideK.mark_frame
#print axioms point
#assert_standard_axioms ColdStartV13.V0808GainWideK.point
end
end ColdStartV13.V0808GainWideK
