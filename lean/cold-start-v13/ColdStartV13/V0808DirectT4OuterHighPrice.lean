import ColdStartV13.V0808DirectT4OuterWeightedRead
import ColdStartV13.V0808InitialHeldSampledJoin
import ColdStartV13.V0808DirectAnyHeightRead

/-! The moment price is paid on the literal fitted high Γ, with its
normalized high position mark and the very H_N norm from the clock
window argument. It uses the original fixed-parameter qualification. -/
namespace ColdStartV13.V0808DirectT4OuterHighPrice
open Set Filter MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open scoped ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (sideMass)
open ColdStartV13.V0808InitialFixedArrayPosition (held)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808InitialHEBWeightedRay (gram)
open ColdStartV13.V0808MixedT4NativeQ (column f original_f)
open ColdStartV13.V0808DirectT4OuterFaceRead (zOld)
open ColdStartV13.V0808DirectT4ClockFaceBills (Ew M)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
open ColdStartV13.V0808InitialHeldOldFisherCanonical (fisher)
open ColdStartV13.V0808OldPositionFisher (potential)
noncomputable section

variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

def upper (D : Inputs d) {E : D.Ambient≃D.Ambient} {p : ℝ}
    (rp : D.Factor E p) (t : ℝ) (y : D.Ambient) : X :=
  D.highFaceMark t rp.fullDensity (face D.spare y)

def weighted (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (p : ℝ) (y : D.Ambient) : X :=
  M D E ht (face D.spare y).1 (face D.spare y).2.1
    (V0808DirectT4ClockHighSpare.field D E t p y)

theorem energy_eq (D : Inputs d) {t p : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (E : D.Ambient≃D.Ambient) (rp : D.Factor E p)
    (y : D.Ambient) :
    ‖upper D rp t y‖^2+‖weighted D E ht p y‖^2 =
      Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y) := add_comm _ _

set_option maxHeartbeats 1800000 in
theorem fixed (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t p : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (hp : 10≤p)
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (rp : D.Factor E p) :
    let Λ := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let s := sampleLength (1/16) D.g₁ D.g₂
    (∫⁻ y,ENNReal.ofReal (Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y)) ∂D.fullLaw E p)≤
      2*fisher D.C D.depth D.ξ D.hist D.step+
      (2*(∫⁻ x,scoreEnergy D.C t Λ (zeroLocal D.C.p D.C.H) s x p ∂Λ.fst)+
        (pricedRead (grid:=D.C.p) D.C.H Λ s p (star D.C t)+
         ENNReal.ofReal ((12*priceC D.C.q)^2*D.C.a)*pricedRead (grid:=D.C.p) D.C.H Λ s p (gram D.C))) := by
  let C := D.C
  let Λ := phaseLaw C.frame D.depth D.ξ D.hist (D.step+1)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame D.depth D.ξ D.hist (D.step+1)).1
  let Γ := D.fullLaw E p
  let s := sampleLength (1/16) D.g₁ D.g₂
  let k := V0808OldBracketL1.likelihood C D.depth D.ξ D.hist D.step p
  let b := column D p
  have hk : ContDiff ℝ 2 k ∧ (∀ y,0<k y) ∧
      (momentumObservedLaw Λ (precisionGain p) (Real.sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k :=
    (V0808CanonicalOldLikelihood.actual C.frame D.depth hξ D.hist D.step).2 p hp
  obtain ⟨_,_,_,_,_,_,_,_,_,hE,hEi⟩ := V0808InitialPositionSelectedChart.actual C ht D.root E he
  have hF : rp.fullDensity=obs E (raw k b) := by
    rw [original_f D hξ hpaths hp E hE hEi rp]
    unfold f
    rw [max_eq_right hp]
  let U := upper D rp t
  let W := weighted D E ht p
  let L : Q→X := fun a=>V0808InitialThinFalsePrice.paid C t s a.1 a.2.1 a.2.2
  let cost := V0808InitialHEBWeightedRay.cost C t
  let B : D.Ambient→ℝ := fun y=>sideMass D.spare rp.fullDensity (face D.spare y).1
  let T := fun y : D.Ambient=>((E.symm y).1,(readBlock D.root (E.symm y).2,zOld D E p y))
  let old := fun y=>V0808InitialSourceScoreMatch.score k (potential C)
    (V0808InitialRawPhase.rawRead b (E.symm y))
  have hB : ∀ᵐ y ∂Γ,0<B y := ae_of_all _ (fun y=>rp.sideMassPos (face D.spare y).1)
  obtain ⟨mL,hPaid⟩ := V0808InitialHeldFalsePriceRead.actual C D.depth hξ D.hist D.step
    D.H D.nw D.time D.g₁ D.g₂ D.paths hpaths ht hp k hk.1 hk.2.1 hk.2.2 E he
  have hTrace : ∀ᵐ y ∂Γ,U y=old y+L (T y) := by
    filter_upwards [(hPaid B hB).1] with y hy
    have hY := V0808DirectT4OuterFaceRead.position D ht E rp y
    change U y=gradient (held D.reference (1-t^2) (t • D.rootMap.adjoint)
      rp.fullDensity y.2 (readBlock D.spare y.2) (B y)) y.1 at hY
    rw [hF] at hY
    exact hY.trans hy
  have mCost : Measurable cost := V0808InitialHeldWeightedPrices.measurable_cost C ht
  have hW : ∀ᵐ y ∂Γ,ENNReal.ofReal (‖W y‖^2)≤cost (T y) := ae_of_all _ fun y=>
    V0808DirectT4OuterWeightedRead.weighted_point D hξ hpaths ht hp E he rp y
  have hPaidRaw := (V0808InitialHEBRootPaid.actual C.frame D.depth hξ D.hist D.step D.H D.nw
    D.time C.p1 D.g₁ D.g₂ D.paths hpaths hp k hk.1 hk.2.1 (potential C)
    (V0808InitialHeldHEBReceiver.enteringLip C) hk.2.2 E hE.continuous hEi.continuous
    U W L cost mL mCost hTrace hW).2
  have hRead (Htable : ℕ) := V0808DirectAnyHeightRead.actual C.frame D.depth hξ D.hist
    D.step D.H D.nw Htable D.time C.p1 D.g₁ D.g₂ D.paths hpaths hp k hk.1 hk.2.1 hk.2.2
    E hE.continuous hEi.continuous
  have hHeight (φ : Q→ℝ≥0∞) (mφ : Measurable φ) :
      pricedRead (grid:=C.p) D.H Λ s p φ=pricedRead (grid:=C.p) C.H Λ s p φ :=
    ((hRead D.H) φ mφ).symm.trans ((hRead C.H) φ mφ)
  have mSq : Measurable (fun a : Q=>ENNReal.ofReal (‖L a‖^2)) := (mL.norm.pow_const 2).ennreal_ofReal
  have hWeight :
      pricedRead (grid:=C.p) C.H Λ s p cost =
        pricedRead (grid:=C.p) C.H Λ s p (star C t)+
          ENNReal.ofReal ((12*priceC C.q)^2*C.a)*pricedRead (grid:=C.p) C.H Λ s p (gram C) :=
    (V0808InitialHeldWeightedPrices.actual C D.depth hξ D.hist D.step D.H D.nw D.time
      D.g₁ D.g₂ D.paths hpaths ht hp k hk.1 hk.2.1 hk.2.2 E hE.continuous hEi.continuous).2
  change (∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ) ≤
    2*fisher C D.depth D.ξ D.hist D.step+
      (2*pricedRead (grid:=C.p) D.H Λ s p (fun a=>ENNReal.ofReal (‖L a‖^2))+
        pricedRead (grid:=C.p) D.H Λ s p cost) at hPaidRaw
  rw [hHeight _ mSq,hHeight _ mCost,hWeight] at hPaidRaw
  have hΓ :
      (∫⁻ y,ENNReal.ofReal (Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y)) ∂D.fullLaw E p)=
      ∫⁻ y,ENNReal.ofReal (‖U y‖^2+‖W y‖^2) ∂Γ :=
    lintegral_congr (fun y=>congrArg ENNReal.ofReal (energy_eq D ht E rp y).symm)
  change (∫⁻ y,ENNReal.ofReal (Ew D E ht p (face D.spare y)+eu D rp t (face D.spare y)) ∂D.fullLaw E p)≤_
  rw [hΓ]
  exact hPaidRaw.trans (add_le_add le_rfl (add_le_add
    (mul_le_mul_right (V0808DirectHeldFalseSquare.fixed C ht Λ s hp) (2 : ℝ≥0∞)) le_rfl))

end
end ColdStartV13.V0808DirectT4OuterHighPrice

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterHighPrice.fixed
