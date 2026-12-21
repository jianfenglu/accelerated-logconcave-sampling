import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalAnchorRead

/-! Position part of the same-book true relative covector. The output
is the exact pairing readback, not an independent aggregate mark or
a score norm estimate. -/
namespace ColdStartV13.V0808GainChronologicalPositionMarks
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill peek)
open ColdStartV13.VisitTriangularTrace (Tape nextCenter)
open ColdStartV13.VisitStackProgramRoutes (pack)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx takeRead)
open ColdStartV13.VisitStackScaledReadIdentity (scaleReads)
open ColdStartV13.VisitStackTapeLagRouting (read)
open ColdStartV13.VisitStackActualReferenceProduct (Book rawRef)
open ColdStartV13.VisitStackBookLagAssembly (Marked)
open ColdStartV13.VisitStackFullSourceLaw (fitted observedLog rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitStackNativeComplementFactor (actual_ref gaussianComplement gaussianComplement_pos)
open ColdStartV13.VisitStackParallelDet (split)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitStackRawRefRegularity (inverse_regular)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open scoped BigOperators RealInnerProductSpace ContDiff
noncomputable section

variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "T" => Tape X n

theorem pack_position (r : Slots m n) (x : X) : r.pack (x,(0:A))=pack x 0 := by
  induction r with
  | root i =>
    change (x,ColdStartV13.ComparisonPhysicalDraws.readBlock i (0:A))=(x,0)
    rw [map_zero]
  | next r w g ih =>
    change (r.pack (x,(0:A)),ColdStartV13.ComparisonPhysicalDraws.readBlock w (0:A),
      ColdStartV13.ComparisonPhysicalDraws.readBlock g (0:A))=(pack x 0,0,0)
    rw [ih,map_zero,map_zero]

theorem center_position (P : Program X n) (x : X) : center P (pack x 0)=x := by
  induction P with
  | root t f =>
    change x+t • (0:X)=x
    rw [smul_zero,add_zero]
  | block P a b f ih =>
    change center P (pack x 0)+a • (0:X)+b • (0:X)=x
    rw [smul_zero,smul_zero,add_zero,add_zero,ih]

/-- Actual all-row identity, before comparison to the corresponding
clock's root-only read. Neither root nor local terms are zeroed
until the literal zero-column certificate has been applied. -/
theorem actual {μ : Measure X} [IsProbabilityMeasure μ]
    {R : Radii n} {P : Program X n} {ρ : ℝ} {e : T≃T}
    {j : Fin (n+1)→T→ℝ} (B : Book μ R P ρ e j) (hρ : 0<ρ) (he : ContDiff ℝ 3 e)
    (r : Slots m n) (hr : r.rows.Nodup)
    (D : A→L[ℝ]X) (hCenter : ∀ y : S,center P (r.pack y)=y.1+D y.2)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin m→ℝ) :
    let E := fitted r hr e
    let L := fun y : S=>Real.log (obs E (raw k b) y/ref μ (ρ^2) D y)
    let U := fun y=>dx (fderiv ℝ L y)
    let u := fun y=>dx (fderiv ℝ (rawLog μ (raw k b)) (E.symm y))
    ∃ M : S→ReadIdx n→X, Continuous M ∧ ∀ y,
      Marked μ R P e j (r.pack y)
        ((fderiv ℝ (rawLog μ (raw k b)) (E.symm y)).comp r.fill) (M y) ∧
        ∀ z : X,⟪U y,z⟫_ℝ-⟪u y,z⟫_ℝ=
          ∑ i,⟪M y i,takeRead i (scaleReads R (read P (pack z 0)))⟫_ℝ := by
  intro E L U u
  let f := raw k b
  obtain ⟨hF,hFP⟩ := raw_jets k hk hkP b
  have hChart : ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm :=
    parallelChart_jets r.pack r.fill (pack_fill r hr) e he (inverse_regular B)
  have hL : L=observedLog μ P ρ r hr e f := by
    funext y
    have hDet := (det_inverse (C:=E.symm) (hChart.2.differentiable (by norm_num))
      (hChart.1.differentiable (by norm_num)) y).1
    have hObs : 0<obs E f y := mul_pos (abs_pos.mpr hDet) (hFP _)
    have hRef : 0<ref μ (ρ^2) D y := by
      change 0<ColdStartV13.HeatEquation.density μ (ρ^2) (y.1+D y.2)*stdDensity y.2
      rw [←heat_eq]
      exact mul_pos (heat_pos μ hρ _) (stdDensity_pos _)
    change Real.log (obs E f y/ref μ (ρ^2) D y)=_
    rw [Real.log_div hObs.ne' hRef.ne']
    unfold observedLog
    rw [V0808GainBookHilbertPoint.reference μ P ρ r hr D hCenter y]
    rfl
  let ref₀ := fun y : S=>rawRef μ (r.pack y)*
    gaussianComplement r ((split r.pack r.fill (pack_fill r hr)) y).2
  have hRef₀ (y : S) : ref₀ y=heat μ 1 y.1*stdDensity y.2 := (actual_ref r hr μ y).symm
  let raw₀ := fun y : S=>Real.log (f y)-Real.log (ref₀ y)
  have hEq : raw₀=rawLog μ f := by funext y; simp only [raw₀,rawLog,hRef₀]
  have hRaw₀ : ContDiff ℝ 2 raw₀ := by
    rw [hEq]
    exact V0808GainBookHilbertPoint.raw_smooth μ k hk hkP b
  have hFamily :=
    VisitStackParallelLag.actual_family B hρ r.pack r.fill (pack_fill r hr)
      (gaussianComplement r) (gaussianComplement_pos r) f hFP hRaw₀
  change Differentiable ℝ (observedLog μ P ρ r hr e f) ∧
    ∃ M : S→ReadIdx n→X, Continuous M ∧ ∀ y,
      Marked μ R P e j (r.pack y) ((fderiv ℝ raw₀ (E.symm y)).comp r.fill) (M y) ∧
      ∀ v, fderiv ℝ (observedLog μ P ρ r hr e f) y v-fderiv ℝ raw₀ (E.symm y) v=
        ∑ i,⟪M y i,takeRead i (scaleReads R (read P (r.pack v)))⟫_ℝ at hFamily
  rw [hEq,←hL] at hFamily
  obtain ⟨_,M,hM,hPay⟩ := hFamily
  refine ⟨M,hM,fun y=>⟨(hPay y).1,?_⟩⟩
  intro z
  have hz := (hPay y).2 ((z:X),(0:A))
  rw [pack_position] at hz
  change ⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ (rawLog μ f) (E.symm y)),z⟫_ℝ=_
  simpa only [dx,toDual_symm_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using hz

end
end ColdStartV13.V0808GainChronologicalPositionMarks
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPositionMarks.actual
#print axioms ColdStartV13.V0808GainChronologicalPositionMarks.actual
