import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalDiagonalJoin
import ColdStartV13.V0808GainB2WholeTableCharge
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.VisitStackOriginalWeightedScore
import ColdStartV13.VisitStackFullSourceLaw

/-! The same paid position-and-lag Book square reads the global
physical radius on the actual support of the chronological chart.
This lets the quantitative high-mark cost use the selected chart,
rather than a padded score with independently chosen radii. -/
namespace ColdStartV13.V0808GainBookPairedPhysicalRead
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (Slots)
open VisitNativeTraceReinsertion (chart)
open VisitNativeChronologicalBridge (label relativeRadius assignedRadius assignedRadius_pos)
open VisitStackScaleConjugacy (Radii)
open VisitStackScaledPath (Program center)
open VisitPhysicalDiagonalMark (scale)
open VisitJointPhaseWhite (Joint)
open VisitNativeArrayBilinear (G)
open VisitActualAngularMixed (Z)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitStackOriginalWeightedScore (dx)
open VisitStackFullSourceLaw (rawLog)
open scoped ContDiff ENNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d
local notation "S" => State d m
local notation "T" => VisitTriangularTrace.Tape X n

theorem actual (π : Measure X) [IsProbabilityMeasure π] {r : ℝ} (hr : 0<r)
    (s : Slots m n) (hs : s.rows.Nodup) (R : Radii n) (P : Program X n)
    (e : T≃T) (D : A→L[ℝ]X)
    (hD : ∀y : S,center P (s.pack y)=y.1+D y.2)
    (pr : Fin m→ℝ) (hPr : ∀i,pr i≠0)
    (hRad : ∀i,pr (label s i)=relativeRadius R i)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀y,0<k y) (b : Fin m→ℝ)
    (E : S≃S) (hC : E=chart s hs e) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (Γ : Measure S) :
    let L := fun y=>Real.log (obs E (raw k b) y/ref π r D y)
    let pos := fun y=>dx (fderiv ℝ L y-fderiv ℝ (rawLog π (raw k b)) (E.symm y))
    let lag := fun y=>G L y-lift b (Z k b E y)
    let Δ := scale (d:=d) (assignedRadius s R) (fun i=>(assignedRadius_pos s R i).ne')
    let Φ := scale (d:=d) pr hPr
    (∫⁻y,ENNReal.ofReal (‖pos y‖^2+‖Φ.symm (lag y)‖^2) ∂Γ)=
      ∫⁻y,ENNReal.ofReal (‖pos y‖^2+‖Δ.symm (lag y)‖^2) ∂Γ := by
  subst E
  intro L pos lag Δ Φ
  apply lintegral_congr
  intro y
  have h := (V0808GainPhysicalDiagonalJoin.actual π hr s hs R P e D hD
    pr hPr hRad k hk hkP b b y hE hI).1
  change Φ.symm (lag y)=Δ.symm (lag y) at h
  rw [h]

end
end ColdStartV13.V0808GainBookPairedPhysicalRead
#assert_standard_axioms ColdStartV13.V0808GainBookPairedPhysicalRead.actual
