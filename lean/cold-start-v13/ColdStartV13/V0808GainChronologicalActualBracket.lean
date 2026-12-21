import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalBracketCS
import ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw
import ColdStartV13.VisitStackAuxiliaryFixedLengthIsometry

/-! No independent momentum-budget hypothesis in the chronological
anchor bracket: use the original compact OU read and its genuine
normalized Fisher cap for the prescribed old phase. -/
namespace ColdStartV13.V0808GainChronologicalActualBracket
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthRawDraw (fill measurable_fill)
open ColdStartV13.VisitActualNativeMomentumEnergy (rawRead rawRead_meas observedMark)
open ColdStartV13.VisitActualPhaseMomentumL2 (score phase_energy continuous_score)
open ColdStartV13.VisitRankOneGaussian (read_replacement)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) (H : C.H=h+1)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Measurable E) (hI : Measurable E.symm)
    (k : ℝ→Joint X→ℝ)
    (hk : ∀ p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀ z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (F : ℝ→State d (M C.p h)→X) (mF : ∀ p,Measurable (F p))
    {I M₀ : ℝ} (hI₀ : 0≤I) (hM₀ : 0≤M₀) :
    let K := (Data.excess Λ ν).toReal
    let ε := Precision.ε₀ C.A C.k
    let T := M₀+I+Precision.ξ C.A C.k C.κ*K+ε^2
    let b := fun p=>column (H ▸ ζ : Reduction C.p (h+1)) s p
    let Γ := fun p=>observed Λ ζ s p H E
    let Z := fun p=>observedMark (k p) p (b p) E
    let P := fun p=>∫ y,⟪F (max 10 p) y,Z (max 10 p) y⟫_ℝ ∂Γ (max 10 p)
    (∀ p,10≤p→(∫⁻ y,ENNReal.ofReal (‖F p y‖^2) ∂Γ p)≤ENNReal.ofReal (4*ε^4)) →
    AEStronglyMeasurable P (bracketMeasure C.L) →
      Integrable P (bracketMeasure C.L) ∧
        |∫ p,P p ∂bracketMeasure C.L|≤C.a*T := by
  intro K ε T b Γ Z P hF mP
  have hM (p : ℝ) (hp : 10≤p) : Measurable (Z p) := by
    let A := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
    change Measurable (A ∘ score (k p) p ∘ rawRead (b p) ∘ ⇑E.symm)
    exact A.continuous.measurable.comp ((continuous_score (k p) (hk p hp).1
      (hk p hp).2.1 p).measurable.comp ((rawRead_meas (b p)).comp hI))
  have hZ (p : ℝ) (hp : 10≤p) :
      (∫⁻ y,ENNReal.ofReal (‖Z p y‖^2) ∂Γ p)≤ENNReal.ofReal ((3*p)*K) := by
    let β := precisionGain p
    let Q := lift (d:=d) (b p)
    let νobs := momentumObservedLaw Λ β (√(1-β^2))
    let A := ArraySpace (M C.p h) d
    let R := rawRead (b p) ∘ ⇑E.symm
    have hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X :=
      VisitStackAuxiliaryFixedLengthIsometry.actual (d:=d) C.p1
        (H ▸ ζ : Reduction C.p (h+1)) hs hp
    have hR : Measurable R := (rawRead_meas (b p)).comp hI
    have hRaw : observed Λ ζ s p H (id : State d (M C.p h)→State d (M C.p h))=
        (νobs.prod (stdGaussian A)).map (fill Q) :=
      VisitStackAuxiliaryFixedLengthRawDraw.actual Λ C.p1 ζ H hs hp
    have hPush : Γ p=(observed Λ ζ s p H (id : State d (M C.p h)→State d (M C.p h))).map E := by
      change (wide Λ ζ s p).map (⇑E ∘ take H)=((wide Λ ζ s p).map (take H)).map E
      rw [Measure.map_map hE (measurable_take H)]
    have hMap : (Γ p).map R=νobs := by
      rw [hPush,Measure.map_map hR hE,
        show R ∘ ⇑E=rawRead (b p) from funext (fun y=>congrArg (rawRead (b p)) (E.symm_apply_apply y)),
        hRaw,Measure.map_map (rawRead_meas (b p)) (measurable_fill Q)]
      rw [show rawRead (b p) ∘ fill Q=(Prod.fst : (X×X)×A→X×X) from
        funext (fun y=>Prod.ext rfl (read_replacement Q hQ y.1.2 y.2))]
      exact measurePreserving_fst.map_eq
    let G := fun w=>ENNReal.ofReal (‖score (k p) p w‖^2)
    have hG : Measurable G := ((continuous_score (k p) (hk p hp).1 (hk p hp).2.1 p).norm.pow 2).measurable.ennreal_ofReal
    have hEq (y : State d (M C.p h)) : ‖Z p y‖=‖score (k p) p (R y)‖ :=
      (toDual ℝ X).symm.norm_map _
    simp_rw [hEq]
    change (∫⁻ y,G (R y) ∂Γ p)≤_
    rw [←lintegral_map hG hR,hMap]
    have h := phase_energy Λ ν hKL hp (k p) (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2
    have hKexact : ENNReal.ofReal K=Data.excess Λ ν := by
      apply ENNReal.ofReal_toReal
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_mul (by linarith : 0≤3*p),hKexact]
    exact h
  exact V0808GainChronologicalBracketCS.actual C H Λ ζ s E k F mF hI₀
    ENNReal.toReal_nonneg hM₀ hM hF hZ mP

end
end ColdStartV13.V0808GainChronologicalActualBracket
#assert_standard_axioms ColdStartV13.V0808GainChronologicalActualBracket.actual
#print axioms ColdStartV13.V0808GainChronologicalActualBracket.actual
