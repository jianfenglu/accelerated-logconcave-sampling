import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalPositionSum
import ColdStartV13.V0808GainLiteralRootBook

/-! Literal single-clock root comparison, using the existing original
RootMaterial and its own physical reference. It supplies exactly the
same direct root mark that the enclosing chronological proof extracts. -/
namespace ColdStartV13.V0808GainChronologicalRootOnly
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackScaledPath (Program center)
open ColdStartV13.VisitStackPaidLagPacking (root_test)
open ColdStartV13.VisitStackScaledReadRows (ReadIdx takeRead)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackFullSourceLaw (fitted rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open ColdStartV13.VisitNativeTraceRead (Slots peek pack_fill)
open ColdStartV13.VisitTraceExtension (read_replace)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.V0806NativeMarkedTape (Direct)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.GibbsCurvature
open scoped BigOperators ContDiff RealInnerProductSpace
noncomputable section

variable {d h : ℕ}
local notation "X" => Space d

theorem actual (C : Data d) {τ : ℝ}
    (E : State d (M C.p h)≃State d (M C.p h)) (a : Fin (M C.p h)→ℝ) (hE : RootMaterial C E a τ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀ z,0<k z) (b : Fin (M C.p h)→ℝ) :
    let L := fun y=>Real.log (obs E (raw k b) y/ref (gibbs (scaledPotential C.U C.a)) (1-τ^2) (lift a).adjoint y)
    let F := rawLog (gibbs (scaledPotential C.U C.a)) (raw k b)
    let root := slot (p:=C.p) (h:=h) none
    ∃ K : State d (M C.p h)→Bool→X,Continuous K ∧
      (∀ y,
        Direct (gibbs (scaledPotential C.U C.a)) .root
          (.root τ (fun z=>z.2-∑ j,ColdStartV13.VisitRootMomentumInverse.primitiveWeight C.p C.p1 (2*τ) j •
            C.frame.force (ColdStartV13.ComparisonTableTree.rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)))
          (y.1,peek root y)
          ((fderiv ℝ F y).comp ((Slots.root root).fill (d:=d))) (K (E y))) ∧
      ∀ (y : State d (M C.p h)) (z : X),
        ⟪dx (fderiv ℝ L y),z⟫_ℝ-⟪dx (fderiv ℝ F (E.symm y)),z⟫_ℝ=⟪K y false,z⟫_ℝ := by
  intro L F root
  let s : Slots (M C.p h) 0 := .root root
  let hs : s.rows.Nodup := List.nodup_singleton _
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  obtain ⟨f,e,hEq,hWeight,he,ht,hF,hCenter,hBook⟩ := hE
  obtain ⟨j,hBook⟩ := hBook μ
  have hEeq : E=fitted s hs e := hEq
  have hρ₀ : 0<1-τ^2 := by
    nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hρ : 0<Real.sqrt (1-τ^2) := Real.sqrt_pos.mpr hρ₀
  have hChart (y : Tape X 0) : e y=ColdStartV13.VisitStackScaledPath.chart (.root τ f) y := by
    cases hBook with
    | root _ _ _ _ h _ _ =>
      exact Prod.ext rfl (h y)
  obtain ⟨K,hK,hFields⟩ := V0808GainChronologicalPositionMarks.actual hBook hρ he
    s hs (lift a).adjoint hCenter k hk hkP b
  refine ⟨K,hK,?_,?_⟩
  · intro y
    have h := V0806NativeMarkedTape.direct (hFields (E y)).1 hChart
    have he' : s.pack (E y)=e (s.pack y) := by
      rw [hEeq]
      exact read_replace s.pack s.fill (pack_fill s hs) e y
    rw [←hEeq,E.symm_apply_apply,he',e.symm_apply_apply] at h
    change Direct μ .root (.root τ f) (y.1,peek root y)
      ((fderiv ℝ F y).comp s.fill) (K (E y)) at h
    rwa [funext hF] at h
  · intro y z
    have h := (hFields y).2 z
    have hSplit := V0808GainChronologicalPositionSum.exact_split (.root : Radii 0) (.root τ f) (K y) z
    rw [hSplit] at h
    simpa only [←hEeq,Real.sq_sqrt hρ₀.le,L,F,
      V0808GainChronologicalRootMark.rootMark,V0808GainChronologicalPositionSum.localSum,
      inner_zero_left,add_zero] using h

end
end ColdStartV13.V0808GainChronologicalRootOnly
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRootOnly.actual
#print axioms ColdStartV13.V0808GainChronologicalRootOnly.actual
