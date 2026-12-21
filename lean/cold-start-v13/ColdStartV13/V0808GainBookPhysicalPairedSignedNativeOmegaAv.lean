import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainBookPhysicalPairedSignedMaterial
import ColdStartV13.V0808GainBookIntegrate

/-! Exact original same-Book paired position-defect/array payment.
Change only the terminal readout to keep its nonnegative position
square. Selected rows, clocks, original measured law and tariffs are
identical to the scalar lag proof. -/
namespace ColdStartV13.V0808GainBookPhysicalPairedSignedNativeOmegaAv
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackAuxiliaryFullLabels (N M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitNativeChronologicalBridge (assignedRadius assignedRadius_pos)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitGrid (Cube)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitActualAngularMixed (Z)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitObservedPhaseWhite (momentumObservedLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitNativeArrayBilinear (G)
open ColdStartV13.VisitActualPathHessianPrice (pathRadius)
open ColdStartV13.VisitCoefficientSourceAddresses (grid)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq survival_support)
open ColdStartV13.VisitLengthDensity (law hi)
open ColdStartV13.VisitLengthEnds (cutoffConstant)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
open ColdStartV13.V0808GainPhysicalSlots (fullSlots)
open ColdStartV13.V0808GainGridWideMark (energy)
open ColdStartV13.V0808GainGridRefreshAnchor (zeroTime)
open ColdStartV13.V0808GainGridOptionOmega (poly)
open ColdStartV13.V0808GainBookTrueWordPay (τ)
open ColdStartV13.V0808GainBookTrueBank (S)
open ColdStartV13.V0808GainLiteralLocalBookAddress (LocalMaterial)
open ColdStartV13.V0808GainBookTrueAverage (height)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitStackOriginalWeightedScore (dx)
open scoped ENNReal BigOperators ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
private def paidPrior (C : Data d) : Measure X := gibbs (scaledPotential C.U C.a)

def charge₀ (C : Data d) := ENNReal.ofReal (C.q⁻¹^11)*VisitTerminalAllMarkOmega.charge C.q
def charge₁ (C : Data d) := ENNReal.ofReal (C.q⁻¹^11)*(1+4*ENNReal.ofReal (poly C)*pricePolynomial C.q⁻¹)
def Ωcharge (C : Data d) := charge₀ C+charge₁ C
def Avcharge (C : Data d) := ENNReal.ofReal (cutoffConstant C.L)*Ωcharge C+
  2*V0808GainTailNumerics.coeff C

theorem actual :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (step : ℕ) {t : ℝ},t∈Icc (0:ℝ) (1/2) →
    ∀ (u : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],
      klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H)
      (w : N C.p (C.H-1)) (node : Cube C.p)
      (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
      (c : Fin (M C.p (C.H-1))→ℝ),
    LocalMaterial C (height C) w u (some node) E c →
    let i := root C w
    let a := branch C (height C) w
    let l := List.ofFn a.2
    let hl : l.length<C.H-1 := by
      rw [List.length_ofFn]
      exact w.property.1
    let _s₀ := fullSlots i.val i.property (i.val::l) (Nat.succ_le_of_lt hl)
    let D := (lift (d:=d) c).adjoint
    let ρ := pathRadius (C.w t u (grid C i a node)).d
    ∃ (R : Radii (l.length+1)) (P : Program (Space d) (l.length+1)),
    TaggedEndpoint (depth:=C.H-1) C.frame i.val l R P ∧
    ∀ (k : ℝ→Joint (Space d)→ℝ),
      (∀ p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀ z,0<k p z) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) →
      let V := fun s p=>
        let b := column (height C ▸ ζ : Reduction C.p ((C.H-1)+1)) s p
        let L := fun y=>Real.log (ColdStartV13.VisitChartContinuity.obs E (raw (k p) b) y/ref (paidPrior C) (ρ^2) D y)
        let Δ := scale (d:=d) (physicalRadius C.q) (fun k=>(bounds C.frame k).1.ne')
        ∫⁻ y,ENNReal.ofReal (‖dx (fderiv ℝ L y-fderiv ℝ (rawLog (paidPrior C) (raw (k p) b)) (E.symm y))‖^2+
          ‖Δ.symm (G L y-lift b (Z (k p) b E y))‖^2)∂observed Λ ζ s p (height C) E
      (∫⁻s,∫⁻p,V s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step)≤
        Ωcharge C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos ∧
      (∫⁻s,∫⁻p,V s (max 10 p)∂bracketMeasure C.L ∂law d step)≤
        Avcharge C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
  obtain ⟨A₀,h₀⟩ := V0808GainBookTrueAverage.actual
  obtain ⟨A₁,h₁⟩ := V0808GainBookSignedAverage.actual
  refine ⟨max A₀ A₁,?_⟩
  intro d C hA step t ht u Λ _ ν _ hKL Ipos ζ w node E c hE i a l hl s₀ D ρ
  let cl := V0808GainBookAncestorClock.choice C l
  have hh : C.H-1≤C.k := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
  obtain ⟨R,P,θ,hTag,hθ,hFixed⟩ :=
    V0808GainBookPhysicalPairedSignedMaterial.actual C (height C) hh w ht u node Λ ζ E c hE
  have hτ : τ C i.val∈Icc (0:ℝ) (1/2) := by
    have h := ColdStartV13.QuadratureError.node_mem_unitInterval ((2^C.p)^2) i.val
    exact ⟨by unfold τ; linarith [h.1],by unfold τ; linarith [h.2]⟩
  refine ⟨R,P,hTag,?_⟩
  intro k hk V
  let A := ENNReal.ofReal (C.q⁻¹^11)
  let F₀ := fun s p=>A*S C (height C) cl (τ C i.val) Λ ζ s p
  let F₁ := fun s p=>A*(∫⁻ x,energy C i a Λ ζ (some node) (zeroTime (u i a)) θ 1 s x p∂Λ.fst)
  have hF₀ : Measurable (fun sp : ℝ×ℝ=>F₀ (clipLen sp.1) (max 10 sp.2)) :=
    measurable_const.mul (V0808GainBookTrueAverage.measurable_bank C cl hτ Λ ζ)
  have hW := V0808GainGridOptionEnergyBorel.actual C Λ i a ζ (some node) (zeroTime (u i a)) θ hθ
  have hF₁ : Measurable (fun sp : ℝ×ℝ=>F₁ (clipLen sp.1) (max 10 sp.2)) := by
    have h := hW.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
    exact measurable_const.mul (h.lintegral_prod_right' (ν:=Λ.fst))
  have hv (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (hp : 10≤p) : V s p≤F₀ s p+F₁ s p := by
    obtain ⟨hK,hP,hLaw⟩ := hk p hp
    exact (hFixed hs hp (k p) hK hP hLaw).trans_eq (mul_add _ _ _)
  have ⟨hΩ,hAv⟩ := V0808GainBookIntegrate.two C step V F₀ F₁ hF₀ hF₁ hv
  obtain ⟨hΩ₀,hAv₀⟩ := h₀ d C ((le_max_left _ _).trans hA) cl hτ step Λ ν hKL Ipos ζ
  obtain ⟨hΩ₁,hAv₁⟩ := h₁ C ((le_max_right _ _).trans hA) step ht u Λ ν hKL Ipos ζ i a node (u i a) θ hθ
  have hSupp (f : ℝ→ℝ→ℝ≥0∞) :
      (∫⁻s,∫⁻p,f s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step)=
      (∫⁻s,∫⁻p,f (clipLen s) (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step) := by
    apply lintegral_congr_ae
    filter_upwards [survival_support d step] with s hs
    rw [clip_eq hs]
  change (∫⁻s,∫⁻p,V s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step)≤
    (∫⁻s,∫⁻p,F₀ s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step)+
    (∫⁻s,∫⁻p,F₁ s (max 10 p)∂bracketMeasure C.L ∂survivalMeasure d step) at hΩ
  rw [hSupp F₀,hSupp F₁] at hΩ
  refine ⟨hΩ.trans ((add_le_add hΩ₀ hΩ₁).trans_eq ?_),hAv.trans ((add_le_add hAv₀ hAv₁).trans_eq ?_)⟩
  · unfold Ωcharge charge₀ charge₁ V0808GainBookTrueAverage.qPrice
    ring
  · unfold Avcharge Ωcharge charge₀ charge₁ V0808GainBookTrueAverage.qPrice
    ring

#assert_standard_axioms ColdStartV13.V0808GainBookPhysicalPairedSignedNativeOmegaAv.actual
end
end ColdStartV13.V0808GainBookPhysicalPairedSignedNativeOmegaAv
