import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw
import ColdStartV13.VisitStackAuxiliaryFixedLengthMarks
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle
import ColdStartV13.VisitStackBookAtoms
import ColdStartV13.VisitStackScheduledReference
import ColdStartV13.VisitStackFullSourceLaw
import ColdStartV13.StandardAxiomAudit

namespace ColdStartV13.V0808GainBookLocalEnergy
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ComparisonTableTree (radius_bounds)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide_integral)
open ColdStartV13.VisitTerminalActualUpperLaw (pack equiv)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientLocalEndpoint (energy)
open ColdStartV13.VisitCoefficientLocalNativeLag (Matches logChart)
open ColdStartV13.VisitStackBookSourceSmooth (pair_regular)
open ColdStartV13.VisitStackActualGainLag (pairLog)
open ColdStartV13.VisitStackConditionalReference (heat heat_pos)
open ColdStartV13.VisitStackScheduledReference (heat_eq)
open ColdStartV13.VisitStackFullSourceLaw (rawLog)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential scaled_integrable gibbs_integrable_of_mode gibbs_probability)
open ColdStartV13.VisitLocalLagTableEnergy (gain)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitCoefficientPhysicalPath (localRetained retained)
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open scoped ENNReal ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The unique position adjustment that makes the native raw covector
*globally* the Book's real unit-reference log, prior to restricting to
the physical root and pair slots. -/
theorem thermal_log (μ : Measure X) [IsProbabilityMeasure μ]
    {m : ℕ} (k : Joint X→ℝ) (b : Fin m→ℝ) :
    let J := fun x : X=>-Real.log (heat μ 1 x)
    ContDiff ℝ 2 J ∧ rawLog μ (raw k b)=rel J k b := by
  intro J
  have hQ : ContDiff ℝ 2 (fun x : X=>heat μ 1 x) := by
    simp_rw [heat_eq,one_pow]
    exact (ColdStartV13.HeatEquation.gaussian_density_contDiff_pos μ (zero_lt_one : (0:ℝ)<1)).1
  refine ⟨(hQ.log (fun x=>(heat_pos μ (by norm_num) x).ne')).neg,?_⟩
  funext y
  unfold rawLog rel
  rw [Real.log_mul (heat_pos μ (by norm_num) y.1).ne' (stdDensity_pos y.2).ne']
  dsimp only [J]
  ring

/-- Literal pull of the coefficient-one local lag under the wide-to-chart
push on the entire actual survival-length range, including lengths not
realizable as a sampled midpoint. -/
theorem local_energy (C : Data d) (H : C.H=h+1) (hh : h≤C.k)
    (w : N C.p h) (u : C.ClockChoice) (term : Bool) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (hF : ContDiff ℝ 3 (fun y : X×B=>θ y.1 y.2))
    (hIθ : ContDiff ℝ 3 (fun y : X×B=>(θ y.1).symm y.2))
    (hg : (gain term C.q)^2+(0:ℝ)^2<1)
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E) (hI : Continuous E.symm)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀v,0<k v)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k) :
    let i := root C w
    let a := branch C H w
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    Matches C hr.1 hr.2 term (u i a) θ →
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let W := VisitStackAuxiliaryBPActualRowView.localView C w g₁ g₂ E θ term (rel J k b)
    (∫⁻ v,ENNReal.ofReal (‖W (pack v)‖^2) ∂observed Λ ζ s p H E)=
      ∫⁻ x,energy C u i a term .lag Λ ζ 1 s x p ∂Λ.fst := by
  intro i a hr hθ b W
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ :=
    gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
        C.hsc C.hU.continuous C.x₀ C.hmode))
  have rPos : 0<ColdStartV13.ComparisonTableTree.radius C.q w.val.2.1
      (ColdStartV13.VisitLocalActualRayEnvelope.rayPath w.val) :=
    (radius_bounds C.frame.q_pos C.frame.q_ceil w.val.2.1
      (ColdStartV13.VisitLocalActualRayEnvelope.rayPath w.val)).1
  obtain ⟨hLog,hDom⟩ := pair_regular μ rPos hg θ hF hIθ
  have hW : Continuous W :=
    VisitStackAuxiliaryBPRowViewContinuity.actual C w g₁ g₂ E hI θ term (rel J k b)
      (VisitStackAuxiliaryBPActualLocalContinuous.raw J hJ k hk hkP b)
      (VisitStackAuxiliaryBPRawTriple.actual C hh w g₁ g₂).continuous
      (hF.of_le (by norm_num)) hDom hLog
  let G := fun v : State d (M C.p h)=>ENNReal.ofReal (‖W (pack v)‖^2)
  have hG : Measurable G := ((hW.comp (equiv d _).continuous).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ v,G v ∂observed Λ ζ s p H E)=_
  rw [wide_integral Λ ζ s p H E hE.measurable G hG]
  have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext j
    simp only [localRetained,one_mul,ite_self]
  simp only [energy,energyAt,he]
  have hm := VisitStackAuxiliaryFixedLengthLocalMark.actual C H w u term Λ J (hJ.of_le (by norm_num))
    ζ hs hp g₁ g₂ θ E k hk hkP hLaw hθ
  apply lintegral_congr_ae
  filter_upwards [hm] with x hx
  exact lintegral_congr (fun y=>congrArg ENNReal.ofReal (hx y))

#assert_standard_axioms ColdStartV13.V0808GainBookLocalEnergy.thermal_log
#assert_standard_axioms ColdStartV13.V0808GainBookLocalEnergy.local_energy
end
end ColdStartV13.V0808GainBookLocalEnergy
