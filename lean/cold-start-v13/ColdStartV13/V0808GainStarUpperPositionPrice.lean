import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarAv
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.V0808GainEndpointPricedNative
import ColdStartV13.V0808GainOldEntropy
import ColdStartV13.VisitTestedScorePrice
import ColdStartV13.VisitOmegaFTC

/-! Pay the position-cotangent defect of the true finite-precision conditional
upper frame on the original star.  The side normalization is literally its
Haar sideTotal (not a freely chosen density).  No change of clock,
observation law, comparison coefficient, or zero-cost assumption is made. -/
namespace ColdStartV13.V0808GainStarUpperPositionPrice
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitNativeTraceRead (atom peek peek_atom)
open ComparisonPhysicalDraws (readBlock frozenImpulse)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open V0808GainPhysicalSplitMap (split erase)
open V0808GainConditionalHaar.SideMap (side)
open V0808GainConditionalHaar.SideReference (rejoin_side_split)
open V0808GainConditionalHaar.NativeConditional (sideTotal sideTotal_pos)
open V0808GainUpperSideThinMap (fibreMap fibreLinear)
open V0808GainUpperSideThinLog (conditionalLog)
open VisitPositionMixedScore (posScore)
open VisitFiniteGaussianProjection (TameRatio)
open VisitNativeTranslatedReference (ref)
open V0808GainStarPreshearPayoff (pos starCoeff)
open V0808GainEndpointStarMaterial (StarMaterial)
open V0808GainStarAv (payoff tableFactor)
open VisitStackPriceCalculus (Priced)
open VisitStackThirdCalculus (PricedThird)
open V0808CanonicalOldLikelihood (canonical)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open GibbsCurvature
open GaussianConvolution (smoothedPotential)
open HeatTail (heatLaw)
open VisitTerminalAllMarkOmega (budget)
open OuterTableColumns (bracketMeasure)
open ClockSurvivalTablePrice (survivalMeasure)
open VisitLengthDensity (law hi)
open VisitLengthEnds (cutoffConstant)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment length baseLaw)
open ComparisonMomentStep (beforeNoiseLaw)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d g h : ℕ}
local notation "X" => Space d
local notation "S" => State d (M g h)
local notation "A" => ArraySpace (M g h) d

/-- Differentiate the *actual normalized side log*: both the conditional mass
and the Gaussian erased-side factor are constants in this position derivative. -/
theorem position (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (j : Fin (M g h)) (hD : ∀v,D (atom j v).2=0)
    (a : A) (ha : readBlock j a=0) (f : S→ℝ) (hf : TameRatio f 1) (z : X×X) :
    posScore (conditionalLog P r D j a f (sideTotal j a f)) z =
      pos (p:=g) (h:=h) (fun y=>Real.log (f y/ref P r D y)) (fibreMap j a z) := by
  obtain ⟨hF,Cp,Ap,bp,_,_,hCp,hAp,hbp,_,_,hup,hlp,_⟩ := hf
  have hP (y : S) : 0<f y := (mul_pos hAp (Real.exp_pos _)).trans_le (hlp y)
  have hM := sideTotal_pos j a f hF.continuous hP hCp hbp hup
  have hR := VisitTestedScorePrice.reference_ratio P hr D
  let L := fun y=>Real.log (f y/ref P r D y)
  have hRef : ContDiff ℝ 1 (ref P r D) := hR.smooth.of_le (by norm_num)
  have hL : Differentiable ℝ L :=
    ((hF.div hRef (fun y=>(hR.pos y).ne')).log
      (fun y=>(div_pos (hP y) (hR.pos y)).ne')).differentiable_one
  apply congrArg (fun t : X→L[ℝ]ℝ=>(toDual ℝ X).symm t)
  ext u
  have hd := V0808GainUpperSideThinLog.derivative P hr D j hD a ha f hP hM z (u,0) (hL _)
  have he : fibreLinear j (u,0)=(u,(0:A)) := by
    change (u,(atom j (0:X)).2)=(u,(0:A))
    exact congrArg (fun w : S=>(u,w.2)) ((atom j).map_zero)
  rw [he] at hd
  exact hd

/-- The observed upper defect on a sample, with its literal erased-side
marginal in the logarithm and the raw old-law score at that same sample. -/
def charge (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (ζ : Reduction C.p C.H)
    (k : ℝ→Joint X→ℝ) (s p : ℝ) (y : State d (M C.p h)) : ℝ≥0∞ :=
  let j := Fin.last (physicalCount C.p h+size C.p h)
  let u := side (split j y)
  let μ := gibbs (scaledPotential C.U C.a)
  let r := 1-∑i,(c i)^2
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := obs E (raw (k p) b)
  let ℒ := conditionalLog μ r (lift c).adjoint j u.1 f (sideTotal j u.1 f)
  let old := VisitTerminalRoughSelectedFisher.score (k p) (smoothedPotential μ 1)
    (VisitActualNativeMomentumEnergy.rawRead b (E.symm y))
  ENNReal.ofReal (‖posScore ℒ u.2-old‖^2)

/-- No almost-everywhere choice of the upper-side read remains. -/
theorem point (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h))
    (c : Fin (M C.p h)→ℝ) (hm : StarMaterial C H E c)
    (ζ : Reduction C.p C.H) (k : ℝ→Joint X→ℝ) (s p : ℝ)
    (ht : TameRatio (obs E (raw (k p) (column (H ▸ ζ : Reduction C.p (h+1)) s p))) 1)
    (y : State d (M C.p h)) :
    charge C H E c ζ k s p y ≤ payoff C H E c ζ k s p y := by
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  let j := Fin.last (physicalCount C.p h+size C.p h)
  let u := side (split j y)
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let f := obs E (raw (k p) b)
  let r := 1-∑i,(c i)^2
  have hc : c=starCoeff C.p h := hm.choose_spec.2.1
  have hr : 0<r := by
    dsimp only [r]
    rw [hc,V0808GainStarPreshearPayoff.mass]
    norm_num
  have hD (v : X) : (lift (d:=d) c).adjoint (atom j v).2=0 := by
    rw [hc,V0808GainStarPreshearPayoff.adjoint,peek_atom,
      ite_eq_right (VisitStackAuxiliaryFullLabels.not_spare none),smul_zero]
  have ha : readBlock j u.1=0 := by
    change peek j (erase j y)=0
    unfold erase
    rw [map_sub,peek_atom,ite_eq_left rfl,sub_self]
  have hRestore : fibreMap j u.1 u.2=y := rejoin_side_split j y
  have hPos := position (g:=C.p) (h:=h) μ hr (lift c).adjoint j hD u.1 ha f ht u.2
  rw [hRestore] at hPos
  unfold charge payoff
  dsimp only
  rw [hPos]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))

/-- The true normalized upper's position defect is fully paid, on both
the original survival and actual sampled-length laws. StarAv's constants
are unchanged; no finiteness, curvature or comparison hypothesis is
added to the original phase or old law. -/
theorem actual : ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    let h := C.H-1
    ∀ (H : C.H=h+1) (E : State d (M C.p h)≃State d (M C.p h))
      (c : Fin (M C.p h)→ℝ), StarMaterial C H E c →
    ∀ {ξ : ℝ},0<ξ→∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
      (ζ : Reduction C.p C.H) (Ipos : ℝ≥0∞),
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ν := heatLaw (gibbs (scaledPotential C.U C.a)) 1
    let costAt := fun s=>∫⁻p,∫⁻y,charge C H E c ζ k s (max 10 p) y
      ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L
    (∫⁻s,costAt s ∂survivalMeasure d step)≤tableFactor C*ENNReal.ofReal C.a*budget C step Λ ν Ipos ∧
    (∫⁻s,costAt s ∂law d step)≤
      (ENNReal.ofReal (cutoffConstant C.L)*tableFactor C+V0808GainTailNumerics.coeff C)*
      ENNReal.ofReal C.a*budget C step Λ ν Ipos := by
  obtain ⟨Amin,hBoth⟩ := V0808GainStarAv.both
  refine ⟨Amin,?_⟩
  intro d C hA h H E c hm ξ hξ history step ζ Ipos Λ ℓ P k ν costAt
  let μ := gibbs (scaledPotential C.U C.a)
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk))
      C.hsc C.hU.continuous C.x₀ C.hmode))
  have he : PricedThird E ∧ Priced E.symm := by
    obtain ⟨E₀,rfl,_,_,_,hRows⟩ := hm
    exact V0808GainEndpointPricedNative.actual C E₀
      (fun a b z=>⟨(hRows a b z).1,(hRows a b z).2.1,(hRows a b z).2.2.2⟩)
  have hI : ContDiff ℝ 3 E.symm := by
    obtain ⟨E₀,rfl,_,h₁,h₂,_⟩ := hm
    exact (VisitTerminalFullArrayPack.actual E₀ h₁ h₂).2.1
  have hOld := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  have hPay := hBoth C hA H E c hm step Λ
    (V0808GainOldEntropy.actual C.frame h hξ history step μ) k hOld.2 Ipos ζ
  let B := fun s=>∫⁻p,∫⁻y,payoff C H E c ζ k s (max 10 p) y
    ∂observed Λ ζ s (max 10 p) H E ∂bracketMeasure C.L
  have hpoint (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) : costAt s≤B s := by
    apply lintegral_mono
    intro p
    obtain ⟨_,_,hT⟩ := V0808GainNativeHaarOrigin.finite C.frame h hξ history step
      C.p1 ζ H hs (le_max_left 10 p) E he.1.smooth hI he.1.price he.2
    exact lintegral_mono (point C H E c hm ζ k s (max 10 p) hT)
  have hvol : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>⟨hs.1.le,hs.2.le⟩)
  have hsurv : ∀ᵐ s ∂survivalMeasure d step,s∈Icc (0:ℝ) (1/16) :=
    (withDensity_absolutelyContinuous _ _).ae_le hvol
  exact ⟨(lintegral_mono_ae (hsurv.mono hpoint)).trans hPay.1,
         (lintegral_mono_ae ((VisitOmegaFTC.law_ae_mem_support d step).mono hpoint)).trans hPay.2⟩

end
end ColdStartV13.V0808GainStarUpperPositionPrice
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionPrice.position
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionPrice.point
#assert_standard_axioms ColdStartV13.V0808GainStarUpperPositionPrice.actual
#print axioms ColdStartV13.V0808GainStarUpperPositionPrice.actual
