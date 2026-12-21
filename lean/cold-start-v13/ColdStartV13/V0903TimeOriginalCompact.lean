import ColdStartV13.V0903TimePhysicalKL
import ColdStartV13.V0903TimeCompactDerivative

namespace ColdStartV13.V0903TimeOriginalCompact
open Filter Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTerminalPaddedFrame (act ncol)
open ColdStartV13.VisitTerminalFrozenSide (side slot)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw)
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.V0903OUFibre (observe)
open ColdStartV13.V0903TimeTwoNoise (shear)
open ColdStartV13.V0903TimeOriginalFamily (fill)
open ColdStartV13.V0903TimeWindow (window)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open V0903TimePhysicalKL (moved kept flux integrand)
open scoped ENNReal Topology
noncomputable section
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Tape" => (S×X)×X
local notation "Full" => (X×X)×X
local notation "Bank" => ArraySpace (m+1) d
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- Compact-time continuity and integrability for the actual two-projection entropy difference on the entire closed interval, including the unsampled upper tip. -/
theorem actual (D : Data d) :
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let m := physicalCount D.p h+Wn D.p h
    let i : Fin m := ⟨0,by
      change 0<physicalCount D.p h+Wn D.p h
      have : 0<physicalCount D.p h := Nat.zero_lt_succ _;omega⟩
    ∃ C : State d (M D.p h)≃State d (M D.p h),
    (∃ E : VisitTerminalAllNodeTape.B D.p h d≃VisitTerminalAllNodeTape.B D.p h d,C=VisitTerminalFullArrayPack.native E) ∧
    (∀g₁ g₂ x,let z := VisitTerminalRealizeInput.draw g₁ g₂ (VisitTerminalFullArrayPack.pack D.p h d x)
      (C x).1=VisitContinuousReadoutGrowth.rootReadout D.frame g₁ g₂ 1 z ∧
      (C x).1=x.1+(1/2:ℝ) • VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot none) (C x) ∧
      ∀w:VisitTerminalAllNodeTape.N D.p h,
        (VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inl w))) (C x),
          VisitNativeTraceRead.peek (VisitStackAuxiliaryFullLabels.slot (some (.inr w))) (C x))=
        VisitLocalActualRayEnvelope.actualLocalReadout D.frame g₁ g₂ w.val VisitTerminalAllVisitChart.zeroGain z) ∧
    (ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧ (∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y) ∧
      ∀y w,C (y+VisitNativeTraceRead.atom (Fin.last m) w)=C y+VisitNativeTraceRead.atom (Fin.last m) w) ∧
    ∀(hist:ℕ→ℝ×ℝ)(step:ℕ)(ζ:Reduction D.p (h+1)),
      let P := phaseLaw D.frame h ξ hist (step+1)
      let η := physicalCoeffs ζ
      let c := fun t=>spareCompletion (η t)
      let μ := fun t=>(fill P (c t)).map C
      let prior₀ := gibbs (scaledPotential D.U D.a)
      let γ := stdGaussian X
      let r := sqrt (1-(1/2:ℝ)^2)
      let Q := ((heatLaw prior₀ (r^2)).prod γ).prod γ
      let R := (heatLaw prior₀ 1).prod γ
      ∀β:ℝ,β^2<1 →
        let J := fun t=>(klDiv (moved μ η i β t) Q).toReal
        let K := fun t=>(klDiv (kept μ η i β t) R).toReal
        ContinuousOn (J-K) (Set.Icc (1/32:ℝ) (1/16)) ∧
          IntervalIntegrable (deriv (J-K)) volume (1/32) (1/16) := by
  intro h ξ m i
  obtain ⟨C,hC,rows,reg,all⟩:=V0903TimePhysicalKL.original D
  refine ⟨C,hC,rows,reg,?_⟩
  intro hist step ζ P η c μ prior₀ γ r Q R β hβ J K
  obtain ⟨k,_,_,ht⟩:=all hist step ζ
  let f:=fun t=>obs C (raw k (c t))
  let N:=((volume : Measure X).prod (volume : Measure X)).prod (volume : Measure X)
  let V:=(volume : Measure X).prod (volume : Measure X)
  let g:=pairDensity (E:=X) (pairDensity (E:=X) (density prior₀ (r^2)))
  let q:=pairDensity (E:=X) (density prior₀ 1)
  let R₀:=fun t=>flux N volume V0903TimePhysicalDrop.keep.symm (integrand f η i β 1 0) g t -
    flux V (vol d (m+1)) V0903TimePhysicalDrop.projected.symm
      (integrand f η i β (1/2) (fst ℝ X (ArraySpace (m+1) d))) q t
  apply V0903TimeCompactDerivative.integrable (J-K) R₀ (by norm_num)
  · intro t ht₁
    exact ((ht t ht₁).2.2.2.2.2 β hβ).2.2.1
  · intro t ht₁
    obtain ⟨M,_,hm⟩:=((ht t ht₁).2.2.2.2.2 β hβ).2.2.2.1
    exact ⟨M,hm⟩
end
end ColdStartV13.V0903TimeOriginalCompact
#assert_standard_axioms ColdStartV13.V0903TimeOriginalCompact.actual
