import ColdStartV13.V0806NativeRealizedArray
import ColdStartV13.V0806InitialAggregate
import ColdStartV13.V0806FullTreeEstimate
import ColdStartV13.V0806NativeFullStack
import ColdStartV13.V0806FixedFourthRoutes
import ColdStartV13.VisitTerminalNativeAllDensityJets
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood

/-! The manuscript's array estimate on every permitted trajectory. The physical
chart is fixed once per trajectory, before the realized previous history; its
positive likelihood is fixed once per history and is used for every retained
column, every admissible test vector, the sharp survival bill and shifted cap.
No density, finite KL, chart agreement or price hypothesis is imposed. -/
namespace ColdStartV13.V0806NativeEstimate
open Set ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitController (rootIndices)

/-- Every chart used by the manuscript; the signed terminal is not replaced
by an unsigned output, and continuous initial time includes zero. -/
inductive Path {d : ℕ} (C : Data d) (h : ℕ) where
  | fullTree
  | initial (t : ℝ) (ht : t∈Icc (0:ℝ) (1/2))
  | physical (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
      (hl : l.length+1≤h) (term : Bool) (u₀ : Icc (0:ℝ) 1)
  | auxiliary (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
      (hl : l.length+1≤h) (k₀ : Option (Cube C.p)) (u₀ : Icc (0:ℝ) 1)


noncomputable section
open Set NNReal
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitAncestralStack ColdStartV13.VisitLocalActualRayEnvelope
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTriangularTrace
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill peek)
open ColdStartV13.VisitTerminalAllNodeTape (B N source)
open ColdStartV13.VisitTerminalFullArrayPack (native pack fill right_inv)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open scoped ContDiff NNReal
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

set_option maxHeartbeats 900000 in
theorem fullTreeRegular (D : Data d) (_H : D.H=h+1) (E : S D≃S D)
    (hNative : ∃ e : B D.p h d≃B D.p h d, E=native e)
    (hRows : ∀ a b x, let z := draw a b (pack D.p h d x)
      (E x).1=rootReadout D.frame a b 1 z ∧
      (E x).1=x.1+(1/2:ℝ) • peek (slot none) (E x) ∧
      ∀ w : N D.p h, (peek (slot (some (.inl w))) (E x),peek (slot (some (.inr w))) (E x))=
        actualLocalReadout D.frame a b w.val zeroGain z) : V0806ChronologicalRegularity.Regular E := by
  have hA : 90≤D.A := by have := D.hA; omega
  have hH : D.H≤D.k := Nat.div_le_self _ _
  obtain ⟨J,_,_,_,_,hRead⟩ := VisitTerminalSharpShear.actual hA D.k16 rfl D.cut D.hk D.hsc D.hU
    D.hlip D.x₀ D.hmode h (by omega)
  have eq : E=native J := V0806FixedFourthRoutes.fullTreeLiteral D E hNative hRows J
    (fun a b z=>⟨(hRead a b z).1,(hRead a b z).2.2.1,(hRead a b z).2.2.2⟩)
  rw [eq]
  intro n
  have hJ := VisitTerminalAllNodeFiniteJets.same_bank hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip
    D.x₀ D.hmode h n J (fun a b z=>⟨(hRead a b z).2.2.1,(hRead a b z).2.1,(hRead a b z).2.2.2⟩)
  exact VisitTerminalNativeAllDensityJets.ambient J hJ.1 hJ.2
end

noncomputable section
open Set MeasureTheory ProbabilityTheory Module WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitPostChartFourthTransport (fourth price)
open ColdStartV13.VisitPostChartPhysicalRaw (rawCap)
open ColdStartV13.VisitPostChartObservedPhase (phaseCap)
open ColdStartV13.VisitPostChartWhitening (diagCap cap_pos)
open ColdStartV13.VisitActualSourceScoreFourth (scalarGaussianFourth)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal ContDiff
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)

def FixedRegular (C : Data d) (H : C.H=h+1) (E : S C≃S C) : Prop :=
  ∀ (hist : ℕ→ℝ×ℝ) (j : ℕ),
    let Λ := phaseLaw C.frame h (Precision.ξ C.A C.k C.κ) hist j
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h (Precision.ξ C.A C.k C.κ) hist j).1
    ∀ (ζ : Reduction C.p C.H) {s p : ℝ}, s∈Icc (0:ℝ) (1/16) → 10≤p →
      ∀ (k : Joint X→ℝ), ContDiff ℝ 2 k → (∀z,0<k z) →
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k →
        let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
        let g := obs E (raw k b)
        observed Λ ζ s p H E=densityLaw (vol d (M C.p h)) g ∧
          (∀z,0<g z) ∧ ContDiff ℝ ω g ∧ VisitFiniteGaussianProjection.TameRatio g 1 ∧
          (∀n,∃K≥1,∀z,‖iteratedFDeriv ℝ n g z‖≤K*(1+‖z‖)^((n+1)*n)*g z) ∧
          V0806RetainedGaussianTails.Retained (observed Λ ζ s p H E) volume g (fun n=>(n+1)*n)

end

noncomputable section
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.GibbsCurvature
open scoped ENNReal ContDiff BigOperators
variable {d h : ℕ}
local notation "X" => Space d

def InitialStack (D : Data d) (height : D.H=h+1) (t : ℝ) (E : State d (M D.p h)≃State d (M D.p h)) : Prop :=
    let r : Slots (M D.p h) 0 := .root (slot none)
    V0806ChronologicalFirst.First D r .root E ∧
      ∀ (choice : D.ClockChoice) (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
        (b₀ : Fin (M D.p h)→ℝ) {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
        let raw := take height (x,y)
        let C := E
        let W := fun a : X=>dArray C (C.symm (a,(C raw).2)) (lift b₀ z)-lift b₀ z
        let s := assignedRadius r .root
        let hs := fun j=>(assignedRadius_pos r .root j).ne'
        let S := weighted t (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x j y z))
        ENNReal.ofReal (‖dArray C raw (lift b₀ z)-lift b₀ z‖^2+
          hsSq basis (fderiv ℝ (fun a=>scale s hs (W a)) x)) ≤
          ENNReal.ofReal (2*commonPrice D.q D.a*(∑j,(b₀ j)^2))*S
set_option maxHeartbeats 900000 in
theorem initialStack (D : Data d) (height : D.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : State d (M D.p h)≃State d (M D.p h))
    (he : ∀y,E y=VisitLiteralTimeVelocity.chartT D.frame D.p1 (lift (VisitSparePhysical.basis (slot none))) (t,y)) :
    InitialStack D height t E := by
  let r : Slots (M D.p h) 0 := .root (slot none)
  let hr : r.rows.Nodup := List.nodup_singleton _
  obtain ⟨_,e,_,_,_,_,hReal,_,hFirst,hPrice⟩ := V0806ContinuousRootStack.actual D height ht
  have eq : fitted r hr e=E := Equiv.ext (fun y=>(hReal y).trans (he y).symm)
  rw [←eq]
  exact ⟨hFirst,hPrice⟩
end
noncomputable section
open Set MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead (Slots pack_fill)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (markRow readMark)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement cost measurable_cost)
open ColdStartV13.VisitStackHstarNumerics (commonPrice)
open ColdStartV13.VisitSparePhysical (basis basis_unit precisionGain)
open ColdStartV13.VisitLiteralTimeVelocity (chartT)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.ComparisonPhysicalDraws (Input comparisonZ)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitCoefficientWeightedTable (weighted billRows)
open ColdStartV13.VisitTerminalOriginalArrayOmegaMerge (row)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitTerminalAllMarkOmega (budget charge)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.V0806ArrayExtras (wCost rest)
open scoped ENNReal BigOperators ContDiff

def InitialSpec {d h : ℕ} (C : Data d) (height : C.H=h+1) (K : ℕ) (t : ℝ) : Prop :=
    let r : Slots (M C.p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∃e : Tape (Space d) 0≃Tape (Space d) 0,
      let E := fitted r hr e
      (∀a b (z : Input C.p (h+1) d),rootReadout C.frame a b (2*t) z=
        z.1.1+t • (e (z.1.1,comparisonZ a b z)).2) ∧
      (∀y,E y=chartT C.frame C.p1 (lift (basis (slot none))) (t,y)) ∧
      InitialStack C height t E ∧ V0806FixedFourth.Paid C height E K ∧ FixedRegular C height E ∧ V0806InitialAggregate.Transpose C E ∧ V0806ChronologicalRegularity.Regular E ∧ V0806ChronologicalRegularity.Densities C E ∧
      (∃K : ℕ,V0806InitialDensityFourth.Paid C E K) ∧
      ∀(history : ℕ→ℝ×ℝ) (j step : ℕ),
      let ξ := Precision.ξ C.A C.k C.κ
      let Λ := ScheduledComparisonLaw.phaseLaw C.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment C.frame h ξ history j).1
      let ν := HeatTail.heatLaw (GibbsCurvature.gibbs (GibbsCurvature.scaledPotential C.U C.a)) 1
      ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) ∧
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H),
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let F := V0806InitialObservedScore.slice C height t Λ E k ζ
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p → observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p))) ∧
        F s p=∫⁻x,VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ s x p ∂Λ.fst) ∧
      ∀(u : C.ClockChoice) (T : Finset (N C.p h)) (flag : N C.p h→Bool) (v : ℝ→ℝ→Fin (M C.p h)→ℝ),
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
      let G := rest C height E Λ ζ k v t u T flag
      (∫⁻s,∫⁻p,F s (max 10 p)+G s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (2*charge C.q+V0806ArrayExtras.wTariff C.q⁻¹*Data.pricePolynomial C.q⁻¹)*
        ENNReal.ofReal C.a*budget C step Λ ν I ∧
      ∀{s p : ℝ},s∈Icc (0:ℝ) (1/16)→10≤p→p≤endPoint C.L+6→
        F s p+G s p≤(2*ENNReal.ofReal (C.q⁻¹^567)+ENNReal.ofReal (C.q⁻¹^96))*(1+Kex Λ ν)
end

noncomputable section
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.V0806BookSchedule (clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped BigOperators ENNReal ContDiff


open ColdStartV13.VisitCoefficientLocalPiolaChart (times u01)
open ColdStartV13.VisitFreshLiteralPair (correction)
open ColdStartV13.VisitLocalLagTableEnergy (gain)


def PhysicalSpec {d h : ℕ} (C : Data d) (height : C.H=h+1) (K : ℕ)
    (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
    (hl : l.length+1≤h) (term : Bool) (u₀ : Icc (0:ℝ) 1) : Prop :=
    let u := times term u₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (gain term C.q) 0
    let μ := gibbs (scaledPotential C.U C.a)
    ∃(R : Radii (l.length+1)) (P : Program (Space d) (l.length+1))
      (e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      V0806ScoreSelector.Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧ V0806FixedFourth.Paid C height E K ∧ FixedRegular C height E ∧
      ∀(history : ℕ→ℝ×ℝ) (j step : ℕ),
      let ξ := Precision.ξ C.A C.k C.κ
      let Λ := ScheduledComparisonLaw.phaseLaw C.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment C.frame h ξ history j).1
      let ν := HeatTail.heatLaw μ 1
      ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) ∧
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (_a _b : ℝ),
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let N := fun s p=>V0806ObservedNativePath.rawCharge μ R P ρ S hs e Λ (precisionGain p) (c s p) (k p)
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→ observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p)))) ∧
      (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (ENNReal.ofReal (C.q⁻¹^12)*charge C.q)*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤ENNReal.ofReal (C.q⁻¹^579)*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N ((ENNReal.ofReal (C.q⁻¹^12)*charge C.q)) (ENNReal.ofReal (C.q⁻¹^579))
end

noncomputable section
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack ColdStartV13.VisitGrid
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitController
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup atNode)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.V0806BookSchedule (clock)
open ColdStartV13.V0806BookOutputRows (rows)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open ColdStartV13.VisitStackAuxiliaryBPActualRootView (rootView)
open ColdStartV13.VisitTerminalActualUpperLaw (pack)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.GaussianObservationTwo (noiseScale)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitShift (endpoint)
open ColdStartV13.V0806BookScore (factor observedScore)
open ColdStartV13.VisitStackAuxiliaryBareGridPoint (pairTimes pairG₁ pairG₂ pair_disk)
open ColdStartV13.VisitStackAuxiliaryRefreshRow (zeroTime native_gains)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed wide take measurable_take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitCoefficientNativeOmegaTonelli (clipLen clip_eq)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open scoped BigOperators ENNReal ContDiff



def AuxiliarySpec {d h : ℕ} (C : Data d) (height : C.H=h+1) (K : ℕ)
    (i j : Clock C.p) (hi : i∈rootIndices C.p) (l : List (Clock C.p))
    (hl : l.length+1≤h) (k₀ : Option (Cube C.p)) (u₀ : Icc (0:ℝ) 1) : Prop :=
    let u := pairTimes (zeroTime u₀) k₀
    let w := atNode i hi l (by omega)
    let r := radius C.q i l
    let S := fullSlots i hi (j::l) hl
    let hs := rows_nodup i hi (j::l) hl
    let ρ := r*noiseScale (pairG₁ C.q k₀) (pairG₂ C.q C.L k₀)
    let μ := gibbs (scaledPotential C.U C.a)
    ∃(R : Radii (l.length+1)) (P : Program (Space d) (l.length+1))
      (e : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
      let E := fitted S hs e
      (∀a b (z : Input C.p (h+1) d),e (rawTrace a b i z l,actualW w.val z,actualG a b w.val z)=
        (obsTrace C.frame C.p1 a b i z l (Nat.le_of_succ_le hl),actualLocalReadout C.frame a b w.val u z)) ∧
      V0806ScoreSelector.Pinned C h i l u R P e ∧ V0806SignedPathOmega.PathBounds C height E ∧
      V0806SignedChronologicalStack.Geometry C height i j hi l hl R E ∧ V0806FixedFourth.Paid C height E K ∧ FixedRegular C height E ∧
      ∀(history : ℕ→ℝ×ℝ) (j step : ℕ),
      let ξ := Precision.ξ C.A C.k C.κ
      let Λ := ScheduledComparisonLaw.phaseLaw C.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (ScheduledComparisonLaw.phaseLaw_hasMoment C.frame h ξ history j).1
      let ν := HeatTail.heatLaw μ 1
      ∃ k : ℝ→Joint (Space d)→ℝ,
      (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀x,0<k p x) ∧
        (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
          (WithLp.toLp 2)=densityLaw (stdGaussian (Joint (Space d))) (k p)) ∧
      ∀(I : ℝ≥0∞) (ζ : Reduction C.p C.H) (_a _b : ℝ),
      let c := fun s p=>column (height ▸ ζ : Reduction C.p (h+1)) s p
      let N := fun s p=>V0806ObservedNativePath.rawCharge μ R P ρ S hs e Λ (precisionGain p) (c s p) (k p)
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→ observed Λ ζ s p height E=
        densityLaw (vol d (M C.p h)) (obs E (raw (k p) (c s p)))) ∧
      (∫⁻s,∫⁻p,N s (max 10 p) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        V0806BookSharpCaps.sharp C.q⁻¹*ENNReal.ofReal C.a*budget C step Λ ν I ∧
      (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
        N s p≤V0806BookSharpCaps.rough C.q⁻¹*(1+Kex Λ ν)) ∧
      V0806ArrayExtras.Combined C height E step Λ ν I ζ k N (V0806BookSharpCaps.sharp C.q⁻¹) (V0806BookSharpCaps.rough C.q⁻¹)
end

noncomputable section
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B N level)
open ColdStartV13.VisitTerminalAllLayers (full)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitTriangularTrace (extend)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitLocalActualRayEnvelope (actualLocalReadout)
open ColdStartV13.VisitTerminalAllVisitChart (zeroGain)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackAuxiliaryBPDeckFits (oneClock)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.GibbsCurvature
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (isProbabilityMeasure_heatLaw)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.VisitStackAuxiliaryBPZeroPairRatio (heat_reference)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthWholeArrayOmega (measureCost)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitTerminalAllMarkOmega (charge budget)
open ColdStartV13.VisitTerminalNativeTail (Kex)
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt)
open ColdStartV13.VisitStackAuxiliaryFullLabels (paths)
open ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitController
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open scoped ENNReal ContDiff BigOperators

def FullTreeSpec {d : ℕ} (D : Data d) (Bcap K : ℕ) : Prop :=
    let X := Space d
    let h := D.H-1
    let ξ := Precision.ξ D.A D.k D.κ
    let μ := gibbs (scaledPotential D.U D.a)
    let ν := heatLaw μ 1
    let J₀ := smoothedPotential μ 1
    let J₁ := smoothedPotential μ (Real.sqrt (1-(1/2:ℝ)^2))
    let T := State d (M D.p h)
    ∃ (H : D.H=h+1) (Cpost : T≃T) (E₀ : B D.p h d≃B D.p h d),
      Cpost=native (E₀.trans (shearPack (1/2))) ∧
      ContDiff ℝ 3 Cpost ∧ ContDiff ℝ 3 Cpost.symm ∧
      ContDiff ℝ 3 (native E₀) ∧ ContDiff ℝ 3 (native E₀).symm ∧
      (∀(g₁ g₂ : ℝ) (x : T),let z:=draw g₁ g₂ (pack D.p h d x)
        (Cpost x).1=rootReadout D.frame g₁ g₂ 1 z ∧
        (Cpost x).1=x.1+(1/2:ℝ) • peek (slot none) (Cpost x) ∧
        ∀w : N D.p h,
          (peek (slot (some (.inl w))) (Cpost x),peek (slot (some (.inr w))) (Cpost x))=
            actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) ∧
      V0806NativeFullStack.Geometry D H E₀ ∧ V0806FullTreeEstimate.Old D h ξ Cpost Bcap ∧ V0806FixedFourth.Paid D H Cpost K ∧ FixedRegular D H Cpost ∧
      ∀ (history : ℕ→ℝ×ℝ) (j step : ℕ),
      let Λ := phaseLaw D.frame h ξ history j
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ history j).1
      ∃ k : ℝ→Joint X→ℝ,
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) ∧
        ∀ (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H) (v : ℝ→ℝ→Fin (M D.p h)→ℝ),
          (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
          let C₀ := native E₀
          let r := physicalRadius D.q (p:=D.p) (h:=h)
          let hr := fun i=>(bounds D.frame i).1.ne'
          let R := scale (d:=d) r hr
          let b := fun s p=>column (H ▸ ζ : Reduction D.p (h+1)) s p
          let L := fun s p=>
            let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ (k p) (b s p)
            let g := obs (native (E₀.trans (shearPack (1/2)))) (raw (k p) (b s p))
            let F := (VisitStackAuxiliaryBPAmbientScore.rel g J₁) ∘ shearAmbient (p:=D.p) (h:=h) (1/2)
            VisitStackOriginalWeightedPayoffMeasurable.cost R
              (fun y=>fderiv ℝ F y-fderiv ℝ f (C₀.symm y))
          let W := fun s p=>VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ (v s p) (b s p) (k p) p
          (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p → observed Λ ζ s p H Cpost=
            densityLaw (vol d (M D.p h)) (obs Cpost (raw (k p) (b s p)))) ∧
          ((∫⁻ s,∫⁻ p,measureCost D H (1/2) (oneClock D) Λ ζ C₀ s (max 10 p) (L s (max 10 p)) (W s (max 10 p))
             ∂bracketMeasure D.L ∂survivalMeasure d step)≤
            ((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
              ENNReal.ofReal D.a*budget D step Λ ν Ipos) ∧
          (∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc 10 (endPoint D.L+6),
            measureCost D H (1/2) (oneClock D) Λ ζ C₀ s p (L s p) (W s p)≤
              ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν))
end

/-- Native chart, original conditional score differences, observed Haar density,
fourth moments, matrix errors and weighted error bill for the indicated path. -/
noncomputable def Estimate {d h : ℕ} (C : Data d) (height : C.H=h+1) (Bcap K : ℕ) : Path C h → Prop
  | .fullTree => FullTreeSpec C Bcap K
  | .initial t _ => InitialSpec C height K t
  | .physical i j hi l hl flag u => PhysicalSpec C height K i j hi l hl flag u
  | .auxiliary i j hi l hl k u => AuxiliarySpec C height K i j hi l hl k u

open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw

set_option maxHeartbeats 1600000 in
/-- Eq. (array-est) with its shifted crude bound, simultaneously for the four
original chart families, with one universal precision threshold. -/
theorem assemble (hRegular : ∀ {d h : ℕ} (C : Data d) (H : C.H=h+1)
    (E : VisitNativeAncestralDensity.State d (VisitStackAuxiliaryFullLabels.M C.p h)≃
      VisitNativeAncestralDensity.State d (VisitStackAuxiliaryFullLabels.M C.p h)),
    V0806ChronologicalRegularity.Regular E → FixedRegular C H E) : ∃ Amin Bcap K : ℕ,∀{d : ℕ} (C : Data d),Amin≤C.A→
    let h := C.H-1
    ∀(height : C.H=h+1) (route : Path C h), Estimate C height Bcap K route := by
  obtain ⟨A,hA⟩ := V0806InitialAggregate.actual
  obtain ⟨B,hB⟩ := V0806NativeRealizedArray.physical
  obtain ⟨Z,hZ⟩ := V0806NativeRealizedArray.auxiliary
  obtain ⟨W,Bcap,hW⟩ := V0806FullTreeEstimate.assemble
  obtain ⟨K,hK⟩ := V0806FixedFourth.of_price
  refine ⟨max W (max A (max B Z)),Bcap,K,?_⟩
  intro d C hBig h height route
  have hMin : max A (max B Z)≤C.A := (le_max_right W _).trans hBig
  cases route with
  | fullTree =>
    change FullTreeSpec C Bcap K
    obtain ⟨H,Cpost,E₀,hChart,hC,hI,hPre,hPreI,hRows,hOld,hFamily⟩ := hW C ((le_max_left W _).trans hBig)
    refine ⟨H,Cpost,E₀,hChart,hC,hI,hPre,hPreI,hRows,V0806NativeFullStack.of_chart C H Cpost E₀ hChart hPre hPreI hRows,hOld,hK C H Cpost (V0806FixedFourthRoutes.fullTree C H Cpost ⟨_,hChart⟩ hRows),hRegular C H Cpost (fullTreeRegular C H Cpost ⟨_,hChart⟩ hRows),?_⟩
    intro history j step Λ iΛ
    obtain ⟨hKL,k,hk⟩ := V0806NativeArrayJoin.history C h history j
    exact ⟨k,hk,hFamily step Λ hKL k hk⟩
  | physical i j hi l hl flag u =>
    change PhysicalSpec C height K i j hi l hl flag u
    obtain ⟨R,P,e,hRead,hPin,hBounds,hGeo,hFamily⟩ := hB C ((le_max_left B Z).trans ((le_max_right A _).trans hMin)) height i j hi l hl flag u
    exact ⟨R,P,e,hRead,hPin,hBounds,hGeo,hK C height _ (V0806FixedFourthRoutes.signed C height i j hi l hl (VisitCoefficientLocalPiolaChart.times flag u) e hRead),hRegular C height _ hBounds.1,hFamily⟩
  | auxiliary i j hi l hl idx u =>
    change AuxiliarySpec C height K i j hi l hl idx u
    obtain ⟨R,P,e,hRead,hPin,hBounds,hGeo,hFamily⟩ := hZ C ((le_max_right B Z).trans ((le_max_right A _).trans hMin)) height i j hi l hl idx u
    exact ⟨R,P,e,hRead,hPin,hBounds,hGeo,hK C height _ (V0806FixedFourthRoutes.signed C height i j hi l hl (VisitStackAuxiliaryBareGridPoint.pairTimes (VisitStackAuxiliaryRefreshRow.zeroTime u) idx) e hRead),hRegular C height _ hBounds.1,hFamily⟩
  | initial t ht =>
    change InitialSpec C height K t
    obtain ⟨e,hRead,hChart,hTr,hReg,hDens,hFourth,hFam⟩ := hA C ((le_max_left A _).trans hMin) height ht
    refine ⟨e,hRead,hChart,initialStack C height ht _ hChart,hK C height _ (V0806FixedFourthRoutes.initial C ht _ hChart),hRegular C height _ hReg,hTr,hReg,hDens,hFourth,?_⟩
    intro history j step ξ Λ iΛ ν
    obtain ⟨hKL,k,hk⟩ := V0806NativeArrayJoin.history C h history j
    refine ⟨k,hk,?_⟩
    intro I ζ
    let μ := gibbs (scaledPotential C.U C.a)
    let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable C.pars.1
      (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le C.hk)) C.hsc C.hU.continuous C.x₀ C.hmode))
    let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw μ 1
    exact hFam step Λ ν hKL I ζ k hk

end ColdStartV13.V0806NativeEstimate
#assert_standard_axioms ColdStartV13.V0806NativeEstimate.assemble
#print axioms ColdStartV13.V0806NativeEstimate.assemble
