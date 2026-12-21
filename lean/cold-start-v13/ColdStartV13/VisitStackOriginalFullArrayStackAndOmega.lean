import ColdStartV13.VisitStackOriginalFullArrayRegularOmegaAndTailSelected
import ColdStartV13.VisitStackOriginalSelectedCombinedStack
import ColdStartV13.VisitStackOriginalAtPreshearFirst

namespace ColdStartV13.VisitStackOriginalFullArrayStackAndOmega
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledHstarPrice.Data (pricePolynomial)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B N level)
open ColdStartV13.VisitTerminalAllLayers (full)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitGramGeometry (hsSq)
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
open scoped ENNReal ContDiff BigOperators
noncomputable section

set_option maxHeartbeats 450000 in

/-- Attach the complete native stack geometry to the exact old
regular Ω/tail selector. The chart and likelihood are not redrawn:
the already proved Ω/tail is returned untouched on that witness. -/
theorem actual (g₁ g₂ : ℝ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (D : Data d), Amin≤D.A →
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
      (∀x : T,let z:=draw g₁ g₂ (pack D.p h d x)
        (Cpost x).1=rootReadout D.frame g₁ g₂ 1 z ∧
        (Cpost x).1=x.1+(1/2:ℝ) • peek (slot none) (Cpost x) ∧
        ∀w : N D.p h,
          (peek (slot (some (.inl w))) (Cpost x),peek (slot (some (.inr w))) (Cpost x))=
            actualLocalReadout D.frame g₁ g₂ w.val zeroGain z) ∧
      (let C₀ := native E₀
       let r := physicalRadius D.q (p:=D.p) (h:=h)
       let hr := fun i=>(bounds D.frame i).1.ne'
       let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) r hr)
       (∀ y : T,‖fderiv ℝ (fun w : T=>(C₀ (L.symm w)).2-(L.symm w).2) y‖≤
         528482304*D.q⁻¹^12*D.a) ∧
       ∀ t∈Icc (0:ℝ) (1/2),∀ (u : D.ClockChoice) (x z : X)
         (y : ArraySpace (Total D.p D.H+1) d) (v : Fin (M D.p h)→ℝ),
         (∑j,(v j)^2≤4) → ∀ {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X),
         let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) H) ▸ y
         let raw : T := (x,keep (select (p:=D.p) (h:=h)) y')
         let B := weighted t (fun j=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t u x j y z))
         let W := fun w : X=>dArray C₀ (C₀.symm (w,(C₀ raw).2)) (lift v z)-lift v z
         ENNReal.ofReal (‖dArray C₀ raw (lift v z)-lift v z‖^2+
           hsSq basis (fderiv ℝ (fun w=>scale r hr (W w)) x))≤
           2*(ENNReal.ofReal (D.q⁻¹^100*D.a)*B)) ∧
      ∀ (history : ℕ→ℝ×ℝ) (step : ℕ),
      let Λ := phaseLaw D.frame h ξ history (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ history (step+1)).1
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
          ((∫⁻ s,∫⁻ p,measureCost D H (1/2) (oneClock D) Λ ζ C₀ s (max 10 p) (L s (max 10 p)) (W s (max 10 p))
             ∂bracketMeasure D.L ∂survivalMeasure d step)≤
            ((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
              ENNReal.ofReal D.a*budget D step Λ ν Ipos) ∧
          (∀ s∈Icc (0:ℝ) (1/16),∀ p∈Icc 10 (endPoint D.L+6),
            measureCost D H (1/2) (oneClock D) Λ ζ C₀ s p (L s p) (W s p)≤
              ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν)) := by
  obtain ⟨Amin,hSelected⟩ := VisitStackOriginalFullArrayRegularOmegaAndTailSelected.actual g₁ g₂
  refine ⟨Amin,?_⟩
  intro d D hA X h ξ μ ν J₀ J₁ T
  obtain ⟨H,Cpost,E₀,hChart,hC,hI,hC₀,hI₀,hRows,hPrice⟩ := hSelected D hA
  have hY (x : T) := (hRows x).1
  have hZ (x : T) := (hRows x).2.1
  have hRow (x : T) := (hRows x).2.2
  obtain ⟨hPos,hFirst,hInv⟩ := VisitStackOriginalAtPreshearFirst.actual D g₁ g₂ Cpost E₀ hChart hY hZ hRow
  refine ⟨H,Cpost,E₀,hChart,hC,hI,hC₀,hI₀,hRows,⟨hFirst,?_⟩,hPrice⟩
  intro t ht u x z y v hv I hI' basis
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  exact VisitStackOriginalSelectedCombinedStack.actual D g₁ g₂ ht u ν H Cpost E₀ hChart
    (hC₀.of_le (by norm_num)) (hI₀.differentiable (by norm_num)) hInv hPos hY hZ hRow x z y v hv basis

end
end ColdStartV13.VisitStackOriginalFullArrayStackAndOmega
#print axioms ColdStartV13.VisitStackOriginalFullArrayStackAndOmega.actual
