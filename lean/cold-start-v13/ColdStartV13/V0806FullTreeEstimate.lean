import ColdStartV13.VisitStackAuxiliaryOriginalArrayRoughTail
import ColdStartV13.VisitStackOriginalAtPreshearWRoughBundle
import ColdStartV13.VisitStackOriginalArrayOmegaSharp
import ColdStartV13.VisitStackOriginalWeightedPayoffMeasurable
import ColdStartV13.VisitStackOriginalPhysicalWeightedScore
import ColdStartV13.VisitStackOriginalAtPreshearFirst
import ColdStartV13.VisitTerminalOriginalNoisyRealization
import ColdStartV13.VisitStackAuxiliaryBPSelectedDeck
import ColdStartV13.VisitStackAuxiliaryFixedLengthLikelihood
import ColdStartV13.V0806NativeFixedLengthDensity
import ColdStartV13.VisitTerminalOriginalTargetReference

namespace ColdStartV13.V0806FullTreeEstimate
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
noncomputable section

/-- The actual density on the full post-shear chart, before additional precision
smoothing, including the initial Gaussian history; all-order jets, and its
global fourth envelope from the actual realized full tree. -/
def Old {d : ℕ} (D : Data d) (h : ℕ) (ξ : ℝ) (Cpost : State d (M D.p h)≃State d (M D.p h)) (Bcap : ℕ) : Prop :=
      ∀(hist:ℕ→ℝ×ℝ)(step time:ℕ)(g₁ g₂:ℝ)(ζ:Reduction D.p (h+1)),
        let e:=paddedRows_length D.p (h+1) (VisitStackAuxiliaryFullLabels.size D.p h) g₁ g₂
        let R:=fun j=>reduceAt ζ (j.cast e)
        let μ:=(reindex (congrArg (·+1) e)
          (inputLaw D.frame h ξ hist step (h+1) (VisitStackAuxiliaryFullLabels.size D.p h) time g₁ g₂ (paths D.p h) R)).map Cpost
        IsProbabilityMeasure μ ∧ HasMoment μ ∧
        ∃f,μ=densityLaw (vol d (M D.p h)) f ∧ ContDiff ℝ ω f ∧ (∀z,0<f z) ∧ TameRatio f 1 ∧
          (∀j,∃D₀≥1,∀z,‖iteratedFDeriv ℝ j f z‖≤D₀*(1+‖z‖)^((j+1)*j)*f z) ∧
          fourth μ f≤ENNReal.ofReal ((2:ℝ)^(D.L*Bcap))

/-- All-node manuscript path, retaining every genuine zero-gain edge and the
post-shear B_c chart. The integrated price uses the corresponding same
pre-shear state, before selecting the realized history or retained column. -/
def Spec {d : ℕ} (D : Data d) (Bcap : ℕ) : Prop :=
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
      Old D h ξ Cpost Bcap ∧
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

/-- Same selected chart, abstracted only over the input history proof. -/
def GeneralSpec {d : ℕ} (D : Data d) (Bcap : ℕ) : Prop :=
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
      Old D h ξ Cpost Bcap ∧
      ∀ (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ],
      klDiv Λ (ν.prod (stdGaussian X))≠⊤ → ∀ (k : ℝ→Joint X→ℝ),
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
            (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) →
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


set_option maxHeartbeats 800000 in
theorem assemble : ∃ Amin Bcap : ℕ,∀{d : ℕ} (D : Data d), Amin≤D.A→GeneralSpec D Bcap := by
  let g₁ : ℝ := 0
  let g₂ : ℝ := 0
  obtain ⟨Bcap,hReal⟩ := VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨AΩ,hOmega⟩ := VisitStackOriginalArrayOmegaSharp.actual g₁ g₂
  obtain ⟨AT,hTail⟩ := VisitStackAuxiliaryOriginalArrayRoughTail.actual
  refine ⟨max AΩ AT,Bcap,?_⟩
  intro d D hA
  unfold GeneralSpec
  intro X h ξ μ ν J₀ J₁ T
  obtain ⟨H,_hξ,Cpost,hNative,hC,hI,hInv,_,_,hRows,hOld⟩ := hReal D
  obtain ⟨E,hNativeE,_⟩ := hNative
  have hh : h≤D.k := (Nat.sub_le D.H 1).trans (show D.H≤D.k from Nat.div_le_self _ _)
  let hY := fun x=>(hRows g₁ g₂ x).1
  let hZ := fun x=>(hRows g₁ g₂ x).2.1
  let hRows' := fun x=>(hRows g₁ g₂ x).2.2
  obtain ⟨c,θ₀,θ,hChart,hC₀,hI₀,_,hc,h₀,h₀I,hf,hfi,hm₀,hm,hm',hCenter,_⟩ :=
    VisitStackAuxiliaryBPSelectedDeck.actual D H hh g₁ g₂ Cpost ⟨E,hNativeE⟩
      hY hZ hRows' hI hInv
  let R₀ := extend (Equiv.refl X) (id : X→X) (fun z=>(θ₀ z).toEquiv)
  let E₀ := (full level c (fun i z=>(θ i z).toEquiv) h).trans (Equiv.prodCongr R₀ (Equiv.refl (N D.p h→X×X)))
  have hP : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))) := hChart ▸ hC
  have hPI : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))).symm := hChart ▸ hI
  obtain ⟨hPos,_,hInv₂⟩ := VisitStackOriginalAtPreshearFirst.actual D g₁ g₂ Cpost E₀ hChart hY hZ hRows'
  refine ⟨H,Cpost,E₀,hChart,hC,hI,hC₀,hI₀,hRows,hOld,?_⟩
  intro step Λ hΛ hKL k hk
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable D.pars.1
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le D.hk)) D.hsc D.hU.continuous D.x₀ D.hmode))
  let : IsProbabilityMeasure ν := isProbabilityMeasure_heatLaw μ 1
  let w := Real.sqrt (1-(1/2:ℝ)^2)
  have hw : 0<w := Real.sqrt_pos.mpr (by norm_num)
  have hw₁ : w≤1 := Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨hJ₀,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU
    D.hlip D.x₀ D.hmode (by norm_num : 0<(1:ℝ)) (le_refl (1:ℝ))
  obtain ⟨hJ₁,_,_,_,_,_,_,_⟩ := VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU
    D.hlip D.x₀ D.hmode hw hw₁
  intro Ipos ζ v hv C₀ r hr R b L W
  let P := ENNReal.ofReal (D.q⁻¹^8)
  have ht : (1/2:ℝ)∈Icc 0 (1/2) := ⟨by norm_num,le_rfl⟩
  have hLMeas : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→Measurable (L s p) := by
    intro s hs p hp
    exact VisitStackOriginalWeightedPayoffMeasurable.actual Λ D.p1 ζ H hs hp (k p)
      (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 E₀ hI₀.continuous hP hPI
      J₀ J₁ (hJ₀.of_le (by norm_num)) (hJ₁.of_le (by norm_num)) R
  have hLGeom : ∀ s∈Icc (0:ℝ) (1/16),∀ p,10≤p→
      let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ (k p) (b s p)
      let m₀ := VisitStackAuxiliaryBPActualRootView.rootView D (1/2) C₀ θ₀ f
      let m := fun w=>VisitStackAuxiliaryBPActualRowView.localView D w g₁ g₂ C₀ (θ w) false f
      ∀ y : T,L s p y≤P*(ENNReal.ofReal (‖m₀ (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2)+
        ∑w,ENNReal.ofReal (‖m w (ColdStartV13.VisitTerminalActualUpperLaw.pack y)‖^2)) := by
    intro s hs p hp _f _m₀ _m y
    obtain ⟨_,hg,hgP⟩ := V0806NativeFixedLengthDensity.actual Λ D.p1 ζ H hs hp
      (k p) (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2
      (native (E₀.trans (shearPack (1/2)))) hP hPI
    have hpoint := VisitStackOriginalPhysicalWeightedScore.actual D H g₁ g₂ c hc θ₀ θ h₀ h₀I hf hfi hm₀ hm
      (k p) (hk p hp).1 (hk p hp).2.1 (b s p) J₀ J₁ (hJ₀.of_le (by norm_num))
      (hJ₁.differentiable (by norm_num)) (heat_reference μ (by norm_num : 0<(1:ℝ))) (heat_reference μ hw)
      hC₀ hI₀ hP hPI hg hgP hPos hInv₂ hCenter y
    let f := VisitStackAuxiliaryBPNativeRawCovector.rel J₀ (k p) (b s p)
    let z := ColdStartV13.VisitTerminalActualUpperLaw.pack y
    let m₀ := VisitStackAuxiliaryBPActualRootView.rootView D (1/2) C₀ θ₀ f z
    let m := fun w=>VisitStackAuxiliaryBPActualRowView.localView D w g₁ g₂ C₀ (θ w) false f z
    change L s p y≤ENNReal.ofReal (D.q⁻¹^8)*
      (ENNReal.ofReal (‖m₀‖^2)+∑w,ENNReal.ofReal (‖m w‖^2))
    rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>sq_nonneg ‖m w‖),
      ←ENNReal.ofReal_add (sq_nonneg ‖m₀‖) (Finset.sum_nonneg (fun w _=>sq_nonneg ‖m w‖)),
      ←ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _)]
    exact ENNReal.ofReal_le_ofReal hpoint
  refine ⟨fun s hs p hp=>(V0806NativeFixedLengthDensity.actual Λ D.p1 ζ H hs hp (k p)
    (hk p hp).1 (hk p hp).2.1 (hk p hp).2.2 Cpost hC hI).1,?_,?_⟩
  · exact hOmega D ((le_max_left AΩ AT).trans hA) step ht (oneClock D) Λ ν hKL Ipos ζ
      E₀ Cpost hChart (hC₀.of_le (by norm_num)) hI₀.continuous hY hZ hRows' θ₀ hm₀ θ hm'
      J₀ (hJ₀.of_le (by norm_num)) k (fun p hp=>(hk p hp).1) (fun p hp=>(hk p hp).2.1)
      (fun p hp=>(hk p hp).2.2) v hv P ENNReal.ofReal_ne_top L hLMeas hLGeom
  · intro s hs p hp
    have hWGeom : ∀ (y : T) (w : ArraySpace (M D.p h) d),
        ‖VisitNativeChronologicalBridge.dArray C₀ y w-w‖≤
          VisitStackAuxiliaryFixedLengthWDirectTail.bound D*‖w‖ :=
      VisitStackOriginalAtPreshearWRough.actual D g₁ g₂ Cpost E₀
        hChart (hC₀.differentiable (by norm_num)) hY hZ hRows'
    obtain ⟨hkC,hkPos,hkLaw⟩ := hk p hp.1
    have hC₂ : ContDiff ℝ 2 C₀ := hC₀.of_le (by norm_num)
    have hJ₂ : ContDiff ℝ 2 J₀ := hJ₀.of_le (by norm_num)
    have hReady := hTail D ((le_max_right AΩ AT).trans hA) (oneClock D) Λ ν hKL ζ hs ht hp.1 hp.2
      C₀ hC₂ hI₀.continuous g₁ g₂ θ₀ hm₀ θ hm' J₀ hJ₂ (k p) hkC hkPos hkLaw
      (v s p) (hv s hs p hp.1) hWGeom
    refine hReady (L s p) (hLMeas s hs p hp.1) ?_
    exact hLGeom s hs p hp.1

end
end ColdStartV13.V0806FullTreeEstimate
#assert_standard_axioms ColdStartV13.V0806FullTreeEstimate.assemble
#print axioms ColdStartV13.V0806FullTreeEstimate.assemble
