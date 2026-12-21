import ColdStartV13.V0903QuantitativeJointUpper
import ColdStartV13.V0903QuantitativeLiftedSource
import ColdStartV13.V0903QuantitativeRateTape
import ColdStartV13.V0903QuantitativeSecondSource
import ColdStartV13.V0903QuantitativeLossBracket
import ColdStartV13.V0903QuantitativeTail

/-! Native fixed-length terminal precision payment. D₁ and D₂ are
always the same sampled-data KL differences; F is the actual sum of
the two squared momentum defects. The rough cap is exactly the
all-branch tail provided by QuantitativeOmegaSelected. -/
namespace ColdStartV13.V0903QuantitativePrecisionData
open Set Real MeasureTheory ProbabilityTheory InformationTheory WithLp
open VisitArrayConditioning VisitNativeAncestralDensity VisitNativeTraceRead
open VisitReducedInitialRow VisitReducedArrayGainGeometry VisitActualMixedGainTape
open VisitTerminalUnitTaggedDensity VisitActualTraceSlots VisitController
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledHstarPrice (Data)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
open VisitStackAuxiliaryFullLabels (M paths paths_inj)
open VisitOuterArithmetic (sampleLength)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitSubarrayCoordinates (spareCompletion)
open VisitSparePhysical (observedColumn precisionGain)
open VisitTerminalActualUpperLaw (pack)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalComplementLift (vec)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitEdropNativeImpulseMap (chartMap)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take measurable_take)
open VisitActualNativeMomentumEnergy (observedMark)
open ExponentialSquareMoment
open RelativeDeBruijn (densityLaw)
open GibbsCurvature HeatTail GaussianConvolution
open VisitTerminalBetaPhysicalKeepRead (after)
open VisitTerminalPaddedFrame (ncol act ldir dirs)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalFrozenSide (Z side slot)
open VisitTerminalRankLift (gain)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open V0903QuantitativeFirstSource (fullKL diagonalKL)
open V0903QuantitativeJointUpper (two)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (average endPoint)
open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

private theorem selected_probability {d : ℕ} (D : Data d)
    (C : State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec : ⇑C=chartMap D.frame 0 0)
    (hist : ℕ→ℝ×ℝ) (step time : ℕ) (g₁ g₂ : ℝ)
    (ζh : Reduction D.p ((D.H-1)+1)) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let red:=fun j=>reduceAt ζh (j.cast e)
    IsProbabilityMeasure ((reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) red)).map C) := by
  intro h ξ e red
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,C',⟨T,eT,_⟩,_,_,_,_,_,rows,old⟩:=allOld D
  have eC:C=C':=Equiv.ext (fun y=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) y)
  rw [←eC] at old
  obtain ⟨hμ,_⟩:=old hist step time g₁ g₂ ζh
  exact hμ

private theorem collect_point (D₁ D₂ F : ℝ→ℝ) (Ω : ℝ→ℝ≥0∞) (p : ℝ)
    (rate : DifferentiableAt ℝ (D₁+D₂) p ∧
      F p=2*(1+p)^2*deriv (D₁+D₂) p)
    (first : 0≤D₁ p ∧ ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p)
    (second : 0≤D₂ p ∧ ENNReal.ofReal (D₂ p)≤Ω (p+2)) :
    DifferentiableAt ℝ (D₁+D₂) p ∧ F p=2*(1+p)^2*deriv (D₁+D₂) p ∧
      0≤D₁ p ∧ ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p ∧
      0≤D₂ p ∧ ENNReal.ofReal (D₂ p)≤Ω (p+2) :=
  ⟨rate.1,rate.2,first.1,first.2,second⟩

/-- The exact original two-square payoff. Keep its head visible when
matching independently selected aliases; unfold only at the two explicit
equational endpoints. -/
@[irreducible] private def ratePayoff {m d : ℕ} (P : Measure (Z m d×Space d))
    (zβ w w₀ wₓ : Z m d×Space d→Space d) (b : ℝ) : ℝ :=
  (∫z,‖zβ z-b⁻¹ • w z‖^2 ∂P)+b⁻¹^2*(∫z,‖w₀ z-wₓ z‖^2 ∂P)

/-- Read the native rate output once while its canonical old measure, marks,
and three scalar rates are abstract. Its integral is the exact two original
squares; only the orientation of the scalar equality changes. -/
private theorem point_rate {d m : ℕ} (D : Data d)
    (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (η : Fin m→ℝ) (i : Fin m)
    (mass : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (rates : V0903SelectedRates.Rates D μ f η i p)
    (marks : ∀t,Continuous (momentum f t) ∧ MemLp (momentum f t) 2 μ)
    (zβ : Z m d×Space d→Space d) :
    let X := Space d
    let γ := stdGaussian X
    let n := ncol η i
    let a := act η
    let l := ldir η
    let b := gain p
    let prior := gibbs (scaledPotential D.U D.a)
    let prior' := heatLaw prior ((sqrt (1-(1/2:ℝ)^2))^2)
    let B := μ.prod γ
    let P := B.prod γ
    let Q := (B.map (VisitTerminalBetaFullNativeB0Law.pack m d)).prod γ
    let R := fun q=>read (Y:=X) (J:=Fin d) n (betaPath a 0 q)
    let ref := (prior'.prod γ).prod γ
    let H := fun q=>(fullKL prior' μ η q).toReal
    let H₁ := fun q=>(diagonalKL prior' μ η i q).toReal
    let K := fun q=>(klDiv (Q.map (R (gain q))) ref).toReal-
      (klDiv (Q.map (after (1/2) ∘ R (gain q))) ((heatLaw prior 1).prod γ)).toReal
    let row := MeasurableSpace.comap
      (lo (fun y : State d (m+1)=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last m)) η i (1/p) p)
      inferInstance
    let A := fun z : Z m d×X=>momentum f l z.1.1
    let raw := fun z : Z m d×X=>b • (A z+(1+1/p) • momentum f (a-l) z.1.1)
    let w := P[raw|row]
    let w₀ := V0903ShearDefect.momentum B (side n) (slot a) b
    let wₓ := V0903ShearDefect.momentum B (V0903PhysicalD2.shear (1/2) ∘ side n) (slot a) b
    MemLp zβ 2 P → P[A|row]=ᵐ[P] P[zβ|row] →
    DifferentiableAt ℝ H p → 2*(1+p)^2*deriv H p=∫z,‖zβ z‖^2 ∂P →
    DifferentiableAt ℝ (H-H₁+K) p ∧
      ratePayoff (m:=m) (d:=d) P zβ w w₀ wₓ b=2*(1+p)^2*deriv (H-H₁+K) p := by
  intro X γ n a l b prior prior' B P Q R ref H H₁ K row A raw w w₀ wₓ izβ tower dH rate
  have native := V0903QuantitativeRateTape.actual D μ f η i mass hp rates marks zβ izβ tower dH rate
  refine ⟨native.1,?_⟩
  unfold ratePayoff
  exact native.2.symm

set_option maxHeartbeats 900000 in
theorem actual {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (k:ℝ→Joint (Space d)→ℝ)(v:ℝ→Fin (M D.p (D.H-1))→ℝ):
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let prior':=heatLaw prior (r^2)
    let J:=smoothedPotential prior r
    let Λ:=phaseLaw D.frame h ξ hist (step+1)
    let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
    let m:=physicalCount D.p h+Wn D.p h
    let s:=sampleLength (1/16) g₁ g₂
    let ζh:Reduction D.p (h+1):=H ▸ ζ
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let R:=fun j=>reduceAt ζh (j.cast e)
    let η:Fin m→ℝ:=fun j=>reduced (paddedCoeff D.p (h+1) (Wn D.p h) g₁ g₂) R (j.cast e.symm)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) R)).map C

    let _ : IsProbabilityMeasure μ := selected_probability D C ec hist step time g₁ g₂ ζh
    let γ:=stdGaussian X
    let B:=μ.prod γ
    let P:=B.prod γ
    let n:=ncol η i
    let a:=act η
    let l:=ldir η
    let δ:=(rho η)⁻¹
    let side0:=fun z:State d (m+1)=>(pack z).1
    let x:=peek (d:=d) (Fin.last m)
    let Q:=(B.map (VisitTerminalBetaFullNativeB0Law.pack m d)).prod γ
    let R:=fun t=>read (Y:=X) (J:=Fin d) n (betaPath a 0 t)
    let ref:=(prior'.prod γ).prod γ
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    ∃f:State d (m+1)→ℝ, μ=densityLaw (vol d (m+1)) f ∧
      ContDiff ℝ ω f ∧ (∀z,0<f z) ∧
      let full:=fun p=>(fullKL prior' μ η p).toReal
      let diag:=fun p=>(diagonalKL prior' μ η i p).toReal
      let D₁:=full-diag
      let D₂:=fun p=>(klDiv (Q.map (R (gain p))) ref).toReal-
        (klDiv (Q.map (after (1/2) ∘ R (gain p))) ((heatLaw prior 1).prod γ)).toReal
      let zβ:=fun p=>observedMark (k p) p (column ζh s p) C ∘ VisitTerminalActualUpperLaw.unpack ∘ two side0 x p δ
      let row:=fun p=>MeasurableSpace.comap
        (lo (fun t:State d (m+1)=>t.1) (fun t j=>peek j.castSucc t) x η i (1/p) p) inferInstance
      let raw:=fun (p:ℝ)(z:Z m d×X)=>gain p •
          (momentum f l z.1.1+(1+1/p) • momentum f (a-l) z.1.1)
      let w:=fun p=>P[raw p|row p]
      let w₀:=fun p=>V0903ShearDefect.momentum B (side n) (slot a) (gain p)
      let wₓ:=fun p=>V0903ShearDefect.momentum B (V0903PhysicalD2.shear (1/2) ∘ side n) (slot a) (gain p)
      let F:=fun p=>(∫z,‖zβ p z-(gain p)⁻¹ • w p z‖^2 ∂P)+(gain p)⁻¹^2*(∫z,‖w₀ p z-wₓ p z‖^2 ∂P)
      (∀p,10≤p→DifferentiableAt ℝ (D₁+D₂) p ∧ F p=2*(1+p)^2*deriv (D₁+D₂) p ∧
        0≤D₁ p ∧ ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p ∧
        0≤D₂ p ∧ ENNReal.ofReal (D₂ p)≤Ω (p+2)) ∧
      ∀I K:ℝ,0≤I→0≤K→
        (∀p∈Icc 10 (endPoint D.L+6),Ω p≤ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) →
        let M:=∫⁻p,Ω p ∂bracketMeasure D.L
        let iStar:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
        ENNReal.ofReal (average D.L F)≤ENNReal.ofReal (2*(1+endPoint D.L)^2)*
          (ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+iStar))+iStar:=by
  intro h ξ X prior r prior' J Λ _ m s ζh e red η μ _ γ B P n a l δ side0 x Q R ref Ω hk
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,hξ,C',⟨T,eT,_⟩,_,_,_,_,_,rows,old⟩:=allOld D
  have eC:C=C':=Equiv.ext (fun y=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) y)
  rw [←eC] at old
  obtain ⟨hμ,hm,f,lf,df,pf,tf,jets,h4⟩:=old hist step time g₁ g₂ ζh
  let : IsProbabilityMeasure μ:=hμ
  refine ⟨f,lf,df,pf,?_⟩
  intro full diag D₁ D₂ zβ row raw w w₀ wₓ F
  have mass:∑j,(η j)^2≤1/128:=(VisitTerminalOriginalCompactEta.actual D.p1 g₁ g₂ ζh).1
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  have hsc:r^2+(1/2:ℝ)^2=1:=by dsimp [r];rw [sq_sqrt (by norm_num)];ring
  let : IsProbabilityMeasure prior:=(SmoothGibbsCurvature.v13_normalized_posterior_curvature
    D.hk D.pars.1 hr hr' D.hsc D.hU.differentiable_one D.hlip D.x₀ D.hmode).1
  have fh:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4
  obtain ⟨_,_,_,_,_,lj,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have marks(t:VisitTerminalPaddedFrame.C m):Continuous (momentum f t) ∧ MemLp (momentum f t) 2 μ:=by
    have z:=(VisitTerminalOriginalPhaseVectors.actual μ hm f (df.of_le (by simp)) pf fh J lj).1 t
    exact ⟨z.1,z.2.mono_exponent (by norm_num)⟩
  have rate(p:ℝ)(hp:10≤p):V0903SelectedRates.Rates D μ f η i p:=
    ⟨V0903DiagonalKL.source μ hm f lf df pf tf (fun j=>(j+1)*j)
      (fun j=>by obtain ⟨K,hK,hj⟩:=jets j; exact ⟨K,by linarith,hj⟩)
      fh η i mass D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr' hp,
     V0903OldPhysicalKL.source μ hm f lf (df.of_le (by simp)) pf tf prior η i mass hr (by norm_num) hsc (by linarith)⟩
  have c₂:ContinuousOn D₂ (Ici 10):=fun p hp=>(rate p hp).2.1.continuousAt.continuousWithinAt
  have block(p:ℝ)(hp:10≤p):DifferentiableAt ℝ (D₁+D₂) p ∧ F p=2*(1+p)^2*deriv (D₁+D₂) p ∧
      0≤D₁ p ∧ ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p ∧
      0≤D₂ p ∧ ENNReal.ofReal (D₂ p)≤Ω (p+2):=by
    obtain ⟨dκ,pκ,lκ⟩:=hk p hp
    let b₀ := observedColumn (spareCompletion η) (Fin.last m) (precisionGain p)
    let oldMark : Z m d×X→X :=
      observedMark (k p) p b₀ C ∘ VisitTerminalActualUpperLaw.unpack ∘ two side0 x p δ
    let positionMark : Z m d×X→X := fun z=>momentum f l z.1.1
    obtain ⟨origMem,origCond,origDiff,origRate⟩ :=
      V0903QuantitativeLiftedSource.actual (p:=p) D hd C ec hist step time g₁ g₂ ζh i hp
        (k p) dκ pκ lκ f df.continuous pf lf
    have oldMem : MemLp oldMark 2 P := origMem
    have oldCond : P[positionMark|row p]=ᵐ[P] P[oldMark|row p] := origCond
    have fullDiff : DifferentiableAt ℝ full p := origDiff
    have oldRate : 2*(1+p)^2*deriv full p=∫z,‖oldMark z‖^2 ∂P := origRate
    have eb : b₀=column ζh s p :=
      congrArg (fun a : Fin m→ℝ=>observedColumn (spareCompletion a) (Fin.last m) (precisionGain p))
        (VisitStackAuxiliaryCompactColumn.literal ζh g₁ g₂).symm
    have sameMark : oldMark=zβ p :=
      congrArg (fun b : Fin (m+1)→ℝ=>
        observedMark (k p) p b C ∘ VisitTerminalActualUpperLaw.unpack ∘ two side0 x p δ) eb
    have intMark : MemLp (zβ p) 2 P := sameMark ▸ oldMem
    have condMark : P[positionMark|row p]=ᵐ[P] P[zβ p|row p] := sameMark ▸ oldCond
    have fullRate : 2*(1+p)^2*deriv full p=∫z,‖zβ p z‖^2 ∂P := sameMark ▸ oldRate
    have nativeRate := point_rate (d:=d) (m:=m) (p:=p) D μ f η i mass hp (rate p hp) marks (zβ p)
    have nativeMem := nativeRate intMark
    have nativeCond := nativeMem condMark
    have nativeDiff := nativeCond fullDiff
    have nativeDone := nativeDiff fullRate
    have sumDiff : DifferentiableAt ℝ ((full-diag)+D₂) p := nativeDone.1
    have nativePayoff :
        ratePayoff (m:=m) (d:=d) P (zβ p) (w p) (w₀ p) (wₓ p) (gain p)=
          2*(1+p)^2*deriv ((full-diag)+D₂) p := nativeDone.2
    have payoffIdentity : F p=ratePayoff (m:=m) (d:=d) P (zβ p) (w p) (w₀ p) (wₓ p) (gain p) := by
      unfold ratePayoff
      rfl
    have sumRate : F p=2*(1+p)^2*deriv ((full-diag)+D₂) p := payoffIdentity.trans nativePayoff
    have rateData : DifferentiableAt ℝ (D₁+D₂) p ∧ F p=2*(1+p)^2*deriv (D₁+D₂) p :=
      ⟨sumDiff,sumRate⟩
    have firstData : 0≤D₁ p ∧ ENNReal.ofReal (D₁ p)≤ENNReal.ofReal (1/2)*Ω p := by
      change 0≤full p-diag p ∧ ENNReal.ofReal (full p-diag p)≤ENNReal.ofReal (1/2)*Ω p
      exact (V0903QuantitativeFirstSource.actual D H C₀ C ec es hist step time g₁ g₂ ζ i hp
        (k p) dκ pκ (v p) lκ).2.2
    obtain ⟨dτ,pτ,lτ⟩:=hk (p+2) (by linarith)
    let low := lo (fun y : State d (m+1)=>y.1) (fun y j=>peek j.castSucc y) x η i 0 p
    let gap := (klDiv (P.map low) ref).toReal -
      (klDiv (P.map (after (1/2) ∘ low)) ((heatLaw prior 1).prod γ)).toReal
    have rawSecond : 0≤gap ∧ ENNReal.ofReal gap≤Ω (p+2) :=
      (V0903QuantitativeSecondSource.actual D hd H C₀ C ec es hist step time g₁ g₂ ζ i hp
        (k (p+2)) dτ pτ (v (p+2)) lτ).2.2
    obtain ⟨m₀,mₓ,_⟩:=V0903QuantitativePhysicalLoss.actual μ hm f lf (df.of_le (by simp))
      pf tf η i mass prior hr (by norm_num : 0≤(1/2:ℝ)) hsc (by linarith : 0<p)
    have hm₀ : P.map low=Q.map (R (gain p)) := m₀
    have hmₓ : P.map (after (1/2) ∘ low)=Q.map (after (1/2) ∘ R (gain p)) := mₓ
    have sameGap : gap=D₂ p := by
      dsimp only [gap,D₂]
      rw [hm₀,hmₓ]
    have secondData : 0≤D₂ p ∧ ENNReal.ofReal (D₂ p)≤Ω (p+2) := sameGap ▸ rawSecond
    exact collect_point D₁ D₂ F Ω p rateData firstData secondData
  refine ⟨block,?_⟩
  intro I K hI hK hcap M iStar
  let L:ℝ:=D.L
  let S:=1+I+K
  let A:=D.q⁻¹^577*(1+K)+I
  have nA:0≤A:=by dsimp [A];have q:=D.frame.q_pos;positivity
  have hL:(1:ℝ)≤L:=by dsimp [L];exact_mod_cast D.pars.2.2
  have hEnd:10≤endPoint L:=by unfold endPoint;linarith
  have cap:∀p∈Icc 10 (endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S):=fun p hp=>
    (hcap p ⟨hp.1,by linarith only [hp.2]⟩).trans (ENNReal.ofReal_le_ofReal (V0903QuantitativeTail.cap D hI hK (by change 4*A≤65536*A;linarith)))
  have ep:D₁ (endPoint L)+D₂ (endPoint L)≤(2:ℝ)^(20*L)*S:=by
    obtain ⟨_,_,_,b₁,_,b₂⟩:=block (endPoint L) hEnd
    have p₁:=hcap (endPoint L) ⟨hEnd,by linarith⟩
    have p₂:=hcap (endPoint L+2) ⟨by linarith,by linarith⟩
    have q₁:=b₁.trans (mul_le_mul_right p₁ (ENNReal.ofReal (1/2)))
    rw [←ENNReal.ofReal_mul (by norm_num : 0≤(1/2:ℝ))] at q₁
    have v₁: D₁ (endPoint L)≤(1/2:ℝ)*(4*A):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 q₁
    have v₂: D₂ (endPoint L)≤4*A:=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (b₂.trans p₂)
    exact V0903QuantitativeTail.cap D hI hK (by change _≤65536*A;nlinarith only [v₁,v₂,nA])
  exact V0903QuantitativeLossBracket.actual hL (by  linarith) D₁ D₂ F Ω (fun p hp=>(block p hp).1) c₂
    (fun p hp=>(block p hp).2.2.1) (fun p hp=>(block p hp).2.2.2.2.1)
    (fun p hp=>(block p hp).2.2.2.1) (fun p hp=>(block p hp).2.2.2.2.2)
    cap ep (fun p hp=>(block p hp).2.1) (fun p _=>add_nonneg (integral_nonneg (fun _=>sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _))))
end
end ColdStartV13.V0903QuantitativePrecisionData
#assert_standard_axioms ColdStartV13.V0903QuantitativePrecisionData.actual
