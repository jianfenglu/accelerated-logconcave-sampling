import ColdStartV13.V0903QuantitativeSignedPrice
import ColdStartV13.V0903QuantitativeOmegaSelected

/-! Select the authentic all-branch Ω, its p★+6 cap and the priced signed projection simultaneously. -/
namespace ColdStartV13.V0903QuantitativeSignedSelected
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
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalCalibratedDirect (hi)
open V0903QuantitativeSignedRead (signed)
open VisitTerminalFrozenSide (Z side slot)
open VisitTerminalRankLift (gain)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaRowNormal (betaPath)
open V0903QuantitativeFirstSource (fullKL diagonalKL)
open V0903QuantitativeJointUpper (two)
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (average endPoint)
open VisitTerminalCombinedRoughCap (rms)
open VisitTerminalSourceRelativeDensity (dens)
open VisitTerminalSourcePositionFisher (intrinsic)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ClockSurvivalTablePrice (survivalMeasure)
open OuterTableColumns (bracketMeasure)
open GibbsCurvature
open HeatTail (heatLaw)
open GaussianConvolution (smoothedPotential)
open ClockScheduledHstarPrice.Data (pricePolynomial)
open VisitTerminalAllMarkOmega (charge budget)
open VisitTerminalNativeTail (Kex)
open VisitPrecisionAverage (endPoint)
open RelativeDeBruijn (densityLaw)

open scoped MeasureTheory ContDiff ENNReal
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

def Priced {d : ℕ} (D:Data d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1)))
    (k:ℝ→Joint (Space d)→ℝ)(v:ℝ→Fin (M D.p (D.H-1))→ℝ)(I K:ℝ):Prop:=
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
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

    let γ:=stdGaussian X
    let B:=μ.prod γ
    let P:=B.prod γ
    let a:=act η
    let l:=ldir η
    let x:=peek (d:=d) (Fin.last m)
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    ∃f:State d (m+1)→ℝ, μ=densityLaw (vol d (m+1)) f ∧
      ContDiff ℝ ω f ∧ (∀z,0<f z) ∧
      let y:=fun t:State d (m+1)=>t.1
      let body:=fun t:State d (m+1)=>fun j:Fin m=>peek j.castSucc t
      let U:=position f J
      let Z₀:=momentum f l
      let F₀:=momentum f (a-l)
      let A:=fun p=>signed B (hi y body x η p) (U ∘ Prod.fst) (Z₀ ∘ Prod.fst)
      let B₁:=fun p=>signed P (lo y body x η i (1/p) p) (fun t=>U t.1.1) (fun t=>Z₀ t.1.1+(1+1/p) • F₀ t.1.1)
      let M:=∫⁻p,Ω p ∂bracketMeasure D.L
      let iStar:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
      ENNReal.ofReal |average D.L A-average D.L B₁|≤M+(ENNReal.ofReal (2*(1+endPoint D.L)^2)*
        (ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+iStar))+iStar)

/-- The real cap used by the price theorem is the original extended cap
when the two input amounts are finite. -/
private theorem cap_toReal {a : ℝ} (ha : 0≤a) {I K : ℝ≥0∞} (fi : I≠⊤) (fk : K≠⊤) :
    ENNReal.ofReal (4*(a*(1+K.toReal)+I.toReal))=4*(ENNReal.ofReal a*(1+K)+I) := by
  have hq : 0≤1+K.toReal:=by positivity
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (mul_nonneg ha hq) ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ha,ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal fi,ENNReal.ofReal_toReal fk,ENNReal.ofReal_one]
  norm_num

private theorem feed_cap {L : ℝ} {Ω₀ Ω : ℝ→ℝ≥0∞} {c : ℝ≥0∞} {P : Prop}
    (priced : (∀p∈Icc 10 (endPoint L+6), Ω₀ p≤c) → P)
    (cap : ∀p∈Icc 10 (endPoint L+6), Ω p≤c) (same : Ω₀=Ω) : P :=
  priced (same.symm ▸ cap)

private theorem align_bound {u₀ v₀ u v : ℝ≥0∞}
    (h : u₀≤v₀) (eu : u₀=u) (ev : v₀=v) : u≤v := by
  subst u
  subst v
  exact h

theorem selected : ∃ Amin : ℕ,∀{d : ℕ}(D : Data d),Amin≤D.A →0<d→
    let X := Space d
    let h := D.H-1
    let T := State d (M D.p h)
    let ξ := Precision.ξ D.A D.k D.κ
    let μ := gibbs (scaledPotential D.U D.a)
    let ν := heatLaw μ 1
    let J₀ := smoothedPotential μ 1
    let J₁ := smoothedPotential μ (Real.sqrt (1-(1/2:ℝ)^2))
    ∃ (H : D.H=h+1) (C₀ C : T≃T),
      (⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀) ∧
      (∀a b,(C:T→T)=chartMap D.frame a b) ∧
      ∀(hist : ℕ→ℝ×ℝ)(step : ℕ),
      let Λ := phaseLaw D.frame h ξ hist (step+1)
      let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame h ξ hist (step+1)).1
      ∃(P : Joint X→ℝ)(k : ℝ→Joint X→ℝ),
        (Λ.map (WithLp.toLp 2)=densityLaw volume P ∧ ContDiff ℝ 2 P ∧ ∀x,0<P x) ∧
        (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
          (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map (WithLp.toLp 2)=
            densityLaw (stdGaussian (Joint X)) (k p)) ∧
        let I := ENNReal.ofReal (rms Λ (intrinsic (dens P) J₀))
        ∀(ζ : Reduction D.p D.H)(v : ℝ→ℝ→Fin (M D.p h)→ℝ),
        (∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑j,(v s p j)^2≤4) →
        let Q := fun s p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J₁ (k p) s p (v s p)
        (∫⁻ s,∫⁻ p,Q s (max 10 p) ∂bracketMeasure D.L ∂survivalMeasure d step) ≤
          4*((((ENNReal.ofReal (D.q⁻¹^8)+1)*charge D.q+ENNReal.ofReal (D.q⁻¹^100)*pricePolynomial D.q⁻¹)*
            ENNReal.ofReal D.a*budget D step Λ ν I)+I) ∧
        (∀s∈Icc (0:ℝ) (1/16),∀p∈Icc 10 (endPoint D.L+6),
          Q s p≤4*(ENNReal.ofReal (D.q⁻¹^577)*(1+Kex Λ ν)+I)) ∧
        ∀(time:ℕ)(g₁ g₂:ℝ)(i:Fin (physicalCount D.p h+Wn D.p h)),
          Priced D H C₀ C hist step time g₁ g₂ ζ i k (v (sampleLength (1/16) g₁ g₂)) I.toReal (Kex Λ ν).toReal:=by
  obtain ⟨Amin,src⟩:=V0903QuantitativeOmegaSelected.actual
  refine ⟨Amin,?_⟩
  intro d D hA hd X h T ξ prior ν J₀ J₁
  obtain ⟨H,C₀,C,es,ec,all⟩:=src D hA
  refine ⟨H,C₀,C,es,ec,?_⟩
  intro hist step Λ _
  obtain ⟨P,k,lP,hk,rest⟩:=all hist step
  refine ⟨P,k,lP,hk,?_⟩
  intro I ζ v hv Q
  obtain ⟨survive,rough⟩:=rest ζ v hv
  refine ⟨survive,rough,?_⟩
  intro time g₁ g₂ i
  let s:=sampleLength (1/16) g₁ g₂
  have hs:s∈Icc (0:ℝ) (1/16):=VisitGaussianDirection.sampleLength_small g₁ g₂
  let K:=Kex Λ ν
  have fi:I≠⊤:=ENNReal.ofReal_ne_top
  have fk:K≠⊤:=ENNReal.ofReal_ne_top
  let c:=ENNReal.ofReal (4*(D.q⁻¹^577*(1+K.toReal)+I.toReal))
  have cap : ∀p∈Icc 10 (endPoint D.L+6), Q s p≤c := by
    intro p hp
    have ha:0≤D.q⁻¹^577:=pow_nonneg (inv_nonneg.mpr D.frame.q_pos.le) _
    dsimp only [c]
    rw [cap_toReal ha fi fk]
    dsimp only [Q,K,I,Λ,ξ,h,J₁,ν,prior,J₀]
    exact rough s hs p hp
  obtain ⟨f,lf,df,pf,pay⟩:=V0903QuantitativeSignedPrice.actual D hd H C₀ C (ec 0 0) es
    hist step time g₁ g₂ ζ i k (v s) hk
  have paid:=feed_cap (L:=D.L) (Ω:=Q s) (c:=c)
    (pay I.toReal K.toReal ENNReal.toReal_nonneg ENNReal.toReal_nonneg) cap
    (by dsimp only [Q,s,Λ,ξ,h,J₁,prior])
  dsimp only [Priced]
  refine ⟨f,lf,df,pf,?_⟩
  refine align_bound paid ?_ ?_
  · rfl
  · dsimp only [s,K,I,Λ,ξ,h,ν,prior,J₀]
end
end ColdStartV13.V0903QuantitativeSignedSelected
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedSelected.selected
