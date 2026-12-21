import ColdStartV13.V0903QuantitativePrecisionData
import ColdStartV13.V0903QuantitativeSignedSource
import ColdStartV13.V0903QuantitativeSignedIntegrable
import ColdStartV13.V0903QuantitativeSignedBracket

/-! Actual upper-to-diagonal terminal projection bill at a sampled physical
length, before survival averaging. One old Haar density witnesses the entire
precision bracket, including its right-hand endpoint and the translated tail. -/
namespace ColdStartV13.V0903QuantitativeSignedPrice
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
open VisitTerminalActualUpperLaw (pack unpack)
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
open scoped MeasureTheory ContDiff ENNReal Gradient
noncomputable section
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

private theorem half_paid {u q r t : ℝ} (h:u≤(q+r)/2) (hq:0≤q) (hr:0≤r) (ht:0≤t) :
    u≤q+(r+t):=by
  linarith only [h,hq,hr,ht]

/-- Keep the four scalar comparisons separate: the selected chart is definitionally
the same at each quantity, but comparing its full expanded inequality is costly. -/
private theorem transport_half {a₀ b₀ o₀ q₀ a b o q : ℝ}
    (h : |a₀-b₀|≤(o₀+q₀)/2) (ha:a₀=a) (hb:b₀=b) (ho:o₀=o) (hq:q₀=q) :
    |a-b|≤(o+q)/2 := by
  subst a
  subst b
  subst o
  subst q
  exact h

private theorem transport_integrable {f g : ℝ→ℝ} {μ : Measure ℝ}
    (hf : Integrable f μ) (e : f=g) : Integrable g μ := e ▸ hf

/-- Transfer the already paired derivative and energy using the two exact
scalar equalities, rather than elaborate both concrete chart expressions in
the callback to signed bracket integration. -/
private theorem transport_rate {f₀ f : ℝ→ℝ} {u₀ u p : ℝ}
    (hD : DifferentiableAt ℝ f₀ p) (hU : u₀=2*(1+p)^2*deriv f₀ p)
    (ef : f₀=f) (eu : u₀=u) : DifferentiableAt ℝ f p ∧ u=2*(1+p)^2*deriv f p := by
  subst f
  subst u
  exact ⟨hD,hU⟩

/-- Apply the endpoint theorem to the same precision-cap function. -/
private theorem feed_tail {L : ℝ} {Ω₀ Ω : ℝ→ℝ≥0∞} {c : ℝ≥0∞} {P : Prop}
    (native : (∀p∈Icc 10 (endPoint L+6), Ω₀ p≤c) → P)
    (cap : ∀p∈Icc 10 (endPoint L+6), Ω p≤c) (eΩ : Ω₀=Ω) : P :=
  native (eΩ.symm ▸ cap)

private theorem transport_tariff {u₀ v₀ u v : ℝ≥0∞}
    (h : u₀≤v₀) (eu : u₀=u) (ev : v₀=v) : u≤v := by
  subst u
  subst v
  exact h

private theorem compose_price {x mass spent price : ℝ≥0∞}
    (h:x≤mass+spent) (hp:spent≤price) : x≤mass+price :=
  h.trans (add_le_add le_rfl hp)

private theorem transport_paid {a₀ b₀ o₀ q₀ e₀ a b o q e : ℝ}
    (h : |a₀-b₀|≤o₀+(q₀+e₀)) (ha:a₀=a) (hb:b₀=b) (ho:o₀=o) (hq:q₀=q) (he:e₀=e) :
    |a-b|≤o+(q+e) := by
  subst a
  subst b
  subst o
  subst q
  subst e
  exact h

/-- The two actual fixed-precision signed rows on the original measure,
with the nonnegative shear remainder included in the price. -/
private theorem point_paid {d : ℕ} (D:Data d) (hd:0<d) (H:D.H=(D.H-1)+1)
    (C₀ C:State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec:⇑C=chartMap D.frame 0 0)
    (es:⇑C=shearAmbient (p:=D.p) (h:=D.H-1) (1/2) ∘ ⇑C₀)
    (hist:ℕ→ℝ×ℝ) (step time:ℕ) (g₁ g₂:ℝ) (ζ:Reduction D.p D.H)
    (i:Fin (physicalCount D.p (D.H-1)+Wn D.p (D.H-1))) {p:ℝ} (hp:10≤p)
    (k:Joint (Space d)→ℝ) (hk:ContDiff ℝ 2 k) (pk:∀x,0<k x)
    (v:Fin (M D.p (D.H-1))→ℝ) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let X:=Space d
    let prior:=gibbs (scaledPotential D.U D.a)
    let r:=sqrt (1-(1/2:ℝ)^2)
    let _prior':=heatLaw prior (r^2)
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
    let y:=fun z:State d (m+1)=>z.1
    let b₀:=fun z:State d (m+1)=>fun j:Fin m=>peek j.castSucc z
    let x:=peek (d:=d) (Fin.last m)
    let β:=precisionGain p
    (momentumObservedLaw Λ β (sqrt (1-β^2))).map (toLp 2)=densityLaw (stdGaussian (Joint X)) k →
    ∀(f:State d (m+1)→ℝ),Continuous f→(∀z,0<f z)→μ=densityLaw (vol d (m+1)) f→
    ∀_hJ:ContDiff ℝ 2 J,
    ∀ [_hμ : IsProbabilityMeasure μ],
    let Ω:=V0903QuantitativeOmega.native D H Λ ζ C₀ C J k s p v
    let B:=μ.prod γ
    let P:=B.prod γ
    let O:=hi y b₀ x η p
    let L:=lo y b₀ x η i (1/p) p
    let row:=MeasurableSpace.comap L inferInstance
    let oldU:=position f J
    let oldZ:=momentum f (ldir η)
    let oldE:=momentum f (act η-ldir η)
    let old:=fun t:(State d (m+1)×X)×X=>oldZ t.1.1+(1+1/p) • oldE t.1.1
    let w:=P[fun t=>β • old t|row]
    let K:=V0903QuantitativeJointUpper.two (fun t=>(y t,b₀ t)) x p (rho η)⁻¹
    let zβ:=observedMark k p (column ζh s p) C ∘ unpack ∘ K
    let A:=V0903QuantitativeSignedRead.signed B O (oldU ∘ Prod.fst) (oldZ ∘ Prod.fst)
    let B₁:=V0903QuantitativeSignedRead.signed (mA:=Prod.instMeasurableSpace) P L
      (fun t=>oldU t.1.1) old
    let q:=∫t,‖zβ t-β⁻¹ • w t‖^2 ∂P
    let n:=ncol η i
    let w₀:=V0903ShearDefect.momentum B (side n) (slot (act η)) β
    let wₓ:=V0903ShearDefect.momentum B (V0903PhysicalD2.shear (1/2) ∘ side n) (slot (act η)) β
    let eₓ:=β⁻¹^2*(∫t,‖w₀ t-wₓ t‖^2 ∂P)
    Ω≠⊤ → |A-B₁|≤Ω.toReal+(q+eₓ):=by
  intro h ξ X prior r _ J Λ _ m s ζh e R η μ γ y b₀ x β lk f cf pf lf hJ _ Ω B P O L row oldU oldZ oldE old w K zβ A B₁ q n w₀ wₓ eₓ fin
  have hq:0≤q:=integral_nonneg (fun _=>sq_nonneg _)
  have he:0≤eₓ:=mul_nonneg (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _))
  have donor:=
    (V0903QuantitativeSignedSource.actual D hd H C₀ C ec es hist step time g₁ g₂ ζ i (p:=p) hp
      k hk pk v lk f cf pf lf hJ fin).2
  have hb:|A-B₁|≤(Ω.toReal+q)/2:=by
    refine transport_half (a:=A) (b:=B₁) (o:=Ω.toReal) (q:=q) donor ?_ ?_ ?_ ?_
    all_goals
      dsimp only [A,B₁,Ω,q,zβ,w,old,row,O,L,oldU,oldZ,oldE,K,β,y,b₀,x,B,P,γ,X,
        μ,η,R,e,ζh,m,s,Λ,J,r,prior,ξ,h]
  exact half_paid hb ENNReal.toReal_nonneg hq he

/-- Integrability of both original signed rows, proved directly on the
shared old tape before specializing its selected chart and tariff. -/
private theorem tape_integrable {m d : ℕ} {L : ℝ} (hL : 1≤L)
    (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (f : State d (m+1)→ℝ) (df : ContDiff ℝ 2 f) (pf : ∀t,0<f t)
    (h4 : VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J : Space d→ℝ) {K : NNReal} (lj : LipschitzWith K (gradient J))
    (η : Fin m→ℝ) (i : Fin m) :
    let y:=fun t : State d (m+1)=>t.1
    let body:=fun t : State d (m+1)=>fun j : Fin m=>peek j.castSucc t
    let x:=peek (d:=d) (Fin.last m)
    let U:=position f J
    let Z₀:=momentum f (ldir η)
    let F₀:=momentum f (act η-ldir η)
    let B:=μ.prod (stdGaussian (Space d))
    let P:=B.prod (stdGaussian (Space d))
    let A:=fun p=>signed B (hi y body x η p) (U ∘ Prod.fst) (Z₀ ∘ Prod.fst)
    let B₁:=fun p=>signed P (lo y body x η i (1/p) p)
      (fun t=>U t.1.1) (fun t=>Z₀ t.1.1+(1+1/p) • F₀ t.1.1)
    Integrable A (bracketMeasure L) ∧ Integrable B₁ (bracketMeasure L):=by
  intro y body x U Z₀ F₀ B P A B₁
  obtain ⟨rel,_,_,cu,iu⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f df pf h4 J lj
  have mbody:Measurable body:=Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)
  have res:=V0903QuantitativeSignedIntegrable.actual hL μ y body x U Z₀ F₀
    measurable_fst mbody x.continuous.measurable cu.measurable
    (rel (ldir η)).1.measurable (rel (act η-ldir η)).1.measurable
    (iu.mono_exponent (by norm_num)) ((rel (ldir η)).2.mono_exponent (by norm_num))
    ((rel (act η-ldir η)).2.mono_exponent (by norm_num)) η i
  exact ⟨res.1,res.2.1⟩

/-- Reuse only the moment facts from the literal selected old chart.
Uniqueness moves the scalar fourth moment to the current analytic density. -/
private theorem old_moments {d : ℕ} (D : Data d) (hd : 0<d)
    (C : State d (M D.p (D.H-1))≃State d (M D.p (D.H-1)))
    (ec : ⇑C=chartMap D.frame 0 0)
    (hist : ℕ→ℝ×ℝ) (step time : ℕ) (g₁ g₂ : ℝ)
    (ζh : Reduction D.p ((D.H-1)+1)) :
    let h:=D.H-1
    let ξ:=Precision.ξ D.A D.k D.κ
    let m:=physicalCount D.p h+Wn D.p h
    let e:=paddedRows_length D.p (h+1) (Wn D.p h) g₁ g₂
    let red:=fun j=>reduceAt ζh (j.cast e)
    let μ:=(reindex (congrArg (·+1) e)
      (inputLaw D.frame h ξ hist step (h+1) (Wn D.p h) time g₁ g₂ (paths D.p h) red)).map C
    ∀f:State d (m+1)→ℝ, μ=densityLaw (vol d (m+1)) f → ContDiff ℝ ω f → (∀z,0<f z) →
      IsProbabilityMeasure μ ∧ HasMoment μ ∧ VisitPostChartFourthTransport.fourth μ f≠⊤ := by
  intro h ξ m e red μ f lf df pf
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨_,allOld⟩:=VisitTerminalOriginalNoisyRealization.actual
  obtain ⟨_,_,C',⟨T,eT,_⟩,_,_,_,_,_,rows,old⟩:=allOld D
  have eC:C=C':=Equiv.ext (fun t=>congrFun (ec.trans
    (V0903SelectedChart.actual D.frame D.p1 0 0 C' T eT (rows 0 0)).symm) t)
  have localOld:=old hist step time g₁ g₂ ζh
  rw [←eC] at localOld
  obtain ⟨hμ,hm,f',lf',df',pf',_,_,h4⟩:=localOld
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have ef:f'=f:=VisitTerminalSameDensityTame.same _ f' f df'.continuous df.continuous
    (fun t=>(pf' t).le) (fun t=>(pf t).le) (lf'.symm.trans lf)
  have emom:=congrArg (VisitPostChartFourthTransport.fourth μ) ef
  exact ⟨hμ,hm,emom ▸ ne_top_of_le_ne_top ENNReal.ofReal_ne_top h4⟩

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

    let γ:=stdGaussian X
    let B:=μ.prod γ
    let P:=B.prod γ
    let n:=ncol η i
    let a:=act η
    let l:=ldir η
    let _δ:=(rho η)⁻¹
    let _side0:=fun z:State d (m+1)=>(pack z).1
    let x:=peek (d:=d) (Fin.last m)
    let _Q:=(B.map (VisitTerminalBetaFullNativeB0Law.pack m d)).prod γ
    let _R:=fun t=>read (Y:=X) (J:=Fin d) n (betaPath a 0 t)
    let _ref:=(prior'.prod γ).prod γ
    let Ω:=fun p=>V0903QuantitativeOmega.native D H Λ ζ C₀ C J (k p) s p (v p)
    (∀p,10≤p→ContDiff ℝ 2 (k p) ∧ (∀z,0<k p z) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (toLp 2)=
        densityLaw (stdGaussian (Joint X)) (k p)) →
    ∃f:State d (m+1)→ℝ, μ=densityLaw (vol d (m+1)) f ∧
      ContDiff ℝ ω f ∧ (∀z,0<f z) ∧
      let y:=fun t:State d (m+1)=>t.1
      let body:=fun t:State d (m+1)=>fun j:Fin m=>peek j.castSucc t
      let U:=position f J
      let Z₀:=momentum f l
      let F₀:=momentum f (a-l)
      let A:=fun p=>signed B (hi y body x η p) (U ∘ Prod.fst) (Z₀ ∘ Prod.fst)
      let B₁:=fun p=>signed P (lo y body x η i (1/p) p) (fun t=>U t.1.1) (fun t=>Z₀ t.1.1+(1+1/p) • F₀ t.1.1)
      ∀I K:ℝ,0≤I→0≤K→
        (∀p∈Icc 10 (endPoint D.L+6),Ω p≤ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I))) →
        let M:=∫⁻p,Ω p ∂bracketMeasure D.L
        let iStar:=ENNReal.ofReal ((2:ℝ)^(-4*(D.L:ℝ))*(1+I+K))
        ENNReal.ofReal |average D.L A-average D.L B₁|≤M+(ENNReal.ofReal (2*(1+endPoint D.L)^2)*
          (ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+iStar))+iStar):=by
  intro h ξ X prior r prior' J Λ _ m s ζh e red η μ γ B P n a l δ side0 x Q R ref Ω hk
  obtain ⟨f,lf,df,pf,rates,price⟩:=V0903QuantitativePrecisionData.actual D hd H C₀ C ec es hist step time g₁ g₂ ζ i k v hk
  refine ⟨f,lf,df,pf,?_⟩
  intro y body U Z₀ F₀ A B₁ I K nI nK cap M iStar
  let : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  obtain ⟨hμ,hm,h4⟩:=old_moments D hd C ec hist step time g₁ g₂ ζh f lf df pf
  let : IsProbabilityMeasure μ:=hμ
  have hr:0<r:=by dsimp [r];norm_num
  have hr':r≤1:=by dsimp only [r];exact Real.sqrt_le_one.mpr (by norm_num)
  obtain ⟨dJ,_,_,_,_,lj,_,_⟩:=VisitTerminalOriginalTargetReference.actual D.hk D.pars.1 D.hsc D.hU D.hlip D.x₀ D.hmode hr hr'
  have hL:1≤(D.L:ℝ):=by exact_mod_cast D.pars.2.2
  obtain ⟨ia,ib⟩:=tape_integrable (m:=m) (d:=d) hL μ hm f (df.of_le (by simp)) pf
    h4 J lj η i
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
  have fn(p:ℝ):0≤F p:=add_nonneg (integral_nonneg fun _=>sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _))
  have point (p:ℝ)(hp:p∈Ioc 10 (endPoint D.L))(fin:Ω p≠⊤) : |A p-B₁ p|≤(Ω p).toReal+F p := by
    obtain ⟨ck,pk,lk⟩:=hk p hp.1.le
    have bound:=point_paid D hd H C₀ C ec es hist step time g₁ g₂ ζ i (p:=p) hp.1.le
      (k p) ck pk (v p) lk f df.continuous pf lf (dJ.of_le (by norm_num)) (_hμ:=hμ) fin
    let q:=∫t,‖zβ p t-(gain p)⁻¹ • w p t‖^2 ∂P
    let eₓ:=(gain p)⁻¹^2*(∫t,‖w₀ p t-wₓ p t‖^2 ∂P)
    change |A p-B₁ p|≤(Ω p).toReal+(q+eₓ)
    refine transport_paid (a:=A p) (b:=B₁ p) (o:=(Ω p).toReal) (q:=q) (e:=eₓ)
      bound ?_ ?_ ?_ ?_ ?_
    all_goals
      dsimp only [A,B₁,Ω,q,eₓ,zβ,w,raw,row,w₀,wₓ,U,Z₀,F₀,side0,a,l,n,δ,y,body,x,B,P,γ,X,
        μ,η,red,e,ζh,m,s,Λ,J,r,prior,ξ,h,VisitTerminalActualUpperLaw.pack,
        VisitTerminalRankLift.gain,precisionGain]
  have intA:Integrable A (bracketMeasure D.L):=by
    refine transport_integrable (g:=A) ia ?_
    dsimp only [A,B,γ,X,y,body,x,U,Z₀]
  have intB:Integrable B₁ (bracketMeasure D.L):=by
    refine transport_integrable (g:=B₁) ib ?_
    dsimp only [B₁,P,B,γ,X,y,body,x,U,Z₀,F₀,a,l]
  have rate (p:ℝ)(hp:10≤p) :
      DifferentiableAt ℝ (D₁+D₂) p ∧ F p=2*(1+p)^2*deriv (D₁+D₂) p := by
    have source := rates p hp
    refine transport_rate (f:=D₁+D₂) (u:=F p) source.1 source.2.1 ?_ ?_
    · dsimp only [D₁,D₂,full,diag,Q,R,ref,prior',prior,r,B,γ,X,n,a,μ,η,red,e,ζh,m,ξ,h]
    · dsimp only [F,zβ,w,raw,row,w₀,wₓ,side0,δ,x,P,B,γ,X,n,a,l,μ,η,red,e,ζh,m,s,ξ,h]
  have diffs : ∀p,10≤p→DifferentiableAt ℝ (D₁+D₂) p := fun p hp=>(rate p hp).1
  have paidRate : ∀p,10≤p→F p=2*(1+p)^2*deriv (D₁+D₂) p := fun p hp=>(rate p hp).2
  have both:=V0903QuantitativeSignedBracket.actual hL A B₁ (D₁+D₂) F Ω intA intB
    diffs (fun p _=>fn p) paidRate point
  let tariff:=ENNReal.ofReal (2*(1+endPoint D.L)^2)*
    (ENNReal.ofReal (1/2)*M+ENNReal.ofReal (exp 2)*(M+iStar))+iStar
  have rawBill:=feed_tail (L:=D.L) (Ω:=Ω) (c:=ENNReal.ofReal (4*(D.q⁻¹^577*(1+K)+I)))
    (price I K nI nK) cap (by dsimp only [Ω,Λ,J,r,prior,s,ξ,h])
  have finalBill : ENNReal.ofReal (average D.L F)≤tariff := by
    refine transport_tariff (u:=ENNReal.ofReal (average D.L F)) (v:=tariff) rawBill ?_ ?_
    · dsimp only [F,zβ,w,raw,row,w₀,wₓ,side0,δ,x,P,B,γ,X,n,a,l,μ,η,red,e,ζh,m,s,ξ,h]
    · dsimp only [tariff,M,iStar,Ω,Λ,J,r,prior,s,ξ,h]
  have bracketBill : ENNReal.ofReal |average D.L A-average D.L B₁|≤
      M+ENNReal.ofReal (average D.L F) := by
    dsimp only [M]
    exact both
  change ENNReal.ofReal |average D.L A-average D.L B₁|≤M+tariff
  exact compose_price bracketBill finalBill
end
end ColdStartV13.V0903QuantitativeSignedPrice
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedPrice.actual
