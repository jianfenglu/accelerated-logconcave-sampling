import ColdStartV13.V0808GainChronologicalPrefixReduce
import ColdStartV13.V0808GainChronologicalRatePaid
import ColdStartV13.V0808GainChronologicalActualFTC
import ColdStartV13.V0808GainChronologicalNativePairL1
import ColdStartV13.V0808GainRootTimeAnchor
import ColdStartV13.V0808GainZeroLengthBudgetRef
import ColdStartV13.V0808GainPureRootZeroPaid
import ColdStartV13.V0808GainChronologicalZeroReductionPaid
import ColdStartV13.V0808GainAllPathReceiver
import ColdStartV13.StandardAxiomAudit

/-! The two honest chronological endpoint prices. A root path pays
zero for the θ=0 chart comparison, because the same kept reads give
C*(t,s) exactly. A local path pays its actual native local-versus-root
score difference; zero length is paid against the heated budget. -/
namespace ColdStartV13.V0808GainChronologicalFreshQuote
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ClockScheduledTableAddresses (Root Prefix)
open VisitGrid (Cube tilt)
open VisitStackAuxiliaryFullLabels (M)
open VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open VisitActualPathHessianPrice (pathRadius)
open VisitCoefficientSourceAddresses (native_read grid_at output_at)
open VisitLocalReadoutGrowth (UBox)
open V0808GainAllChartBook (height Material node)
open V0808GainLiteralLocalAddress (addr box)
open V0808GainLiteralLocalBookAddress (LocalMaterial)
open V0808GainLiteralRootBook (RootMaterial)
open V0808GainChronologicalPrefixReduce (leaf)
open V0808GainChronologicalRatePaid (Geometry frames select)
open V0808GainMaximumReadback (Path t₀)
open V0808GainChronologicalActualFTC (nativePair)
open V0808GainStarZeroRootRead (zeroScale)
open V0808UniformGainColumn (scaledReduction)
open V0808GainChronologicalZeroReductionEnergy (difference)
open V0808GainRootTimeAnchor (zeroPair_native)
open V0808OldBracketL1 (likelihood)
open V0808OldPositionFisher (prior)
open V0808MixedT4WeightedQ (canonical)
open V0808TimeOriginalPrefix (F C₀)
open V0106PrefixReceiver (Hist n theta T M i)
open V0808GainAvTail (bill)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open RandomLengthDisintegration (pastLengths pastKernel_eq_frozenPhase)
open VisitLengthDensity (law)
open OuterTableColumns (bracketMeasure)
open HeatTail (heatLaw)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackOriginalWeightedScore (dx)
open GaussianObservationTwo (noiseScale gainNorm)
open VisitShift (radial)
open ComparisonTableTree (radius rootRadius)
open VisitAmbientGainPDE (raw)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open private common_budget from ColdStartV13.V0808GainAllPathReceiver
open private observed_cast from ColdStartV13.V0808GainChronologicalRatePaid
open private p_support from ColdStartV13.V0808TimeOriginalPrefix
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "rootAddr" => VisitCoefficientSourceAddresses.root
local notation "Z" => ℝ×ℝ
local notation "I" => Icc (0:ℝ) (1/16)
local notation "Q" => Icc (0:ℝ) (1/2)
set_option maxHeartbeats 2200000

def Quote (C : Data d) (hist : Hist) (step : ℕ) (r : Path C) (J J₀ : Z→ℝ) : Prop :=
  let D := canonical C (n C) hist step 0 0 0
  let μ := law d (step+1)
  let π := bracketMeasure C.L
  let τ := t₀ C r
  let B := T C hist (step+1)
  Integrable (fun p=>J (0,p)) π ∧ |τ*((∫p,J (0,p) ∂π)-C₀ D)|≤(τ*C.a)*B ∧
  ∃ R P : Z→ℝ,
    (∀ᵐ s ∂μ,(∫p,R (s,p) ∂π)=F D τ s) ∧
    (∀ᵐ s ∂μ,∀ᵐ p ∂π,J₀ (s,p)-R (s,p)=P (s,p)) ∧
    (∀ᵐ s ∂μ,Integrable (fun p=>P (s,p)) π) ∧
    Integrable (fun s=>∫p,P (s,p) ∂π) μ ∧
    |τ*(∫s,∫p,P (s,p) ∂π ∂μ)|≤(τ*C.a)*B

private theorem budget_value (C : Data d) (hist : Hist) (step : ℕ) :
    let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
    let ν := heatLaw (prior C) 1
    let z := pastLengths (step+1) hist
    M C hist (step+1)+i C (step+1) z+theta C*(Data.excess Λ ν).toReal+(Precision.ε₀ C.A C.k)^2=
      T C hist (step+1) := by
  intro Λ ν z
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  have hKL := (common_budget C hist step).1
  have hOld : V0106PrefixReceiver.h C (step+1) z≠⊤ := by
    unfold V0106PrefixReceiver.h KineticActualHistoryAveraging.sourcePhaseEntropy
    rw [pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist,←V0808OriginalGainTimeBudget.target C]
    exact hKL
  let e := KineticActualHistoryAveraging.sourceMomentumEntropy C.frame (n C) (theta C) (step+1)
    (GibbsCurvature.gibbs (V0106PrefixReceiver.V C)) z
  have he : Data.excess Λ ν=ENNReal.ofReal e := by
    change Data.excess (phaseLaw C.frame (n C) (theta C) hist (step+1)) ν=_
    rw [show ν=GibbsCurvature.gibbs (V0106PrefixReceiver.V C) from V0808OriginalGainTimeBudget.target C,
      ←pastKernel_eq_frozenPhase C.frame (n C) (theta C) (step+1) hist]
    rfl
  rw [he,ENNReal.toReal_ofReal (V0106PreparedAdapters.momentum_nonneg C (step+1) z hOld)]
  rfl

private theorem root_clock (C : Data d) (r : Path C) (j : Option (Root C.p))
    (hr : r.row=j.elim none (rootAddr C)) :
    t₀ C r∈Q ∧ pathRadius (C.w r.start r.clock r.row).d=Real.sqrt (1-(t₀ C r)^2) := by
  cases j with
  | none =>
    have h : t₀ C r=(r.start:ℝ) := by simp only [t₀,hr,Option.elim_none]
    refine ⟨h.symm ▸ r.start.property,?_⟩
    rw [h,hr]
    change Real.sqrt (1-∑ _ : Fin 1,(r.start:ℝ)^2)=_
    simp
  | some j =>
    have h : t₀ C r=Quadrature.node ((2^C.p)^2) j.val/2 :=
      (congrArg (fun q : C.Idx=>q.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)) hr).trans
        rfl
    have hI := QuadratureError.node_mem_unitInterval ((2^C.p)^2) j.val
    refine ⟨⟨by rw [h];linarith only [hI.1],by rw [h];linarith only [hI.2]⟩,?_⟩
    rw [h,hr]
    exact (VisitCoefficientSourceAddresses.root_at C r.start r.clock j 0 0).1

private theorem local_radius (C : Data d) (r : Path C) (w : VisitStackAuxiliaryFullLabels.N C.p (n C))
    (j : Option (Cube C.p)) (hr : r.row=addr C (height C) w j) :
    let B := box C (height C) w r.clock j
    radius C.q (root C w).val (List.ofFn (branch C (height C) w).2)*
      noiseScale (VisitGrid.time C.p (C.q^2) B.2.1) (tilt (C.q^2) C.L B.2.2)=
      pathRadius (C.w r.start r.clock r.row).d := by
  intro B
  have hNoise (a b : ℝ) : noiseScale a b=radial a b := by
    unfold noiseScale gainNorm radial
    rw [Real.sq_sqrt (by positivity : 0≤a^2+b^2)]
    congr 1
    ring
  rw [hNoise,hr]
  let i := root C w
  let a := branch C (height C) w
  let r₀ := radius C.q i.val (List.ofFn a.2)
  cases j with
  | some k =>
    change r₀*VisitGrid.scale C.p (C.q^2) C.L k=pathRadius (C.w r.start r.clock
      (VisitCoefficientSourceAddresses.grid C i a k)).d
    exact (grid_at C r.start r.clock i a k 0 0).1.symm
  | none =>
    change r₀*radial (VisitGrid.time C.p (C.q^2) 1) (tilt (C.q^2) C.L (1/2))=
      pathRadius (C.w r.start r.clock (VisitCoefficientSourceAddresses.output C i a)).d
    have hR : pathRadius (C.w r.start r.clock (VisitCoefficientSourceAddresses.output C i a)).d=r₀*C.q^2 :=
      (output_at C r.start r.clock i a 0 0).1
    rw [VisitGrid.time_one,show tilt (C.q^2) C.L (1/2)=0 by simp only [tilt,sub_self,mul_zero],hR]
    apply congrArg (fun z : ℝ=>r₀*z)
    have hCoords := VisitGrid.out_coords C.p1 i.val (C.q^2) (C.L:ℝ)
    have hCopy := (VisitGrid.out_copy C.p1 i.val (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil (C.L:ℝ)).1
    rwa [VisitGrid.scale,hCoords.1,hCoords.2] at hCopy

/-- Endpoint supplies at the exact paid chart, with one threshold for
every dimension and ambient depth. -/
theorem actual :
    ∃ A : ℕ,∀ {d : ℕ} (C : Data d),A≤C.A →
    ∀ (hist : Hist) (step : ℕ) (r : Path C),leaf C r.row →
    ∀ (E : State d (M C.p (n C))≃State d (M C.p (n C)))
      (c : Fin (M C.p (n C))→ℝ),Geometry C r E c →
    ∀ J J₀ : Z→ℝ,
      let Λ := phaseLaw C.frame (n C) (theta C) hist (step+1)
      letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
      let ζ := (height C ▸ r.red : Reduction C.p (n C+1))
      let k := likelihood C (n C) (theta C) hist step
      let ρ := pathRadius (C.w r.start r.clock r.row).d
      let D := (lift (d:=d) c).adjoint
      (∀s∈I,∀v≥10,J (s,v)=nativePair Λ ζ E k (prior C) (ρ^2) D s v ∧
        J₀ (s,v)=nativePair Λ (scaledReduction ζ zeroScale) E k (prior C) (ρ^2) D s v) →
      Quote C hist step r J J₀ := by
  obtain ⟨A₀,hRootPaid⟩ := V0808GainPureRootZeroPaid.actual_uniform
  obtain ⟨A₁,hLocalLength⟩ := V0808GainZeroLengthBudgetRef.actual_uniform
  obtain ⟨A₂,hLocalReduction⟩ := V0808GainChronologicalZeroReductionPaid.actual_uniform
  refine ⟨max A₀ (max A₁ A₂),?_⟩
  intro d C hA hist step r hLeaf E c g J J₀ Λ ζ k ρ D hEnds
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame (n C) (theta C) hist (step+1)).1
  let μ := law d (step+1)
  let π := bracketMeasure C.L
  let τ := t₀ C r
  let C' := canonical C (n C) hist step 0 0 0
  let ν := heatLaw (prior C) 1
  let : IsProbabilityMeasure (prior C) := (V0808OldPositionFisher.reference C).1
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw _ _
  let I₀ := i C (step+1) (pastLengths (step+1) hist)
  let M₀ := M C hist (step+1)
  have hI : 0≤I₀ := KineticCanonicalFisherHistory.canonicalFisher_nonneg _ _ _ _ _ _
  have hM : 0≤M₀ := ENNReal.toReal_nonneg
  obtain ⟨hKL,_,_,_,hT⟩ := common_budget C hist step
  have hB := budget_value C hist step
  have hξ : 0<theta C := (V0808DirectFourthWidth.actual_inputs C).2.1
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame (n C) hξ hist step
  have hsupp : ∀ᵐ s ∂μ,s∈I := VisitPathLengthFTC.support d (step+1)
  have pSupp : ∀ᵐ p ∂π,10≤p := p_support C
  have hs₀ : (0:ℝ)∈I := by constructor <;> norm_num
  have hObs (v : ℝ) : observed Λ r.red 0 v (height C) E=observed Λ ζ 0 v rfl E :=
    (observed_cast C Λ r.red 0 v E).symm
  let old₀ : ℝ := ∫p,∫ y,V0808ZeroClockProduct.oldProduct (prior C) (k p)
      (VisitSparePhysical.precisionGain p) y
        ∂VisitObservedPhaseWhite.momentumObservedLaw Λ (VisitSparePhysical.precisionGain p)
          (Real.sqrt (1-(VisitSparePhysical.precisionGain p)^2)) ∂π
  have hOld : old₀=C₀ C' := rfl
  let stock := M₀+I₀+theta C*(Data.excess Λ ν).toReal+(Precision.ε₀ C.A C.k)^2
  let chartPair := fun rad v : ℝ=>
    let q := max 10 v
    let b := column ζ 0 q
    let L := fun y=>Real.log (obs E (raw (k q) b) y/ref (prior C) rad D y)
    ∫ y,inner ℝ (dx (fderiv ℝ L y)) (observedMark (k q) q b E y)
      ∂observed Λ r.red 0 q (height C) E
  let nativeZero := fun rad v : ℝ=>nativePair Λ ζ E k (prior C) rad D 0 (max 10 v)
  have hChartPair (rad : ℝ) : chartPair rad=nativeZero rad := by
    funext p
    dsimp only [chartPair,nativeZero,nativePair]
    rw [hObs]
  have hRootCase (j : Option (Root C.p)) (hr : r.row=j.elim none (rootAddr C))
      (hm : RootMaterial C E c τ) : Quote C hist step r J J₀ := by
    obtain ⟨ht,hr⟩ := root_clock C r j hr
    have hPositive : 0<1-τ^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (show 0≤(1/2:ℝ)+τ from by linarith only [ht.1])]
    have hRadSq : ρ^2=1-τ^2 := by
      change (pathRadius (C.w r.start r.clock r.row).d)^2=1-(t₀ C r)^2
      rw [hr,Real.sq_sqrt hPositive.le]
    have hPaidRoot := hRootPaid (h:=n C) (d:=d) C ((le_max_left _ _).trans hA) (height C)
      (t:=τ) ht E c hm g.smooth g.inverse (n C) (theta C) hist step r.red k mk I₀ M₀ hI hM ν hKL hk
    have iPair : Integrable (chartPair ((Real.sqrt (1-τ^2))^2)) π := hPaidRoot.1
    have hPay : |τ*((∫p,chartPair ((Real.sqrt (1-τ^2))^2) p ∂π)-old₀)|≤(τ*C.a)*stock :=
      hPaidRoot.2
    have eRad : (Real.sqrt (1-τ^2))^2=ρ^2 := congrArg (fun t : ℝ=>t^2) hr.symm
    rw [hChartPair,eRad] at iPair hPay
    let Z₀ := nativeZero (ρ^2)
    have hJ₀ : (fun p=>J (0,p))=ᵐ[π] Z₀ :=
      pSupp.mono (fun p hp=>by
        change J (0,p)=nativePair Λ ζ E k (prior C) (ρ^2) D 0 (max 10 p)
        rw [max_eq_right hp]
        exact (hEnds 0 hs₀ p hp).1)
    have hZero : |τ*((∫p,J (0,p) ∂π)-C₀ C')|≤(τ*C.a)*T C hist (step+1) := by
      rw [integral_congr_ae hJ₀,←hOld,←hB]
      exact hPay
    let R := fun z : Z=>V0808GainRootTimeAnchor.zeroPair C' ζ E c τ z.1 z.2
    have hRoot : ∀ᵐ s ∂μ,(∫p,R (s,p) ∂π)=F C' τ s := by
      change ∀ᵐ s ∂law d (step+1),(∫p,R (s,p) ∂π)=F C' τ s
      rw [V0808GainChronologicalPaidError.step_law d (step+1) step]
      exact V0808GainRootTimeAnchor.actual_av C' hξ (VisitTerminalAllLabels.paths_inj C.p (n C))
        ht ζ E c hm g.smooth g.inverse g.pos g.spare
    have he : ∀ᵐ s ∂μ,∀ᵐ p ∂π,J₀ (s,p)-R (s,p)=0 := hsupp.mono (fun s hs=>pSupp.mono (fun p hp=>by
      rw [(hEnds s hs p hp).2]
      unfold R
      rw [zeroPair_native C' ζ E c τ s p hp]
      change nativePair Λ (scaledReduction ζ zeroScale) E k (prior C) (ρ^2) D s p-
        nativePair Λ (scaledReduction ζ zeroScale) E k (prior C) (1-τ^2) D s p=0
      rw [hRadSq,sub_self]))
    refine ⟨iPair.congr hJ₀.symm,hZero,R,fun _=>0,hRoot,he,ae_of_all _ (fun _=>integrable_zero ℝ ℝ π),
      ?_,?_⟩
    · simp only [integral_zero];exact integrable_zero ℝ ℝ μ
    · simp only [integral_zero,mul_zero,abs_zero]
      exact mul_nonneg (mul_nonneg ht.1 C.pars.1.le) hT
  have hLocalCase (w : VisitStackAuxiliaryFullLabels.N C.p (n C)) (b : Option (Cube C.p))
      (hr : r.row=addr C (height C) w b)
      (hm : LocalMaterial C (height C) w r.clock b E c) :
      Quote C hist step r J J₀ := by
    let u := root C w
    let r₀ : Path C := {r with row:=rootAddr C u}
    have ht : τ=Quadrature.node ((2^C.p)^2) u.val/2 :=
      (congrArg (fun q : C.Idx=>q.elim r.start.val (ClockScheduledTableAddresses.time C.p C.H)) hr).trans
        (by cases b <;> rfl)
    have hC : τ∈Q := by
      have he := QuadratureError.node_mem_unitInterval ((2^C.p)^2) u.val
      exact ⟨by rw [ht];linarith only [he.1],by rw [ht];linarith only [he.2]⟩
    have hRad := local_radius C r w b hr
    have hR₂ : 0<1-τ^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hC.2) (show 0≤(1/2:ℝ)+τ from by linarith only [hC.1])]
    obtain ⟨R,c₀,g₀⟩ := select C r₀
    have hm₀ : RootMaterial C R c₀ τ := by
      rw [ht]
      exact g₀.mat
    have hN : r.row≠some none := by
      rw [hr]
      cases b with
      | none => exact fun h=>Option.some_ne_none _ (Option.some.inj h)
      | some j => exact fun h=>Option.some_ne_none _ (Option.some.inj h)
    have hN₀ : r₀.row≠some none := fun h=>Option.some_ne_none _ (Option.some.inj h)
    obtain ⟨hE,hInv⟩ := frames C r hN E c g
    obtain ⟨hE₀,hI₀⟩ := frames C r₀ hN₀ R c₀ g₀
    have hPaidLocal := hLocalLength (h:=n C) (d:=d)
      C ((le_max_left _ _).trans ((le_max_right _ _).trans hA)) (height C) w r.clock b E c
      hm g.smooth g.inverse (n C) (theta C) hist step r.red k mk I₀ M₀ hI hM ν hKL hk
    let B := box C (height C) w r.clock b
    let e := radius C.q u.val (List.ofFn (branch C (height C) w).2)*
      noiseScale (VisitGrid.time C.p (C.q^2) B.2.1) (tilt (C.q^2) C.L B.2.2)
    change e=ρ at hRad
    let t := Quadrature.node ((2^C.p)^2) u.val/2
    have iPair : Integrable (chartPair (e^2)) π := hPaidLocal.1
    have hPay : |t*((∫p,chartPair (e^2) p ∂π)-old₀)|≤(t*C.a)*stock := hPaidLocal.2
    change τ=t at ht
    rw [hChartPair,hRad] at iPair hPay
    rw [←ht] at hPay
    let Z₀ := nativeZero (ρ^2)
    have hJ₀ : (fun p=>J (0,p))=ᵐ[π] Z₀ :=
      pSupp.mono (fun p hp=>by
        change J (0,p)=nativePair Λ ζ E k (prior C) (ρ^2) D 0 (max 10 p)
        rw [max_eq_right hp]
        exact (hEnds 0 hs₀ p hp).1)
    have hZero : |τ*((∫p,J (0,p) ∂π)-C₀ C')|≤(τ*C.a)*T C hist (step+1) := by
      rw [integral_congr_ae hJ₀,←hOld,←hB]
      exact hPay
    have hmT : RootMaterial C R c₀ t := by rw [←ht]; exact hm₀
    have hPaidFresh := hLocalReduction (h:=n C) (d:=d) C
      ((le_max_right _ _).trans ((le_max_right _ _).trans hA))
      (height C) w r.clock b E R c c₀ hm g.smooth g.inverse g₀.smooth g₀.inverse
      hmT (step+1) Λ ν hKL ζ k mk hk I₀ M₀ hI hM
    let ζ₀ := scaledReduction ζ zeroScale
    let mixedPair := fun rad cl : ℝ=>fun z : Z=>
      let v := max 10 z.2
      let b := column ζ₀ z.1 v
      ∫ y,inner ℝ (difference C E R c c₀ rad cl (k v) b y) (observedMark (k v) v b E y)
        ∂observed Λ ζ₀ z.1 v rfl E
    have hPoint : ∀s∈I,Integrable (fun p=>mixedPair e t (s,p)) π :=
      fun s hs=>(hPaidFresh.1 s hs).1
    have iFresh : Integrable (fun s=>∫p,mixedPair e t (s,p) ∂π) μ := hPaidFresh.2.1
    have hFresh : |t*(∫s,∫p,mixedPair e t (s,p) ∂π ∂μ)|≤(t*C.a)*stock := hPaidFresh.2.2
    rw [hRad,←ht] at hPoint iFresh hFresh
    let P := mixedPair ρ τ
    let A := fun z : Z=>V0808GainRootTimeAnchor.zeroPair C' ζ R c₀ τ z.1 z.2
    have hRoot : ∀ᵐ s ∂μ,(∫p,A (s,p) ∂π)=F C' τ s := by
      change ∀ᵐ s ∂law d (step+1),(∫p,A (s,p) ∂π)=F C' τ s
      rw [V0808GainChronologicalPaidError.step_law d (step+1) step]
      exact V0808GainRootTimeAnchor.actual_av C' hξ (VisitTerminalAllLabels.paths_inj C.p (n C))
        hC ζ R c₀ hm₀ g₀.smooth g₀.inverse g₀.pos g₀.spare
    have hEq : ∀ᵐ s ∂μ,∀ᵐ p ∂π,J₀ (s,p)-A (s,p)=P (s,p) :=
      hsupp.mono (fun s hs=>pSupp.mono (fun p hp=>by
        obtain ⟨hDx,hMark,hL₁⟩ := V0808GainChronologicalNativePairL1.actual C hξ hist step ζ₀ hs hp
          (sq_pos_of_pos g.radPos) E hE hInv g.inverse D
        let D₀ := (lift (d:=d) c₀).adjoint
        obtain ⟨hDr,_,hL₀⟩ := V0808GainChronologicalNativePairL1.actual C hξ hist step ζ₀ hs hp
          hR₂ R hE₀ hI₀ g₀.inverse D₀
        have hF : Continuous (fun y=>inner ℝ (difference C E R c c₀ ρ τ (k p) (column ζ₀ s p) y)
            (observedMark (k p) p (column ζ₀ s p) E y)) :=
          (hDx.sub (hDr.comp (g₀.smooth.continuous.comp g.inverse.continuous))).inner hMark
        let bp := column ζ₀ s p
        let LE := fun y=>Real.log (obs E (raw (k p) bp) y/ref (prior C) (ρ^2) D y)
        let LR := fun y=>Real.log (obs R (raw (k p) bp) y/ref (prior C) (1-τ^2) D₀ y)
        let fE := fun y=>inner ℝ (dx (fderiv ℝ LE y)) (observedMark (k p) p bp E y)
        let fR := fun y=>inner ℝ (dx (fderiv ℝ LR y)) (observedMark (k p) p bp R y)
        let fΔ := fun y=>inner ℝ (difference C E R c c₀ ρ τ (k p) bp y) (observedMark (k p) p bp E y)
        have hTransfer (y : State d (M C.p (n C))) : fE (E y)-fR (R y)=fΔ (E y) := by
          have hMarkEq : observedMark (k p) p bp R (R y)=observedMark (k p) p bp E (E y) := by
            unfold observedMark
            rw [R.symm_apply_apply,E.symm_apply_apply]
          have hDxEq : difference C E R c c₀ ρ τ (k p) bp (E y)=
              dx (fderiv ℝ LE (E y))-dx (fderiv ℝ LR (R y)) := by
            unfold difference
            dsimp only
            rw [E.symm_apply_apply]
            rfl
          dsimp only [fE,fR,fΔ]
          rw [hMarkEq,hDxEq,inner_sub_left]
        have hh := V0808GainChronologicalPairTransfer.observed_sub Λ ζ₀ s p E R
          g.smooth.continuous.measurable g₀.smooth.continuous.measurable
          fE fR fΔ hF.measurable hL₁ hL₀ hTransfer
        rw [(hEnds s hs p hp).2]
        dsimp only [A,P,mixedPair]
        rw [zeroPair_native C' ζ R c₀ τ s p hp,max_eq_right hp]
        exact hh))
    refine ⟨iPair.congr hJ₀.symm,hZero,A,P,hRoot,hEq,hsupp.mono (fun s hs=>hPoint s hs),
      iFresh,?_⟩
    rw [←hB]
    exact hFresh
  cases hRow : r.row with
  | none =>
    apply hRootCase none hRow
    change RootMaterial C E c (t₀ C r)
    simpa only [t₀,hRow,Option.elim_none,Material] using g.mat
  | some h =>
    cases h with
    | none => simp only [hRow,leaf] at hLeaf
    | some j =>
      obtain ⟨u,a⟩ := j
      cases a with
      | none =>
        have hτ : τ=Quadrature.node ((2^C.p)^2) u.val/2 := by
          change t₀ C r=_
          rw [t₀,hRow]
          rfl
        apply hRootCase (some u) hRow
        rw [hτ]
        simpa only [hRow,Material] using g.mat
      | some a =>
        obtain ⟨a,b⟩ := a
        cases b with
        | none => simp only [hRow,leaf] at hLeaf
        | some b =>
          let w := node C u a
          have hAddr : addr C (height C) w b=some (some (u,some (a,some b))) := by
            cases b <;> rfl
          exact hLocalCase w b (hRow.trans hAddr.symm) (by simpa only [hRow,Material] using g.mat)

end
end ColdStartV13.V0808GainChronologicalFreshQuote
#assert_standard_axioms ColdStartV13.V0808GainChronologicalFreshQuote.actual
