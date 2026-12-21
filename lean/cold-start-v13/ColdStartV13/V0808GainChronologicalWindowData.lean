import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMeasureContract
import ColdStartV13.V0808GainChronologicalNativeWindow
import ColdStartV13.V0808GainChronologicalSignedProfile
import ColdStartV13.V0808GainChronologicalTerminalUpper
import ColdStartV13.V0808GainChronologicalBookFrame
import ColdStartV13.V0808GainChronologicalMarkScheduled
import ColdStartV13.V0808GainChronologicalUpperScheduled

/-! Genuine chronological WindowData and the numeric bills, on the
literal chosen node of the original controller. Both Ω and Av use the
same tested direction and signed observed law but their own paid costs. -/
namespace ColdStartV13.V0808GainChronologicalWindowData
open Set Filter MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitCoefficientSplitArray (keep)
open VisitCoefficientWeightedTable (weighted)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitActualPathHessianPrice (pathRead pathRadius)
open VisitSparePhysical (precisionGain)
open VisitPrecisionAverage (endPoint)
open VisitGeneralMixedNormalize (price)
open VisitMatrixEntropyEndpoints (dimension)
open VisitTerminalCharts (clip clip_eq clip_meas)
open VisitLengthDensity (law)
open VisitLengthEnds (cutoffConstant)
open KineticCanonicalFisherHistory (canonicalFisher)
open RandomLengthDisintegration (pastLengths)
open ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open V0808GainB2SelectedAv (oldLikelihood)
open V0808GainMaximumReadback (Path t₀)
open V0808GainAllChartBook (height Material)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainChronologicalMixedMarks (direction firstMark secondMark)
open V0808GainChronologicalMixedWindowRead (payOne payTwo)
open V0808GainChronologicalJointPaid (Ωcoeff Avcoeff)
open V0808GainAvTail (bill)
open V0808GainIntegratedSignedOuter (WindowData)
open V0808GainStarChargeScalars (terminal)
open V0808PaidGainHessian (prior)
open ClockSurvivalTablePrice (survivalMeasure survivalMeasure_mass_le_one)
open OuterTableColumns (bracketMeasure)
open V0808GainChronologicalMeasureContract (real_integral)
open scoped ENNReal ContDiff BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "T" => ℝ×ℝ
local notation "N" C:max => physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1)

def mixed (C : Data d) (p : Path C) (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ζ : Reduction C.p C.H) (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ)
    (E : S C≃S C) (c : Fin (M C.p (C.H-1))→ℝ) (q : T) : ℝ :=
  let h := C.H-1
  let ξ := Precision.ξ C.A C.k C.κ
  let Λ := phaseLaw C.frame h ξ history (step+1)
  let _ : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  let k := oldLikelihood C h ξ history step
  let D := (lift (d:=d) c).adjoint
  let r := pathRadius (C.w p.start p.clock p.row).d
  let ζ₀ := (height C ▸ ζ : Reduction C.p (h+1))
  let s := clip (1/16) q.1
  let v := max 10 q.2
  let b := column ζ₀ s v
  let w := direction ζ₀ (u s) s v
  let O₁ := payOne (prior C) (r^2) D E (Fin.last (N C)) (k v) b w v
  let O₂ := payTwo (prior C) (r^2) D E (radial C).toContinuousLinearMap
    (radial C).symm.toContinuousLinearMap (Fin.last (N C)) (k v) b w v
  t₀ C p*(∫y,O₁ y+O₂ y ∂observed Λ ζ s v (height C) E)

theorem actual :
    ∃ K Amin : ℕ,∀ {d : ℕ} (C : Data d),Amin≤C.A →
    ∀ (p : Path C),p.row≠some none → ∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
    (ν : Measure (Space d)) [IsProbabilityMeasure ν] (ζ : Reduction C.p C.H)
    (u : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ), (∀i,Measurable (fun s=>u s i)) →
    (∀s∈Icc (0:ℝ) (1/16),∑i,(testedVector C (u s) i)^2≤4) →
    0<dimension (Fin d) → Real.log (dimension (Fin d))≤(C.L:ℝ) →
    ∀ (E : (State d (M C.p (C.H-1)))≃(State d (M C.p (C.H-1)))) (c : Fin (M C.p (C.H-1))→ℝ), Material C p.start p.clock p.row E c →
    ContDiff ℝ 3 E → ContDiff ℝ 3 E.symm → (∀y,(E y).1=y.1) →
    (∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y) →
    (∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z) →
    c (Fin.last (N C))=0 →
    let ρ := pathRadius (C.w p.start p.clock p.row).d
    0<ρ → ρ≤1 →
    (∀x y,(E (take (height C) (x,y))).1+(lift (d:=d) c).adjoint (E (take (height C) (x,y))).2=
      pathRead x (C.w p.start p.clock p.row).d (C.obs p.start p.clock p.row x) (keep y)) →
    (∀ (x z : (Space d)) (y : ArraySpace (Total C.p C.H+1) d) (b : Fin (M C.p (C.H-1))→ℝ),
      (∑i,(b i)^2)≤4 →
      ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
        ENNReal.ofReal (C.q⁻¹^100*C.a)*
          weighted p.start (fun i=>ENNReal.ofReal
            (VisitCoefficientRetainedRows.row C p.start p.clock x i y z))) →
    let h := C.H-1
    let ξ := Precision.ξ C.A C.k C.κ
    let Λ := phaseLaw C.frame h ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
    klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤ →
    let I := ENNReal.ofReal (canonicalFisher C.frame h ξ (V0808OldPositionFisher.potential C)
        (step+1) (pastLengths (step+1) history))
    let J := Data.excess Λ ν
    let T₀ := bill C step Λ ν I
    let ε := (2:ℝ)^(-4*(C.L:ℝ))
    let Cw := (10/9:ℝ)*(4*price K C.L (1/8) (1/2))*√(2:ℝ)
    let B := ENNReal.ofReal (C.q⁻¹^660)*(1+I+J)
    ∃ F G : T→ℝ≥0∞,
      Measurable (mixed C p history step ζ u E c) ∧ Measurable F ∧ Measurable G ∧
      (∀s∈Icc (0:ℝ) (1/16),WindowData C.L Cw (mixed C p history step ζ u E c)
        (fun q=>(F q).toReal) (fun q=>(G q).toReal) (fun _=>B.toReal) (fun _=>B.toReal) s) ∧
      (∫⁻s,∫⁻v,F (s,v) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        (9*(V0808GainSquareBills.P C+Ωcoeff C))*ENNReal.ofReal C.a*T₀ ∧
      (∫⁻s,∫⁻v,F (s,v) ∂bracketMeasure C.L ∂law d step)≤
        (9*(V0808GainSquareBills.A C+Avcoeff C))*ENNReal.ofReal C.a*T₀ ∧
      (∫⁻s,∫⁻v,G (s,v) ∂bracketMeasure C.L ∂survivalMeasure d step)≤
        4*(I+Ωcoeff C*ENNReal.ofReal C.a*T₀)+2*C.maximum step Λ+
          V0808GainSquareBills.P C*ENNReal.ofReal C.a*T₀+ENNReal.ofReal ε ∧
      (∫⁻s,∫⁻v,G (s,v) ∂bracketMeasure C.L ∂law d step)≤
        4*(I+Avcoeff C*ENNReal.ofReal C.a*T₀)+
        2*ENNReal.ofReal (cutoffConstant C.L*(C.maximum step Λ).toReal+
          (V0808GainTailNumerics.coeff C).toReal*C.a*T₀.toReal)+
          V0808GainSquareBills.A C*ENNReal.ofReal C.a*T₀+ENNReal.ofReal ε := by
  obtain ⟨K,hWindow⟩ := V0808GainChronologicalNativeWindow.actual
  obtain ⟨AM,hMark⟩ := V0808GainChronologicalMarkScheduled.actual
  obtain ⟨AU,hUpper⟩ := V0808GainChronologicalUpperScheduled.actual
  obtain ⟨AT,hTerminal⟩ := V0808GainChronologicalTerminalUpper.actual
  refine ⟨K,max AM (max AU AT),?_⟩
  intro d C hA p hStar history step ν _ ζ u mu hu hd hdL E c hMat hE hI hX hSp hShift hc
    r hr hr₁ hCtr hDis h ξ Λ hKL I J T₀ ε Cw B
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame h ξ history (step+1)).1
  have hξ : 0<ξ := (VisitPostChartClockRank.parameters C.hA (zero_le_one.trans C.hk) C.hku).2.1
  have hAM : AM≤C.A := (le_max_left _ _).trans hA
  have hAU : AU≤C.A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hAT : AT≤C.A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  let H := height C
  let τ := t₀ C p
  let k := oldLikelihood C h ξ history step
  let D := (lift (d:=d) c).adjoint
  have hD (z : (Space d)) : D (atom (Fin.last (N C)) z).2=0 := by
    change (lift (d:=d) c).adjoint (atom (Fin.last (N C)) z).2=0
    rw [V0808GainNativeSplitOrigin.Split.read_atom c _ _,hc,zero_smul]
  have hCert : V0808GainB2Pointwise.Certificate C (height C) E :=
    V0808GainAllRowB2Prices.certificate C p.start p.clock p.row E c hMat hX
  have hT : τ∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C p.start.property p.row
  have hτ : τ^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  obtain ⟨mk,hk⟩ := V0808CanonicalOldLikelihood.actual C.frame h hξ history step
  obtain ⟨m,book,hbook,e,hEd,hoff,he,hei,hPriced,hInv,hJet,hContract,hChart⟩ :=
    V0808GainChronologicalBookFrame.actual C p.start p.clock p.row hStar E c hMat
  let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
  let s' := fun q : T=>clip (1/16) q.1
  let v' := fun q : T=>max 10 q.2
  let b := fun q=>column ζ₀ (s' q) (v' q)
  let w := fun q=>direction ζ₀ (u (s' q)) (s' q) (v' q)
  let Γ := fun q=>observed Λ ζ (s' q) (v' q) H E
  let F₁ := fun q=>firstMark (prior C) (r^2) D E (k (v' q)) (b q) (w q) (v' q)
  let F₂ := fun q=>secondMark (prior C) (r^2) D E (radial C).symm.toContinuousLinearMap (k (v' q)) (b q)
  let F := fun q=>∫⁻y,ENNReal.ofReal (‖F₁ q y‖^2+‖F₂ q y‖^2) ∂Γ q
  let Δ := fun q=>V0808GainChronologicalDefectPaid.profile C H Λ ζ E D (r^2) k (s' q) (v' q)
  let R := fun q=>ENNReal.ofReal (τ^2)*
    V0808GainChronologicalSelectedStatic.profile C H Λ ζ E D r hr k (s' q) (v' q)
  let W := fun q=>∫⁻y,V0808GainChronologicalLengthB2.high C H E ζ u k τ (s' q) (v' q) y ∂Γ q
  let G₀ := fun q=>4*(I+Δ q)+2*R q+W q
  let G := fun q=>G₀ q+ENNReal.ofReal ε
  let Φ := mixed C p history step ζ u E c
  have mΦ : Measurable Φ := by
    have mS : Measurable s' := (clip_meas _).comp measurable_fst
    obtain ⟨_,_,hPhi⟩ := V0808GainChronologicalSignedProfile.actual C Λ H ζ Prod.fst Prod.snd
      measurable_fst measurable_snd (u ∘ s') (fun i=>(mu i).comp mS) (sq_pos_of_pos hr) D E hE hI k mk hk
    exact measurable_const.mul hPhi
  obtain ⟨mF,hFΩ,hFAv⟩ := hMark C hAM p hStar step Λ ν hKL I ζ E c hE hI hMat hX hSp hShift
    hDis hr hD u mu hu k mk hk
  obtain ⟨mD,mR,mW,mG₀,hGΩ,hGAv⟩ := hUpper C hAU p hStar step hξ history ν ζ E c hE hI hMat hX
    hShift hr hr₁ hCtr u mu hu hKL
  have mG : Measurable G := mG₀.add measurable_const
  have hPad (μ : Measure ℝ) (hμ : μ univ≤1) :
      (∫⁻s,∫⁻v,G (s,v) ∂bracketMeasure C.L ∂μ)≤
        (∫⁻s,∫⁻v,G₀ (s,v) ∂bracketMeasure C.L ∂μ)+ENNReal.ofReal ε := by
    let ρ := bracketMeasure C.L
    let : IsProbabilityMeasure ρ := VisitMixedBracketTail.bracket_probability (by exact_mod_cast C.pars.2.2)
    have hP (s : ℝ) : (∫⁻v,G (s,v) ∂ρ)=(∫⁻v,G₀ (s,v) ∂ρ)+ENNReal.ofReal ε := by
      unfold G
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    change (∫⁻s, (∫⁻v,G (s,v) ∂ρ) ∂μ) ≤ (∫⁻s, (∫⁻v,G₀ (s,v) ∂ρ) ∂μ)+ENNReal.ofReal ε
    rw [show (fun s => ∫⁻v,G (s,v) ∂ρ) = (fun s => (∫⁻v,G₀ (s,v) ∂ρ)+ENNReal.ofReal ε) from funext hP]
    rw [lintegral_add_right _ measurable_const,lintegral_const]
    exact add_le_add le_rfl ((mul_le_mul' le_rfl hμ).trans_eq (mul_one _))
  refine ⟨F,G,mΦ,mF,mG,?_,hFΩ,hFAv,
    (hPad _ (survivalMeasure_mass_le_one d step)).trans (add_le_add hGΩ le_rfl),
    (hPad _ (by rw [measure_univ])).trans (add_le_add hGAv le_rfl)⟩
  intro s hs
  obtain ⟨hFin,hTailF,hTailG⟩ := hTerminal C hAT p hStar step Λ ν hKL I ζ E c hE hI hMat hX hSp
    hShift hDis hr hr₁ hD u k mk hk hs (hu s hs)
  have hFF (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) :
      F (s,v)≠⊤ ∧ Δ (s,v)≠⊤ ∧ R (s,v)≠⊤ ∧ W (s,v)≠⊤ := by
    have he : s' (s,v)=s := clip_eq hs
    simpa only [F,Δ,R,W,F₁,F₂,Γ,b,w,he,v'] using hFin v hv
  have hGG (v : ℝ) (hv : v∈Icc (10:ℝ) (endPoint C.L+2)) : G (s,v)≠⊤ := by
    obtain ⟨_,dFin,rFin,wFin⟩ := hFF v hv
    have iFin : I≠⊤ := ENNReal.ofReal_ne_top
    unfold G G₀
    finiteness
  constructor
  · intro n hn v hv
    have hv₁ : 10≤v := by linarith [hv.1,show (0:ℝ)≤n by positivity]
    have hvEnd : v≤endPoint C.L+2 := by
      have hn' : (n:ℝ)+1≤100*(C.L:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hn)
      unfold endPoint
      linarith [hv.2]
    have hvL : v≤100*(C.L:ℝ)+13 := by unfold endPoint at hvEnd;linarith
    obtain ⟨hFv,hDv,_,_⟩ := hFF v ⟨hv₁,hvEnd⟩
    have ht := hWindow C H history step ν ζ (u s) hs hr hr₁
      (le_add_of_nonneg_right (Nat.cast_nonneg n)) hv hT.1 hτ p.start.property p.clock
      hd hdL hvL D hD book hbook hoff e he hei
    dsimp only at ht
    rw [←hEd] at ht
    have hFv' : (∫⁻y,ENNReal.ofReal (‖F₁ (s,v) y‖^2+‖F₂ (s,v) y‖^2) ∂Γ (s,v))≠⊤ := hFv
    have he : s' (s,v)=s := clip_eq hs
    have hv' : v' (s,v)=v := max_eq_right hv₁
    have hFv'' := hFv'
    simp only [F₁,F₂,Γ,b,w,he,hv'] at hFv''
    have hDv' := hDv
    simp only [Δ,he,hv'] at hDv'
    have hWin := ht hX hPriced hInv hJet hContract hChart hCert (hu s hs) hKL hFv'' hDv'
    have hEq (q : ℝ) : Φ (s,q)=
        τ*(∫y,(payOne (prior C) (r^2) D E (Fin.last (N C)) (k (max 10 q))
            (column ζ₀ s (max 10 q)) (direction ζ₀ (u s) s (max 10 q)) (max 10 q) y+
          payTwo (prior C) (r^2) D E (radial C).toContinuousLinearMap
            (radial C).symm.toContinuousLinearMap (Fin.last (N C)) (k (max 10 q))
            (column ζ₀ s (max 10 q)) (direction ζ₀ (u s) s (max 10 q)) (max 10 q) y)
          ∂observed Λ ζ s (max 10 q) H E) := by unfold Φ mixed;dsimp only;rw [clip_eq hs]
    change IntegrableOn (fun q => Φ (s,q)) (Icc (10+(n:ℝ)) (10+(n:ℝ)+1)) ∧
      (∫ q in Icc (10+(n:ℝ)) (10+(n:ℝ)+1), |Φ (s,q)|) ≤
        Cw * √(F (s,v)).toReal * √(G (s,v)).toReal
    simp_rw [hEq]
    have hHigh (y : State d (M C.p (C.H-1))) :
        V0808GainChronologicalLengthB2.high C H E ζ u k τ s v y =
          V0808GainChronologicalLengthB2.high C H E ζ (fun _ => u s) k τ s v y := rfl
    simpa only [Cw,F,G,G₀,Δ,R,W,F₁,F₂,Γ,b,w,he,hv',hHigh,k,Λ,I,ε] using hWin
  · have hDom : ∀ᵐv ∂terminal C,v∈Icc (10:ℝ) (endPoint C.L+2) :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun v hv=>
        ⟨by have h := hv.1;unfold endPoint at h;linarith [show (0:ℝ)≤C.L by positivity],hv.2⟩)
    have hB : B≠⊤ := by
      have hI : I≠⊤ := ENNReal.ofReal_ne_top
      have hJ : J≠⊤ := ENNReal.ofReal_ne_top
      unfold B
      finiteness
    have hF' : (∫⁻v,F (s,v) ∂terminal C)≤2*B := by
      simpa only [F,F₁,F₂,Γ,b,w,s',v',clip_eq hs] using hTailF
    have hG' : (∫⁻v,G (s,v) ∂terminal C)≤2*B := by
      simpa only [G,G₀,Δ,R,W,Γ,s',v',clip_eq hs] using hTailG
    obtain ⟨iF,bF⟩ := real_integral (terminal C) (fun v=>F (s,v))
      (mF.comp (measurable_const.prodMk measurable_id)) (hDom.mono (fun v hv=>(hFF v hv).1)) hB hF'
    obtain ⟨iG,bG⟩ := real_integral (terminal C) (fun v=>G (s,v))
      (mG.comp (measurable_const.prodMk measurable_id)) (hDom.mono hGG) hB hG'
    exact ⟨iF,iG,bF,bG⟩

end
end ColdStartV13.V0808GainChronologicalWindowData
#assert_standard_axioms ColdStartV13.V0808GainChronologicalWindowData.actual
