import ColdStartV13.V0808DirectT4ClockFaceBills
import ColdStartV13.V0808DirectT4ClockPriceOnNativeLower
import ColdStartV13.V0808DirectT4ClockHighLawBind
import ColdStartV13.V0808DirectT4ClockLowerRelative
import ColdStartV13.V0808MixedT4UpperL2

/-! Actual numeric H-price on the original high padded law. The high
conditional kernels come from its NativeFactor, never from the lower law. -/
namespace ColdStartV13.V0808DirectT4ClockWindowH
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ENNReal ContDiff MeasureTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionClockMarker (selectedBlock localClockJet)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw sideKernel sectional)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized carrier)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
open ColdStartV13.V0808DirectT4ClockPhysicalDensity (prior retainedA)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G)
open ColdStartV13.V0808DirectT4ClockHighLawBind (upper)
open ColdStartV13.V0808DirectT4ClockFaceBills (N M H Ew)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X
local notation "V" => (volume : Measure X)

def eu (D : Inputs d) {E : D.Ambient≃D.Ambient} {v : ℝ} (rv : D.Factor E v)
    (t : ℝ) (q : D.Erased×Z) : ℝ := ‖D.highFaceMark t rv.fullDensity q‖^2

private theorem enlarge (x : X) {B D₁ : ℝ} (hB : 0≤B) (hD : B≤D₁) :
    B≤D₁*(1+‖x‖)^1 := by
  rw [pow_one]
  exact hD.trans (le_mul_of_one_le_right (hB.trans hD) (le_add_of_nonneg_right (norm_nonneg x)))

set_option maxHeartbeats 4100000 in
private theorem on_side (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0) (ν : Measure X) [IsProbabilityMeasure ν] :
    let κ := prior D.spare rv.unitDensity b
    let β := absoluteGain D.retainedMass v
    let J := D.heatField t b
    let U := upper D rv t b
    let F := normalized D.spare rv.fullDensity b
    let μ := ν ⊗ₘ observe κ β
    μ=sideLaw D.spare rv.fullDensity b →
    (∀ z : Z,F z=Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2))) →
    (∀ z : Z,U z.1 z.2=loLog D t rv.fullDensity b z) →
    (∃ C k : ℝ,0<C ∧ 0<k ∧ ∀ z : Z,F z≤C*Real.exp (-k*‖z‖^2)) →
    ((fun p=>Function.uncurry (relativeJointLog κ (retainedA D.spare rv.unitDensity b J)
      (Real.exp (-ouPrecisionClock D.retainedMass v p)*β)))
        =ᵐ[(volume : Measure ℝ).restrict (Icc a (a+1))] (fun p=>G D E t (p,b))) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z : Z,upperPositionScore U z.1 z.2=D.highFaceMark t rv.fullDensity (b,z)) →
    (∀ (z : Z) (P : X→L[ℝ]X),weightedScore (κ z.1) P β z.2=P (w D E t b v z)) →
    Integrable (fun z=>H D E ht a v χ (b,z)) μ ∧
      (∫ z,H D E ht a v χ (b,z) ∂μ) ≤
        (4*v^2)*((∫ z,Ew D E ht v (b,z) ∂μ)+4*v^2*(∫ z,eu D rv t (b,z) ∂μ)) := by
  intro κ β J U F μ hμ hDen hL hTail hSame hU hPos hSpare
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  obtain ⟨C,k,hC,hk,hT⟩ := hTail
  obtain ⟨hJ,hPSD,B,hB,hJG⟩ := V0808DirectT4ClockHeatReference.fixed_side D ht b
  obtain ⟨hN,K,hK,hND⟩ := V0808DirectT4ClockRootChosen.fixed_side D ht E he b
  obtain ⟨A,hA,hAD⟩ := V0808DirectT4ClockUpperRelative.fixed_side D hξ hpaths ht hv₀
    E he rv b (hJ.differentiable (by norm_num)) hB (fun x=>(hJG x).1)
  let D₁ := B+K+A
  have hD₁ : 0≤D₁ := by dsimp only [D₁]; positivity
  have hBD : B≤D₁ := by dsimp only [D₁]; linarith only [hK,hA]
  have hKD : K≤D₁ := by dsimp only [D₁]; linarith only [hB,hA]
  have hAD' : A≤D₁ := by dsimp only [D₁]; linarith only [hB,hK]
  have hUeq : Function.uncurry U=loLog D t rv.fullDensity b := funext hL
  have hUD (z : Z) : ‖fderiv ℝ (Function.uncurry U) z‖≤D₁*(1+‖z‖)^1 := by
    rw [hUeq,pow_one]
    exact (hAD z).trans (mul_le_mul_of_nonneg_right hAD' (by positivity))
  have hJ₂ (x : X) : ‖fderiv ℝ (fderiv ℝ J) x‖≤D₁*(1+‖x‖)^1 :=
    ((hJG x).2).trans (enlarge x hB hBD)
  have hDN (x : X) (i : Fin d) : ‖fderiv ℝ (N D E b) x (std i)‖≤D₁*(1+‖x‖)^1 := by
    let L := fderiv ℝ (N D E b) x
    have hh : ‖L (std (I:=Fin d) i)‖≤K := by
      simpa only [(std (I:=Fin d)).norm_eq_one,mul_one] using
        ((L.le_opNorm (std i)).trans (mul_le_mul_of_nonneg_right (hND x) (norm_nonneg _)))
    exact hh.trans (enlarge x hK hKD)
  let q := fun z : Z=>ENNReal.ofReal (F z)
  have hμ' : μ=(Measure.prod V V).withDensity q := hμ
  have hTail' : ∀ᵐ z ∂Measure.prod V V,q z≤ENNReal.ofReal (C*Real.exp (-k*‖z‖^2)) :=
    ae_of_all _ (fun z=>ENNReal.ofReal_le_ofReal (hT z))
  have hDen' (z : Z) : q z=ENNReal.ofReal (Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2))) :=
    congrArg ENNReal.ofReal (hDen z)
  have hPaid := V0808DirectT4ClockPriceOnNativeLower.actual D hξ hpaths ht ha hv E he hE hEi rv
    b hb ν (N D E b) (hN.of_le (by norm_num)) χ hχM hχ q hk hC.le hTail' 1 hD₁
    hμ' hDen' hJ hPSD hJ₂ hDN hU hUD hSame
  let LL := fun z : Z=>hsSq (std (I:=Fin d)) ((M D E ht b z.1).comp
      (selectedBlock (w D E t b) D.retainedMass a v χ z.2 z.1))+
        localClockJet (w D E t b) D.retainedMass a v χ z.1 z.2
  have hLH : (fun z=>H D E ht a v χ (b,z))=LL :=
    funext (V0808DirectT4ClockFaceBills.at_carrier D E ht a v χ b hb)
  have hLW : (fun z : Z=>‖weightedScore (κ z.1) (M D E ht b z.1) β z.2‖^2)=
      fun z=>Ew D E ht v (b,z) := by
    funext z
    exact congrArg (fun u : X=>‖u‖^2) (hSpare z (M D E ht b z.1))
  have hLU : (fun z : Z=>‖upperPositionScore U z.1 z.2‖^2)=fun z=>eu D rv t (b,z) :=
    funext (fun z=>congrArg (fun u : X=>‖u‖^2) (hPos z))
  rw [hLH]
  change Integrable LL μ ∧ _≤_
  have hP₁ : Integrable LL μ := hPaid.1
  have hP₂ : (∫ z,LL z ∂μ) ≤
      (4*v^2)*((∫ z,‖weightedScore (κ z.1) (M D E ht b z.1) β z.2‖^2 ∂μ)+
        4*v^2*(∫ z,‖upperPositionScore U z.1 z.2‖^2 ∂μ)) := hPaid.2
  rw [hLW,hLU] at hP₂
  exact ⟨hP₁,hP₂⟩

set_option maxHeartbeats 4800000 in
theorem actual_face (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1) :
    let μ := (D.fullLaw E v).map (face D.spare)
    Integrable (H D E ht a v χ) μ ∧
      (∫ q,H D E ht a v χ q ∂μ)≤(4*v^2)*
        ((∫ q,Ew D E ht v q ∂μ)+4*v^2*(∫ q,eu D rv t q ∂μ)) := by
  intro μ
  let Γ := D.fullLaw E v
  let ν := ((D.unitLaw E).map (split D.spare)).fst
  let : IsProbabilityMeasure ν := rv.retainedProb
  let R := retainedSwap ν
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let κ := unitSpare D.spare rv.unitDensity
  let : IsMarkovKernel κ := rv.unitSpareMarkov
  let β := absoluteGain D.retainedMass v
  let K := sideKernel R κ β
  let : IsMarkovKernel K := V0808MixedHeldNormalizedSideLaw.sideKernel_markov R κ β
  have hFace : μ=R.fst ⊗ₘ K :=
    V0808InitialHeldSideFactor.actual D.spare Γ ν (observe κ β) rv.fullSplit
  have hMarg : Γ.map (fun y=>(face D.spare y).1)=R.fst := rv.sideMarginal
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hV : 0<v := by linarith
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hβ : β^2<1 := sub_pos.mp ((show 0<1/(2*v) by positivity).trans_le (physical_noise_lower hc hc' hv₀))
  have hj (b : D.Erased) : Continuous (D.heatField t b) :=
    (V0808DirectT4ClockFaceBills.heat_C2 D ht b).continuous
  have hD := V0808DirectT4ClockPhysicalDensity.actual D.spare (D.unitLaw E) Γ hβ rv (D.heatField t) hj
  have hP := V0808DirectT4ClockHighLawBind.actual D hξ hpaths ht hv₀ E he hE hEi rv hj
  have hSame := V0808DirectT4ClockLowerRelative.actual D hξ hpaths ht ha hv E he hE hEi rv
  have hC := carrier D.spare Γ
  rw [hMarg] at hD hP hSame hC
  have hH : Measurable (H D E ht a v χ) :=
    V0808DirectT4ClockFaceBills.H_measurable D hξ hpaths E ht ha hv he hE hEi χ (fun p=>(hχ p).2)
  have hW : Integrable (Ew D E ht v) μ :=
    (V0808DirectT4ClockFaceBills.Ew_integrable D hξ hpaths ht hv₀ E he hE hEi rv).2
  have hL := V0808MixedT4UpperL2.actual D hξ hpaths ht hv₀ E he rv
  have hU : Integrable (eu D rv t) μ :=
    (memLp_two_iff_integrable_sq_norm hL.2.aestronglyMeasurable).1 hL.2
  rw [hFace] at hW hU ⊢
  refine V0808DirectT4ClockJoin.joint_clock_price R.fst K
    (H D E ht a v χ) (Ew D E ht v) (eu D rv t) hH
    (V0808DirectT4ClockFaceBills.H_nonneg D E ht a v χ)
    (V0808DirectT4ClockFaceBills.Ew_nonneg D E ht v) (fun _=>sq_nonneg _) hW hU v ?_
  filter_upwards [hC,hD,hP,hSame] with b hb hd hp hs
  have hKb : K b=R.condKernel b ⊗ₘ observe (prior D.spare rv.unitDensity b) β :=
    sectional R κ β b
  rw [hKb]
  exact on_side D hξ hpaths ht ha hv E he hE hEi rv χ hχM hχ b hb (R.condKernel b)
    hd.1.symm hd.2.1 hd.2.2.1 hd.2.2.2 hs hp.1 hp.2.1 hp.2.2

def originalH (D : Inputs d) (E : D.Ambient≃D.Ambient) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (a v : ℝ) (χ : ℝ→ℝ) (y : D.Ambient) : ℝ :=
  let q := face D.spare y
  hsSq (std (I:=Fin d)) ((M D E ht q.1 q.2.1).comp
    (selectedBlock (w D E t q.1) D.retainedMass a v χ q.2.2 q.2.1))+
      localClockJet (w D E t q.1) D.retainedMass a v χ q.2.1 q.2.2

set_option maxHeartbeats 2800000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1) :
    let Γ := D.fullLaw E v
    Integrable (originalH D E ht a v χ) Γ ∧
      (∫ y,originalH D E ht a v χ y ∂Γ)≤(4*v^2)*
        ((∫ y,Ew D E ht v (face D.spare y) ∂Γ)+4*v^2*(∫ y,eu D rv t (face D.spare y) ∂Γ)) := by
  intro Γ
  let Φ := face (d:=d) D.spare
  have hΦ : Measurable Φ := face_meas D.spare
  obtain ⟨hI,hP⟩ := actual_face D hξ hpaths ht ha hv E he hE hEi rv χ hχM hχ
  have hAt : H D E ht a v χ ∘ Φ=originalH D E ht a v χ := by
    funext y
    have hb : peek D.spare ((0:X),(Φ y).1)=0 :=
      V0808DirectT4ClockLowerCarrierJets.clean_carrier D y.2
    exact V0808DirectT4ClockFaceBills.at_carrier D E ht a v χ (Φ y).1 hb (Φ y).2
  have hCI := hI.comp_measurable hΦ
  rw [hAt] at hCI
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  have hW := (V0808DirectT4ClockFaceBills.Ew_integrable D hξ hpaths ht hv₀ E he hE hEi rv).2
  have hU := (V0808MixedT4UpperL2.actual D hξ hpaths ht hv₀ E he rv).1.measurable
  have hHMap := integral_map hΦ.aemeasurable hI.aestronglyMeasurable
  have hWMap := integral_map hΦ.aemeasurable hW.aestronglyMeasurable
  have hUMap := integral_map (μ:=Γ) hΦ.aemeasurable
    (show AEStronglyMeasurable (eu D rv t) (Γ.map Φ) from (hU.norm.pow_const 2).aestronglyMeasurable)
  change (∫ q,H D E ht a v χ q ∂Γ.map Φ)≤(4*v^2)*
    ((∫ q,Ew D E ht v q ∂Γ.map Φ)+4*v^2*(∫ q,eu D rv t q ∂Γ.map Φ)) at hP
  rw [hHMap,hWMap,hUMap] at hP
  change (∫ y,(H D E ht a v χ ∘ Φ) y ∂Γ)≤_ at hP
  rw [hAt] at hP
  exact ⟨hCI,hP⟩

end
end ColdStartV13.V0808DirectT4ClockWindowH

#assert_standard_axioms ColdStartV13.V0808DirectT4ClockWindowH.actual_face
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockWindowH.actual
