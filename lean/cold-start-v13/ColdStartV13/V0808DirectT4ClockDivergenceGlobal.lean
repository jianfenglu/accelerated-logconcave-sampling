import ColdStartV13.V0808DirectT4ClockDivergenceBorel
import ColdStartV13.V0808MixedT4SignedWindowRead
import ColdStartV13.VisitAdjointSourcePricedPair

/-! Position-adjoint energy on the whole original high law. Integrate the
literal conditional div² price with a nonnegative measurable side
function; no uniform bound in the erased tape is presumed. -/
namespace ColdStartV13.V0808DirectT4ClockDivergenceGlobal
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory ContDiff ENNReal Gradient RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitMomentumRegression (absoluteGain physical_noise_lower)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808InitialHeldSideHaar (face face_meas)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob)
open ColdStartV13.V0808InitialHeldFromUnitAndHigh (observe)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare)
open ColdStartV13.V0808MixedHeldNormalizedSideLaw (sideLaw sideKernel sectional)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (carrier)
open ColdStartV13.V0808MixedT4NativeQ (retained_mass_bounds)
open ColdStartV13.V0808DirectT4ClockPhysicalDensity (prior)
open ColdStartV13.V0808DirectT4ClockFaceBills (H)
open ColdStartV13.V0808DirectT4ClockDivergenceBorel (div cost)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X

private theorem joint {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (τ : Measure A) [SFinite τ] (κ : Kernel A Z) [IsSFiniteKernel κ]
    (F G : A×Z→ℝ) (mF : Measurable F)
    (nF : ∀ q,0≤F q) (iG : Integrable G (τ ⊗ₘ κ))
    (hLocal : ∀ᵐ a ∂τ,Integrable (fun z=>F (a,z)) (κ a) ∧
      (∫ z,F (a,z) ∂κ a)≤∫ z,G (a,z) ∂κ a) :
    Integrable F (τ ⊗ₘ κ) ∧ (∫ q,F q ∂τ ⊗ₘ κ)≤∫ q,G q ∂τ ⊗ₘ κ := by
  let A₀ := fun a=>∫ z,F (a,z) ∂κ a
  let B₀ := fun a=>∫ z,G (a,z) ∂κ a
  have hB : Integrable B₀ τ := iG.integral_compProd
  have hA : Integrable A₀ τ := by
    apply hB.norm.mono' (mF.stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable
    exact hLocal.mono (fun a ha=>by
      rw [Real.norm_of_nonneg (integral_nonneg fun z=>nF (a,z))]
      exact ha.2.trans (le_abs_self _))
  have hFI : Integrable F (τ ⊗ₘ κ) := by
    apply (Measure.integrable_compProd_iff mF.aestronglyMeasurable).mpr
    refine ⟨hLocal.mono (fun _ h=>h.1),?_⟩
    simpa only [Real.norm_of_nonneg (nF _)] using hA
  refine ⟨hFI,?_⟩
  rw [Measure.integral_compProd hFI,Measure.integral_compProd iG]
  exact integral_mono_ae hA hB (hLocal.mono (fun _ h=>h.2))

set_option maxHeartbeats 4200000 in
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (χ : ℝ→ℝ) (hm : Measurable χ) (hn : ∀ p,0≤χ p ∧ χ p≤1) :
    let μ := (D.fullLaw E v).map (face D.spare)
    let A := div D E t a v χ
    let Q := cost D E t a v χ rv
    Integrable Q μ →
    Measurable A ∧ Integrable (fun z=>‖A z‖^2) μ ∧
      (∫ z,‖A z‖^2 ∂μ)≤100*((∫ z,H D E ht a v χ z ∂μ)+(∫ z,Q z ∂μ)) := by
  intro μ A Q hQ
  let Γ := D.fullLaw E v
  let ν := ((D.unitLaw E).map (split D.spare)).fst
  let R := retainedSwap ν
  let : IsProbabilityMeasure ν := rv.retainedProb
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
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hβ : β^2<1 := sub_pos.mp ((show 0<1/(2*v) by positivity).trans_le (physical_noise_lower hc hc' hv₀))
  have hj (b : D.Erased) : Continuous (D.heatField t b) :=
    (V0808DirectT4ClockFaceBills.heat_C2 D ht b).continuous
  have hD := V0808DirectT4ClockPhysicalDensity.actual D.spare (D.unitLaw E) Γ hβ rv (D.heatField t) hj
  have hP := V0808DirectT4ClockHighLawBind.actual D hξ hpaths ht hv₀ E he hE hEi rv hj
  have hC := carrier D.spare Γ
  rw [hMarg] at hD hP hC
  have hM := (V0808DirectT4ClockDivergenceBorel.actual D hξ hpaths ht ha hv E he hE hEi rv χ
    (fun p=>(hn p).2)).1
  have hH : Integrable (H D E ht a v χ) μ :=
    (V0808DirectT4ClockWindowH.actual_face D hξ hpaths ht ha hv E he hE hEi rv χ hm hn).1
  let G := fun z=>100*(H D E ht a v χ z+Q z)
  have hG : Integrable G μ := (hH.add hQ).const_mul 100
  have hLocal : ∀ᵐ b ∂R.fst,
      Integrable (fun z : S=>‖A (b,z)‖^2) (K b) ∧
        (∫ z : S,‖A (b,z)‖^2 ∂K b)≤∫ z : S,G (b,z) ∂K b := by
    filter_upwards [hC,hD,hP] with b hb hd hp
    have hK : K b=sideLaw D.spare rv.fullDensity b :=
      (sectional R κ β b).trans hd.1.symm
    obtain ⟨hi,hp'⟩ := V0808DirectT4ClockDivergenceSide.actual D hξ hpaths ht ha hv E he hE hEi
      rv χ hm hn b hb (K b) hK hd.2.1 hd.2.2.1 hd.2.2.2 hp.1 hp.2.1
    have hDiv (z : S) := V0808DirectT4ClockDivergenceBorel.at_carrier D E t a v χ b hb z
    have hCost (z : S) : Q (b,z) =
        ‖VisitPositionClockMarker.selectedBlock (V0808MixedT4NativeQ.w D E t b)
          D.retainedMass a v χ z.2 z.1‖^2*V0808DirectT4ClockWindowH.eu D rv t (b,z) := by
      unfold Q cost
      rw [V0808DirectT4ClockSelectedBorel.at_carrier D E t a v χ b hb z.2]
    have hEq : (fun z : S=>A (b,z))=_ := funext hDiv
    have hEqSq : (fun z : S=>‖A (b,z)‖^2)=_ :=
      congrArg (fun f : S→X=>fun z=>‖f z‖^2) hEq
    refine ⟨?_,?_⟩
    · rw [hEqSq]
      exact hi
    · rw [hEqSq]
      simpa only [←hCost,G,integral_const_mul] using hp'
  rw [hFace] at hG
  obtain ⟨hFI,hPrice⟩ := joint R.fst K (fun z=>‖A z‖^2) G (hM.norm.pow_const 2)
    (fun _=>sq_nonneg _) hG hLocal
  rw [←hFace] at hFI hPrice
  refine ⟨hM,hFI,?_⟩
  exact hPrice.trans_eq (by unfold G; rw [integral_const_mul,integral_add hH hQ])

end
end ColdStartV13.V0808DirectT4ClockDivergenceGlobal
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockDivergenceGlobal.actual
