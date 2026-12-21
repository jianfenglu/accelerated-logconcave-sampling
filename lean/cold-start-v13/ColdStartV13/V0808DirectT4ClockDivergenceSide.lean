import ColdStartV13.V0808DirectT4ClockSpareThird
import ColdStartV13.V0808DirectT4ClockWindowH
import ColdStartV13.VisitHardWindowEnergy

/-! Exact conditional position-adjoint energy on the actual high
Gaussian side. The upper density is the original normalized one,
and G is the original pinned lower log density for every precision. -/
namespace ColdStartV13.V0808DirectT4ClockDivergenceSide
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped MeasureTheory ContDiff ENNReal Gradient
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitMatrixPositionCutoff (localDiv scoreCost)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR)
open ColdStartV13.VisitPositionClockMarker (selectedBlock)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808MixedT4NativeQ (w retained_mass_bounds)
open ColdStartV13.V0808MixedT4PhysicalLower (loLog)
open ColdStartV13.V0808MixedT4RawNativeMultiplier (chosen native_contract)
open ColdStartV13.V0808MixedHeldNormalizedScheduledJet (normalized)
open ColdStartV13.V0808DirectT4ClockWindowH (eu)
open ColdStartV13.V0808DirectT4ClockFaceBills (H N)
open ColdStartV13.V0808DirectT4ClockLowerNativeBorel (G log_C2)
open ColdStartV13.V0808DirectT4ClockHighLawBind (upper)
open ColdStartV13.VisitRetainedPositionScore (upperPositionScore)
open ColdStartV13.VisitFreshThirdCalculus (second_norm third_norm)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.HeatEquation (density_integrable_volume)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" => X×X
local notation "V" => (volume : Measure X)

private theorem reference_integrable (D : Inputs d) {t : ℝ}
    (ht : t∈Icc (0:ℝ) (1/2)) (b : D.Erased) :
    Integrable (fun x=>Real.exp (-(D.heatField t b x))) V := by
  let h := t • D.rootMap.adjoint b
  let r := 1-t^2
  let : IsProbabilityMeasure D.reference := D.reference_probability
  have hr : 0<r := by
    dsimp only [r]; nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have he : (fun x=>Real.exp (-(D.heatField t b x)))=fun x=>density D.reference r (x+h) := by
    funext x
    change Real.exp (-(-Real.log (density D.reference r (x+h))))=_
    rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos D.reference hr).2 _)]
  rw [he]
  exact (density_integrable_volume D.reference hr).comp_add_right h

set_option maxHeartbeats 4300000 in
set_option maxSynthPendingDepth 16 in
set_option synthInstance.maxSize 2048 in
/-- Actual divergence and its energy on the true native high side. -/
theorem actual (D : Inputs d) (hξ : 0<D.ξ) (hpaths : Function.Injective D.paths)
    {t a v : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (E : D.Ambient≃D.Ambient) (he : D.Chart t E) (hE : ContDiff ℝ 3 E)
    (hEi : ContDiff ℝ 3 E.symm) (rv : D.Factor E v)
    (χ : ℝ→ℝ) (hm : Measurable χ) (hn : ∀ p,0≤χ p ∧ χ p≤1)
    (b : D.Erased) (hb : peek D.spare ((0:X),b)=0)
    (μ : Measure S) [IsFiniteMeasure μ] :
    let J := D.heatField t b
    let U := upper D rv t b
    let F := normalized D.spare rv.fullDensity b
    let T := fun o=>selectedBlock (w D E t b) D.retainedMass a v χ o
    let Δ := fun z : S=>localDiv (std (I:=Fin d)) (gradient J) (sourceR (N D E b) (T z.2)) z.1
    μ=(Measure.prod V V).withDensity (fun z=>ENNReal.ofReal (F z)) →
    (∀ z,F z=Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2))) →
    (∀ z,U z.1 z.2=loLog D t rv.fullDensity b z) →
    (∃ C k : ℝ,0<C ∧ 0<k ∧ ∀ z : S,F z≤C*Real.exp (-k*‖z‖^2)) →
    ContDiff ℝ 2 (Function.uncurry U) →
    (∀ z : S,upperPositionScore U z.1 z.2=D.highFaceMark t rv.fullDensity (b,z)) →
    Integrable (fun z=>‖Δ z‖^2) μ ∧
      (∫ z,‖Δ z‖^2 ∂μ)≤100*(∫ z,H D E ht a v χ (b,z)+‖T z.2 z.1‖^2*eu D rv t (b,z) ∂μ) := by
  intro J U F T Δ hμ hDen hL hTail hU hPos
  obtain ⟨C,k,hC,hk,hC₀⟩ := hTail
  obtain ⟨hJ,hPSD,A,hA,hJD⟩ := V0808DirectT4ClockHeatReference.fixed_side D ht b
  obtain ⟨hN,B,hB,hND⟩ := V0808DirectT4ClockRootChosen.fixed_side D ht E he b
  have hv₀ : 10≤v := by linarith only [ha,hv.1]
  obtain ⟨C₁,hC₁,hUD⟩ := V0808DirectT4ClockUpperRelative.fixed_side D hξ hpaths ht hv₀ E he rv
    b (hJ.differentiable (by norm_num)) hA (fun x=>(hJD x).1)
  obtain ⟨C₂,hC₂,hW⟩ := V0808DirectT4ClockSpareThird.actual D hξ hpaths E ht he b hb
  let P := A+B+C₁+C₂
  have hP : 0≤P := by dsimp [P]; positivity
  have wide (c : ℝ) (hc : c≤P) (x : X) : c≤P*(1+‖x‖)^13 := by
    have hx : (1:ℝ)≤1+‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    exact hc.trans (le_mul_of_one_le_right hP (one_le_pow₀ hx))
  have h₁ (x : X) : ‖fderiv ℝ (fderiv ℝ J) x‖≤P*(1+‖x‖)^13 :=
    ((hJD x).2).trans (wide A (by dsimp [P]; linarith) x)
  have h₂ (x : X) : ‖fderiv ℝ (N D E b) x‖≤P*(1+‖x‖)^13 :=
    (hND x).trans (wide B (by dsimp [P]; linarith) x)
  have h₃ (z : S) : ‖fderiv ℝ (Function.uncurry U) z‖≤P*(1+‖z‖)^13 := by
    have hEq : Function.uncurry U=loLog D t rv.fullDensity b := funext hL
    rw [hEq]
    have hz : 1≤1+‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
    have hn13 : (1:ℕ)≤13 := by omega
    have hGrow : 1+‖z‖≤(1+‖z‖)^13 := by
      simpa only [pow_one] using pow_le_pow_right₀ hz hn13
    have hC₁P : C₁≤P := by dsimp [P]; linarith
    exact (hUD z).trans (mul_le_mul hC₁P hGrow (by positivity) hP)
  have hNop (x : X) : ‖N D E b x‖≤1 := (native_contract D ht E he).2 (x,b)
  have hC₂P : C₂≤P := by dsimp [P]; linarith
  let w₀ := w D E t b
  let g := fun p=>G D E t (p,b)
  have hg (p : ℝ) : ContDiff ℝ 2 (g p) := log_C2 D hξ hpaths E ht he hE hEi (p,b)
  have hw : (fun p=>momScore (g p))=w₀ := rfl
  have hB₁ (j : ℕ) (hj : j≤3) (p : ℝ) (z : S) :
      ‖iteratedFDeriv ℝ j (w₀ p) z‖≤P*(1+‖z‖)^13 :=
    (((hW p).2 j hj z)).trans (mul_le_mul_of_nonneg_right hC₂P (by positivity))
  let r := fun z : ℝ×S=>((z.1,b),z.2)
  have mr : Measurable r := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  obtain ⟨_,_,mW₁,mW₂⟩ := V0808DirectT4ClockLowerCarrierJets.actual D hξ hpaths E ht he hE hEi
  have m₁ : Measurable (fun z : ℝ×S=>fderiv ℝ (w₀ z.1) z.2) := by
    convert mW₁.comp mr using 1
    funext z
    change fderiv ℝ (w D E t b z.1) z.2=
      fderiv ℝ (V0808DirectT4ClockLowerCarrierJets.W D E t (z.1,b)) z.2
    exact congrArg (fun F : S→X=>fderiv ℝ F z.2)
      (V0808DirectT4ClockLowerCarrierJets.exact_same D E t z.1 b hb).symm
  have m₂ : Measurable (fun z : ℝ×S=>fderiv ℝ (fderiv ℝ (w₀ z.1)) z.2) := by
    convert mW₂.comp mr using 1
    funext z
    change fderiv ℝ (fderiv ℝ (w D E t b z.1)) z.2=
      fderiv ℝ (fderiv ℝ (V0808DirectT4ClockLowerCarrierJets.W D E t (z.1,b))) z.2
    exact congrArg (fun F : S→X=>fderiv ℝ (fderiv ℝ F) z.2)
      (V0808DirectT4ClockLowerCarrierJets.exact_same D E t z.1 b hb).symm
  have m₃ : Measurable (fun z : ℝ×S=>fderiv ℝ (fderiv ℝ (fderiv ℝ (w₀ z.1))) z.2) := by
    apply V0808BorelSpatialJets.fderiv_joint
      (fun p=>fderiv ℝ (fderiv ℝ (w₀ p))) m₂
    exact fun p=>(((hW p).1.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hWPoly (p : ℝ) (z : S) :
      ‖fderiv ℝ (w₀ p) z‖≤P*(1+‖z‖)^13 ∧
      ‖fderiv ℝ (fderiv ℝ (w₀ p)) z‖≤P*(1+‖z‖)^13 ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (w₀ p))) z‖≤P*(1+‖z‖)^13 := by
    rw [←norm_iteratedFDeriv_one,second_norm,third_norm]
    exact ⟨hB₁ 1 (by omega) p z,hB₁ 2 (by omega) p z,hB₁ 3 (by omega) p z⟩
  obtain ⟨hc,hc'⟩ := retained_mass_bounds D
  have hμ' : μ=(Measure.prod V V).withDensity
      (fun z=>ENNReal.ofReal (Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2)))) := by
    rw [hμ]; congr 1; funext z; rw [hDen]
  have hQt : ∀ᵐ z ∂Measure.prod V V,
      Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z.1 z.2))≤C*Real.exp (-k*‖z‖^2) :=
    ae_of_all _ (fun z=>by rw [←hDen]; exact hC₀ z)
  have h := VisitHardWindowEnergy.actual_window_energy μ J hJ hPSD (reference_integrable D ht b)
    U hU (N D E b) hN hNop g hc hc' ha hv χ hm hn (fun p _=>hg p)
    hk hC.le hQt hμ' 13 hP h₁ h₂ h₃
  rw [hw] at h
  obtain ⟨_,hDiv,_,hCost⟩ := h (fun p _=>(hW p).1) m₁ m₂ m₃ (fun p _ z=>hWPoly p z)
  refine ⟨hDiv,?_⟩
  apply hCost.trans_eq
  congr 1
  apply integral_congr_ae (ae_of_all _ fun z=>?_)
  let H₀ := VisitGramGeometry.hsSq (std (I:=Fin d))
    ((V0808DirectT4ClockFaceBills.M D E ht b z.1).comp (T z.2 z.1)) +
      VisitPositionClockMarker.localClockJet w₀ D.retainedMass a v χ z.1 z.2
  have hH : H D E ht a v χ (b,z)=H₀ :=
    V0808DirectT4ClockFaceBills.at_carrier D E ht a v χ b hb z
  rw [hH]
  change H₀+‖T z.2 z.1‖^2*‖gradient (fun x=>U x z.2) z.1‖^2=
    H₀+‖T z.2 z.1‖^2*‖D.highFaceMark t rv.fullDensity (b,z)‖^2
  exact congrArg (fun Y : X=>H₀+‖T z.2 z.1‖^2*‖Y‖^2) (hPos z)

end
end ColdStartV13.V0808DirectT4ClockDivergenceSide
#assert_standard_axioms ColdStartV13.V0808DirectT4ClockDivergenceSide.actual
