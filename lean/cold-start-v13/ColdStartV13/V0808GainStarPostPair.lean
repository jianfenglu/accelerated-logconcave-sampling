import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarPreshearPayoff
import ColdStartV13.V0808GainNormalizedAngularMarks
import ColdStartV13.V0808GainEndpointStarMaterial
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw

/-! Pull the literal signed high pair back through the actual
post-star shear. The old normalized price and chart do not change. -/
namespace ColdStartV13.V0808GainStarPostPair
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitStackAuxiliaryFullLabels (M size slot)
open VisitActualTraceSlots (physicalCount)
open VisitTerminalAllNodeTape (B)
open VisitTerminalFullArrayPack (native)
open VisitStackAuxiliaryBPNativeShear (shearPack shearAmbient)
open VisitTerminalActualUpperLaw (pack unpack equiv)
open VisitStackAuxiliaryBPObservedMarks (U U_continuous)
open VisitStackAuxiliaryBPAmbientScore (rel position)
open V0808GainStarPreshearPayoff (pos starCoeff)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualAngularMixed (Z)
open VisitAmbientGainPDE (raw raw_jets)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed take measurable_take)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitNativeTranslatedReference (ref)
open VisitNativeTraceRead (peek)
open VisitSparePhysical (precisionGain)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open V0808PaidGainHessian (prior)
open GaussianConvolution (smoothedPotential smoothedPotential_contDiff)
open private raw_normalized from ColdStartV13.V0808GainNormalizedAngularMarks
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "r" => (1-(1/2:ℝ)^2)

set_option maxHeartbeats 1200000 in
theorem actual (C : Data d) (H : C.H=h+1) (E₀ : B C.p h d≃B C.p h d)
    (hE : ContDiff ℝ 3 (native E₀)) (hI : ContDiff ℝ 3 (native E₀).symm)
    (hP : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))))
    (hPI : ContDiff ℝ 3 (native (E₀.trans (shearPack (1/2)))).symm)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (s p : ℝ) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀y,0<k y)
    (c : Fin (M C.p h)→ℝ) (hc : c=starCoeff C.p h) :
    let E := native E₀
    let F := native (E₀.trans (shearPack (1/2)))
    let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
    let g := obs F (raw k b)
    let J := smoothedPotential (prior C) (Real.sqrt r)
    let L := fun y=>Real.log (obs E (raw k b) y/ref (prior C) r (lift c).adjoint y)
    (∫y,⟪U (g ∘ unpack) J (pack y),observedMark k p b F y⟫_ℝ ∂observed Λ ζ s p H F)=
      ∫y,⟪pos L y,(precisionGain p)⁻¹ • Z k b E y⟫_ℝ ∂observed Λ ζ s p H E := by
  intro E F b g J L
  let Sₗ : S C→L[ℝ]S C :=
    ((fst ℝ X (A C))+(1/2:ℝ) • peek (slot (p:=C.p) (h:=h) none)).prod (snd ℝ X (A C))
  have hFac : ⇑F=Sₗ ∘ E := VisitStackAuxiliaryBPNativeShear.factor E₀ (1/2)
  have hInv (y : S C) : F.symm (Sₗ y)=E.symm y := by
    have h : F (E.symm y)=Sₗ y := by
      rw [show F (E.symm y)=(Sₗ ∘ E) (E.symm y) from congrFun hFac _]
      simp only [Function.comp_apply,Equiv.apply_symm_apply]
    rw [←h,F.symm_apply_apply]
  obtain ⟨hR,hRP⟩ := raw_jets k hk hK b
  let m := vol d (M C.p h)
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  have hG : ContDiff ℝ 2 g ∧ (∀y : S C,0<g y) :=
    (VisitFullArrayChart.positive_C2_density_of_chart m F hP hPI (raw k b) hR hRP).2
  have hJC : ContDiff ℝ 2 J := smoothedPotential_contDiff (prior C) (Real.sqrt_pos.mpr (by norm_num : 0<r))
  have hJ := hJC.differentiable (by norm_num)
  have hrc : 1-(∑ i,(c i)^2)=r := by
    rw [hc,V0808GainStarPreshearPayoff.mass]
  have hLog : rel g J ∘ Sₗ=L := by
    have hClosed := V0808GainStarPreshearPayoff.likelihood (prior C) E₀ hE hI hP hPI (raw k b) hR hRP c hc
    change rel g J ∘ shearAmbient (p:=C.p) (h:=h) (1/2)=L
    simpa only [hrc] using hClosed
  have hDiff := VisitStackAuxiliaryBPAmbientScore.differentiable g hG.1 hG.2 J hJ
  have hPU (y : S C) : U (g ∘ unpack) J (pack (Sₗ y))=pos L y := by
    let I := inl ℝ X (A C)
    have hI₀ (v : X) : Sₗ (I v)=I v := by
      apply Prod.ext
      · change v+(1/2:ℝ) • peek (slot (p:=C.p) (h:=h) none) (v,0)=v
        simp [peek]
      · rfl
    have hP₀ : unpack (pack (Sₗ y))=Sₗ y :=
      (equiv d (physicalCount C.p h+size C.p h)).symm_apply_apply (Sₗ y)
    apply ext_inner_right ℝ
    intro v
    rw [position g hG.1 hG.2 J hJ,hP₀,pos,toDual_symm_apply]
    change fderiv ℝ (rel g J) (Sₗ y) (I v)=fderiv ℝ L y (I v)
    have hDer := ((hDiff (Sₗ y)).hasFDerivAt.comp y Sₗ.hasFDerivAt).fderiv
    rw [hLog] at hDer
    rw [hDer,ContinuousLinearMap.comp_apply,hI₀]
  have hZ (y : S C) : observedMark k p b F (Sₗ y)=(precisionGain p)⁻¹ • Z k b E y := by
    have hβ : precisionGain p≠0 :=
      (Real.sqrt_pos.mpr (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
    rw [raw_normalized k b E y p hβ,smul_smul,inv_mul_cancel₀ hβ,one_smul]
    unfold observedMark
    rw [hInv]
  have hLaw : (observed Λ ζ s p H E).map Sₗ=observed Λ ζ s p H F := by
    let W := VisitStackAuxiliaryFixedLengthObservedLaw.wide Λ ζ s p
    change ((W.map (E ∘ take H)).map Sₗ)=W.map (F ∘ take H)
    rw [Measure.map_map Sₗ.continuous.measurable (hE.continuous.measurable.comp (measurable_take H)),hFac]
    rfl
  have hCU : Continuous (fun y=>U (g ∘ unpack) J (pack y)) :=
    (U_continuous _ (hG.1.comp (equiv d _).symm.contDiff) (fun q=>hG.2 _) J hJC).comp
      (equiv d _).continuous
  have hCZ := VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b F hPI.continuous k hk hK
  rw [←hLaw,integral_map Sₗ.continuous.measurable.aemeasurable
    (hCU.inner hCZ).measurable.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    change ⟪U (g ∘ unpack) J (pack (Sₗ y)),observedMark k p b F (Sₗ y)⟫_ℝ =
      ⟪pos L y,(precisionGain p)⁻¹ • Z k b E y⟫_ℝ
    rw [hPU y,hZ y])

end
end ColdStartV13.V0808GainStarPostPair
#assert_standard_axioms ColdStartV13.V0808GainStarPostPair.actual
