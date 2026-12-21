import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitNativeArrayBilinear
import ColdStartV13.VisitActualAngularMixed
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitPricedObservedScore
import ColdStartV13.VisitRawScoreGainVelocity
import ColdStartV13.VisitTameIntegrand
import ColdStartV13.VisitFullArrayThirdChart

/-! Individual mixed contractions, not just their sum, are integrable
on the true compact lower law. This is an analytic L¹ fact, not a
high-price estimate, and uses only the same priced compact chart and
raw log jets as the signed derivative. -/
namespace ColdStartV13.V0808GainPairedSignedMoment
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualAngularMixed (Z correction)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitNativeArrayBilinear (B G)
open ColdStartV13.VisitAmbientGainPDE (full raw)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.VisitStackThirdCalculus (PricedThird)
open ColdStartV13.VisitDensityRatioCalculus (RatioTwo)
open ColdStartV13.VisitPricedObservedScore (jet_linear jet_sub jet_add priced_observed_score)
open ColdStartV13.VisitPricedGainFlux (djet)
open ColdStartV13.VisitRawLogPrice (ratio_jet)
open ColdStartV13.VisitJetPolyPrice (Jet mono)
open ColdStartV13.VisitTestedScorePrice (relative_jet reference_ratio)
open ColdStartV13.VisitTameIntegrand (Tame)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ContDiff RealInnerProductSpace
noncomputable section

private theorem tame_inner {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E→F} (hf : Tame f) (hg : Tame g) :
    Tame (fun x=>⟪f x,g x⟫_ℝ) :=
  ⟨hf.cont.inner hg.cont,mono (VisitNativePairAdjoints.Poly.mul hf.price hg.price)
    (fun x=>by simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f x) (g x))⟩

/-- A bounded polynomial times the actual law controls the absolute
integral of either individual contraction without a side price. -/
theorem bil_integrable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : HasMoment μ)
    {f g : E→F} (hf : Jet f) (hg : Jet g) (u v : E) :
    Integrable (fun x=>B f g x u v) μ := by
  change Integrable (fun x=>⟪fderiv ℝ f x v,fderiv ℝ g x u⟫_ℝ+
    ⟪fderiv ℝ f x u,fderiv ℝ g x v⟫_ℝ) μ
  exact ((tame_inner ((Tame.jac hf).apply (Tame.const v)) ((Tame.jac hg).apply (Tame.const u))).add
    (tame_inner ((Tame.jac hf).apply (Tame.const u)) ((Tame.jac hg).apply (Tame.const v)))).int μ hμ

variable {n d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n

theorem jets (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : PricedThird E) (hIP : Priced E.symm) (hI : ContDiff ℝ 3 E.symm)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hK : ∀x,0<k x)
    (b t : Fin n→ℝ) (hb : (lift (d:=d) b).adjoint.comp (lift b)=ContinuousLinearMap.id ℝ X)
    (hRaw : RatioTwo (raw (n:=n) k b)) (p : ℝ) (_hp : precisionGain p≠0) (R Ri : A→L[ℝ]A) :
    let β := precisionGain p
    let z := observedMark k p b E
    let f := obs E (raw k b)
    let L := fun y=>Real.log (f y/ref P r D y)
    let H := fun y=>G L y-lift b (Z k b E y)
    let W := correction k b t E
    let U₁ := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
    ContDiff ℝ 2 L ∧ Jet z ∧ Jet H ∧ Jet W ∧ Jet U₁ ∧ Jet (R ∘ W) ∧ Jet (Ri ∘ H) := by
  intro β z f L H W U₁
  have hIP' := hIP
  obtain ⟨_,_,hInv⟩ := hIP'
  let Q := lift (d:=d) b
  let U := (inr ℝ X A).comp Q
  let T := (compL ℝ X S ℝ).flip U
  let V := (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J := V.comp T
  let cA := Q.adjoint.comp (snd ℝ X A)
  let P₀ := fderiv ℝ (Real.log ∘ raw k b)
  have hP₀ : Jet P₀ := ratio_jet hRaw
  have hM : VisitGainNativeSpare.momentum k b = fun y=>cA y+J (P₀ y) := by
    funext y
    exact VisitRawScoreGainVelocity.column_score k hk hK b hb y.1 y.2
  have hZ : Jet (Z k b E) := by
    unfold Z
    rw [hM]
    exact (jet_add (jet_linear cA) (Jet.linear_after J hP₀)).comp_lip hInv.lip (hI.of_le (by norm_num))
  have hz : Jet z := by
    let Sβ := β⁻¹ • ContinuousLinearMap.id ℝ X
    have he : z=Sβ ∘ Z k b E := by
      funext y
      simp only [z,Sβ,β,observedMark,VisitActualPhaseMomentumL2.score,VisitActualNativeMomentumEnergy.rawRead,Z,
        Function.comp_apply,VisitGainNativeSpare.momentum,gradient,smul_apply,ContinuousLinearMap.id_apply,map_smul]
    rw [he]
    exact Jet.linear_after Sβ hZ
  have hW₀ := VisitRawScoreGainVelocity.raw_vel_jet k hk hK b t hb hP₀
  have hR : Jet (push E (full k b t)) :=
    ((djet hE.smooth hE.price).comp_lip hInv.lip (hI.of_le (by norm_num))).apply
      (hW₀.comp_lip hInv.lip (hI.of_le (by norm_num)))
  have hW : Jet W :=
    jet_sub (Jet.linear_after (snd ℝ X A) hR) (Jet.linear_after (lift t) hZ)
  let m := vol d n
  let : m.IsAddHaarMeasure := by unfold m vol; infer_instance
  obtain ⟨_,hf,hF⟩ := VisitFullArrayChart.positive_C2_density_of_chart m E hE.smooth hI _ hRaw.smooth hRaw.pos
  have hObs := priced_observed_score E hE hIP hI (raw k b)
    (hRaw.smooth.differentiable (by norm_num)) hRaw.pos hP₀
  have hRef : RatioTwo (ref P r D) := reference_ratio P hr D
  have hLF : ContDiff ℝ 2 L := (hf.div hRef.smooth (fun y=>(hRef.pos y).ne')).log
    (fun y=>(div_pos (hF y) (hRef.pos y)).ne')
  have hL := relative_jet f (ref P r D) (hf.differentiable (by norm_num))
    (hRef.smooth.differentiable (by norm_num)) hF hRef.pos hObs (ratio_jet hRef)
  let M := ((toDual ℝ A).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((compL ℝ A S ℝ).flip (inr ℝ X A))
  have hG : Jet (G L) := Jet.linear_after M hL
  have hH : Jet H := jet_sub hG (Jet.linear_after (lift b) hZ)
  have hU₁ : Jet U₁ := Jet.linear_after (β • ContinuousLinearMap.id ℝ X)
    (jet_add (Jet.linear_after (lift b).adjoint hW) (Jet.linear_after (lift t).adjoint hH))
  exact ⟨hLF,hz,hH,hW,hU₁,Jet.linear_after R hW,Jet.linear_after Ri hH⟩

end
end ColdStartV13.V0808GainPairedSignedMoment
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedMoment.bil_integrable
#assert_standard_axioms ColdStartV13.V0808GainPairedSignedMoment.jets
#print axioms ColdStartV13.V0808GainPairedSignedMoment.jets
