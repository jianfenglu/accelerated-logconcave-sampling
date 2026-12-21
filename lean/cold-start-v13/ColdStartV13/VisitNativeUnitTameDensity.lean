import ColdStartV13.VisitTerminalUnitTaggedDensity
import ColdStartV13.VisitActualRawGaussianBounds
import ColdStartV13.VisitTameChartDensity
namespace ColdStartV13.VisitNativeUnitTameDensity
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitTerminalUnitSource ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitObservedPhaseTwoSided ColdStartV13.VisitAmbientGaussianBounds
open ColdStartV13.VisitActualRawGaussianBounds ColdStartV13.VisitTameChartDensity
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitGaussianChartTransport ColdStartV13.VisitStackPriceCalculus
open ColdStartV13.VisitRawFullDensity ColdStartV13.VisitFullArrayChart ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitGaussianSupply ColdStartV13.VisitObservedPhaseWhite ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableTree ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 1450000

/-- Strengthen the true Fresh β=1 density with the Gaussian and relative
gradient budgets available for the same physical refresh at full precision. -/
theorem raw {grid rows d : ℕ} {q L : ℝ} (F : Frame rows q L (Space d)) (depth : ℕ) {ξ : ℝ}
    (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (jstep H nw time : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ)
    (paths : Fin nw→List (Edge grid)) (hi : Function.Injective paths)
    (ζ : Fin (paddedRows grid H nw g₁ g₂).length→ℝ) (hζ₀ : ∀i,0≤ζ i) (hζ₁ : ∀i,ζ i≤1) :
    let n := (paddedRows grid H nw g₁ g₂).length+1
    let μ := inputLaw F depth ξ history jstep H nw time g₁ g₂ paths ζ
    ∃ f : State d n→ℝ, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1 := by
  intro n μ
  let ν := phaseLaw F depth ξ history (jstep+1)
  let : IsProbabilityMeasure ν := (phaseLaw_hasMoment F depth ξ history (jstep+1)).1
  let η := reduced (paddedCoeff grid H nw g₁ g₂) ζ
  let tags := actualMixedTags H time g₁ g₂ paths
  let Q := lift (d:=d) (spareCompletion η)
  let T : State d n→L[ℝ]Joint (Space d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Space d) (Space d)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).prod (Q.adjoint.comp (ContinuousLinearMap.snd ℝ _ _)))
  have h1 : momentumObservedLaw ν 1 (√(1-(1:ℝ)^2))=ν := by
    rw [show √(1-(1:ℝ)^2)=0 by norm_num, momentumObservedLaw]
    have he : observeMomentum (E:=Space d) 1 0=Prod.fst := by funext z; simp [observeMomentum]
    rw [he,measurePreserving_fst.map_eq]
  have hTwo := actual_observed_two_sided F depth hξ history jstep (β:=1) zero_le_one le_rfl
  dsimp only at hTwo
  change momentumObservedLaw (phaseLaw F depth ξ history (jstep+1)) 1 (√(1-(1:ℝ)^2))=ν at h1
  rw [h1] at hTwo
  obtain ⟨f,hP,hC,hpos,⟨D,hD,hRat⟩,C,c,B,b,hC₀,hc,hB,hb,hUp,hLow⟩ :
      ∃ f : Joint (Space d)→ℝ,
        ν.map (WithLp.toLp 2)=densityLaw volume f ∧ ContDiff ℝ 2 f ∧ (∀y,0<f y) ∧
        (∃ D>0,∀y,‖fderiv ℝ f y‖≤D*(1+‖y‖)*f y) ∧
        ∃ C c B b : ℝ,0<C ∧ 0<c ∧ 0<B ∧ 0<b ∧
          (∀ y,f y≤C*Real.exp (-c*‖y‖^2)) ∧ (∀ y,B*Real.exp (-b*‖y‖^2)≤f y) :=
    ⟨_,hTwo⟩
  let k := fun x=>f (T x)/stdDensity (T x)
  have hkC : ContDiff ℝ 2 k := (hC.comp T.contDiff).div (stdDensity_contDiff.comp T.contDiff)
    (fun x=>(stdDensity_pos _).ne')
  have hkp (x : State d n) : 0<k x := div_pos (hpos _) (stdDensity_pos _)
  have hs := taggedArray_standard (d:=d) tags (actualMixedTags_injective H time g₁ g₂ paths hi)
  have hQ := reduced_complement_complete (d:=d) _ _ (paddedCoeff_mass _ _ _ hg _ _) hζ₀ hζ₁
  have h := unit_law ν (baseMeasure d) (taggedArray tags) (taggedArray_measurable tags)
    hs Q hQ f hC hP
  obtain ⟨H₀,H₂,_⟩ := fixed_ambient_density k hkC hkp
  obtain ⟨C',c',B',b',hC',hc',hB',hb',hUp',hLow'⟩ := ambient_two_sided Q hQ f hC₀ hc hB hb hUp hLow
  obtain ⟨D',hD',hGrad'⟩ := ambient_gradient_ratio Q hQ f hC hpos hD.le hRat
  refine ⟨_,h.trans H₀,H₂,⟨H₂.of_le (by norm_num),C',B',c',b',D',hC',hB',hc',hb',hD'.le,hUp',hLow',?_⟩⟩
  intro y
  have hkE : k = (fun z : State d n=>f (WithLp.toLp 2 (z.1,Q.adjoint z.2))/stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := rfl
  rw [hkE,pow_one]
  exact hGrad' y

theorem observed {d n : ℕ} (μ : Measure (State d n)) (C : State d n≃State d n)
    (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm) (hPC : Priced C) (hPI : Priced C.symm)
    (h : ∃ f, μ=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧ TameRatio f 1) :
    ∃ g, μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ TameRatio g 1 := by
  obtain ⟨f,hf,hD,hT⟩ := h
  let : (vol d n).IsAddHaarMeasure := by unfold vol; infer_instance
  rw [hf]
  exact ⟨_,tame_density_after_priced_chart (vol d n) C hC hI hPC hPI f hD hT⟩
end
end ColdStartV13.VisitNativeUnitTameDensity
#print axioms ColdStartV13.VisitNativeUnitTameDensity.raw
#print axioms ColdStartV13.VisitNativeUnitTameDensity.observed
