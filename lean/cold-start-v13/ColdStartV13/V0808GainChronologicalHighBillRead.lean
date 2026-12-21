import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedWindowActual
import ColdStartV13.V0808GainChronologicalFourthRead

/-! Convert the independently priced observed squares into the
actual paired-window HighBill and the two Bochner energies. The
comparison is through the native side rejoin, never a new phase. -/
namespace ColdStartV13.V0808GainChronologicalHighBillRead
open Set Filter MeasureTheory ProbabilityTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitGeneralSideFrame (Frame)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable)
open V0808GainChronologicalMixedWindowActual (HighBill)
open V0808GainNativePairedWindow (markEnergy scoreEnergy)
open V0808GainChronologicalFourthRead (joint)
open VisitPostChartFourthTransport (fourth)
open VisitPositionMixedScore (posScore posScore_eq_gradient)
open VisitNativeBracketNormalization (fibreMap)
open VisitComplementDensity (stdDensity)
open scoped ENNReal Gradient ContDiff
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "A" => ArraySpace n d
local notation "S" => State d n

private theorem pull_square (μ : Measure (A×Y)) (Γ : Measure S) (j : Fin n)
    (hΓ : μ.map (rejoin j)=Γ) (f : A×Y→ℝ) (g : S→ℝ)
    (hEq : f=ᵐ[μ] g ∘ rejoin j) (mg : Measurable g) (hg : ∀y,0≤g y)
    (hFin : (∫⁻y,ENNReal.ofReal (g y) ∂Γ)≠⊤) :
    Integrable f μ ∧ (∫q,f q ∂μ)=(∫⁻y,ENNReal.ofReal (g y) ∂Γ).toReal := by
  have iG : Integrable g Γ := ⟨mg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hg)).2 (lt_top_iff_ne_top.mpr hFin)⟩
  have iF : Integrable f μ :=
    ((integrable_map_measure mg.aestronglyMeasurable (rejoin_measurable j).aemeasurable).mp
      (hΓ.symm ▸ iG)).congr hEq.symm
  refine ⟨iF,?_⟩
  have iGmap : Integrable g (μ.map (rejoin j)) := hΓ.symm ▸ iG
  have hT : (∫q,f q ∂μ) = ∫y,g y ∂Γ := calc
    _ = ∫q,(g ∘ rejoin j) q ∂μ := integral_congr_ae hEq
    _ = ∫y,g y ∂(μ.map (rejoin j)) :=
      (integral_map (μ:=μ) (φ:=rejoin j) (f:=g)
        (rejoin_measurable j).aemeasurable iGmap.aestronglyMeasurable).symm
    _ = _ := by rw [hΓ]
  rw [hT,←ofReal_integral_eq_lintegral_ofReal iG (ae_of_all _ hg),
    ENNReal.toReal_ofReal (integral_nonneg hg)]

theorem actual {K : Type*} [Fintype K] [DecidableEq K] (P : Measure A) (Q : Kernel A Y)
    (F : A→Frame (Fin d) K) (v B L : ℝ) (j : Fin n) (Γ : Measure S)
    (hΓ : (P ⊗ₘ Q).map (rejoin j)=Γ) (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀y,0<f y)
    (hB : fourth Γ f≤ENNReal.ofReal ((2:ℝ)^(L*B)))
    (hSide : ∀ᵐ q ∂P ⊗ₘ Q,Differentiable ℝ (Function.uncurry ((F q.1).upper v)) ∧
      0<V0808GainConditionalHaar.NativeConditional.sideTotal j q.1 f ∧
      ∀z,Function.uncurry ((F q.1).upper v) z=Real.log
        ((f (fibreMap j q.1 z)/V0808GainConditionalHaar.NativeConditional.sideTotal j q.1 f)/
          (Real.exp (-(F q.1).J z.1)*stdDensity z.2)))
    (M G H : S→ℝ) (mM : Measurable M) (mG : Measurable G) (mH : Measurable H)
    (nM : ∀y,0≤M y) (nG : ∀y,0≤G y) (nH : ∀y,0≤H y)
    (pM : (∫⁻y,ENNReal.ofReal (M y) ∂Γ)≠⊤)
    (pG : (∫⁻y,ENNReal.ofReal (G y) ∂Γ)≠⊤)
    (pH : (∫⁻y,ENNReal.ofReal (H y) ∂Γ)≠⊤)
    (eM : (fun q : A×Y=>‖(F q.1).ψ q.2‖^2)=ᵐ[P ⊗ₘ Q] M ∘ rejoin j)
    (eG : (fun q : A×Y=>‖(F q.1).pos v q.2‖^2)=ᵐ[P ⊗ₘ Q] G ∘ rejoin j)
    (eH : (fun q : A×Y=>‖(F q.1).weighted v q.2‖^2)=ᵐ[P ⊗ₘ Q] H ∘ rejoin j) :
    HighBill P Q F v B L ∧
      markEnergy P Q F=(∫⁻y,ENNReal.ofReal (M y) ∂Γ).toReal ∧
      scoreEnergy P Q F v=(∫⁻y,ENNReal.ofReal (G y) ∂Γ).toReal+
        (∫⁻y,ENNReal.ofReal (H y) ∂Γ).toReal := by
  let μ := P ⊗ₘ Q
  obtain ⟨iM,hM⟩ := pull_square μ Γ j hΓ _ M eM mM nM pM
  obtain ⟨iG,hG⟩ := pull_square μ Γ j hΓ _ G eG mG nG pG
  obtain ⟨iH,hH⟩ := pull_square μ Γ j hΓ _ H eH mH nH pH
  have hData : ∀ᵐ q ∂μ,Differentiable ℝ (F q.1).J ∧
      Differentiable ℝ (Function.uncurry ((F q.1).upper v)) ∧
      0<V0808GainConditionalHaar.NativeConditional.sideTotal j q.1 f ∧
      ∀z,Function.uncurry ((F q.1).upper v) z=Real.log
        ((f (fibreMap j q.1 z)/V0808GainConditionalHaar.NativeConditional.sideTotal j q.1 f)/
          (Real.exp (-(F q.1).J z.1)*stdDensity z.2)) :=
    hSide.mono (fun q h=>⟨(F q.1).J2.differentiable (by norm_num),h⟩)
  have hd := joint f hf hfP j (fun q=>(F q).J) (fun q=>Function.uncurry ((F q).upper v))
    (fun q=>V0808GainConditionalHaar.NativeConditional.sideTotal j q f) μ Γ hΓ hData hB (by positivity)
  have hExact : (fun q : A×Y=>‖(F q.1).pos v q.2-gradient (F q.1).J q.2.1‖^4)=ᵐ[μ]
      fun q=>‖posScore (Function.uncurry ((F q.1).upper v)) q.2-gradient (F q.1).J q.2.1‖^4 := by
    filter_upwards [hSide] with q hq
    rw [posScore_eq_gradient _ _ (hq.1 q.2)]
    rfl
  refine ⟨⟨iM,iG,iH,hd.1.congr hExact.symm,?_⟩,hM,?_⟩
  · rw [integral_congr_ae hExact]
    exact hd.2
  · unfold scoreEnergy
    rw [integral_add iG iH,hG,hH]

end
end ColdStartV13.V0808GainChronologicalHighBillRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighBillRead.actual
