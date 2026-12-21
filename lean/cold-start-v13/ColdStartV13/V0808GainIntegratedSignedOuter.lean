import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainIntegralMixedWindow
import ColdStartV13.V0808GainOmegaAverage

/-! The same compensated precision-window price is integrated under
either original length measure. The terminal strip stays integrated
on its two actual windows, so neither an auxiliary pointwise cap nor
a new loss factor is needed. -/
namespace ColdStartV13.V0808GainIntegratedSignedOuter

open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitLengthOmega (omega)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open private sqrt_product from ColdStartV13.V0808GainPrecisionWindows
open scoped ENNReal
noncomputable section

def WindowData {Z : Type*} (L : ℕ) (C : ℝ)
    (signed F G : Z×ℝ→ℝ) (BF BG : Z→ℝ) (z : Z) : Prop :=
  (∀ j : ℕ,j<100*L→∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
    IntegrableOn (fun p=>signed (z,p)) (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
    (∫p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1),|signed (z,p)|)≤
      C*√(F (z,v))*√(G (z,v))) ∧
  (IntegrableOn (fun p=>F (z,p)) (Ioc (endPoint L) (endPoint L+2)) ∧
    IntegrableOn (fun p=>G (z,p)) (Ioc (endPoint L) (endPoint L+2)) ∧
    (∫p in Ioc (endPoint L) (endPoint L+2),F (z,p))≤2*BF z ∧
    (∫p in Ioc (endPoint L) (endPoint L+2),G (z,p))≤2*BG z)

def Price (L : ℕ) (C : ℝ) (XF XG YF YG : ℝ) : ℝ :=
  let δ := 2*exp (1-100*(L:ℝ))
  C*exp 3*√(XF+δ*YF)*√(XG+δ*YG)

private theorem paid {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (f : Z→ℝ) (mF : Measurable f) (nF : ∀ z,0≤f z) {B : ℝ} (nB : 0≤B)
    (hF : (∫⁻ z,ENNReal.ofReal (f z) ∂μ)≤ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ z,f z ∂μ)≤B := by
  have hi : Integrable f μ := ⟨mF.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ nF)).2 (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,(ENNReal.ofReal_le_ofReal_iff nB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ nF)]
  exact hF

set_option maxHeartbeats 1300000 in
theorem actual {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [SFinite μ]
    (L : ℕ) (hL : 1≤L) {C : ℝ} (hC : 0≤C)
    (s F G : Z×ℝ→ℝ) (mS : Measurable s) (mF : Measurable F) (mG : Measurable G)
    (nF : ∀ q,0≤F q) (nG : ∀ q,0≤G q)
    (BF BG : Z→ℝ) (mBF : Measurable BF) (mBG : Measurable BG)
    (nBF : ∀ z,0≤BF z) (nBG : ∀ z,0≤BG z)
    {XF XG YF YG : ℝ} (nXF : 0≤XF) (nXG : 0≤XG) (nYF : 0≤YF) (nYG : 0≤YG)
    (hXF : (∫⁻ z,∫⁻ p,ENNReal.ofReal (F (z,p)) ∂bracketMeasure L ∂μ)≤ENNReal.ofReal XF)
    (hXG : (∫⁻ z,∫⁻ p,ENNReal.ofReal (G (z,p)) ∂bracketMeasure L ∂μ)≤ENNReal.ofReal XG)
    (hYF : (∫⁻ z,ENNReal.ofReal (BF z) ∂μ)≤ENNReal.ofReal YF)
    (hYG : (∫⁻ z,ENNReal.ofReal (BG z) ∂μ)≤ENNReal.ofReal YG)
    (hWin : ∀ᵐ z ∂μ,WindowData L C s F G BF BG z) :
    let ρ := bracketMeasure L
    let J := fun z=>∫ p,s (z,p) ∂ρ
    Integrable s (μ.prod ρ) ∧ Integrable J μ ∧
      (∫ z,|J z| ∂μ)≤Price L C XF XG YF YG ∧
      (∫ q,|s q| ∂(μ.prod ρ))≤Price L C XF XG YF YG := by
  intro ρ J
  let : SFinite ρ := by unfold ρ bracketMeasure; infer_instance
  let γ := μ.prod ρ
  let δ := 2*exp (1-100*(L:ℝ))
  let K := C*exp 3
  have hδ : 0≤δ := by unfold δ; positivity
  have hK : 0≤K := mul_nonneg hC (exp_pos _).le
  have qrF : (∫⁻ z,ENNReal.ofReal (F z) ∂γ)≤ENNReal.ofReal XF := by
    rw [lintegral_prod _ mF.ennreal_ofReal.aemeasurable]
    exact hXF
  have qrG : (∫⁻ z,ENNReal.ofReal (G z) ∂γ)≤ENNReal.ofReal XG := by
    rw [lintegral_prod _ mG.ennreal_ofReal.aemeasurable]
    exact hXG
  obtain ⟨iF,hF⟩ := paid γ F mF nF nXF qrF
  obtain ⟨iG,hG⟩ := paid γ G mG nG nXG qrG
  obtain ⟨iBF,hBF⟩ := paid μ BF mBF nBF nYF hYF
  obtain ⟨iBG,hBG⟩ := paid μ BG mBG nBG nYG hYG
  let R := fun z=>∫ p,|s (z,p)| ∂ρ
  let F₀ := fun z=>∫ p,F (z,p) ∂ρ
  let G₀ := fun z=>∫ p,G (z,p) ∂ρ
  let F₁ := fun z=>F₀ z+δ*BF z
  let G₁ := fun z=>G₀ z+δ*BG z
  have mAbs : Measurable (fun q=>|s q|) := by
    simpa only [Real.norm_eq_abs] using mS.norm
  have mR : Measurable R := mAbs.stronglyMeasurable.integral_prod_right'.measurable
  have mF₀ : Measurable F₀ := mF.stronglyMeasurable.integral_prod_right'.measurable
  have mG₀ : Measurable G₀ := mG.stronglyMeasurable.integral_prod_right'.measurable
  have iF₀ : Integrable F₀ μ := iF.integral_prod_left
  have iG₀ : Integrable G₀ μ := iG.integral_prod_left
  have iF₁ : Integrable F₁ μ := iF₀.add (iBF.const_mul δ)
  have iG₁ : Integrable G₁ μ := iG₀.add (iBG.const_mul δ)
  have mF₁ : Measurable F₁ := mF₀.add (measurable_const.mul mBF)
  have mG₁ : Measurable G₁ := mG₀.add (measurable_const.mul mBG)
  have nF₁ (z : Z) : 0≤F₁ z := add_nonneg (integral_nonneg (fun p=>nF (z,p)))
    (mul_nonneg hδ (nBF z))
  have nG₁ (z : Z) : 0≤G₁ z := add_nonneg (integral_nonneg (fun p=>nG (z,p)))
    (mul_nonneg hδ (nBG z))
  have hSlice : ∀ᵐ z ∂μ,Integrable (fun p=>s (z,p)) ρ ∧ R z≤K*√(F₁ z)*√(G₁ z) := by
    filter_upwards [hWin,iF.prod_right_ae,iG.prod_right_ae] with z hw hf hg
    have hs : Measurable (fun p : ℝ=>(z,p)) := measurable_const.prodMk measurable_id
    have hs' : Measurable (fun p=>s (z,p)) := mS.comp hs
    have h := V0808GainIntegralMixedWindow.shifted_mixed_bracket_integral_tail
      (fun p=>|s (z,p)|) (fun p=>F (z,p)) (fun p=>G (z,p))
      (mAbs.comp hs) (mF.comp hs) (mG.comp hs)
      (fun p=>abs_nonneg (s (z,p))) (fun p=>nF (z,p)) (fun p=>nG (z,p))
      L hL hC (nBF z) (nBG z) hf hg
      (fun j hj p hp=>⟨(hw.1 j hj p hp).1.abs,(hw.1 j hj p hp).2⟩) hw.2
    refine ⟨h.1.mono' hs'.aestronglyMeasurable
      (ae_of_all _ fun p=>by rw [Real.norm_eq_abs]),h.2⟩
  obtain ⟨iProd,hProd⟩ := sqrt_product μ F₁ G₁ mF₁ mG₁ nF₁ nG₁ iF₁ iG₁
  let B := fun z=>K*(√(F₁ z)*√(G₁ z))
  have iB : Integrable B μ := iProd.const_mul K
  have hR : R≤ᵐ[μ] B := hSlice.mono (fun z hz=>hz.2.trans_eq (mul_assoc _ _ _))
  have iR : Integrable R μ := by
    refine iB.mono' mR.aestronglyMeasurable (hR.mono (fun z hz=>?_))
    rw [Real.norm_of_nonneg (integral_nonneg (fun p=>abs_nonneg (s (z,p))))]
    exact hz
  have iS : Integrable s γ := (integrable_prod_iff mS.aestronglyMeasurable).2
    ⟨hSlice.mono (fun _ hz=>hz.1),by simpa only [R,Real.norm_eq_abs] using iR⟩
  have iJ : Integrable J μ := iS.integral_prod_left
  have hNF : (∫ z,F₁ z ∂μ)≤XF+δ*YF := by
    change (∫ z,F₀ z+δ*BF z ∂μ)≤_
    rw [integral_add iF₀ (iBF.const_mul δ),←integral_prod F iF,integral_const_mul]
    exact add_le_add hF (mul_le_mul_of_nonneg_left hBF hδ)
  have hNG : (∫ z,G₁ z ∂μ)≤XG+δ*YG := by
    change (∫ z,G₀ z+δ*BG z ∂μ)≤_
    rw [integral_add iG₀ (iBG.const_mul δ),←integral_prod G iG,integral_const_mul]
    exact add_le_add hG (mul_le_mul_of_nonneg_left hBG hδ)
  have hPay : (∫ z,R z ∂μ)≤Price L C XF XG YF YG := calc
    _ ≤ ∫ z,B z ∂μ := integral_mono_ae iR iB hR
    _ = K*(∫ z,√(F₁ z)*√(G₁ z) ∂μ) := integral_const_mul _ _
    _ ≤ K*(√(∫ z,F₁ z ∂μ)*√(∫ z,G₁ z ∂μ)) := mul_le_mul_of_nonneg_left hProd hK
    _ ≤ K*(√(XF+δ*YF)*√(XG+δ*YG)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (sqrt_le_sqrt hNF) (sqrt_le_sqrt hNG) (sqrt_nonneg _) (sqrt_nonneg _)) hK
    _ = _ := (mul_assoc _ _ _).symm
  refine ⟨iS,iJ,(integral_mono iJ.abs iR ?_).trans hPay,?_⟩
  · intro z
    simpa only [J,R,Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (μ:=ρ) (fun p=>s (z,p)))
  · exact (integral_prod (fun q=>|s q|) iS.abs).trans_le hPay

/-- Once the independent square charges are paid, close them at the
exact geometric-mean coefficient. No extra dyadic or cutoff factor is
introduced here. -/
theorem price_bound (L : ℕ) (C a T F G TF TG PF PG : ℝ)
    (hC : 0≤C) (ha : 0≤a) (hT : 0≤T) (hPF : 0≤PF) (hPG : 0≤PG)
    (hF : F+2*exp (1-100*(L:ℝ))*TF≤(a*PF)*T)
    (hG : G+2*exp (1-100*(L:ℝ))*TG≤PG*T) :
    Price L C F G TF TG≤(C*exp 3*√PF*√PG)*√a*T := by
  have hK : 0≤C*exp 3 := mul_nonneg hC (exp_pos _).le
  unfold Price
  calc
    _ ≤ (C*exp 3)*(√((a*PF)*T)*√(PG*T)) := by
      rw [mul_assoc (C*exp 3)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (sqrt_le_sqrt hF) (sqrt_le_sqrt hG) (sqrt_nonneg _) (sqrt_nonneg _)) hK
    _ = _ := by
      rw [sqrt_mul (mul_nonneg ha hPF),sqrt_mul hPG,sqrt_mul ha]
      calc
        _ = (C*exp 3*√PF*√PG)*√a*(√T*√T) := by ring
        _ = _ := by rw [mul_self_sqrt hT]

/-- The signed survival payoff, not an absolute-before-conditioning
replacement, is the actual Ω consumed by the chronological receiver. -/
theorem omega_bound (d step : ℕ) (J : ℝ→ℝ) {P : ℝ}
    (h : (∫ s,|J s| ∂survivalMeasure d step)≤P) :
    |omega d step J|≤P := by
  rw [V0808GainOmegaAverage.exact_omega]
  exact abs_integral_le_integral_abs.trans h

end
end ColdStartV13.V0808GainIntegratedSignedOuter
#assert_standard_axioms ColdStartV13.V0808GainIntegratedSignedOuter.actual
#assert_standard_axioms ColdStartV13.V0808GainIntegratedSignedOuter.price_bound
#assert_standard_axioms ColdStartV13.V0808GainIntegratedSignedOuter.omega_bound
