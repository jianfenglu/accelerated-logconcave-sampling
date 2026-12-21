import ColdStartV13.V0808DirectT4OuterCoefficient
import ColdStartV13.V0808GainPrecisionWindows
import ColdStartV13.VisitLengthDensity

/-! The original normalized bracket, original sampled length, and original
clock integral. Quantitative upper moments and terminal caps remain the
explicit pending input; the algebra does not infer them from H. -/
namespace ColdStartV13.V0808DirectT4OuterSample
open MeasureTheory ProbabilityTheory Set Filter Real
open ColdStartV13.VisitPrecisionAverage (endPoint)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.V0808GainPrecisionWindows (bracket_probability)
open ColdStartV13.V0808DirectT4OuterCoefficient (hsBudget specBudget coefficient
  coefficient_nonneg fixed_price legal_high_window)
open private sqrt_product from ColdStartV13.V0808GainPrecisionWindows
noncomputable section

def sampledMeasure (d step : ℕ) : Measure (ℝ×ℝ) :=
  ((volume : Measure ℝ).restrict (Icc (0:ℝ) (1/2))).prod (law d step)

private theorem integ_nonnegative_section {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (ρ : Measure ℝ) [SFinite ρ] (f : P×ℝ→ℝ) (h₀ : ∀ q,0≤f q)
    (hi : Integrable f (μ.prod ρ)) :
    Integrable (fun z=>∫ p,f (z,p) ∂ρ) μ := by
  have h := hi.integral_norm_prod_left
  have he : (fun q=>‖f q‖)=f := funext (fun q=>Real.norm_of_nonneg (h₀ q))
  change Integrable (fun z=>∫ p,(fun q=>‖f q‖) (z,p) ∂ρ) μ at h
  rwa [he] at h

set_option maxHeartbeats 1800000 in
theorem aggregate {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ]
    (L : ℕ) (hL : 1≤L) (B : ℝ)
    (s F Ew Eu : P×ℝ→ℝ) (mS : Measurable s) (mF : Measurable F)
    (mW : Measurable Ew) (mU : Measurable Eu)
    (nF : ∀ q,0≤F q) (nW : ∀ q,0≤Ew q) (nU : ∀ q,0≤Eu q)
    (S : P→ℝ) (mCap : Measurable S) (hCap : ∀ z,1≤S z) (iCap : Integrable S μ) :
    let ρ := bracketMeasure L
    let γ := μ.prod ρ
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let G := fun q=>Ew q+Eu q
    Integrable F γ → Integrable G γ →
    (∀ᵐ z ∂μ,∀ j : ℕ,j<100*L→∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn (fun p=>s (z,p)) (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1),|s (z,p)|) ≤ (20/9:ℝ)*Real.sqrt (F (z,v))*
        (Real.sqrt (100*(hsBudget v (Ew (z,v)) (Eu (z,v))+specBudget B L v (Eu (z,v))))+
          Real.sqrt (specBudget B L v (Eu (z,v))))) →
    (∀ᵐ z ∂μ,∀v∈Ioc (endPoint L) (endPoint L+2),
       F (z,v)≤(2:ℝ)^(20*(L:ℝ))*S z ∧ G (z,v)+ε≤(2:ℝ)^(20*(L:ℝ))*S z) →
    let loss := ε*(∫ z,S z ∂μ)
    Integrable s γ ∧ (∫ q,|s q| ∂γ) ≤ (2*coefficient B L*Real.exp 3)*
      Real.sqrt ((∫ q,F q ∂γ)+loss)*Real.sqrt ((∫ q,G q ∂γ)+loss) := by
  intro ρ γ ε G iF iG hWin hEnd loss
  have hLR : 1≤(L:ℝ) := by exact_mod_cast hL
  have hL₀ : 0≤(L:ℝ) := (by norm_num : (0:ℝ)≤1).trans hLR
  let : IsProbabilityMeasure ρ := bracket_probability hLR
  let F₀ := fun z=>∫ p,F (z,p) ∂ρ
  let G₀ := fun z=>∫ p,G (z,p) ∂ρ
  let R := fun z=>∫ p,|s (z,p)| ∂ρ
  let δ := fun z=>ε*S z
  have mG : Measurable G := mW.add mU
  have nG (q : P×ℝ) : 0≤G q := add_nonneg (nW q) (nU q)
  have mF₀ : Measurable F₀ := mF.stronglyMeasurable.integral_prod_right'.measurable
  have mG₀ : Measurable G₀ := mG.stronglyMeasurable.integral_prod_right'.measurable
  have mAbs : Measurable (fun q=>|s q|) := by simpa only [Real.norm_eq_abs] using mS.norm
  have mR : Measurable R := mAbs.stronglyMeasurable.integral_prod_right'.measurable
  have iF₀ : Integrable F₀ μ := integ_nonnegative_section μ ρ F nF iF
  have iG₀ : Integrable G₀ μ := integ_nonnegative_section μ ρ G nG iG
  have hε : 0≤ε := by dsimp only [ε]; positivity
  have hδ (z : P) : 0≤δ z := mul_nonneg hε ((by norm_num : (0:ℝ)≤1).trans (hCap z))
  have iδ : Integrable δ μ := iCap.const_mul ε
  have mδ : Measurable δ := measurable_const.mul mCap
  have nF₀ (z : P) : 0≤F₀ z := integral_nonneg (fun _=>nF _)
  have nG₀ (z : P) : 0≤G₀ z := integral_nonneg (fun _=>nG _)
  have hSlice : ∀ᵐ z ∂μ,Integrable (fun p=>s (z,p)) ρ ∧ R z≤
      (2*coefficient B L*Real.exp 3)*Real.sqrt (F₀ z+δ z)*Real.sqrt (G₀ z+δ z) := by
    filter_upwards [iF.prod_right_ae,iG.prod_right_ae,hWin,hEnd] with z hzF hzG hw he
    have hsec : Measurable (fun p : ℝ=>(z,p)) := measurable_const.prodMk measurable_id
    exact V0808GainPrecisionWindows.signed (fun p=>s (z,p)) (fun p=>F (z,p)) (fun p=>G (z,p))
      (mS.comp hsec) (mF.comp hsec) (mG.comp hsec) (fun p=>nF (z,p)) (fun p=>nG (z,p))
      L hL (coefficient_nonneg B L) (hCap z) hzF hzG
      (fun j hj v hv=>⟨(hw j hj v hv).1,(hw j hj v hv).2.trans
        (fixed_price B L v (F (z,v)) (Ew (z,v)) (Eu (z,v)) hL₀
          (legal_high_window L j hj hv).1 (legal_high_window L j hj hv).2 (nW (z,v)) (nU (z,v)))⟩) he
  let F₁ := fun z=>F₀ z+δ z
  let G₁ := fun z=>G₀ z+δ z
  obtain ⟨hi,hp⟩ := sqrt_product μ F₁ G₁ (mF₀.add mδ) (mG₀.add mδ)
    (fun z=>add_nonneg (nF₀ z) (hδ z)) (fun z=>add_nonneg (nG₀ z) (hδ z))
    (iF₀.add iδ) (iG₀.add iδ)
  let C := 2*coefficient B L*Real.exp 3
  have hC : 0≤C := by dsimp only [C]; positivity [coefficient_nonneg B L]
  let out := fun z=>C*(Real.sqrt (F₁ z)*Real.sqrt (G₁ z))
  have hiOut : Integrable out μ := hi.const_mul C
  have hnR (z : P) : 0≤R z := integral_nonneg (fun _=>abs_nonneg _)
  have hR : R≤ᵐ[μ] out := hSlice.mono (fun z hz=>hz.2.trans_eq (mul_assoc _ _ _))
  have hiR : Integrable R μ := by
    refine hiOut.mono' mR.aestronglyMeasurable (hR.mono (fun z hz=>?_))
    rw [Real.norm_of_nonneg (hnR z)]
    exact hz
  have hiS : Integrable s γ := (integrable_prod_iff mS.aestronglyMeasurable).2
    ⟨hSlice.mono (fun _ hz=>hz.1),by simpa only [Real.norm_eq_abs] using hiR⟩
  have hOut := integral_mono_ae hiR hiOut hR
  have hF₁ : (∫ z,F₁ z ∂μ)=(∫ q,F q ∂γ)+loss := by
    change (∫ z,F₀ z+δ z ∂μ)=_
    rw [integral_add iF₀ iδ,←integral_prod F iF]
    change (∫ q,F q ∂γ)+(∫ z,ε*S z ∂μ)=_
    exact congrArg (fun x : ℝ=>(∫ q,F q ∂γ)+x) (integral_const_mul ε S)
  have hG₁ : (∫ z,G₁ z ∂μ)=(∫ q,G q ∂γ)+loss := by
    change (∫ z,G₀ z+δ z ∂μ)=_
    rw [integral_add iG₀ iδ,←integral_prod G iG]
    change (∫ q,G q ∂γ)+(∫ z,ε*S z ∂μ)=_
    exact congrArg (fun x : ℝ=>(∫ q,G q ∂γ)+x) (integral_const_mul ε S)
  refine ⟨hiS,?_⟩
  calc
    _ = ∫ z,R z ∂μ := integral_prod _ hiS.abs
    _ ≤ ∫ z,out z ∂μ := hOut
    _ = C*(∫ z,Real.sqrt (F₁ z)*Real.sqrt (G₁ z) ∂μ) := integral_const_mul _ _
    _ ≤ C*(Real.sqrt (∫ z,F₁ z ∂μ)*Real.sqrt (∫ z,G₁ z ∂μ)) := mul_le_mul_of_nonneg_left hp hC
    _ = _ := by rw [hF₁,hG₁,←mul_assoc C]

/-- The real product law is the sampled length law, not the survival law
for a different stage. Both global moments and the small terminal bound
remain explicit. -/
theorem sampled (d step L : ℕ) (hL : 1≤L) (B : ℝ)
    (s F Ew Eu : (ℝ×ℝ)×ℝ→ℝ) (mS : Measurable s) (mF : Measurable F)
    (mW : Measurable Ew) (mU : Measurable Eu)
    (nF : ∀ q,0≤F q) (nW : ∀ q,0≤Ew q) (nU : ∀ q,0≤Eu q)
    (S : ℝ×ℝ→ℝ) (mCap : Measurable S) (hCap : ∀ z,1≤S z)
    (iCap : Integrable S (sampledMeasure d step)) :
    let μ := sampledMeasure d step
    let ρ := bracketMeasure L
    let γ := μ.prod ρ
    let ε := (2:ℝ)^(-4*(L:ℝ))
    let G := fun q=>Ew q+Eu q
    Integrable F γ → Integrable G γ →
    (∀ᵐ z ∂μ,∀ j : ℕ,j<100*L→∀v∈Icc (10+(j:ℝ)+2) (10+(j:ℝ)+3),
      IntegrableOn (fun p=>s (z,p)) (Icc (10+(j:ℝ)) (10+(j:ℝ)+1)) ∧
      (∫p in Icc (10+(j:ℝ)) (10+(j:ℝ)+1),|s (z,p)|) ≤ (20/9:ℝ)*Real.sqrt (F (z,v))*
        (Real.sqrt (100*(hsBudget v (Ew (z,v)) (Eu (z,v))+specBudget B L v (Eu (z,v))))+
          Real.sqrt (specBudget B L v (Eu (z,v))))) →
    (∀ᵐ z ∂μ,∀v∈Ioc (endPoint L) (endPoint L+2),
       F (z,v)≤(2:ℝ)^(20*(L:ℝ))*S z ∧ G (z,v)+ε≤(2:ℝ)^(20*(L:ℝ))*S z) →
    let loss := ε*(∫ z,S z ∂μ)
    Integrable s γ ∧ (∫ q,|s q| ∂γ) ≤ (2*coefficient B L*Real.exp 3)*
      Real.sqrt ((∫ q,F q ∂γ)+loss)*Real.sqrt ((∫ q,G q ∂γ)+loss) := by
  let : SFinite (sampledMeasure d step) := by
    unfold sampledMeasure
    infer_instance
  exact aggregate (sampledMeasure d step) L hL B s F Ew Eu mS mF mW mU nF nW nU S mCap hCap iCap

end
end ColdStartV13.V0808DirectT4OuterSample

#assert_standard_axioms ColdStartV13.V0808DirectT4OuterSample.aggregate
#assert_standard_axioms ColdStartV13.V0808DirectT4OuterSample.sampled
