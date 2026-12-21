import ColdStartV13.ClockWeightedSkew
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-! Exact warm-fibre adjoint exchange and the price of the two
remaining local-clock residual pairings. -/
namespace ColdStartV13.LocalResidualPrice
open MeasureTheory Filter InnerProductSpace
open ColdStartV13.ClockWeightedDivergence ColdStartV13.ClockWeightedSkew
open scoped ContDiff RealInnerProductSpace

noncomputable section
variable {B E ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem local_residual_adjoint (base : Measure B) [base.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ B) (U : B→ℝ) (K : B→B→L[ℝ]B)
    (z R : B→E) (hz : ContDiff ℝ 2 z) (hR : ContDiff ℝ 2 R)
    (hU : Differentiable ℝ U) (hK : Differentiable ℝ K)
    (hZ : Integrable (fun x => Real.exp (-U x)) base)
    (hSk : ∀ x i j, b.coord i (K x (b j))=-b.coord j (K x (b i)))
    (hS : MemLp (fderiv ℝ U) 2 (law base U))
    (hF : ∀ i, MemLp (flux b K (fun x => ⟪z x,R x⟫_ℝ) i) 2 (law base U))
    (hFD : ∀ i, Integrable (fun x => fderiv ℝ (flux b K (fun x => ⟪z x,R x⟫_ℝ) i) x (b i))
      (law base U)) :
    let V := skewVelocity b U K
    let P := fun x => ⟪z x,fderiv ℝ R x (V x)⟫_ℝ
    let Q := fun x => ⟪fderiv ℝ z x (V x),R x⟫_ℝ
    Integrable P (law base U) → Integrable Q (law base U) →
      (∫ x,P x ∂law base U) = -(∫ x,Q x ∂law base U) := by
  intro V P Q hPI hQI
  have hTest := ContDiff.inner ℝ hz hR
  have he (x : B) : fderiv ℝ (fun x => ⟪z x,R x⟫_ℝ) x (V x) = P x+Q x := by
    have h := HasFDerivAt.inner ℝ
      ((hz.differentiable (by norm_num) x).hasFDerivAt)
      ((hR.differentiable (by norm_num) x).hasFDerivAt)
    rw [h.fderiv]
    change fderivInnerCLM ℝ (z x,R x) (fderiv ℝ z x (V x),fderiv ℝ R x (V x)) = _
    rw [fderivInnerCLM_apply]
  have hZero := (skew_stationary_gibbs base b U K _ hU hK hTest hZ hSk hS hF hFD).2
  change (∫ x,fderiv ℝ (fun x => ⟪z x,R x⟫_ℝ) x (V x) ∂law base U) = 0 at hZero
  simp_rw [he] at hZero
  rw [integral_add hPI hQI] at hZero
  linarith only [hZero]

omit [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [BorelSpace B] [Fintype ι] in
theorem two_residual_pairings_cost (μ : Measure B) (Q V D Δ : B→E)
    (hQ : Integrable (fun x => ‖Q x‖^2) μ) (hV : Integrable (fun x => ‖V x‖^2) μ)
    (hD : Integrable (fun x => ‖D x‖^2) μ) (hΔ : Integrable (fun x => ‖Δ x‖^2) μ)
    (hP : Integrable (fun x => ⟪Q x,V x⟫_ℝ) μ)
    (h' : Integrable (fun x => ⟪D x,Δ x⟫_ℝ) μ) :
    |(∫ x,⟪Q x,V x⟫_ℝ ∂μ)+(∫ x,⟪D x,Δ x⟫_ℝ ∂μ)| ≤
      ((∫ x,‖Q x‖^2 ∂μ)+(∫ x,‖V x‖^2 ∂μ)+(∫ x,‖D x‖^2 ∂μ)+(∫ x,‖Δ x‖^2 ∂μ))/2 := by
  have hf (a b : E) : |⟪a,b⟫_ℝ|≤(‖a‖^2+‖b‖^2)/2 := by
    have h := abs_real_inner_le_norm a b
    nlinarith only [h,sq_nonneg (‖a‖-‖b‖)]
  have hk (A B : B→E) (hA : Integrable (fun x => ‖A x‖^2) μ)
      (hB : Integrable (fun x => ‖B x‖^2) μ) (hI : Integrable (fun x => ⟪A x,B x⟫_ℝ) μ) :
      |∫ x,⟪A x,B x⟫_ℝ ∂μ|≤((∫ x,‖A x‖^2 ∂μ)+(∫ x,‖B x‖^2 ∂μ))/2 := by
    have hInt := ((hA.add hB).div_const 2)
    have h := integral_mono hI.abs hInt (fun x => hf (A x) (B x))
    have hi := integral_div (2:ℝ) (fun x => ‖A x‖^2+‖B x‖^2) (μ:=μ)
    have hS := integral_add hA hB
    have hn := norm_integral_le_integral_norm (μ:=μ) (f:=fun x => ⟪A x,B x⟫_ℝ)
    simp only [Real.norm_eq_abs] at hn
    exact hn.trans (h.trans (hi.trans (congrArg (fun t : ℝ => t/2) hS)).le)
  have h := (abs_add_le _ _).trans (add_le_add (hk Q V hQ hV hP) (hk D Δ hD hΔ h'))
  exact h.trans_eq (by ring)

end
end ColdStartV13.LocalResidualPrice
