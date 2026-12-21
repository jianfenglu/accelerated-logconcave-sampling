import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainExactUpperSide
import ColdStartV13.VisitTerminalSameDensityTame
import ColdStartV13.VisitTerminalWindowAnalyticPredecessors
import ColdStartV13.V0808PolynomialSpatial
import ColdStartV13.VisitGainTimeQuadraticHeatJets
import ColdStartV13.VisitTerminalOriginalTargetReference
import ColdStartV13.V0808PaidGainHessian

/-! Pointwise full-log analytic data of the very same physical gain
side. The original phase density and the original E remain unchanged.
The reference parameter is the scenario variance r², not radius r. -/
namespace ColdStartV13.V0808GainSideAnalytic
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitStackPolynomialLogTransport (PolyJets poly_comp poly_add)
open ColdStartV13.VisitStackAllLogJacobian (native_log_jacobian)
open ColdStartV13.VisitChartContinuity (obs det_inverse)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.V0808GainUpperSideThinMap (fibreMap fibreLinear)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly)
open ColdStartV13.VisitPositionMixedScore (posScore)
open ColdStartV13.V0808PolynomialSpatial (two affine derivative_subst smooth_subst)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_pos)
open ColdStartV13.VisitGainTimeQuadraticHeatJets (gaussConstant)
open ColdStartV13.V0808GainUpperSideThinLog (sidePotential conditionalLog)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808PaidGainHessian (prior)
open scoped ContDiff ENNReal Gradient
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "S" => State d n
local notation "Y" => X×X

theorem log_transport (f : S→ℝ) (g : S→ℝ) (heq : f=fun z=>Real.exp (g z))
    (hg : ContDiff ℝ ω g) (hp : PolyJets g 2 3)
    (E : S≃S) (hE : ∀i,FiniteJet i (E:S→S)) (hI : ∀i,FiniteJet i (E.symm:S→S)) :
    let F := Real.log ∘ obs E f
    ContDiff ℝ ω F ∧ C1Poly (fderiv ℝ F) := by
  intro F
  obtain ⟨_,_,hEf⟩ := VisitTerminalSameDensityTame.priced (E:S→S) (hE 2)
  obtain ⟨_,_,hEi⟩ := VisitTerminalSameDensityTame.priced (E.symm:S→S) (hI 2)
  let G := g ∘ E.symm
  let J := fun y : S=>Real.log |(fderiv ℝ E.symm y).det|
  have hG : ContDiff ℝ ω G := hg.comp ((hI 2).1)
  obtain ⟨hJ,hJB⟩ := native_log_jacobian E (hE 3).1 (hI 3).1 hEf.lip hEi.lip (n:=2) (hI 3).2
  have hDj (y : S) : 0 < |(fderiv ℝ E.symm y).det| :=
    abs_pos.mpr (det_inverse (C:=E.symm) hEi.diff hEf.diff y).1
  have hF : F = G+J := by
    funext y
    change Real.log (obs E f y)=g (E.symm y)+J y
    rw [obs,heq,Real.log_mul (hDj y).ne' (Real.exp_pos _).ne',Real.log_exp]
    change J y+g (E.symm y)=g (E.symm y)+J y
    exact add_comm _ _
  have hP := poly_comp g E.symm hg (hI 2).1 hp (hI 2).2 hEi.lip
  obtain ⟨C,hC,hCj⟩ := poly_add G J hG hJ hP hJB
  rw [hF]
  exact ⟨hG.add hJ,two ((hG.add hJ).of_le (by norm_num)) (zero_le_one.trans hC) hCj⟩

/-- Actual side potential, with the original translated heat reference. -/
theorem reference (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) (D : A→L[ℝ]X) (a : A) :
    let J := sidePotential (prior C) (r^2) D a
    ContDiff ℝ 4 J ∧ C1Poly J ∧ C1Poly (fderiv ℝ J) ∧
      Integrable (fun x=>Real.exp (-J x)) volume ∧
      (∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z) := by
  intro J
  let V := smoothedPotential (prior C) r
  let T := ContinuousLinearMap.id ℝ X
  let u := fun x : X=>T x+D a
  obtain ⟨hV,hDensity,hVP,hVd,hInt,_,hPSD,_⟩ :=
    VisitTerminalOriginalTargetReference.actual C.hk C.pars.1 C.hsc C.hU C.hlip C.x₀ C.hmode hr hr₁
  have he : J=V ∘ u := by
    funext x
    change -Real.log (ColdStartV13.HeatEquation.density (prior C) (r^2) (u x))=V (u x)
    have hRead : Real.exp (-V (u x))=ColdStartV13.HeatEquation.density (prior C) (r^2) (u x) :=
      hDensity (u x)
    rw [←hRead,Real.log_exp,neg_neg]
  obtain ⟨hu,hud⟩ := affine T (D a)
  have hU : ContDiff ℝ 4 u := T.contDiff.add contDiff_const
  have hComp : fderiv ℝ (V ∘ u)=fun x=>fderiv ℝ V (u x) := by
    funext x
    exact fderiv_comp_add_right (D a)
  have hSecond (x : X) : fderiv ℝ (fderiv ℝ (V ∘ u)) x=fderiv ℝ (fderiv ℝ V) (u x) := by
    rw [hComp]
    exact fderiv_comp_add_right (D a)
  rw [he]
  refine ⟨hV.comp hU,smooth_subst hVP hu,
    derivative_subst (hV.differentiable (by norm_num)) hu hVd hud,?_,?_⟩
  · exact (measurePreserving_add_right (volume : Measure X) (D a)).integrable_comp_of_integrable hInt
  · intro x z;rw [hSecond];exact hPSD (u x) z

/-- The actual finite conditional log, with no Gaussian marginal
substitution. The same density gives both all spatial jets through
the requested order and the upper Gaussian tail. -/
theorem conditional (π : Measure X) (r : ℝ) (D : A→L[ℝ]X) (j : Fin n) (a : A)
    (f : S→ℝ) (hP : ∀y,0<f y) (hF : ContDiff ℝ ω (Real.log ∘ f))
    (hPoly : C1Poly (fderiv ℝ (Real.log ∘ f))) {M C b : ℝ}
    (hM : 0<M) (hC : 0≤C) (hb : 0<b) (hf : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (hJC : ContDiff ℝ 4 (sidePotential π r D a))
    (hJP : C1Poly (fderiv ℝ (sidePotential π r D a))) :
    let J := sidePotential π r D a
    let U := conditionalLog π r D j a f M
    ContDiff ℝ 4 U ∧ C1Poly (fderiv ℝ U) ∧ ContDiff ℝ 2 (posScore U) ∧
      C1Poly (posScore U) ∧ ∃b'>0,∃A'≥0,∀z : Y,
        Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z))≤A'*Real.exp (-b'*‖z‖^2) := by
  intro J U
  let H := (Real.log ∘ f) ∘ fibreMap j a
  let T := fibreLinear (d:=d) j
  let δ := -Real.log M-Real.log (gaussConstant (E:=X))
  have eT : fibreMap j a=fun y=>T y+((0:X),a) := by
    funext y
    exact Prod.ext rfl (add_comm a (atom j y.2).2)
  obtain ⟨hT,hTd⟩ := affine T ((0:X),a)
  have hHJ : ContDiff ℝ ω H := by
    dsimp only [H];rw [eT]
    exact hF.comp (T.contDiff.add contDiff_const)
  have hHd : C1Poly (fderiv ℝ H) := by
    dsimp only [H];rw [eT]
    exact derivative_subst (hF.differentiable (by simp)) hT hPoly hTd
  have hU : U=fun z:Y=>H z+J z.1+‖z.2‖^2/2+δ := by
    funext z
    have hp : 0<gaussConstant (E:=X) := by unfold gaussConstant; positivity [Real.pi_pos]
    have hs : Real.log (stdDensity z.2)=Real.log (gaussConstant (E:=X))-‖z.2‖^2/2 := by
      unfold stdDensity gaussConstant
      rw [Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',Real.log_exp]
      ring
    change Real.log ((f (fibreMap j a z)/M)/(Real.exp (-J z.1)*stdDensity z.2))=_
    rw [Real.log_div (div_pos (hP _) hM).ne' (mul_pos (Real.exp_pos _) (stdDensity_pos _)).ne',
      Real.log_div (hP _).ne' hM.ne',Real.log_mul (Real.exp_pos _).ne' (stdDensity_pos _).ne',
      Real.log_exp,hs]
    dsimp [H,δ]
    ring
  have hU4 : ContDiff ℝ 4 U := by
    rw [hU]
    exact (((hHJ.of_le (by norm_num)).add (hJC.comp contDiff_fst)).add
      ((contDiff_snd.norm_sq ℝ).div_const _)).add contDiff_const
  have hJets := VisitTerminalWindowPositionJets.actual H J δ (hHJ.of_le (by norm_num))
    (hJC.of_le (by norm_num)) hHd hJP
  refine ⟨hU4,hU.symm ▸ hJets.2.1,hU.symm ▸ hJets.2.2.1,hU.symm ▸ hJets.2.2.2,?_⟩
  let e := Real.exp (-(b/2)*‖a‖^2)
  have he : 0<e := Real.exp_pos _
  refine ⟨b/4,by positivity,C/e/M,by positivity,fun z=>?_⟩
  have hObs : Real.exp (-J z.1)*(stdDensity z.2*Real.exp (U z))=f (fibreMap j a z)/M := by
    change Real.exp (-J z.1)*(stdDensity z.2*
      Real.exp (Real.log ((f (fibreMap j a z)/M)/(Real.exp (-J z.1)*stdDensity z.2))))=_
    rw [Real.exp_log (div_pos (div_pos (hP _) hM) (mul_pos (Real.exp_pos _) (stdDensity_pos _)))]
    field_simp [(Real.exp_pos (-J z.1)).ne',(stdDensity_pos z.2).ne',hM.ne']
  rw [hObs]
  have hB := V0808GainExactUpperSide.ContinuousMass.scaled j f hC hb.le hf a z
  have hA : 0≤C/e/M := by positivity
  have hNorm : ‖z‖^2≤‖z.1‖^2+‖z.2‖^2 := by
    rw [Prod.norm_def,max_def]
    split_ifs <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
  calc
    _ = (e*f (fibreMap j a z))/e/M := by rw [mul_div_cancel_left₀ _ he.ne']
    _ ≤ (C*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2)))/e/M :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hB he.le) hM.le
    _ = (C/e/M)*(Real.exp (-(b/4)*‖z.1‖^2)*Real.exp (-(b/4)*‖z.2‖^2)) := by ring
    _ ≤ _ := by
      rw [←Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith [mul_le_mul_of_nonneg_left hNorm (show 0≤b/4 by positivity)])) hA

end
end ColdStartV13.V0808GainSideAnalytic

#assert_standard_axioms ColdStartV13.V0808GainSideAnalytic.log_transport
#assert_standard_axioms ColdStartV13.V0808GainSideAnalytic.reference
#assert_standard_axioms ColdStartV13.V0808GainSideAnalytic.conditional
#print axioms ColdStartV13.V0808GainSideAnalytic.log_transport
#print axioms ColdStartV13.V0808GainSideAnalytic.reference
#print axioms ColdStartV13.V0808GainSideAnalytic.conditional
