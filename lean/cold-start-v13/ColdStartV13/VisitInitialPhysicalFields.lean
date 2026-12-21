import ColdStartV13.VisitActualMovingChartControls
import ColdStartV13.VisitMovingEulerianPrices
import ColdStartV13.VisitInitialReferenceLogPrices
import ColdStartV13.VisitRelativePairUniform
namespace ColdStartV13.VisitInitialPhysicalFields
open Set MeasureTheory
open ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity ColdStartV13.VisitFamilyPoly
open ColdStartV13.VisitMovingChartControls ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitMovingEulerianPrices ColdStartV13.VisitInitialReferenceLogPrices ColdStartV13.VisitInitialReferencePrices
open ColdStartV13.VisitRelativePairUniform ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitRawLogPrice ColdStartV13.VisitDensityRatioCalculus
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitMovingRelativeNativeScore ColdStartV13.VisitTestedScorePrice
open ColdStartV13.VisitPricedGainFlux ColdStartV13.VisitInitialReferencePDE
noncomputable section
set_option maxHeartbeats 850000
def w (i : IntTime) : Window := ⟨i.val,closed_mem i⟩
def p₀ {d n : ℕ} (e : IntTime→State d n≃State d n) (f : State d n→ℝ) (t : IntTime) := obs (e t) f
def q₀ {d n : ℕ} (P : Measure (Space d)) (R : Space d→L[ℝ]ArraySpace n d) (t : IntTime) := rdens P R t.val
def L₀ {d n : ℕ} (p q : IntTime→State d n→ℝ) (t : IntTime) (x : State d n) := Real.log (p t x)-Real.log (q t x)
def B₀ {d n : ℕ} (P : Measure (Space d)) (R : Space d→L[ℝ]ArraySpace n d) (t : IntTime) := B P R (w t)
def V₀ {d n : ℕ} (P : Measure (Space d)) (R : Space d→L[ℝ]ArraySpace n d)
    (e : IntTime→State d n≃State d n) (v : IntTime→State d n→State d n) (t : IntTime) :=
  fun x=>W e v t x-B₀ P R t x
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem smoothDiv {f : E→E} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (div f) :=
  (tr (E:=E)).contDiff.comp (hf.fderiv_right (m:=1) (by norm_num))
theorem divsub {f g : E→E} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    div (fun x=>f x-g x)=fun x=>div f x-div g x := by
  funext x
  change tr (fderiv ℝ (f-g) x)=_
  rw [((hf x).hasFDerivAt.sub (hg x).hasFDerivAt).fderiv,map_sub]; rfl
theorem fields {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] (R : Space d→L[ℝ]ArraySpace n d)
    (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d))
    (e : IntTime→State d n≃State d n) (v : IntTime→State d n→State d n) (hc : Controls e v)
    (f : State d n→ℝ) (hf : RatioTwo f) :
    let p := p₀ e f
    let q := q₀ P R
    Fields p q (L₀ p q) (B₀ P R) (V₀ P R e v) ∧
      ∀ t,Jet (B₀ P R t) ∧ Jet (V₀ P R e v t) ∧ Jet (div (V₀ P R e v t)) := by
  intro p q
  obtain ⟨hW,hDW,hDivW,hdw⟩ := transport hc
  obtain ⟨hb,hdb,hDivB,hdd⟩ := VisitInitialReferencePrices.field P R hR
  obtain ⟨hSref,hH⟩ := VisitInitialReferenceLogPrices.fields P R
  have hObs := observed hc f (hf.smooth.differentiable (by norm_num)) hf.pos (ratio_jet hf).val
  have hAbs (t : IntTime) : Differentiable ℝ (Real.log ∘ p t) := by
    let m := vol d n
    let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
    have H := positive_C2_density_of_chart m (e t) (hc.sm t) (hc.invsm t) f hf.smooth hf.pos
    exact (H.2.1.log (fun x=>(H.2.2 x).ne')).differentiable (by norm_num)
  have hRef (t : IntTime) : Differentiable ℝ (Real.log ∘ q t) := by
    have H := reference_ratio P (positive (w t)) (t.val • R.adjoint)
    exact (H.smooth.log (fun x=>(H.pos x).ne')).differentiable (by norm_num)
  have hB (t : IntTime) : ContDiff ℝ 2 (B₀ P R t) := ref_field_C2 P R t.val (positive (w t))
  have hC (t : IntTime) : ContDiff ℝ 2 (W e v t) := (hc.velSm t).comp ((hc.invsm t).of_le (by norm_num))
  have hV (t : IntTime) : ContDiff ℝ 2 (V₀ P R e v t) := (hC t).sub (hB t)
  have hv : Family (V₀ P R e v) := hW.sub (reindex hb w)
  have hdv : Family (fun t=>fderiv ℝ (V₀ P R e v t)) := by
    have heq (t : IntTime) : fderiv ℝ (V₀ P R e v t)=fun x=>fderiv ℝ (W e v t) x-fderiv ℝ (B₀ P R t) x :=
      funext (fun x=>(((hC t).differentiable (by norm_num) x).hasFDerivAt.sub (((hB t).differentiable (by norm_num) x).hasFDerivAt)).fderiv)
    simp only [heq]; exact hDW.sub (reindex hdb w)
  have hEq (t : IntTime) : div (V₀ P R e v t)=fun x=>div (W e v t) x-div (B₀ P R t) x :=
    divsub ((hC t).differentiable (by norm_num)) ((hB t).differentiable (by norm_num))
  have hDv : Family (fun t=>div (V₀ P R e v t)) := by simp only [hEq]; exact hDivW.sub (reindex hDivB w)
  have hDDv : Family (fun t=>fderiv ℝ (div (V₀ P R e v t))) := by
    have heq (t : IntTime) : fderiv ℝ (div (V₀ P R e v t))=fun x=>fderiv ℝ (div (W e v t)) x-fderiv ℝ (div (B₀ P R t)) x := by
      rw [hEq]; exact funext (fun x=>(((smoothDiv (hC t)).differentiable_one x).hasFDerivAt.sub
        (((smoothDiv (hB t)).differentiable_one x).hasFDerivAt)).fderiv)
    simp only [heq]; exact hdw.sub (reindex hdd w)
  refine ⟨⟨?_,hObs,reindex hH w,hv,reindex hdb w,hdv,hDDv⟩,fun t=>⟨⟨(hB t).of_le (by norm_num),
    hb.each (w t),hdb.each (w t)⟩,⟨(hV t).of_le (by norm_num),hv.each t,hdv.each t⟩,⟨smoothDiv (hV t),hDv.each t,hDDv.each t⟩⟩⟩
  have heq (t : IntTime) : fderiv ℝ (L₀ p q t)=fun x=>fderiv ℝ (Real.log ∘ p t) x-fderiv ℝ (Real.log ∘ q t) x :=
    funext (fun x=>((hAbs t x).hasFDerivAt.sub (hRef t x).hasFDerivAt).fderiv)
  simp only [heq]; exact hObs.sub (reindex hSref w)
end
end ColdStartV13.VisitInitialPhysicalFields
#print axioms ColdStartV13.VisitInitialPhysicalFields.fields
