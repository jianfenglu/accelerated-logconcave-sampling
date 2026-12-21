import ColdStartV13.VisitRawLogPrice
import ColdStartV13.VisitPricedObservedScore
import ColdStartV13.VisitAggregateAdjoint
import ColdStartV13.VisitInitialReferencePDE
namespace ColdStartV13.VisitTestedScorePrice
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitNativePairAdjoints ColdStartV13.VisitAggregateAdjoint
open ColdStartV13.VisitPricedObservedScore ColdStartV13.VisitRawLogPrice ColdStartV13.VisitChartDivergence
open ColdStartV13.VisitDensityRatioCalculus ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeTranslatedReference
open ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn ColdStartV13.ExponentialSquareMoment
noncomputable section
set_option maxHeartbeats 650000
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem grows_real {f : E→ℝ} (h : Grows f) : Poly f := by
  obtain ⟨C,hC,k,hf⟩ := h
  exact ⟨C,hC,k,fun x=>by simpa using hf x⟩

theorem dir_jet (f : E→ℝ) (h : Jet (fderiv ℝ f)) (u : E) : Jet (dir f u) :=
  Jet.linear_after (ContinuousLinearMap.apply ℝ ℝ u) h

theorem relative_jet (p q : E→ℝ) (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (hP : ∀ z,0<p z) (hQ : ∀ z,0<q z)
    (hs : Jet (fderiv ℝ (Real.log ∘ p))) (ht : Jet (fderiv ℝ (Real.log ∘ q))) :
    Jet (fderiv ℝ (fun x=>Real.log (p x/q x))) := by
  have he : (fun x=>Real.log (p x/q x)) = fun x=>Real.log (p x)-Real.log (q x) :=
    funext (fun x=>Real.log_div (hP x).ne' (hQ x).ne')
  rw [he]
  have e : fderiv ℝ (fun x=>Real.log (p x)-Real.log (q x)) =
      fun x=>fderiv ℝ (Real.log ∘ p) x-fderiv ℝ (Real.log ∘ q) x :=
    funext (fun x=>(((hp x).log (hP x).ne').hasFDerivAt.sub ((hq x).log (hQ x).ne').hasFDerivAt).fderiv)
  rw [e]; exact jet_sub hs ht

theorem reference_ratio {d n : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : ArraySpace n d→L[ℝ]Space d) : RatioTwo (ref P r D) := by
  let C : State d n→L[ℝ]Space d := ContinuousLinearMap.fst ℝ _ _ + D.comp (ContinuousLinearMap.snd ℝ _ _)
  let V := ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d)
  have h₁ : RatioTwo (HeatEquation.density P r ∘ C) := (heat_ratio_two P hr).comp_linear C
  have h₂ : RatioTwo (stdDensity ∘ V) := (std_ratio_two (E:=ArraySpace n d)).comp_linear V
  change RatioTwo (fun x => HeatEquation.density P r (C x) * stdDensity (V x))
  exact h₁.prod h₂

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
theorem tested_log_ratio (m : Measure E) [m.IsAddHaarMeasure] (p q : E→ℝ) (W : E→E)
    (hp : ContDiff ℝ 1 p) (hP : ∀ z,0<p z) (hq : RatioTwo q)
    (hs : Jet (fderiv ℝ (Real.log ∘ p))) (hW : Jet W) (hD : Jet (div W))
    [IsFiniteMeasure (densityLaw m p)] (hm : HasMoment (densityLaw m p))
    (b : Module.Basis I ℝ E) (u θ : E) :
    let L := fun x => Real.log (p x/q x)
    (∫ x,dir L θ x * (-dir (div W) u x-fderiv ℝ (Real.log ∘ p) x (fderiv ℝ W x u)) ∂densityLaw m p) =
      ∫ x, fderiv ℝ (dir L θ) x (fderiv ℝ W x u) ∂densityLaw m p := by
  intro L
  have hL : Jet (fderiv ℝ L) := relative_jet p q hp.differentiable_one (hq.smooth.differentiable (by norm_num))
    hP hq.pos hs (ratio_jet hq)
  have hT := dir_jet L hL θ
  have hC (i : I) : Jet (coord b W i) := Jet.linear_after (b.coord i).toContinuousLinearMap hW
  exact tested_native m p _ W b u hp hP hT.smooth hW.smooth hD.smooth.differentiable_one hm
    (fun i=>grows_real (dir_jet _ hs (b i)).val) (grows_real hT.val) (fun i=>hT.dir_poly (b i))
    (fun i=>grows_real (hC i).val) (fun i=>(hC i).dir_poly (b i)) (fun i=>(hC i).dir_poly u)
    (grows_real hD.val) (hD.dir_poly u)
end
end ColdStartV13.VisitTestedScorePrice
#print axioms ColdStartV13.VisitTestedScorePrice.tested_log_ratio
