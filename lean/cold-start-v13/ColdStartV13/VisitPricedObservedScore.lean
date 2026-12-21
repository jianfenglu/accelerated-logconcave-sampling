import ColdStartV13.VisitPricedGainFlux
namespace ColdStartV13.VisitPricedObservedScore
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitChartDivergence ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitPricedGainFlux
open ColdStartV13.VisitTranslatedPolyIntegral ColdStartV13.VisitNativePairAdjoints
noncomputable section
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
set_option maxHeartbeats 650000
theorem jet_const (z : F) : Jet (fun _ : E => z) := by
  refine ⟨contDiff_const,bounded _ (norm_nonneg z) (fun _=>le_rfl),bounded 0 le_rfl ?_⟩
  intro x
  rw [show fderiv ℝ (fun _ : E => z) x=0 from (hasFDerivAt_const z x).fderiv,norm_zero]
theorem jet_sub {f g : E→F} (hf : Jet f) (hg : Jet g) : Jet (fun x=>f x-g x) := by
  refine ⟨hf.smooth.sub hg.smooth,mono (poly_add hf.val hg.val) (fun x=>norm_sub_le _ _),?_⟩
  apply mono (poly_add hf.grad hg.grad)
  intro x
  change ‖fderiv ℝ (f-g) x‖ ≤ _
  rw [((hf.smooth.differentiable_one x).hasFDerivAt.sub (hg.smooth.differentiable_one x).hasFDerivAt).fderiv]
  exact norm_sub_le _ _
theorem jet_add {f g : E→F} (hf : Jet f) (hg : Jet g) : Jet (fun x=>f x+g x) := by
  refine ⟨hf.smooth.add hg.smooth,mono (poly_add hf.val hg.val) (fun x=>norm_add_le _ _),?_⟩
  apply mono (poly_add hf.grad hg.grad)
  intro x
  change ‖fderiv ℝ (f+g) x‖ ≤ _
  rw [((hf.smooth.differentiable_one x).hasFDerivAt.add (hg.smooth.differentiable_one x).hasFDerivAt).fderiv]
  exact norm_add_le _ _

theorem jet_compose {a : E→G→L[ℝ]H} {b : E→F→L[ℝ]G} (ha : Jet a) (hb : Jet b) :
    Jet (fun x => (a x).comp (b x)) := by
  let C := ContinuousLinearMap.compL ℝ F G H
  have h := Jet.linear_after (E:=E) (F:=G→L[ℝ]H) (G:=(F→L[ℝ]G)→L[ℝ](F→L[ℝ]H)) C ha
  exact h.apply hb

theorem jet_linear (A : E→L[ℝ]F) : Jet A := ⟨A.contDiff,grows_lip A.lipschitzWith,
  bounded ‖A‖ (norm_nonneg _) (fun x=> (congrArg norm (A.fderiv (x:=x))).le)⟩

variable [FiniteDimensional ℝ E]
theorem priced_logdet (C : E≃E) (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm) :
    Jet (fderiv ℝ (logdet C)) := by
  obtain ⟨L,M,hf⟩ := hC.price
  obtain ⟨l,m,hg⟩ := hi
  let U := fun x => fderiv ℝ C.symm (C x)
  let D := fderiv ℝ (fderiv ℝ C)
  have hU : Jet U := (djet hI ⟨l,m,hg⟩).comp_lip hf.lip (hC.smooth.of_le (by norm_num))
  have hD : Jet D := ddjet hC
  let K := ContinuousLinearMap.compL ℝ E E E
  have ht := jet_compose (jet_const (E:=E) (tr (E:=E))) (Jet.linear_after K hU)
  have h := jet_compose ht hD
  have eq : fderiv ℝ (logdet C) = fun x => (tr.comp (K (U x))).comp (D x) := by
    funext x
    ext v
    exact chart_logdet_dir C (hC.smooth.of_le (by norm_num)) hg.diff x v
  rw [eq]
  exact h

/-- First *and* second logarithmic-density derivative prices survive the
true full fitted coordinate change. Forward D³ plus inverse D² suffice.
No inverse D³ price or fourth-derivative chart estimate is used. -/
theorem priced_observed_score (C : E≃E) (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm)
    (p : E→ℝ) (hp : Differentiable ℝ p) (hpos : ∀ z,0<p z) (hScore : Jet (fderiv ℝ (Real.log ∘ p))) :
    Jet (fderiv ℝ (Real.log ∘ obs C p)) := by
  obtain ⟨L,M,hf⟩ := hC.price
  obtain ⟨l,m,hg⟩ := hi
  have hIjet := djet hI ⟨l,m,hg⟩
  have hdet := priced_logdet C hC ⟨l,m,hg⟩ hI
  let q := fun x => Real.log (p x)-logdet C x
  have hq : Differentiable ℝ q := (hp.log (fun z=>(hpos z).ne')).sub
    (logdet_diff (hC.smooth.of_le (by norm_num)) hg.diff)
  have h1 : fderiv ℝ q = fun x => fderiv ℝ (Real.log ∘ p) x-fderiv ℝ (logdet C) x := by
    funext x
    exact (((hp x).log (hpos x).ne').hasFDerivAt.sub
      ((logdet_diff (hC.smooth.of_le (by norm_num)) hg.diff x).hasFDerivAt)).fderiv
  have h0 := log_pull hf.diff hg.diff p (fun z => (hpos z).ne')
  have eq : (Real.log ∘ obs C p) = q ∘ C.symm := by
    funext y
    have e := congrFun h0 (C.symm y)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e
  have he : fderiv ℝ (Real.log ∘ obs C p) = fun y => (fderiv ℝ q (C.symm y)).comp (fderiv ℝ C.symm y) := by
    rw [eq]; exact funext (fun y=>fderiv_comp y (hq _) (hg.diff _))
  rw [he,h1]
  exact jet_compose ((jet_sub hScore hdet).comp_lip hg.lip (hI.of_le (by norm_num))) hIjet
end
end ColdStartV13.VisitPricedObservedScore
#print axioms ColdStartV13.VisitPricedObservedScore.priced_logdet
#print axioms ColdStartV13.VisitPricedObservedScore.priced_observed_score
