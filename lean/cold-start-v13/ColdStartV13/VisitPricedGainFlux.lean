import ColdStartV13.VisitStackActualNativeThird
import ColdStartV13.VisitGainDivergenceCancellation
import ColdStartV13.VisitJetPolyPrice
namespace ColdStartV13.VisitPricedGainFlux
open ColdStartV13.VisitStackPriceCalculus ColdStartV13.VisitStackThirdCalculus ColdStartV13.VisitFreshThirdCalculus
open ColdStartV13.VisitJetPolyPrice ColdStartV13.VisitChartDivergence
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxHeartbeats 650000

omit [FiniteDimensional ℝ E] in
theorem djet {f : E→E} (h : ContDiff ℝ 3 f) (hP : Priced f) : Jet (fderiv ℝ f) := by
  obtain ⟨L,M,hf⟩ := hP
  exact Jet.of_bounded _ (h.fderiv_right (m:=1) (by norm_num)) L M
    (fun x => (hf.diff x).hasFDerivAt.le_of_lipschitz hf.lip)
    (fun x => ((h.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hf.dlip)

omit [FiniteDimensional ℝ E] in
theorem ddjet {f : E→E} (h : PricedThird f) : Jet (fderiv ℝ (fderiv ℝ f)) := by
  obtain ⟨L,M,hf⟩ := h.price
  obtain ⟨N,hN⟩ := h.bound
  exact Jet.of_bounded _ ((h.smooth.fderiv_right (m:=2) (by norm_num)).fderiv_right (m:=1) (by norm_num)) M N
    (fun x => ((h.smooth.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt.le_of_lipschitz hf.dlip)
    (fun x => (third_norm f x).trans_le (hN x))

def tr : (E→L[ℝ]E)→L[ℝ]ℝ :=
  let A : (E→L[ℝ]E) →ₗ[ℝ] (E→ₗ[ℝ]E) :=
    { toFun := fun M => M.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp A)

/-- The root-proved bounded third jet of the actual forward chart plus just
the first two inverse jets give the full first polynomial price of the
pushed velocity AND the scalar divergence. No inverse third price required.
This is exactly the scalar shift needed by the weak aggregate adjoint. -/
theorem priced_zero_div (C : E≃E) (hC : PricedThird (⇑C)) (hi : Priced (⇑C.symm)) (hI : ContDiff ℝ 3 C.symm)
    (b : E→E) (hb : Jet b) (hzero : ∀ x,div b x=0) :
    Jet (push C b) ∧ Jet (div (push C b)) := by
  obtain ⟨L,M,hf⟩ := hC.price
  obtain ⟨l,m,hg⟩ := hi
  have hC' := hC.smooth.of_le (by norm_num : (1:WithTop ℕ∞)≤3)
  have hi' := hI.of_le (by norm_num : (1:WithTop ℕ∞)≤3)
  have hIjet := djet hI ⟨l,m,hg⟩
  have hJ := (djet hC.smooth hC.price).apply hb
  refine ⟨hJ.comp_lip hg.lip hi',?_⟩
  let U := fun x => fderiv ℝ C.symm (C x)
  let B := fun x => fderiv ℝ (fderiv ℝ C) x (b x)
  have hU : Jet U := hIjet.comp_lip hf.lip hC'
  have hB : Jet B := (ddjet hC).apply hb
  let T := ContinuousLinearMap.compL ℝ E E E
  have hAB : Jet (fun x => (U x).comp (B x)) := (Jet.linear_after T hU).apply hB
  have htr := (Jet.linear_after (tr (E:=E)) hAB).comp_lip hg.lip hi'
  have eq : div (push C b) = (fun x => tr ((U x).comp (B x))) ∘ C.symm := by
    funext y
    let x := C.symm y
    have he : C x = y := C.apply_symm_apply y
    have h := div_push C (hC.smooth.of_le (by norm_num)) hg.diff b hb.smooth.differentiable_one x
    rw [he,hzero,zero_add,chart_logdet_dir C (hC.smooth.of_le (by norm_num)) hg.diff] at h
    exact h
  rw [eq]
  exact htr
end
end ColdStartV13.VisitPricedGainFlux
#print axioms ColdStartV13.VisitPricedGainFlux.priced_zero_div
