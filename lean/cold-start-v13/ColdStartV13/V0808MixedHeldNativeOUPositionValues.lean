import ColdStartV13.V0808MixedHeldNativeOULowerAEMass

/-! Only continuity in the position to be differentiated is needed.
The original across-Haar equality therefore upgrades to every
position at almost every actual observed spare. There is no assumed
pointwise formula on an unrelated cylindrical density. -/
namespace ColdStartV13.V0808MixedHeldNativeOUPositionValues
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.HeatEquation (weight prefactor)
open ColdStartV13.V0808MixedHeldNativeOUTransition (variance positive_variance)
open ColdStartV13.V0808MixedHeldNativeOULowerAEMass (w w_positive w_bound lowerDensity)
noncomputable section
variable {n : ℕ}
local notation "X" => VisitArrayConditioning.Space n
local notation "S" => X×X
local notation "V" => (volume : Measure X)

theorem position_continuous {s : ℝ} (hs : 0<s) (f : S→ℝ) (hf : Continuous f)
    (hP : ∀q,0≤f q) (R : X→ℝ) (hR : Integrable R V) (hTail : ∀q,f q≤R q.2) (y : X) :
    Continuous (fun x : X=>lowerDensity s f (x,y)) := by
  let W : X→ℝ := fun o=>w s y o
  let F : X→X→ℝ := fun x o=>W o*f (x,o)
  let L := prefactor X (variance s)
  let B : X→ℝ := fun o=>L*R o
  have hB : Integrable B V := hR.const_mul L
  have hL : 0≤L := by
    have := positive_variance hs
    unfold L prefactor
    positivity
  have hW : Continuous W := by
    change Continuous (fun o : X=>w s y o)
    unfold w weight
    fun_prop
  have hm (x : X) : AEStronglyMeasurable (F x) V := by
    have hR₀ : Continuous (fun o : X=>(x,o)) := continuous_const.prodMk continuous_id
    have hF₀ : Continuous (fun o : X=>f (x,o)) := hf.comp hR₀
    exact (hW.mul hF₀).aestronglyMeasurable
  have hD (x : X) : ∀ᵐ o ∂V,‖F x o‖≤B o := ae_of_all _ fun o=>by
    have hW₀ : 0≤W o := (w_positive hs y o).le
    have hW₁ : W o≤L := w_bound hs y o
    change ‖W o*f (x,o)‖≤L*R o
    rw [Real.norm_of_nonneg (mul_nonneg hW₀ (hP _))]
    exact mul_le_mul hW₁ (hTail (x,o)) (hP _) hL
  have hCont (o : X) : Continuous (fun x : X=>F x o) := by
    have hR₀ : Continuous (fun x : X=>(x,o)) := continuous_id.prodMk continuous_const
    have hF₀ : Continuous (fun x : X=>f (x,o)) := hf.comp hR₀
    exact continuous_const.mul hF₀
  change Continuous (fun x : X=>∫ o,F x o ∂V)
  exact continuous_of_dominated (μ:=V) (F:=F) (bound:=B) hm hD hB (ae_of_all V hCont)

/-- At almost every actual retained lower spare, the genuine regular
lower density equals the original OU integral at every position. -/
theorem actual {s : ℝ} (hs : 0<s) (f g : S→ℝ) (hf : Continuous f) (hg : Continuous g)
    (hP : ∀q,0≤f q) (R : X→ℝ) (hR : Integrable R V) (hTail : ∀q,f q≤R q.2)
    (hAE : g=ᵐ[(V).prod V] lowerDensity s f) :
    ∀ᵐ y ∂V,∀x : X,g (x,y)=lowerDensity s f (x,y) := by
  have hSwap : g=ᵐ[((V).prod V).map (Prod.swap : S→S)] lowerDensity s f := by
    rw [Measure.prod_swap]
    exact hAE
  have hA : ∀ᵐ q : S ∂(V).prod V,g (q.2,q.1)=lowerDensity s f (q.2,q.1) :=
    ae_of_ae_map measurable_swap.aemeasurable hSwap
  have hSlice : ∀ᵐ y ∂V,∀ᵐ x ∂V,g (x,y)=lowerDensity s f (x,y) :=
    Measure.ae_ae_of_ae_prod hA
  filter_upwards [hSlice] with y hy
  have hgY : Continuous (fun x : X=>g (x,y)) :=
    hg.comp (continuous_id.prodMk continuous_const)
  exact congrFun (Measure.eq_of_ae_eq hy hgY (position_continuous hs f hf hP R hR hTail y))

end
end ColdStartV13.V0808MixedHeldNativeOUPositionValues
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUPositionValues.position_continuous
#print axioms ColdStartV13.V0808MixedHeldNativeOUPositionValues.position_continuous
#assert_standard_axioms ColdStartV13.V0808MixedHeldNativeOUPositionValues.actual
#print axioms ColdStartV13.V0808MixedHeldNativeOUPositionValues.actual
