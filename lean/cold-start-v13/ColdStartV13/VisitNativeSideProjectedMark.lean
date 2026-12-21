import ColdStartV13.VisitNativeSideFibres
namespace ColdStartV13.VisitNativeSideProjectedMark
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeSideFibres ColdStartV13.VisitNativeSideCoupling ColdStartV13.VisitNativeProjectedVector
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.OUIntegratedMark ColdStartV13.OUGradientBudget
noncomputable section
set_option maxHeartbeats 1050000
variable {d n : ℕ}

theorem compProd_section {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (F : Kernel A B) [IsMarkovKernel F] (K : Kernel (A×B) E) [IsMarkovKernel K] (a : A) :
    (F ⊗ₖ K) a=F a ⊗ₘ K.comap (Prod.mk a) measurable_prodMk_left := by
  ext s hs
  rw [Kernel.compProd_apply hs,Measure.compProd_apply hs]
  rfl

/-- Genuine side-by-side projected L² mark. In the lower observation
the physically unchanged position is retained along with the low spare. -/
theorem actual_side_mark (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K]
    (H L : State d n×Space d→Space d) {t : ℝ} (ht : 0<t)
    (hH : StronglyMeasurable H) (hI : MemLp H 2 (ν ⊗ₘ K))
    (h : ∀ᵐ R ∂ν, ∀ y u : Space d, ⟪L (R,y),u⟫_ℝ=
      ouMark (K R) (fun w=>⟪H (R,w),u⟫_ℝ) t y) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let κ := sideSpareKernel K
    letI := sideSpareKernel_markov K
    ∀ᵐ a ∂R.fst,
    let ψ := fun z : Space d×Space d=>H ((z.1,a),z.2)
    let φ := fun z : Space d×Space d=>L ((z.1,a),z.2)
    let Ka := κ.comap (Prod.mk a) measurable_prodMk_left
    let μ := R.condKernel a ⊗ₘ Ka.prod (Kernel.const (Space d) (stdGaussian (Space d)))
    let Y := fun z : Space d×(Space d×Space d)=>(z.1,observedPair t z.2)
    MemLp ψ 2 ((R.condKernel ⊗ₖ κ) a) ∧
      μ[fun z=>ψ (z.1,z.2.1) | (inferInstance : MeasurableSpace (Space d×Space d)).comap Y] =ᵐ[μ] φ ∘ Y := by
  intro R κ
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let : IsMarkovKernel κ := sideSpareKernel_markov K
  let J := R.condKernel ⊗ₖ κ
  let F := fun z : ArraySpace n d×(Space d×Space d)=>H ((z.2.1,z.1),z.2.2)
  have hM : StronglyMeasurable F := hH.comp_measurable (by fun_prop)
  have hF : MemLp F 2 (R.fst ⊗ₘ J) := by
    rw [←actual_factor ν K]
    exact (memLp_map_measure_iff hM.aestronglyMeasurable side_measurable.aemeasurable).2 hI
  have hFn := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hF
  have hCond := (Measure.integrable_compProd_iff (by fun_prop :
    AEStronglyMeasurable (fun z=>‖F z‖^2) (R.fst ⊗ₘ J))).1 hFn
  have hPr := projection_fibres ν K H L h
  filter_upwards [hCond.1,hPr] with a ha hKa
  intro ψ φ Ka μ Y
  have hψ : StronglyMeasurable ψ := hH.comp_measurable (by fun_prop)
  have hL : MemLp ψ 2 (J a) := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).2 ha
  refine ⟨hL,?_⟩
  have hL' : Integrable ψ (R.condKernel a ⊗ₘ Ka) := by
    rw [←compProd_section R.condKernel κ a]
    exact hL.integrable (by norm_num)
  exact vector (R.condKernel a) Ka ht ψ φ hψ hL' hKa
end
end ColdStartV13.VisitNativeSideProjectedMark
#print axioms ColdStartV13.VisitNativeSideProjectedMark.actual_side_mark
