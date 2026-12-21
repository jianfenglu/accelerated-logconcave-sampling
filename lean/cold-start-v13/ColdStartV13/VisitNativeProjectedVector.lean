import ColdStartV13.VisitActualShiftedScoreProjection
import ColdStartV13.VisitExactOUProjectionDerivative
import ColdStartV13.VisitProjectedAffinePrice
namespace ColdStartV13.VisitNativeProjectedVector
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitExactOUProjectionDerivative
open ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
noncomputable section
set_option maxHeartbeats 1200000
variable {A : Type*} [MeasurableSpace A] {d : ℕ}

theorem high_integrable (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A (Space d))
    [IsMarkovKernel K] (H : A×Space d→Space d) (hM : StronglyMeasurable H)
    (hI : Integrable H (ν ⊗ₘ K)) :
    Integrable (fun z : A×(Space d×Space d)=>H (z.1,z.2.1))
      (ν ⊗ₘ K.prod (Kernel.const A (stdGaussian (Space d)))) := by
  let Γ := stdGaussian (Space d)
  let η := K.prod (Kernel.const A Γ)
  let F := fun z : A×(Space d×Space d)=>H (z.1,z.2.1)
  have hFM : StronglyMeasurable F := hM.comp_measurable (measurable_fst.prodMk measurable_snd.fst)
  have h := (Measure.integrable_compProd_iff hM.aestronglyMeasurable).1 hI
  apply (Measure.integrable_compProd_iff hFM.aestronglyMeasurable).2
  constructor
  · filter_upwards [h.1] with a ha
    change Integrable (fun x : Space d×Space d=>H (a,x.1)) (η a)
    rw [show η a=(K a).prod Γ by unfold η; rw [Kernel.prod_apply,Kernel.const_apply]]
    exact ha.comp_fst Γ
  · change Integrable (fun a=>∫ z,‖H (a,z.1)‖ ∂η a) ν
    apply h.2.congr
    filter_upwards [h.1] with a ha
    rw [show η a=(K a).prod Γ by unfold η; rw [Kernel.prod_apply,Kernel.const_apply],
      integral_prod _ (ha.norm.comp_fst _)]
    simp [probReal_univ]

/-- Scalar OU projection in each tested spatial direction is the actual
conditional expectation of the vector. This uses the true joint
conditional expectation, not a new assumption on the lower vector. -/
theorem vector (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A (Space d)) [IsMarkovKernel K]
    {t : ℝ} (ht : 0<t) (H L : A×Space d→Space d)
    (hM : StronglyMeasurable H) (hI : Integrable H (ν ⊗ₘ K))
    (hProj : ∀ᵐ a ∂ν, ∀ y u : Space d,
      ⟪L (a,y),u⟫_ℝ=ouMark (K a) (fun w=>⟪H (a,w),u⟫_ℝ) t y) :
    let μ := ν ⊗ₘ K.prod (Kernel.const A (stdGaussian (Space d)))
    let Y := fun z : A×(Space d×Space d)=>(z.1,observedPair t z.2)
    μ[fun z=>H (z.1,z.2.1) | (inferInstance : MeasurableSpace (A×Space d)).comap Y] =ᵐ[μ] L ∘ Y := by
  intro μ Y
  let F := fun z : A×(Space d×Space d)=>H (z.1,z.2.1)
  let m := (inferInstance : MeasurableSpace (A×Space d)).comap Y
  let η := K.prod (Kernel.const A (stdGaussian (Space d)))
  have hF : Integrable F μ := high_integrable ν K H hM hI
  have hQ : Measure.QuasiMeasurePreserving (Prod.fst : A×(Space d×Space d)→A) μ ν := by
    refine ⟨measurable_fst,?_⟩
    change μ.fst ≪ ν
    rw [show μ=ν ⊗ₘ η from rfl,Measure.fst_compProd]
  have hP := hQ.ae hProj
  have hOne (i : Fin d) :
      ∀ᵐ z ∂μ, (μ[F|m] z) i=(L (Y z)) i := by
    let u := EuclideanSpace.basisFun (Fin d) ℝ i
    let T := innerSL ℝ u
    have hTM : StronglyMeasurable (T ∘ H) := T.continuous.comp_stronglyMeasurable hM
    have hTI : Integrable (T ∘ H) (ν ⊗ₘ K) := T.integrable_comp hI
    have hcan := retained_physical_ou_condExp ν K ht hTM hTI
    have hh := (ContinuousLinearMap.comp_condExp_comm (m:=m) hF T).trans hcan
    filter_upwards [hh,hP] with z hz hp
    change T (μ[F|m] z)=ouMark (K z.1) (fun y=>T (H (z.1,y))) t (Y z).2 at hz
    have e (w : Space d) : T w=⟪w,u⟫_ℝ :=
      (innerSL_apply_apply _ _ _).trans (real_inner_comm _ _)
    simp_rw [e] at hz
    have hp' := hp (Y z).2 u
    change ⟪L (Y z),u⟫_ℝ=_ at hp'
    rw [←hp',EuclideanSpace.inner_basisFun_real,EuclideanSpace.inner_basisFun_real] at hz
    exact hz
  filter_upwards [ae_all_iff.2 hOne] with z hz
  ext i
  exact hz i
end
end ColdStartV13.VisitNativeProjectedVector
#print axioms ColdStartV13.VisitNativeProjectedVector.vector
