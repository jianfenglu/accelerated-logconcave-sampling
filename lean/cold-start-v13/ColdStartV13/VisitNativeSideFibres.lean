import ColdStartV13.VisitNativeSideCoupling
import ColdStartV13.VisitNativeProjectedVector
namespace ColdStartV13.VisitNativeSideFibres
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitNativeSideCoupling ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitPhysicalSourceKernels
open ColdStartV13.OUIntegratedMark
noncomputable section
set_option maxHeartbeats 1100000

/-- Reindex the retained first coordinate by a literal measurable equivalence;
this does not add a second conditional distribution. -/
theorem map_retained {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]
    (ν : Measure A) [IsFiniteMeasure ν] (K : Kernel A E) [IsMarkovKernel K] (e : A≃ᵐ B) :
    (ν ⊗ₘ K).map (Prod.map e id)=ν.map e ⊗ₘ (K.comap e.symm e.symm.measurable) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have h1 : Measurable (Prod.map e id : A×E→B×E) := e.measurable.prodMap measurable_id
  have h2 : Measurable (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) := by
    exact hg.lintegral_kernel_prod_right' (κ:=K.comap e.symm e.symm.measurable)
  rw [lintegral_map hg h1]
  change (∫⁻ a : A×E, (g ∘ Prod.map e id) a ∂ν ⊗ₘ K)=_
  rw [Measure.lintegral_compProd (hg.comp h1),
    Measure.lintegral_compProd hg,show (fun y : B=>∫⁻ z,g (y,z) ∂(K.comap e.symm e.symm.measurable) y)=
      (fun y : B=>∫⁻ z,g (y,z) ∂K (e.symm y)) from rfl,lintegral_map h2 e.measurable]
  simp only [Prod.map_apply,id_eq,MeasurableEquiv.symm_apply_apply,Function.comp_apply]

variable {d n : ℕ}

def retainedSwap (ν : Measure (State d n)) : Measure (ArraySpace n d×Space d) :=
  ν.map MeasurableEquiv.prodComm

theorem retainedSwap_prob (ν : Measure (State d n)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (retainedSwap ν) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodComm.measurable.aemeasurable).2 inferInstance

def sideSpareKernel (K : Kernel (State d n) (Space d)) :
    Kernel (ArraySpace n d×Space d) (Space d) :=
  K.comap Prod.swap measurable_swap

theorem sideSpareKernel_markov (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    IsMarkovKernel (sideSpareKernel K) := by
  unfold sideSpareKernel
  infer_instance

theorem actual_factor (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    (ν ⊗ₘ K).map side=R.fst ⊗ₘ (R.condKernel ⊗ₖ sideSpareKernel K) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  let e : State d n ≃ᵐ ArraySpace n d×Space d := MeasurableEquiv.prodComm
  let S := sideSpareKernel K
  let : IsMarkovKernel S := sideSpareKernel_markov K
  let A : (ArraySpace n d×Space d)×Space d ≃ᵐ ArraySpace n d×(Space d×Space d) :=
    MeasurableEquiv.prodAssoc
  have hE : (ν ⊗ₘ K).map (Prod.map e id)=R ⊗ₘ S := map_retained ν K e
  have hSide : side (d:=d) (n:=n)=A ∘ Prod.map e id := rfl
  rw [hSide,←Measure.map_map A.measurable (e.measurable.prodMap measurable_id),hE]
  conv_lhs => rw [←R.disintegrate R.condKernel]
  exact Measure.compProd_assoc'

/-- A genuine global tested-score projection can be used at a.e. fixed
retained array state, under the same exact physical (X,spare) fibre. -/
theorem projection_fibres (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K]
    (H L : State d n×Space d→Space d) {t : ℝ}
    (h : ∀ᵐ R ∂ν, ∀ y u : Space d, ⟪L (R,y),u⟫_ℝ=
      ouMark (K R) (fun w=>⟪H (R,w),u⟫_ℝ) t y) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    ∀ᵐ a ∂R.fst, ∀ᵐ x ∂R.condKernel a, ∀ y u : Space d,
      ⟪L ((x,a),y),u⟫_ℝ=ouMark (sideSpareKernel K (a,x)) (fun w=>⟪H ((x,a),w),u⟫_ℝ) t y := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  have hF : Measure.QuasiMeasurePreserving (Prod.swap : ArraySpace n d×Space d→State d n) R ν := by
    refine ⟨measurable_swap,?_⟩
    have he : R.map Prod.swap=ν := by
      unfold R retainedSwap
      rw [Measure.map_map measurable_swap MeasurableEquiv.prodComm.measurable]
      exact Measure.map_id
    rw [he]
  have h' := hF.ae h
  rw [←R.disintegrate R.condKernel] at h'
  exact Measure.ae_ae_of_ae_compProd h'
end
end ColdStartV13.VisitNativeSideFibres
#print axioms ColdStartV13.VisitNativeSideFibres.actual_factor
#print axioms ColdStartV13.VisitNativeSideFibres.projection_fibres
