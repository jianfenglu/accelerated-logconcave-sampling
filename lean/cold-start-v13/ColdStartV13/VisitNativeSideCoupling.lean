import ColdStartV13.VisitActualShiftedScoreProjection
import ColdStartV13.VisitRetainedOUProjection
namespace ColdStartV13.VisitNativeSideCoupling
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitParametricRetainedMap
open ColdStartV13.VisitMomentumClock ColdStartV13.VisitMomentumSemigroup ColdStartV13.VisitMomentumRegression ColdStartV13.OUGradientBudget
open ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitSparePhysical
noncomputable section
set_option maxHeartbeats 1100000
variable {A : Type*} [MeasurableSpace A] {d : ℕ}

theorem kernel_convolution (K : Kernel A (Space d)) [IsMarkovKernel K] {c : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (m : A→Space d) (hm : Measurable m)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v) :
    let t := ouPrecisionClock c v p
    let H := sourceSpareKernel K (fun _=>c) m v
    sourceSpareKernel K (fun _=>c) m p =
      retainingMap (H.prod (Kernel.const A (stdGaussian (Space d))))
        (fun z : A×(Space d×Space d)=>observedPair t z.2) := by
  intro t H
  have ht : 0<t := clock_image_positive hc₀ hc₁ hp le_rfl hpv ⟨p,⟨le_rfl,le_rfl⟩,rfl⟩
  let : IsMarkovKernel H := sourceSpareKernel_markov K measurable_const hm v
  let : IsMarkovKernel (sourceSparePrior K (fun _=>c) m) := sourceSparePrior_markov K measurable_const hm
  have hobs : Measurable (observedPair (E:=Space d) t) := by
    unfold observedPair
    fun_prop
  ext a s hs
  have hc : c<1 := by linarith
  have E := sourceSpareKernel_apply K (c:=fun _ => c) measurable_const hm p a hc
  have hEm : Measurable (fun z : A×(Space d×Space d)=>observedPair t z.2) := hobs.comp measurable_snd
  rw [E,retainingMap_apply (H.prod (Kernel.const A (stdGaussian (Space d)))) hEm,Kernel.prod_apply,Kernel.const_apply]
  have G : H a=physicalMomentumLaw (sourceSparePrior K (fun _=>c) m a) c v :=
    sourceSpareKernel_apply K (c:=fun _ => c) measurable_const hm v a hc
  rw [G]
  exact congrArg (fun μ : Measure (Space d)=>μ s)
    (physical_lower_law_matches_observedPair (sourceSparePrior K (fun _=>c) m a) hc₀ hc₁ hp hpv.le ht.le)

theorem actual_convolution (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A (Space d)) [IsMarkovKernel K] {c : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (m : A→Space d) (hm : Measurable m)
    {p v : ℝ} (hp : 10≤p) (hpv : p<v) :
    let t := ouPrecisionClock c v p
    let H := sourceSpareKernel K (fun _=>c) m v
    ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p =
      ((ν ⊗ₘ H).prod (stdGaussian (Space d))).map
        (fun z : (A×Space d)×Space d=>(z.1.1,observedPair t (z.1.2,z.2))) := by
  intro t H
  let : IsMarkovKernel H := sourceSpareKernel_markov K measurable_const hm v
  have hobs : Measurable (observedPair (E:=Space d) t) := by unfold observedPair; fun_prop
  rw [kernel_convolution K hc₀ hc₁ m hm hp hpv]
  exact (noisy_retainingMap_law ν H (stdGaussian (Space d)) (hobs.comp measurable_snd)).symm

def side {n : ℕ} (z : State d n×Space d) : ArraySpace n d×(Space d×Space d) :=
  (z.1.2,(z.1.1,z.2))

theorem side_measurable {n : ℕ} : Measurable (side (d:=d) (n:=n)) := by unfold side; fun_prop

/-- The global true low precision after choosing arbitrary random retained
array side data. This couples the genuine native conditional high/low
laws on the identical (X,spare) pair as the random-side bracket. -/
theorem actual_side {n : ℕ} (ν : Measure (State d n)) [IsProbabilityMeasure ν]
    (K : Kernel (State d n) (Space d)) [IsMarkovKernel K] {c : ℝ}
    (hc₀ : 0≤c) (hc₁ : c≤1/128) (m : State d n→Space d) (hm : Measurable m)
    (v : ℝ) :
    let J := fun p=>ν ⊗ₘ sourceSpareKernel K (fun _=>c) m p
    ∃ μ : Measure (ArraySpace n d), ∃ H : Kernel (ArraySpace n d) (Space d×Space d),
      IsProbabilityMeasure μ ∧ IsMarkovKernel H ∧
      (J v).map side=μ ⊗ₘ H ∧
      ∀ {p : ℝ}, 10≤p → p<v →
        (J p).map side =
          ((μ ⊗ₘ H).prod (stdGaussian (Space d))).map
            (fun z : (ArraySpace n d×(Space d×Space d))×Space d=>
              (z.1.1,retainedRead (ouPrecisionClock c v p) (z.1.2,z.2))) := by
  intro J
  let γ := stdGaussian (Space d)
  let U := (J v).map side
  let : IsMarkovKernel (sourceSpareKernel K (fun _=>c) m v) := sourceSpareKernel_markov K measurable_const hm v
  let : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff side_measurable.aemeasurable).2 inferInstance
  refine ⟨U.fst,U.condKernel,inferInstance,inferInstance,(U.disintegrate U.condKernel).symm,?_⟩
  intro p hp hpv
  let t := ouPrecisionClock c v p
  let W := fun z : (State d n×Space d)×Space d=>(z.1.1,observedPair t (z.1.2,z.2))
  let R := fun z : (ArraySpace n d×(Space d×Space d))×Space d=>(z.1.1,retainedRead t (z.1.2,z.2))
  have hW : Measurable W := by unfold W observedPair; fun_prop
  have hR : Measurable R := measurable_fst.fst.prodMk
    ((retainedRead_fixed_measurable t).comp (measurable_fst.snd.prodMk measurable_snd))
  have hJ : J p=((J v).prod γ).map W := actual_convolution ν K hc₀ hc₁ m hm hp hpv
  change _ = ((U.fst ⊗ₘ U.condKernel).prod γ).map R
  rw [hJ,Measure.map_map side_measurable hW,U.disintegrate U.condKernel]
  change _ = (((J v).map side).prod γ).map R
  have hProd := Measure.map_prod_map (J v) γ side_measurable (measurable_id : Measurable (id : Space d→Space d))
  rw [Measure.map_id] at hProd
  rw [hProd,Measure.map_map hR (side_measurable.prodMap measurable_id)]
  rfl
end
end ColdStartV13.VisitNativeSideCoupling
#print axioms ColdStartV13.VisitNativeSideCoupling.actual_side
