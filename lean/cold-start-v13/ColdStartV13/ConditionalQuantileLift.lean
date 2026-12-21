import ColdStartV13.ParametricQuantile
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! # Exact lifting of a transported prefix through one conditional fiber -/
namespace ColdStartV13.ConditionalQuantileLift

open MeasureTheory ProbabilityTheory Filter Set Function
open ColdStartV13.PositiveQuantile ColdStartV13.ParametricQuantile
open scoped Topology ENNReal ProbabilityTheory

noncomputable section

theorem map_compProd_by_fiber {A B E F : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {κ : Kernel A E} [IsSFiniteKernel κ] {η : Kernel B F} [IsSFiniteKernel η]
    {P : A → B} {Q : A × E → F} (hP : Measurable P) (hQ : Measurable Q)
    (hmap : μ.map P = ν) (hfiber : ∀ a, (κ a).map (fun x => Q (a,x)) = η (P a)) :
    (μ ⊗ₘ κ).map (fun p => (P p.1,Q p)) = ν ⊗ₘ η := by
  have hT : Measurable (fun p => (P p.1,Q p)) :=
    (hP.comp measurable_fst).prodMk hQ
  ext s hs
  rw [Measure.map_apply hT hs,Measure.compProd_apply (hs.preimage hT),
    Measure.compProd_apply hs,← hmap]
  have hη : Measurable (fun b => η b (Prod.mk b ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  rw [lintegral_map hη hP]
  apply lintegral_congr
  intro a
  have hQa : Measurable (fun x => Q (a,x)) := hQ.comp measurable_prodMk_left
  rw [← hfiber a,Measure.map_apply hQa (hs.preimage measurable_prodMk_left)]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H]

def densityKernel (f : H → ℝ → ℝ) : Kernel H ℝ :=
  (Kernel.const H (volume : Measure ℝ)).withDensity (fun x y => ENNReal.ofReal (f x y))

omit [NormedAddCommGroup H] [NormedSpace ℝ H] [BorelSpace H] in
theorem densityKernel_apply {f : H → ℝ → ℝ} (hf : Measurable (uncurry f)) (h : H) :
    densityKernel f h = (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f h x)) := by
  unfold densityKernel
  have h' : Measurable (uncurry (fun x y => ENNReal.ofReal (f x y))) :=
    ENNReal.measurable_ofReal.comp hf
  rw [Kernel.withDensity_apply _ h',Kernel.const_apply]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] [BorelSpace H] in
theorem densityKernel_markov {f : H → ℝ → ℝ} (hf : Measurable (uncurry f))
    (hF : PositiveFiber f) : IsMarkovKernel (densityKernel f) := by
  constructor
  intro x
  constructor
  rw [densityKernel_apply hf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hF.integrable x)
      (Filter.Eventually.of_forall fun y => (hF.positive x y).le),
    hF.mass x,ENNReal.ofReal_one]

theorem contDiff_and_map_lift
    {f g : H → ℝ → ℝ} (hf : PositiveFiber f) (hg : PositiveFiber g)
    (hfm : Measurable (uncurry f)) (hgm : Measurable (uncurry g))
    (hfc : ContDiff ℝ 1 (cum f)) (hgc : ContDiff ℝ 1 (cum g))
    {P : H → H} (hP : ContDiff ℝ 1 P)
    {μ ν : Measure H} [SFinite μ] [SFinite ν] (hmap : μ.map P = ν) :
    let gh := fun x => g (P x)
    let hg' : PositiveFiber gh :=
      ⟨fun x => hg.integrable (P x),fun x => hg.continuous (P x),
        fun x => hg.positive (P x),fun x => hg.mass (P x)⟩
    let T := fun p : H × ℝ => (P p.1,fiberQuantile hf hg' p)
    ContDiff ℝ 1 T ∧ (μ ⊗ₘ densityKernel f).map T = ν ⊗ₘ densityKernel g := by
  intro gh hg' T
  have hgm' : ContDiff ℝ 1 (cum gh) :=
    hgc.comp (((hP.comp contDiff_fst).prodMk contDiff_snd))
  have hQ : ContDiff ℝ 1 (fiberQuantile hf hg') :=
    contDiff_fiberQuantile hf hg' hfc hgm'
  have hTc : ContDiff ℝ 1 T := (hP.comp contDiff_fst).prodMk hQ
  let : IsMarkovKernel (densityKernel f) := densityKernel_markov hfm hf
  let : IsMarkovKernel (densityKernel g) := densityKernel_markov hgm hg
  refine ⟨hTc,map_compProd_by_fiber hP.continuous.measurable hQ.continuous.measurable hmap ?_⟩
  intro a
  rw [densityKernel_apply hfm,densityKernel_apply hgm]
  exact rearrange_map (hf.integrable a) (hf.continuous a) (hf.positive a) (hf.mass a)
    (hg.integrable (P a)) (hg.continuous (P a)) (hg.positive (P a)) (hg.mass (P a))

end
end ColdStartV13.ConditionalQuantileLift
