import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitSpareMehlerProjection
import ColdStartV13.V0808GainCompactProjectedSource
import ColdStartV13.V0808GainProjectedAffineMark
import ColdStartV13.V0808GainConditionalHaar
import ColdStartV13.VisitGeneralGainFacts

/-! Pointwise-in-precision projection for the canonical retained upper
pair. The base normalization is the gain times one fixed variance
constant. Establish the OU conditional identity on each side for
every lower precision, before transporting either affine mark. -/
namespace ColdStartV13.V0808GainStarPairedProjection
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Real
open VisitArrayConditioning (Space)
open GaussianSobolev (V)
open VisitGeneralGainClock (Window time attenuation)
open VisitGeneralActualEasyRead (ProjectedMark)
open RetainedWarmLikelihood (ell ell_contDiff retainedLaw)
open OUIntegratedMark (ouMark)
open OUGradientBudget (observedPair)
open V0808GainConditionalHaar.SideObservation (observeKernel observeKernel_apply observeKernel_markov)
open scoped RealInnerProductSpace Gradient MeasureTheory ProbabilityTheory ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×X

/-- If `σ²` is the retained row's fixed variance before normalizing
its gain, then the original compact spare is σ times that gain. -/
def normalized (κ : Kernel X X) (σ g : ℝ) (w : Y) : X :=
  (σ*g)⁻¹ • gradient (ell (κ w.1) g) w.2

theorem inner (κ : Kernel X X) (σ g : ℝ) (w : Y) (u : X) :
    ⟪normalized κ σ g w,u⟫_ℝ=fderiv ℝ (ell (κ w.1) g) w.2 (σ⁻¹ • u)/g := by
  rw [normalized,real_inner_smul_left,inner_gradient_left,map_smul,smul_eq_mul,mul_inv_rev,div_eq_mul_inv]
  ring

/-- The actual OU formula, with the same fixed canonical prior at
both precisions. It does not rely on selecting a set of high side
rows simultaneously for an uncountable collection of lower rates. -/
theorem base (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Kernel X X) [IsMarkovKernel κ] (σ : ℝ)
    {g speed : ℝ→ℝ} {a v m : ℝ} (w : Window g speed a v m)
    (hGain : ∀p∈Icc a v,(g p)^2<1) :
    let hi := observeKernel κ (g v)
    letI := observeKernel_markov κ (g v)
    let zH := normalized κ σ (g v)
    let zL := fun p=>normalized κ σ (g p)
    StronglyMeasurable zH → MemLp zH 2 (ν ⊗ₘ hi) →
    ProjectedMark ν hi a (time g v) zH zL := by
  intro hi zH zL hm hLp
  let : IsMarkovKernel hi := observeKernel_markov κ (g v)
  have hVa : v∈Icc a v := ⟨by linarith [w.gap],le_rfl⟩
  have hv : (g v)^2<1 := hGain v hVa
  have hv₀ : 0<g v := w.positive v hVa
  have hP (p : ℝ) (hp : p∈Icc a (a+1)) : p∈Icc a v :=
    ⟨hp.1,hp.2.trans w.gap.le⟩
  have hWindow : ∀ᵐ p ∂(volume : Measure ℝ).restrict (Icc a (a+1)),p∈Icc a (a+1) :=
    ae_restrict_mem measurableSet_Icc
  refine ⟨hm,hLp,?_,?_⟩
  · filter_upwards [hWindow] with p hp
    exact ae_of_all _ (fun x=>by
      have he := (ell_contDiff (κ x) (hGain p (hP p hp))).continuous_fderiv (by norm_num)
      change Continuous (fun o=> (σ*g p)⁻¹ • gradient (ell (κ x) (g p)) o)
      have hS : Continuous (fun _ : X => (σ*g p)⁻¹) := continuous_const
      exact hS.smul ((InnerProductSpace.toDual ℝ X).symm.continuous.comp he))
  · filter_upwards [hWindow] with p hp
    obtain ⟨ht,hg⟩ := attenuation w hp
    refine V0808GainCompactSideCE.Vector.vector ν hi ht zH (zL p) hm (hLp.integrable (by norm_num)) ?_
    apply ae_of_all
    intro x y u
    have hq := VisitSpareMehlerProjection.actual_normalized_lower_score_projected
      (κ x) ht hv₀ hv y (σ⁻¹ • u)
    change fderiv ℝ (ell (κ x) (exp (-time g v p)*g v)) y (σ⁻¹ • u) /
      (exp (-time g v p)*g v) =
      ouMark (retainedLaw (κ x) (g v)) (fun o=>fderiv ℝ (ell (κ x) (g v)) o (σ⁻¹ • u)/g v)
        (time g v p) y at hq
    rw [hg] at hq
    rw [show hi x=retainedLaw (κ x) (g v) from observeKernel_apply κ (g v) x]
    simpa only [zH,zL,inner] using hq

/-- Transport both held affine marks through that single canonical
projection. The two affine coefficients and offsets are fixed in the
held spatial argument, never independently refit at a lower precision. -/
theorem paired {I K : Type*} [Fintype I] [Fintype K]
    (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ] (σ : ℝ)
    {g speed : ℝ→ℝ} {a v m : ℝ} (w : Window g speed a v m)
    (hGain : ∀p∈Icc a v,(g p)^2<1)
    (A₁ : X→X→L[ℝ]V I) (b₁ : X→V I) (A₂ : X→X→L[ℝ]V K) (b₂ : X→V K)
    (ha₁ : Continuous A₁) (hb₁ : Continuous b₁) (ha₂ : Continuous A₂) (hb₂ : Continuous b₂)
    {B₁ B₂ : ℝ} (h₁ : ∀x,‖A₁ x‖≤B₁) (h₂ : ∀x,‖A₂ x‖≤B₂) :
    let hi := observeKernel κ (g v)
    letI := observeKernel_markov κ (g v)
    let z := fun p=>normalized κ σ (g p)
    let F₁ := fun p q=>b₁ q.1+A₁ q.1 (z p q)
    let F₂ := fun p q=>b₂ q.1+A₂ q.1 (z p q)
    StronglyMeasurable (z v) → MemLp (z v) 2 (ν ⊗ₘ hi) →
    MemLp (F₁ v) 2 (ν ⊗ₘ hi) → MemLp (F₂ v) 2 (ν ⊗ₘ hi) →
    ProjectedMark ν hi a (time g v) (F₁ v) F₁ ∧ ProjectedMark ν hi a (time g v) (F₂ v) F₂ := by
  intro hi z F₁ F₂ hm hz hF₁ hF₂
  let : IsMarkovKernel hi := observeKernel_markov κ (g v)
  have hp : ProjectedMark ν hi a (time g v) (z v) z :=
    base ν κ σ w hGain hm hz
  exact ⟨V0808GainProjectedAffineMark.actual_of_uniform ν hi a (time g v) (z v) z hp
      A₁ b₁ ha₁ hb₁ B₁ h₁ hF₁,
    V0808GainProjectedAffineMark.actual_of_uniform ν hi a (time g v) (z v) z hp
      A₂ b₂ ha₂ hb₂ B₂ h₂ hF₂⟩

end
end ColdStartV13.V0808GainStarPairedProjection
#assert_standard_axioms ColdStartV13.V0808GainStarPairedProjection.base
#assert_standard_axioms ColdStartV13.V0808GainStarPairedProjection.paired
#print axioms ColdStartV13.V0808GainStarPairedProjection.paired
