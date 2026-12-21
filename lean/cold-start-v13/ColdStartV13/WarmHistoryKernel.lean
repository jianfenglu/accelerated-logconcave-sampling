import ColdStartV13.WarmClockFibre
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Disintegration of the likelihood-weighted Gaussian local block
over the actual fixed remaining-array history. -/
namespace ColdStartV13.WarmHistoryKernel
open MeasureTheory ProbabilityTheory Filter
open ColdStartV13.LocalZeroGainRN ColdStartV13.WarmClockFibre
open scoped ENNReal ProbabilityTheory

noncomputable section
variable {H E : Type*} [MeasurableSpace H] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local instance referenceIsProbability : IsProbabilityMeasure (reference E) := by
  unfold reference
  infer_instance

def logWeight (ell : H→E→ℝ) (y : H→E) (c : ℝ) (ha : H×(E×E)) : ℝ :=
  ell ha.1 (gainRead (y ha.1) c ha.2)

def normalizer (ell : H→E→ℝ) (y : H→E) (c : ℝ) (h : H) : ℝ :=
  ∫ a, Real.exp (logWeight ell y c (h,a)) ∂reference E

def normalizedDensity (ell : H→E→ℝ) (y : H→E) (c : ℝ) (h : H) (a : E×E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (logWeight ell y c (h,a))/normalizer ell y c h)

def historyKernel (ell : H→E→ℝ) (y : H→E) (c : ℝ) : Kernel H (E×E) :=
  (Kernel.const H (reference E)).withDensity (normalizedDensity ell y c)

def sourceLaw (σ : Measure H) (ell : H→E→ℝ) (y : H→E) (c : ℝ) : Measure (H×(E×E)) :=
  (σ.prod (reference E)).withDensity (fun p => ENNReal.ofReal (Real.exp (logWeight ell y c p)))

omit [CompleteSpace E] in
theorem logWeight_measurable (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (Function.uncurry ell)) (hy : Measurable y) :
    Measurable (logWeight ell y c) := by
  change Measurable (Function.uncurry ell ∘ fun p : H×(E×E) => (p.1,gainRead (y p.1) c p.2))
  apply he.comp
  unfold gainRead
  fun_prop

theorem normalize_measurable (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (logWeight ell y c)) :
    Measurable (normalizer ell y c) := (he.exp.stronglyMeasurable.integral_prod_right').measurable

theorem normalizedDensity_measurable (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (logWeight ell y c)) :
    Measurable (Function.uncurry (normalizedDensity ell y c)) :=
  (he.exp.div ((normalize_measurable ell y c he).comp measurable_fst)).ennreal_ofReal

theorem historyKernel_apply (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (logWeight ell y c)) (h : H) :
    historyKernel ell y c h = warm (ell h) (y h) c := by
  rw [historyKernel,Kernel.withDensity_apply _ (normalizedDensity_measurable ell y c he),Kernel.const_apply]
  rfl

theorem historyKernel_markov (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (logWeight ell y c))
    (hZ : ∀ h, Integrable (fun a => Real.exp (logWeight ell y c (h,a))) (reference E)) :
    IsMarkovKernel (historyKernel ell y c) := by
  constructor
  intro h
  rw [historyKernel_apply ell y c he]
  exact isProbabilityMeasure_tilted (hZ h)

set_option maxHeartbeats 900000 in
theorem sourceLaw_disintegrates (σ : Measure H) [SFinite σ]
    (ell : H→E→ℝ) (y : H→E) (c : ℝ)
    (he : Measurable (logWeight ell y c))
    (hZ : ∀ h, Integrable (fun a => Real.exp (logWeight ell y c (h,a))) (reference E)) :
    sourceLaw σ ell y c =
      (sourceLaw σ ell y c).fst ⊗ₘ historyKernel ell y c := by
  let κ := historyKernel ell y c
  let d := fun h => ENNReal.ofReal (normalizer ell y c h)
  let ρ := σ.withDensity d
  let baseK := Kernel.const H (reference E)
  let : IsMarkovKernel κ := historyKernel_markov ell y c he hZ
  let : IsMarkovKernel (baseK.withDensity (normalizedDensity ell y c)) :=
    historyKernel_markov ell y c he hZ
  have hm : Measurable d := (normalize_measurable ell y c he).ennreal_ofReal
  have hd := normalizedDensity_measurable ell y c he
  let D := fun p : H×(E×E) => d p.1 * normalizedDensity ell y c p.1 p.2
  have hD : (fun p : H×(E×E) => ENNReal.ofReal (Real.exp (logWeight ell y c p))) = D := by
    funext p
    have hp : 0 < normalizer ell y c p.1 := integral_exp_pos (hZ p.1)
    change ENNReal.ofReal (Real.exp (logWeight ell y c p)) =
      ENNReal.ofReal (normalizer ell y c p.1) *
        ENNReal.ofReal (Real.exp (logWeight ell y c p)/normalizer ell y c p.1)
    rw [← ENNReal.ofReal_mul hp.le]
    congr 1
    field_simp [hp.ne']
  have hρ : sourceLaw σ ell y c = ρ ⊗ₘ κ := by
    calc
      _ = (σ.prod (reference E)).withDensity D :=
        congrArg (Measure.withDensity (σ.prod (reference E))) hD
      _ = (σ ⊗ₘ baseK).withDensity D :=
        congrArg (fun m : Measure (H×(E×E)) => m.withDensity D)
          (Measure.compProd_const (μ:=σ) (ν:=reference E)).symm
      _ = _ := (Measure.withDensity_compProd_withDensity (μ:=σ) (κ:=baseK)
        (f:=d) (g:=normalizedDensity ell y c) hm hd).symm
  have hfst : (sourceLaw σ ell y c).fst = ρ :=
    (congrArg Measure.fst hρ).trans (Measure.fst_compProd (μ:=ρ) (κ:=κ))
  exact hρ.trans (congrArg (fun m : Measure H => m ⊗ₘ κ) hfst.symm)

end
end ColdStartV13.WarmHistoryKernel
