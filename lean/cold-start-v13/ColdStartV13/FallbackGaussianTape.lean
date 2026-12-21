import ColdStartV13.FallbackQueryAccounting
import ColdStartV13.ExactLMCMixing

/-!
# Independent Gaussian tape for the counted fallback path

The tape starts with an independent standard Gaussian initial state
and appends one fresh independent Gaussian per Euler step. Its endpoint
law is exactly the same LMC kernel already verified for TV.
-/

namespace ColdStartV13.FallbackGaussianTape

open Set InnerProductSpace Metric MeasureTheory ProbabilityTheory
open ColdStartV13.ApproxLMCTransfer ColdStartV13.ExactLMCMixing ColdStartV13.FallbackQueryAccounting
open scoped ProbabilityTheory

noncomputable section

def Tape (E : Type*) : ℕ → Type _
  | 0 => E
  | n+1 => Tape E n × E

instance tapeSpace {E : Type*} [MeasurableSpace E] :
    (n : ℕ) → MeasurableSpace (Tape E n)
  | 0 => inferInstanceAs (MeasurableSpace E)
  | n+1 =>
    letI := tapeSpace (E:=E) n
    inferInstanceAs (MeasurableSpace (Tape E n × E))

def initial {E : Type*} : (n : ℕ) → Tape E n → E
  | 0,x => x
  | n+1,z => initial n z.1

def draws {E : Type*} : (n : ℕ) → Tape E n → List E
  | 0,_ => []
  | n+1,z => draws n z.1++[z.2]

theorem draws_length {E : Type*} (n : ℕ) (z : Tape E n) : (draws n z).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (draws n z.1++[z.2]).length = n+1
    rw [List.length_append,ih]
    rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
def endpoint (g : E → E) (h : ℝ) : (n : ℕ) → Tape E n → E
  | 0,x => x
  | n+1,z => eulerMean g h (endpoint g h n z.1)+Real.sqrt (2*h) • z.2

omit [CompleteSpace E] in
theorem endpoint_measurable (g : E → E) (hg : Measurable g) (h : ℝ) (n : ℕ) :
    Measurable (endpoint g h n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih =>
    change Measurable (fun z : Tape E n×E =>
      eulerMean g h (endpoint g h n z.1)+Real.sqrt (2*h) • z.2)
    have he : Measurable (eulerMean g h) := by unfold eulerMean; fun_prop
    exact (he.comp (ih.comp measurable_fst)).add (measurable_snd.const_smul _)

omit [CompleteSpace E] in
def tapeLaw : (n : ℕ) → Measure (Tape E n)
  | 0 => stdGaussian E
  | n+1 => (tapeLaw n).prod (stdGaussian E)

omit [CompleteSpace E] in
instance tapeLaw_probability (n : ℕ) : IsProbabilityMeasure (tapeLaw (E:=E) n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (stdGaussian E))
  | succ n ih =>
    let : IsProbabilityMeasure (tapeLaw (E:=E) n) := ih
    exact inferInstanceAs (IsProbabilityMeasure ((tapeLaw n).prod (stdGaussian E)))

omit [CompleteSpace E] in
/-- Readout of independent Gaussian draws is the actual kernel law. -/
theorem endpoint_law (g : E → E) (hg : Measurable g) (h : ℝ) (n : ℕ) :
    (tapeLaw n).map (endpoint g h n) = lmcLaw g h n := by
  induction n with
  | zero => exact Measure.map_id
  | succ n ih =>
    let P := fun z : Tape E n×E => (endpoint g h n z.1,z.2)
    let F := fun z : E×E => eulerMean g h z.1+Real.sqrt (2*h) • z.2
    have hPm : Measurable P := (endpoint_measurable g hg h n |>.comp measurable_fst).prodMk measurable_snd
    have hFm : Measurable F := by unfold F eulerMean; fun_prop
    have hMap : ((tapeLaw n).prod (stdGaussian E)).map P =
        ((tapeLaw n).map (endpoint g h n)).prod (stdGaussian E) := by
      have h := Measure.map_prod_map (tapeLaw n) (stdGaussian E)
        (endpoint_measurable g hg h n) measurable_id
      rw [Measure.map_id] at h
      exact h.symm
    change ((tapeLaw n).prod (stdGaussian E)).map (F ∘ P) = _
    rw [← Measure.map_map hFm hPm,hMap,ih]
    let : IsProbabilityMeasure (lmcLaw g h n) := lmcLaw_probability g hg h n
    exact (interpolationLaw_eq_map g hg h).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem endpoint_fold (g : E → E) (h : ℝ) (n : ℕ) (z : Tape E n) :
    endpoint g h n z = (draws n z).foldl
      (fun x y => eulerMean g h x+Real.sqrt (2*h) • y) (initial n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change eulerMean g h (endpoint g h n z.1)+Real.sqrt (2*h) • z.2 =
      (draws n z.1++[z.2]).foldl _ (initial n z.1)
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The actual counted/unrolled program returns exactly the tape endpoint. -/
theorem counted_path_endpoint (V : E → ℝ) (ell h : ℝ) (j n : ℕ) (z : Tape E n) :
    (countedLMCPath V ell h j (initial n z) (draws n z)).2 =
      endpoint (proximalSearchDrift V ell j) h n z := by
  rw [countedLMCPath_value,endpoint_fold]

/-- The same path whose adaptive gradient calls were counted has the
actual approximate-gradient LMC law under the independent tape. -/
theorem counted_path_law (V : E → ℝ) (ell h : ℝ) (j n : ℕ)
    (hg : Measurable (gradient V)) :
    (tapeLaw n).map (fun z => (countedLMCPath V ell h j (initial n z) (draws n z)).2) =
      lmcLaw (proximalSearchDrift V ell j) h n := by
  rw [show (fun z => (countedLMCPath V ell h j (initial n z) (draws n z)).2) =
    endpoint (proximalSearchDrift V ell j) h n from funext (counted_path_endpoint V ell h j n)]
  exact endpoint_law _ (proximalSearchDrift_measurable hg ell j) h n

end
end ColdStartV13.FallbackGaussianTape
