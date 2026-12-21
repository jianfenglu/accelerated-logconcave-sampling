import ColdStartV13.V0107Cost
import ColdStartV13.V0107ChangeTape
import ColdStartV13.V0106Isometry

/-! Canonical Euclidean API: a gradient query receives and returns the user's
literal coordinate vectors. No runtime multiplication by an arbitrary
orthonormal change of basis is hidden in the query counter. The chart is
used solely in the correctness proof transporting the abstract driver. -/
namespace ColdStartV13.V0107Native
open Real Set InnerProductSpace MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitController ColdStartV13.VisitArithmetic ColdStartV13.VisitGaussianSupply
open ColdStartV13.FallbackGaussianTape ColdStartV13.FallbackDenseUpdate ColdStartV13.FallbackDenseSearch
open ColdStartV13.V13OriginalNormalization ColdStartV13.V13OriginalDispatch ColdStartV13.ConditionDispatch
open ColdStartV13.V0107Cost ColdStartV13.V0107ChangeTape ColdStartV13.V0106Isometry
open ColdStartV13.V13LargeConditionFallback ColdStartV13.FallbackScheduleExecution
open ColdStartV13.Precision ColdStartV13.GibbsCurvature ColdStartV13.ConditionSplitAbsorption
open scoped NNReal

noncomputable section
abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev count (d : ℕ) (ε m L : ℝ) :=
  (paramsRun d (L/m) (ε/32) (fallbackPrecision d ε)).value.steps

abbrev RawInput (d : ℕ) (ε m L : ℝ) :=
  Realization d × Tape (X d) (count d ε m L)

def gaussianInput (d : ℕ) (ε m L : ℝ) : Measure (RawInput d ε m L) :=
  (baseMeasure d).prod (tapeLaw (count d ε m L))

instance gaussianInput_probability (d : ℕ) (ε m L : ℝ) :
    IsProbabilityMeasure (gaussianInput d ε m L) := by unfold gaussianInput; infer_instance

/-- Each native fallback vector is exactly a row of independent scalar
standard normals, with only a type-level Euclidean reinterpretation. -/
theorem native_vector_draw (d : ℕ) :
    MeasurePreserving (toLp 2 : Vec d → X d)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) (stdGaussian (X d)) :=
  ⟨WithLp.measurable_toLp 2 _,map_pi_eq_stdGaussian⟩

def program {d : ℕ} (g : Vec d → Vec d) (xstar : Vec d) (A : ℕ) (ε m L : ℝ)
    (w : RawInput d ε m L) : Exec (Run d) :=
  let n := count d ε m L
  originalRun A ε m L xstar g (source w.1) (initial n w.2).ofLp
    ((draws n w.2).map WithLp.ofLp)

def rawGradient {d : ℕ} (W : X d → ℝ) (x : Vec d) : Vec d :=
  (gradient W (toLp 2 x)).ofLp

section Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
local notation "Dim" => Module.finrank ℝ E
local notation "B" => OrthonormalBasis.repr (stdOrthonormalBasis ℝ E)

def chartInput (W : X Dim → ℝ) (p : X Dim) (ε m L : ℝ)
    (w : RawInput Dim ε m L) : Input (W ∘ B) ((B).symm p) ε m L :=
  (w.1,mapTape (B).symm (count Dim ε m L) w.2)

/-- The two executions are identical as full traces on corresponding
tapes, not only almost surely and not only after forgetting the bill. -/
theorem chart_trace {W : X Dim → ℝ} (hD : Differentiable ℝ W)
    (p : X Dim) (A : ℕ) (ε m L : ℝ) (w : RawInput Dim ε m L) :
    execute (W ∘ B) ((B).symm p) A ε m L (chartInput W p ε m L w) =
      program (rawGradient W) p.ofLp A ε m L w := by
  have hr : coordinateOracle (gradient (W ∘ B)) = rawGradient W := by
    funext x
    simp only [coordinateOracle,coords,fromCoords,rawGradient,isometry_gradient B hD,
      LinearIsometryEquiv.apply_symm_apply]
  have hx (z : X Dim) : coords ((B).symm z) = z.ofLp := by
    simp only [coords,LinearIsometryEquiv.apply_symm_apply]
  change originalRun A ε m L (coords ((B).symm p)) (coordinateOracle (gradient (W ∘ B)))
      (source w.1) (coords (initial (count Dim ε m L) (mapTape (B).symm _ w.2)))
      ((draws (count Dim ε m L) (mapTape (B).symm _ w.2)).map coords) = _
  rw [hr]
  simp only [program,hx,initial_mapTape,draws_mapTape,List.map_map,Function.comp_def]

/-- This purely resource-theoretic promise has no accuracy, curvature,
moderate mixing, or output-law premise. -/
def CostPromise (d : ℕ) : Prop :=
  ∀ {W : X d → ℝ}, Differentiable ℝ W → ∀ (p : X d) (A : ℕ), 16*(thresholdPower+10) ≤ A →
  ∀ {ε m L : ℝ}, 0 < ε → 1 ≤ L/m → 1 ≤ d → ∀ w : RawInput d ε m L,
    let r := program (rawGradient W) p.ofLp A ε m L w
    let u := size d ε
    let b := finalConstant A*√(L/m)*exp (finalConstant A*√(log u*log (log u)))
    (r.value.queries : ℝ) ≤ b ∧
      ((r.tape.length + r.value.gradientAdapter : ℕ):ℝ) ≤ 9*(d:ℝ)*b

private theorem cost_in_chart : CostPromise Dim := by
  intro W hD p A hA ε m L hε hk hd w
  have hw := every_execution_budget (hD.comp (B).differentiable) ((B).symm p) A hA hε hk hd
    (chartInput W p ε m L w)
  dsimp only at hw
  rw [chart_trace hD p A ε m L w] at hw
  exact hw

end Chart

/-- Both regimes, every random tape, using the supplied gradient in literal
coordinates. This result is independent of all remaining accuracy obligations. -/
theorem native_every_budget (d : ℕ) : CostPromise d := by
  have h : CostPromise (Module.finrank ℝ (X d)) := @cost_in_chart (X d) _ _ _ _
  rwa [finrank_euclideanSpace_fin] at h

/-- The paper's resource statement with a single positive constant fixed
*before* the dimension, accuracy, potential, and random choices. It uses the
original full-gradient oracle on canonical vectors. No accuracy or output-law
certificate is an input. -/
theorem uniform_manuscript_cost (A : ℕ) (hA : 16*(thresholdPower+10) ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (W : X d → ℝ),
      Differentiable ℝ W → ∀ {m L : ℝ≥0}, 0 < m → StrongConvexOn univ (m:ℝ) W →
      LipschitzWith L (gradient W) → ∀ p : X d, (∀ x, W p ≤ W x) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1/4 → ∀ w : RawInput d ε m L,
        let u := size d ε
        let b := C*√((L:ℝ)/m)*exp (C*√(log u*log (log u)))
        let r := program (rawGradient W) p.ofLp A ε m L w
        (r.value.queries : ℝ) ≤ b ∧
          ((r.tape.length+r.value.gradientAdapter : ℕ):ℝ) ≤ 9*(d:ℝ)*b := by
  refine ⟨finalConstant A,?_,?_⟩
  · unfold finalConstant
    apply lt_of_lt_of_le ?_ (le_max_left _ _)
    have hpos : 0 < combinedCoefficient := lt_of_lt_of_le zero_lt_one (combinedCoefficient_ge 1 (by norm_num))
    positivity
  · intro d hd W hD m L hm hSC hLip p _hMode ε hε _hUpper w
    let : Nontrivial (X d) := Module.nontrivial_of_finrank_pos (R:=ℝ) (by
      rw [finrank_euclideanSpace_fin]; omega)
    have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    have hk : 1 ≤ (L:ℝ)/m := (le_div_iff₀ hm').2
      (by simpa only [one_mul] using original_condition_ge_one hSC hD hLip)
    exact native_every_budget d hD p A hA hε hk hd w

end
end ColdStartV13.V0107Native

#assert_standard_axioms ColdStartV13.V0107Native.chart_trace
#assert_standard_axioms ColdStartV13.V0107Native.native_every_budget
#assert_standard_axioms ColdStartV13.V0107Native.uniform_manuscript_cost
