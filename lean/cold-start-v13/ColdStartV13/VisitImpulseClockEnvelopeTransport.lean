import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace ColdStartV13.VisitImpulseClockEnvelopeTransport
open Set MeasureTheory ProbabilityTheory
noncomputable section
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [MeasurableSpace E]

/-- Pull back the actual clock parametrization through a single
L² renderer. The derivative is defined literally after pullback. -/
theorem actual (μ : Measure A) [IsProbabilityMeasure μ] (R : A → E)
    (hR : Measurable R) (h₂ : MemLp R 2 μ)
    (j k : ℝ × E → ℝ) (hj : Measurable j)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun u=>j (u,x)) (k (t,x)) t)
    (hz : ∀ x,j (0,x)=0) (N : ℝ) (hN : 0≤N)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖k (t,x)‖≤N*(1+‖x‖)^2) :
    let f := fun z : ℝ×A => j (z.1,R z.2)
    let w := fun z : ℝ×A => deriv (fun t => f (t,z.2)) z.1
    Measurable f ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, HasDerivAt (fun s => f (s,y)) (w (t,y)) t) ∧
      (∀ y,f (0,y) = 0) ∧
      ∃ D : A → ℝ, Integrable D μ ∧ (∀ y,0 ≤ D y) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖w (t,y)‖ ≤ D y) := by
  intro f w
  let L : ℝ×A → ℝ×E := fun z => (z.1,R z.2)
  have hL : Measurable L := measurable_fst.prodMk (hR.comp measurable_snd)
  have hf : Measurable f := hj.comp hL
  have hQ : MemLp (fun y : A => 1+‖R y‖) 2 μ :=
    (show MemLp (fun _ : A => (1 : ℝ)) 2 μ from memLp_const _).add h₂.norm
  let D : A → ℝ := fun y => N*(1+‖R y‖)^2
  have hD : Integrable D μ := hQ.integrable_sq.const_mul N
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : A) : w (t,y)=k (t,R y) :=
    (hd t ht (R y)).deriv
  refine ⟨hf,?_,fun y=>hz (R y),D,hD,fun y=>mul_nonneg hN (sq_nonneg _),?_⟩
  · intro t ht y
    rw [hW t ht y]
    exact hd t ht (R y)
  · intro t ht y
    rw [hW t ht y]
    exact hB t ht (R y)

end
end ColdStartV13.VisitImpulseClockEnvelopeTransport
#print axioms ColdStartV13.VisitImpulseClockEnvelopeTransport.actual
