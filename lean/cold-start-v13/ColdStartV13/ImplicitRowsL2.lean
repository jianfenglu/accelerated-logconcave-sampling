import ColdStartV13.ImplicitRowMap

/-!
# Random-input exact implicit rows in conditional RMS

The same finite operator is a contraction over each finite conditional
law. Although force maps need not vanish at zero, their affine lift to
L² preserves the same Lipschitz constant and agrees with direct
composition almost everywhere. The L² fixed point is the pointwise
finite table on its actual random right side.
-/
namespace ColdStartV13.ImplicitRowsL2

open MeasureTheory Filter
open ColdStartV13.ImplicitRowMap
open scoped BigOperators

noncomputable section

variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem centered_lipschitz {a : NNReal} {f : E → E} (h : LipschitzWith a f) :
    LipschitzWith a (fun z => f z-f 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm,sub_sub_sub_cancel_right]
  exact h.norm_sub_le x y

def lift {a : NNReal} {f : E → E} (h : LipschitzWith a f) (X : Lp E 2 μ) : Lp E 2 μ :=
  (centered_lipschitz h).compLp (by simp) X +
    (memLp_const (f 0) : MemLp (fun _ : Ω => f 0) 2 μ).toLp (fun _ => f 0)

omit [NormedSpace ℝ E] in
theorem lift_ae {a : NNReal} {f : E → E} (h : LipschitzWith a f) (X : Lp E 2 μ) :
    lift h X =ᵐ[μ] fun ω => f (X ω) := by
  let Y := (centered_lipschitz h).compLp (by simp) X
  have hy : Y =ᵐ[μ] (fun z => f z-f 0) ∘ X := (centered_lipschitz h).coeFn_compLp (by simp) X
  let C := (memLp_const (f 0) : MemLp (fun _ : Ω => f 0) 2 μ).toLp (fun _ => f 0)
  have hC : C =ᵐ[μ] fun _ => f 0 := MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_add Y C,hy,hC] with ω hω hY hCω
  change (Y+C) ω = f (X ω)
  rw [hω]
  change Y ω+C ω = _
  rw [hY,hCω,Function.comp_apply,sub_add_cancel]

omit [NormedSpace ℝ E] in
theorem lift_lipschitz {a : NNReal} {f : E → E} (h : LipschitzWith a f) :
    LipschitzWith a (lift (μ:=μ) h) := by
  have hl := (centered_lipschitz h).lipschitzWith_compLp
    (p:=2) (μ:=μ) (show f 0-f 0=0 by simp)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  unfold lift
  rw [dist_add_right]
  exact hl.dist_le_mul _ _

omit [IsFiniteMeasure μ] [NormedSpace ℝ E] in
private theorem coe_sum {I : Type*} (s : Finset I) (x : I → Lp E 2 μ) :
    ⇑(∑ i ∈ s, x i) =ᵐ[μ] fun ω => ∑ i ∈ s, x i ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E 2 μ] with ω hω
    simpa only [Finset.sum_empty,Pi.zero_apply] using hω
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (x i) (∑ j ∈ S, x j),ih] with ω hω hS
    change (x i+∑ j ∈ S, x j) ω = x i ω + ∑ j ∈ S, x j ω
    rw [hω]
    change _ + (∑ j ∈ S, x j) ω = _
    rw [hS]

variable [Fintype ι] [CompleteSpace E]

theorem l2_solve_eq_pointwise (A : ι → ι → ℝ) (f : ι → E → E) {a M : NNReal}
    (hf : ∀ j, LipschitzWith a (f j)) (hrow : ∀ i, ∑ j, |A i j| ≤ (M:ℝ)) (hsmall : a*M<1)
    (rhs : ι → Lp E 2 μ) :
    let fL := fun j => lift (μ:=μ) (hf j)
    let Y := solve A fL (fun j => lift_lipschitz (hf j)) hrow hsmall rhs
    ∀ᵐ ω ∂μ, (fun j => Y j ω) = solve A f hf hrow hsmall (fun i => rhs i ω) := by
  intro fL Y
  have hY (i : ι) :
      Y i = rhs i + ∑ j, A i j • fL j (Y j) :=
    congrFun (solve_eq A fL (fun j => lift_lipschitz (hf j)) hrow hsmall rhs) i
  have hSum (i : ι) : ∀ᵐ ω ∂μ,
      (∑ j, A i j • fL j (Y j)) ω = ∑ j, A i j • f j (Y j ω) := by
    have hEach : ∀ᵐ ω ∂μ, ∀ j,
        (A i j • fL j (Y j)) ω = A i j • f j (Y j ω) := ae_all_iff.mpr <| by
      intro j
      filter_upwards [Lp.coeFn_smul (A i j) (fL j (Y j)),lift_ae (hf j) (Y j)] with ω h₁ h₂
      exact h₁.trans (congrArg (fun z=>A i j • z) h₂)
    filter_upwards [coe_sum Finset.univ (fun j => A i j • fL j (Y j)),hEach] with ω h₁ h₂
    exact h₁.trans (Finset.sum_congr rfl fun j _ => h₂ j)
  have hPoint : ∀ᵐ ω ∂μ, ∀ i, Y i ω = rhs i ω + ∑ j, A i j • f j (Y j ω) := ae_all_iff.mpr <| by
    intro i
    filter_upwards [Lp.coeFn_add (rhs i) (∑ j, A i j • fL j (Y j)),hSum i] with ω h₁ h₂
    simpa only [← hY i,Pi.add_apply] using h₁.trans (congrArg (fun z=>rhs i ω+z) h₂)
  filter_upwards [hPoint] with ω hω
  have hR : residual A f (fun j => Y j ω) = fun i => rhs i ω := by
    funext i
    change Y i ω-(∑ j, A i j • f j (Y j ω)) = rhs i ω
    exact (sub_eq_iff_eq_add).mpr (hω i)
  rw [← hR,solve_residual]

end
end ColdStartV13.ImplicitRowsL2
