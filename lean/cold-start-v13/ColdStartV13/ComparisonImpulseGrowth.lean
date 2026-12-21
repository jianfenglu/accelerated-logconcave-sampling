import ColdStartV13.ComparisonMomentStep
import ColdStartV13.ImplicitRowMap
import ColdStartV13.VisitRankOneGaussian

/-! The frozen-length comparison impulse uses a rank-one replacement,
finite implicit tables, and a linear weighted read of posterior forces.
These pieces preserve global Lipschitz continuity; the constants need
not be uniform in length, dimension, or the chosen table. -/
namespace ColdStartV13.ComparisonImpulseGrowth
open InnerProductSpace MeasureTheory Set
open ColdStartV13.ComparisonMomentStep ColdStartV13.ImplicitRowMap
open ColdStartV13.VisitRankOneGaussian
open scoped BigOperators

noncomputable section
variable {E R D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup D]

theorem conditioned_input_lipschitz [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    (J : E →L[ℝ] R) :
    ∃ c : NNReal, LipschitzWith c
      (fun z : (E×E)×R => (z.1.1,replaceProjection J z.1.2 z.2)) := by
  have h₁ : LipschitzWith 1 (Prod.fst : E×E → E) := (projection_lipschitz E).1
  have h₂ : LipschitzWith 1 (Prod.snd : E×E → E) := (projection_lipschitz E).2
  have hL : LipschitzWith 1 (Prod.fst : (E×E)×R → E×E) := (projection_lipschitz R).1
  have hR : LipschitzWith 1 (Prod.snd : (E×E)×R → R) := (projection_lipschitz R).2
  have h := (h₁.comp hL).prodMk
    (((remainder J).lipschitzWith.comp hR).add (J.lipschitzWith.comp (h₂.comp hL)))
  simpa only [Function.comp_def,← replaceProjection_split] using
    (show ∃ c : NNReal, LipschitzWith c _ from ⟨_,h⟩)

variable {ι : Type*} [Fintype ι]

theorem solve_lipschitz [CompleteSpace E] (A : ι → ι → ℝ)
    (f : ι → E → E) {a L : NNReal} (hf : ∀ j, LipschitzWith a (f j))
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1) :
    LipschitzWith ((1-a*L)⁻¹) (solve A f hf hrow hsmall) := by
  have hsmall' : (a:ℝ)*(L:ℝ) ≤ 1 := by exact_mod_cast hsmall.le
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa only [dist_eq_norm, div_eq_mul_inv, NNReal.coe_inv, NNReal.coe_sub hsmall.le,
    NNReal.coe_one,NNReal.coe_mul,mul_comm] using solve_dist_bound A f hf hrow hsmall x y

theorem implicit_output_lipschitz [CompleteSpace E] (A : ι → ι → ℝ)
    (f : ι → E → E) {a L K : NNReal} (hf : ∀ j, LipschitzWith a (f j))
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1)
    {d : D → (ι → E)} (hd : LipschitzWith K d) :
    ∃ c : NNReal, LipschitzWith c (fun x => solve A f hf hrow hsmall (d x)) :=
  ⟨_,(solve_lipschitz A f hf hrow hsmall).comp hd⟩

omit [InnerProductSpace ℝ E] [Fintype ι] in
private theorem finite_sum_lipschitz (g : ι → D → E) (c : ι → NNReal)
    (hg : ∀ i, LipschitzWith (c i) (g i)) (s : Finset ι) :
    ∃ C : NNReal, LipschitzWith C (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,by simpa only [Finset.sum_empty] using (LipschitzWith.const (0:E) : LipschitzWith 0 (fun _ : D => (0:E)))⟩
  | insert i s hi ih =>
    obtain ⟨_,h⟩ := ih
    simp only [Finset.sum_insert hi]
    exact ⟨_,(hg i).add h⟩

theorem impulse_of_lipschitz_leaf_centres (b : ℝ) (w : ι → ℝ)
    (f : ι → E → E) (Y : ι → D → E) {a K : NNReal}
    (hf : ∀ i, LipschitzWith a (f i)) (c : ι → NNReal)
    (hy : ∀ i, LipschitzWith (c i) (Y i)) {P : D → E} (hP : LipschitzWith K P) :
    ∃ C : NNReal, LipschitzWith C (fun z => P z-b • ∑ i, w i • f i (Y i z)) := by
  have h (i : ι) := smul_lipschitz ((hf i).comp (hy i)) (w i)
  obtain ⟨_,h⟩ := finite_sum_lipschitz _ _ h Finset.univ
  exact ⟨_,hP.sub (smul_lipschitz h b)⟩

theorem conditioned_impulse_lipschitz [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    (J : E →L[ℝ] R) (b : ℝ) (w : ι → ℝ) (f : ι → E → E)
    {a K : NNReal} (hf : ∀ i, LipschitzWith a (f i)) {Y : E×R → (ι → E)}
    (hY : LipschitzWith K Y) :
    ∃ C : NNReal, LipschitzWith C
      (fun z : (E×E)×R => z.1.2-b • ∑ i, w i • f i (Y (z.1.1,replaceProjection J z.1.2 z.2) i)) := by
  obtain ⟨_,hD⟩ := conditioned_input_lipschitz J
  have h₁ : LipschitzWith 1 (Prod.fst : (E×E)×R → E×E) := (projection_lipschitz R).1
  have h₂ : LipschitzWith 1 (Prod.snd : E×E → E) := (projection_lipschitz E).2
  have he (i : ι) : LipschitzWith 1 (fun q : ι → E => q i) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact norm_le_pi_norm (x-y) i
  exact impulse_of_lipschitz_leaf_centres b w f _ hf _
    (fun i => (he i).comp (hY.comp hD)) (h₂.comp h₁)

/-- A table whose right side is Lipschitz after earlier tables gives
another admissible row stage. The impulse uses no substitute for the
fixed-point output of this stage. -/
theorem conditioned_implicit_impulse_lipschitz [FiniteDimensional ℝ E] [FiniteDimensional ℝ R]
    [CompleteSpace E] (J : E →L[ℝ] R) (b : ℝ) (w : ι → ℝ) (A : ι → ι → ℝ)
    (f : ι → E → E) {a L K : NNReal} (hf : ∀ i, LipschitzWith a (f i))
    (hrow : ∀ i, ∑ j, |A i j| ≤ (L:ℝ)) (hsmall : a*L<1)
    {d : E×R → (ι → E)} (hd : LipschitzWith K d) :
    let Y := fun x => solve A f hf hrow hsmall (d x)
    ∃ C : NNReal, LipschitzWith C
      (fun z : (E×E)×R => z.1.2-b • ∑ i, w i • f i (Y (z.1.1,replaceProjection J z.1.2 z.2) i)) := by
  intro Y
  obtain ⟨_,hY⟩ := implicit_output_lipschitz A f hf hrow hsmall hd
  exact conditioned_impulse_lipschitz J b w f hf hY

end
end ColdStartV13.ComparisonImpulseGrowth
