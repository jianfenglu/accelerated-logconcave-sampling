import ColdStartV13.FiniteMeasureQuantization

/-!
# Bounded-continuous quadratic transport potentials from finite codes

Two c-transforms extend discrete feasible potentials, dominate them at
the representative points, and preserve the sharp separate Lipschitz
constant of the capped cost. No compact-support restriction is used.
-/

namespace ColdStartV13.CappedTransportExtension
open MeasureTheory Set
open ColdStartV13.QuadraticDualityBridge ColdStartV13.FiniteMeasureQuantization
open scoped ENNReal BoundedContinuousFunction
noncomputable section

private theorem infRangeBddBelow {X I : Type*} {g : I → X → ℝ} {D : ℝ}
    (hg : ∀ i x, |g i x| ≤ D) (x : X) : BddBelow (range fun i => g i x) :=
  ⟨-D, fun _ ⟨i, hi⟩ => hi ▸ (abs_le.mp (hg i x)).1⟩

private theorem le_ciInf_shift {I : Type*} [Nonempty I] {u v : I → ℝ} {r : ℝ}
    (hub : BddBelow (range u)) (huv : ∀ i, u i ≤ v i + r) :
    (⨅ i, u i) ≤ (⨅ i, v i) + r := by
  apply sub_le_iff_le_add.mp
  refine le_ciInf fun i => sub_le_iff_le_add.mpr ?_
  exact (ciInf_le hub i).trans (huv i)

private theorem exists_bounded_inf {E I : Type*} [NormedAddCommGroup E] [Nonempty I]
    (g : I → E → ℝ) (D L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ i x, |g i x| ≤ D)
    (hLip : ∀ i x y, |g i x-g i y| ≤ L*‖x-y‖) :
    ∃ f : E →ᵇ ℝ, (∀ x, f x = ⨅ i, g i x) ∧
       (∀ x y, |f x-f y| ≤ L*‖x-y‖) := by
  let f (x : E) := ⨅ i, g i x
  have hB : ∀ x, |f x| ≤ D := fun x => abs_le.mpr ⟨
    le_ciInf fun i => (abs_le.mp (hg i x)).1,
    (ciInf_le (infRangeBddBelow hg x) (Classical.choice ‹Nonempty I›)).trans
      (abs_le.mp (hg _ x)).2⟩
  have hp (x y : E) : f x ≤ f y + L*‖x-y‖ :=
    le_ciInf_shift (infRangeBddBelow hg x) fun i =>
      (sub_le_iff_le_add'.mp) ((le_abs_self _).trans (hLip i x y))
  have hf (x y : E) : |f x-f y| ≤ L*‖x-y‖ := by
    have h := hp y x
    rw [norm_sub_rev] at h
    exact abs_le.mpr ⟨by linarith only [h], by linarith only [hp x y]⟩
  have hcont : Continuous f :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L,hL⟩) fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hf x y).continuous
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hcont D
    (fun x => by simpa only [Real.norm_eq_abs] using hB x), fun _ => rfl, hf⟩

private theorem cap_two_bounds {E : Type*} [NormedAddCommGroup E] (k : ℕ) (z : E × E) :
    0 ≤ capQuadratic k z ∧ capQuadratic k z ≤ 2*(k:ℝ) :=
  ⟨le_min (quadratic_nonneg _) (by positivity), min_le_right _ _⟩

/-- Feasible finite-code potentials extend to the state space, with no reduction
at the sample points and with the same global Lipschitz bound as the cost. -/
theorem exists_continuous_extension {E I J : Type*} [NormedAddCommGroup E]
    [Finite I] [Nonempty I] (k : ℕ) (u : I → E) (v : J → E)
    (α : I → ℝ) (β : J → ℝ)
    (hfeas : ∀ i j, α i + β j ≤ capQuadratic k (u i,v j)) :
    ∃ g f : E →ᵇ ℝ, (∀ x y, g x + f y ≤ capQuadratic k (x,y)) ∧
      (∀ i, α i ≤ g (u i)) ∧ (∀ j, β j ≤ f (v j)) ∧
      (∀ x x', |g x-g x'| ≤ (2*Real.sqrt (k:ℝ))*‖x-x'‖) ∧
      (∀ y y', |f y-f y'| ≤ (2*Real.sqrt (k:ℝ))*‖y-y'‖) := by
  let L := 2*Real.sqrt (k:ℝ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => |α i|
  let P (i : I) (y : E) := capQuadratic k (u i,y) - α i
  have hP (i : I) (y : E) : |P i y| ≤ 2*(k:ℝ)+|α i₀| := by
    calc |P i y| ≤ |capQuadratic k (u i,y)|+|α i| := abs_sub _ _
      _ ≤ 2*(k:ℝ)+|α i₀| := add_le_add
        (by rw [abs_of_nonneg (cap_two_bounds k _).1]; exact (cap_two_bounds k _).2)
        (hi₀ i)
  obtain ⟨f, hf, hfL⟩ := exists_bounded_inf P _ L hL hP (fun i y y' => by
    dsimp only [P, L]
    rw [show capQuadratic k (u i,y)-α i-(capQuadratic k (u i,y')-α i) =
      capQuadratic k (u i,y)-capQuadratic k (u i,y') by ring]
    simpa only [sub_self, norm_zero, zero_add] using capQuadratic_perturbation k (u i) y (u i) y')
  let Q (y x : E) := capQuadratic k (x,y) - f y
  have hQ (y x : E) : |Q y x| ≤ 2*(k:ℝ)+‖f‖ := by
    calc |Q y x| ≤ |capQuadratic k (x,y)|+|f y| := abs_sub _ _
      _ ≤ 2*(k:ℝ)+‖f‖ := add_le_add
        (by rw [abs_of_nonneg (cap_two_bounds k _).1]; exact (cap_two_bounds k _).2)
        (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)
  obtain ⟨g, hg, hgL⟩ := exists_bounded_inf Q _ L hL hQ (fun y x x' => by
    dsimp only [Q,L]
    rw [show capQuadratic k (x,y)-f y-(capQuadratic k (x',y)-f y) =
      capQuadratic k (x,y)-capQuadratic k (x',y) by ring]
    simpa only [sub_self, norm_zero, add_zero] using capQuadratic_perturbation k x y x' y)
  refine ⟨g,f,fun x y => ?_,fun i => ?_,fun j => ?_,hgL,hfL⟩
  · rw [hg]
    exact le_sub_iff_add_le.mp (by
      simpa [Q] using ciInf_le (infRangeBddBelow hQ x) y)
  · rw [hg]
    refine le_ciInf fun y => ?_
    have hy := ciInf_le (infRangeBddBelow hP y) i
    rw [← hf] at hy
    dsimp only [P,Q] at *
    linarith only [hy]
  · rw [hf]
    exact le_ciInf fun i => by dsimp only [P]; linarith only [hfeas i j]

end
end ColdStartV13.CappedTransportExtension
