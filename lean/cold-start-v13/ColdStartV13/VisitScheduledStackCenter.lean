import ColdStartV13.VisitStackAffineCenter

namespace ColdStartV13.VisitScheduledStackCenter
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.VisitStackAffineCenter
open ColdStartV13.VisitFreshRootHigher
open scoped BigOperators

noncomputable section

def readWeight (p : ℕ) (R L : ℝ) : (Clock p ⊕ (Cube p×Bool)) → ℝ
  | .inl i => node ((2^p)^2) i/2
  | .inr (i,false) => tAt p R i
  | .inr (i,true) => θAt p R L i

theorem readWeight_abs_le {p : ℕ} {R L : ℝ} (hR : 0<R) (hR₁ : R≤1/2) (hL : 2≤L)
    (i : Clock p ⊕ (Cube p×Bool)) : |readWeight p R L i| ≤ 1 := by
  rcases i with i|⟨i,b⟩
  · have h := node_mem_unitInterval ((2^p)^2) i
    change |node ((2^p)^2) i/2| ≤ 1
    rw [abs_of_nonneg (div_nonneg h.1 (by norm_num))]
    linarith [h.2]
  · have h := geometry hR hR₁ hL i
    cases b with
    | false => exact (abs_of_nonneg h.time_lo).trans_le (h.time_hi.trans h.endpoint_bounds.2.1)
    | true =>
        refine h.angle.trans ((div_le_iff₀ (by linarith)).2 ?_)
        nlinarith only [hR.le,hR₁,hL]

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]

/-- The true center along a finite tagged path, in the coordinates r_iA_i.
Root time is halved; the two local read slots carry their literal t and
θ weights and no inverse-radius loss. -/
theorem scheduled_scaled_center {p : ℕ} {R L : ℝ} (hR : 0<R) (hR₁ : R≤1/2) (hL : 2≤L)
    (tag : I → Clock p ⊕ (Cube p×Bool)) (r : I → ℝ) (hr : ∀ i, 0<r i) :
    let C : (X×(I→X)) →L[ℝ] X :=
      (ContinuousLinearMap.fst ℝ X (I→X)) +
      (weightedCLM (fun i => readWeight p R L (tag i))).comp
        (ContinuousLinearMap.snd ℝ X (I→X))
    ‖C‖ ≤ 1+Fintype.card I ∧
      ∀ (x : X) (A : I→X), C (x,fun i => r i • A i) =
        x + ∑ i,(r i*readWeight p R L (tag i)) • A i := by
  intro C
  let w := fun i => r i*readWeight p R L (tag i)
  have hw (i : I) : |w i| ≤ r i := by
    rw [show w i = r i*readWeight p R L (tag i) from rfl,abs_mul,abs_of_pos (hr i)]
    exact mul_le_of_le_one_right (hr i).le (readWeight_abs_le hR hR₁ hL _)
  have hEq : (fun i => w i/r i) = fun i => readWeight p R L (tag i) := by
    funext i
    dsimp [w]
    field_simp [(hr i).ne']
  have h := scaled_center_norm (X:=X) w r hr hw
  rw [hEq] at h
  refine ⟨h,fun x A => ?_⟩
  change x + weightedCLM (fun i => readWeight p R L (tag i)) (fun i => r i • A i) = _
  simp only [weightedCLM,sum_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_smul]
  simp only [mul_comm]

#print axioms scheduled_scaled_center
end
end ColdStartV13.VisitScheduledStackCenter
