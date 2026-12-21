import ColdStartV13.VisitActualArrayEnvelope
import Mathlib.Data.Fintype.Sigma

/-! Uniform global growth of the *literal* root and local physical table
rays in the scheduled finite comparison. A single constant is chosen
over every root and every path of length at most the recursion depth;
there is no pointwise path-moment assumption. -/
namespace ColdStartV13.VisitFiniteRayEnvelope
open MeasureTheory
open ColdStartV13.VisitActualArrayEnvelope ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonMomentStep
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitArrayConditioning
open scoped NNReal BigOperators
open ColdStartV13.VisitGrid
set_option maxHeartbeats 1500000

noncomputable section

abbrev Ray (p depth : ℕ) := Σ n : Fin (depth+1), Clock p × (Fin n.1 → Clock p)

variable {p depth d : ℕ} {q L : ℝ}

def centerRay (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (z : Input p (depth+1) d) : Space d :=
  F.physicalCenter z.1.1 (comparisonZ g₁ g₂ z)
    (fun j => comparisonW j z) (fun j => comparisonG g₁ g₂ j z) ω.2.1 (List.ofFn ω.2.2)

def forceRay (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (z : Input p (depth+1) d) : Space d :=
  F.physicalForce z.1.1 (comparisonZ g₁ g₂ z)
    (fun j => comparisonW j z) (fun j => comparisonG g₁ g₂ j z) ω.2.1 (List.ofFn ω.2.2)

theorem centerRay_lipschitz (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) : ∃ C : NNReal, LipschitzWith C (centerRay F g₁ g₂ ω) := by
  let R := ArraySpace (actualCount p (depth+1)) d
  let E := Space d
  have h₁ := (projection_lipschitz (E:=E×E) (R×R)).1
  have hX := (projection_lipschitz (E:=E) E).1.comp h₁
  obtain ⟨_,hZ⟩ := comparisonZ_lipschitz (p:=p) (H:=depth+1) (d:=d) g₁ g₂
  exact F.physicalCenter_lipschitz hX hZ (fun j => comparisonW_lipschitz j)
    (fun j => comparisonG_lipschitz g₁ g₂ j) ω.2.1 (List.ofFn ω.2.2)

theorem forceRay_lipschitz (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) : ∃ C : NNReal, LipschitzWith C (forceRay F g₁ g₂ ω) := by
  let R := ArraySpace (actualCount p (depth+1)) d
  let E := Space d
  have h₁ := (projection_lipschitz (E:=E×E) (R×R)).1
  have hX := (projection_lipschitz (E:=E) E).1.comp h₁
  obtain ⟨_,hZ⟩ := comparisonZ_lipschitz (p:=p) (H:=depth+1) (d:=d) g₁ g₂
  exact F.physicalForce_lipschitz hX hZ (fun j => comparisonW_lipschitz j)
    (fun j => comparisonG_lipschitz g₁ g₂ j) ω.2.1 (List.ofFn ω.2.2)

/-- Includes the input position/momentum so the chart has the position
and current force/center components in the same norm. -/
def finiteRayChart (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (z : Input p (depth+1) d) :
    (Space d × Space d) × (Space d × Space d) :=
  (z.1,(centerRay F g₁ g₂ ω z, forceRay F g₁ g₂ ω z))

theorem finiteRayChart_uniform (F : Frame p q L (Space d)) (g₁ g₂ : ℝ) :
    ∃ K : NNReal, ∃ B ≥ (0:ℝ),
      (∀ ω : Ray p depth, LipschitzWith K (finiteRayChart F g₁ g₂ ω)) ∧
      (∀ ω : Ray p depth, ‖finiteRayChart F g₁ g₂ ω 0‖ ≤ B) := by
  classical
  let R := ArraySpace (actualCount p (depth+1)) d
  let E := Space d
  have h₁ := (projection_lipschitz (E:=E×E) (R×R)).1
  have hF : ∀ ω : Ray p depth, ∃ k : NNReal, LipschitzWith k (finiteRayChart F g₁ g₂ ω) := by
    intro ω
    obtain ⟨c,hc⟩ := centerRay_lipschitz F g₁ g₂ ω
    obtain ⟨f,hf⟩ := forceRay_lipschitz F g₁ g₂ ω
    exact ⟨_,h₁.prodMk (hc.prodMk hf)⟩
  choose k hk using hF
  let B : ℝ := ∑ ω : Ray p depth, ‖finiteRayChart F g₁ g₂ ω 0‖
  refine ⟨∑ ω, k ω, B, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_,?_⟩
  · intro ω
    exact (hk ω).weaken (Finset.single_le_sum (f:=k) (fun _ _ => bot_le) (Finset.mem_univ ω))
  · intro ω
    exact Finset.single_le_sum (f:=fun w : Ray p depth => ‖finiteRayChart F g₁ g₂ w 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ ω)

theorem finiteRayChart_fixed_law_envelope (F : Frame p q L (Space d)) (ξ g₁ g₂ : ℝ)
    (history : ℕ → ℝ × ℝ) (j : ℕ)
    (D : Ray p depth → Input p (depth+1) d → ℝ) {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hD : ∀ ω z, ‖D ω z‖ ≤ C*(1+‖finiteRayChart F g₁ g₂ ω z‖)^n) :
    ∃ dom, Integrable dom ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)) ∧
      ∀ z ω, ‖D ω z‖ ≤ dom z := by
  obtain ⟨K,B,hB,hLip,h0⟩ := finiteRayChart_uniform (depth:=depth) F g₁ g₂
  exact scheduled_finite_array_pullback_envelope F depth ξ history j
    (finiteRayChart F g₁ g₂) D (by positivity) hC n
    (uniform_linear_growth_of_lipschitz _ hB hLip h0) hD

end
end ColdStartV13.VisitFiniteRayEnvelope
