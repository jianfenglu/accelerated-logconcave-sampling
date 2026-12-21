import ColdStartV13.VisitLocalReadoutGrowth

/-! All entries under the exact local continuous readout come from
one actual numerically solved table at the given physical path. -/
namespace ColdStartV13.VisitLocalActualRayEnvelope
open MeasureTheory
open ColdStartV13.VisitActualArrayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitGrid
open ColdStartV13.VisitShift ColdStartV13.ImplicitRowMap ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitCoefficients ColdStartV13.QuadratureError
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open scoped NNReal BigOperators
set_option maxHeartbeats 1500000
noncomputable section

variable {p depth d : ℕ} {q L : ℝ}

def rayPath (ω : Ray p depth) : List (Clock p) := List.ofFn ω.2.2

def actualW (ω : Ray p depth) : Input p (depth+1) d → Space d :=
  comparisonW (nodePath ω.2.1 (rayPath ω))

def actualG (g₁ g₂ : ℝ) (ω : Ray p depth) : Input p (depth+1) d → Space d :=
  comparisonG g₁ g₂ (nodePath ω.2.1 (rayPath ω))

def actualLocalTableForce (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (j : Cube p) (z : Input p (depth+1) d) : Space d :=
  let r := radius q ω.2.1 (rayPath ω)
  let hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  F.force (r*scale p (q^2) L j)
    (F.localSolve r hr.1 hr.2 (centerRay F g₁ g₂ ω z) (actualW ω z) (actualG g₁ g₂ ω z) j)

theorem actualLocalTableForce_uniform (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) :
    ∃ K : NNReal, ∃ B ≥ (0:ℝ),
      (∀ j, LipschitzWith K (actualLocalTableForce F g₁ g₂ ω j)) ∧
      (∀ j, ‖actualLocalTableForce F g₁ g₂ ω j 0‖ ≤ B) := by
  classical
  let r := radius q ω.2.1 (rayPath ω)
  have hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  obtain ⟨_,hC⟩ := centerRay_lipschitz F g₁ g₂ ω
  obtain ⟨_,hW⟩ := comparisonW_lipschitz (H:=depth+1) (d:=d) (nodePath ω.2.1 (rayPath ω))
  obtain ⟨_,hG⟩ := comparisonG_lipschitz (H:=depth+1) (d:=d) g₁ g₂ (nodePath ω.2.1 (rayPath ω))
  obtain ⟨c,hR⟩ := localRight_lipschitz p q L r hC hW hG
  have hS := solve_lipschitz _ _ (F.local_force_lip hr.1 hr.2)
    (F.local_row r hr.1 hr.2) F.local_contract
  let b : ℝ := ∑ j : Cube p, ‖actualLocalTableForce F g₁ g₂ ω j 0‖
  refine ⟨F.lip*(1*((1-F.lip*F.localBound)⁻¹*c)), b, ?_,?_,?_⟩
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · intro j
    exact (F.local_force_lip hr.1 hr.2 j).comp ((pi_eval_lipschitz j).comp (hS.comp hR))
  · intro j
    exact Finset.single_le_sum (f:=fun i => ‖actualLocalTableForce F g₁ g₂ ω i 0‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)

def actualLocalReadout (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (u : UBox) (z : Input p (depth+1) d) : Space d × Space d :=
  localReadout p (radius q ω.2.1 (rayPath ω)) (1/2) (q^2) L
    (actualW ω) (actualG g₁ g₂ ω) (actualLocalTableForce F g₁ g₂ ω) u z

def boxNode (j : Cube p) : UBox :=
  (⟨Quadrature.node ((2^p)^2) j.1, node_mem_unitInterval _ _⟩,
   ⟨Quadrature.node (2^p) j.2.1, node_mem_unitInterval _ _⟩,
   ⟨Quadrature.node (2^p) j.2.2, node_mem_unitInterval _ _⟩)

/-- The two actual continuous-coordinate readouts at each tensor node
recombine into the exact solved center, with the same physical W,G
and the literal table weights. -/
theorem actualLocalReadout_node (F : Frame p q L (Space d)) (g₁ g₂ : ℝ)
    (ω : Ray p depth) (j : Cube p) (z : Input p (depth+1) d) :
    let r := radius q ω.2.1 (rayPath ω)
    let hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
    let x := centerRay F g₁ g₂ ω z
    let O := actualLocalReadout F g₁ g₂ ω (boxNode j) z
    F.localSolve r hr.1 hr.2 x (actualW ω z) (actualG g₁ g₂ ω z) j =
      x + (r*tAt p (q^2) j) • O.1 + (r*θAt p (q^2) L j) • O.2 := by
  intro r hr x O
  rw [F.localSolve_eq]
  simp only [localRight, localMatrix, coefficient, O, actualLocalReadout, boxNode,
    localReadout, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  abel

theorem actualLocalReadout_uniform (F : Frame p q L (Space d))
    (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L) (g₁ g₂ : ℝ) (ω : Ray p depth) :
    ∃ K : NNReal, ∃ M ≥ (0:ℝ),
      (∀ u, LipschitzWith K (actualLocalReadout F g₁ g₂ ω u)) ∧
      (∀ u, ‖actualLocalReadout F g₁ g₂ ω u 0‖ ≤ M) := by
  have hr := radius_bounds F.q_pos F.q_ceil ω.2.1 (rayPath ω)
  obtain ⟨_,hW⟩ := comparisonW_lipschitz (H:=depth+1) (d:=d) (nodePath ω.2.1 (rayPath ω))
  obtain ⟨_,hG⟩ := comparisonG_lipschitz (H:=depth+1) (d:=d) g₁ g₂ (nodePath ω.2.1 (rayPath ω))
  obtain ⟨_,B,hB,hF,hF0⟩ := actualLocalTableForce_uniform F g₁ g₂ ω
  exact localReadout_uniform p hr.1.le (by norm_num) (sq_pos_of_pos F.q_pos)
    (by linarith [F.L_floor]) hα (actualW ω) (actualG g₁ g₂ ω)
    (actualLocalTableForce F g₁ g₂ ω) hW hG hF hB hF0

theorem actualLocalReadout_fixed_law_envelope (F : Frame p q L (Space d))
    (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L)
    (ξ g₁ g₂ : ℝ) (history : ℕ → ℝ × ℝ) (j : ℕ) (ω : Ray p depth)
    (D : UBox → Input p (depth+1) d → ℝ) {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hD : ∀ u z, ‖D u z‖ ≤ C*(1+‖actualLocalReadout F g₁ g₂ ω u z‖)^n) :
    ∃ dom, Integrable dom ((phaseLaw F depth ξ history j).prod (baseLaw p (depth+1) d)) ∧
      ∀ z u, ‖D u z‖ ≤ dom z := by
  obtain ⟨K,B,hB,hLip,h0⟩ := actualLocalReadout_uniform F hα g₁ g₂ ω
  exact scheduled_finite_array_pullback_envelope F depth ξ history j
    (actualLocalReadout F g₁ g₂ ω) D (by positivity) hC n
    (uniform_linear_growth_of_lipschitz _ hB hLip h0) hD

end
end ColdStartV13.VisitLocalActualRayEnvelope
#print axioms ColdStartV13.VisitLocalActualRayEnvelope.actualLocalTableForce_uniform
#print axioms ColdStartV13.VisitLocalActualRayEnvelope.actualLocalReadout_uniform
#print axioms ColdStartV13.VisitLocalActualRayEnvelope.actualLocalReadout_fixed_law_envelope

#print axioms ColdStartV13.VisitLocalActualRayEnvelope.actualLocalReadout_node
