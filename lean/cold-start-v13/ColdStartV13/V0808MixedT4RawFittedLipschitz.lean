import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitLiteralTimeVelocity
import ColdStartV13.InitialBlockCoordinates

/-! Qualitative global Lipschitz bound of the original fitted root velocity.
This deliberately does not use the sharp time-price concentration. -/
namespace ColdStartV13.V0808MixedT4RawFittedLipschitz
open Set
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame (rootRight_lipschitz pi_eval_lipschitz)
open ColdStartV13.VisitGrid (Clock)
open ColdStartV13.ComparisonMomentStep (projection_lipschitz)
open ColdStartV13.ComparisonImpulseGrowth (solve_lipschitz impulse_of_lipschitz_leaf_centres)
open ColdStartV13.VisitLiteralTimeVelocity (fitted cardPoly)
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d

theorem actual (F : Frame p q L X) (hp : 1≤p) (t : ℝ) :
    ∃ C : NNReal,LipschitzWith C (fun z : X×X=>fitted F hp t z.1 z.2) := by
  let C₀ : NNReal := (1-F.lip*F.rootBound)⁻¹*(1+1)
  have hx : LipschitzWith 1 (Prod.fst : X×X→X) := (projection_lipschitz X).1
  have hz : LipschitzWith 1 (Prod.snd : X×X→X) := (projection_lipschitz X).2
  have hS : LipschitzWith C₀ (fun z : X×X=>F.rootSolve z.1 z.2) :=
    (solve_lipschitz (rootMatrix p) (fun i=>F.force (rootRadius p i))
      F.root_force_lip F.root_row F.root_contract).comp (rootRight_lipschitz hx hz)
  let g := fun i (z : X×X)=>F.rootSolve z.1 z.2 i
  have hg (i : Clock p) : LipschitzWith (1*C₀) (g i) := (pi_eval_lipschitz i).comp hS
  let P : X×X→X := fun _=>0
  have hP : LipschitzWith 0 P := LipschitzWith.const 0
  obtain ⟨C,hC⟩ := impulse_of_lipschitz_leaf_centres (-1:ℝ)
    (fun i=>(cardPoly p hp i).eval (2*t)) (fun i=>F.force (rootRadius p i))
    g F.root_force_lip (fun _=>1*C₀) hg hP
  exact ⟨C,by simpa only [P,g,fitted,neg_one_smul,zero_sub,neg_neg] using hC⟩

end
end ColdStartV13.V0808MixedT4RawFittedLipschitz
#assert_standard_axioms ColdStartV13.V0808MixedT4RawFittedLipschitz.actual
