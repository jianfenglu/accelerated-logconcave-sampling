import ColdStartV13.VisitStackUnscaledSum
import ColdStartV13.VisitStackBudget

namespace ColdStartV13.VisitScaledActualReadStage
open Set
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitScaledLocalStack ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitStackAffineCenter ColdStartV13.VisitStackDisplacement
open ColdStartV13.VisitStackUnscaledSum ColdStartV13.VisitStackVaryingPrice
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- The true local fitted block supplies both a scaled update stage
and an unscaled readout at a specified ordered affine center. -/
theorem local_scaled_read_stage {B K s d : ℕ}
    (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x) (u : Times)
    (C : S→L[ℝ] V (Fin d)) (R : S→L[ℝ] (V (Fin d)×V (Fin d)))
    (I₀ : (V (Fin d)×V (Fin d))→L[ℝ] S) (I₁ : (V (Fin d)×V (Fin d))→L[ℝ] S) :
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let f := fun x => correction F hr hr1 u (C x) (r⁻¹ • R x)
    ∃ stage : ReadStage S S,
      (∀ x, stage.update x = x+I₀ (r • f x)) ∧ (∀ x, stage.read x = I₁ (f x)) ∧
      LipschitzWith stage.scaledCost (displacement stage.update) ∧
      LipschitzWith stage.readCost stage.read ∧
      (stage.scaledCost:ℝ) = ‖I₀‖*r*(3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K)*‖C.prod R‖ ∧
      (stage.readCost:ℝ) = ‖I₁‖*(3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K)*‖C.prod R‖ := by
  intro F f
  have ha := Precision.a_pos (A:=B) (K:=K) (by omega : 1≤K)
  have hq := Precision.q_pos (A:=B) (K:=K) (by omega : 1≤K)
  let ε : NNReal := ⟨3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K,by positivity⟩
  let φ := fun z : Triple (Fin d) => correction F hr hr1 u z.1 (r⁻¹ • z.2)
  obtain ⟨hφ,hD⟩ := scaled_pair_displacement hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u
  have hphi : LipschitzWith ε φ := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hφ.differentiable (by simp))
    exact fun z => NNReal.coe_le_coe.mp (hD z)
  let L := C.prod R
  let sCost := ‖I₀‖₊*‖r‖₊*(ε*‖L‖₊)
  let rCost := ‖I₁‖₊*(ε*‖L‖₊)
  let stage : ReadStage S S := ⟨fun x => x+I₀ (r • f x),fun x => I₁ (f x),sCost,rCost⟩
  refine ⟨stage,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · exact scaled_update_displacement C R I₀ φ r (K:=‖L‖₊) hphi (by rfl)
  · change LipschitzWith rCost (I₁ ∘ φ ∘ L)
    exact I₁.lipschitzWith.comp (hphi.comp L.lipschitzWith)
  · have hε : (ε:ℝ) = 3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K := rfl
    change (sCost:ℝ) = _
    dsimp only [sCost]
    simp only [NNReal.coe_mul,coe_nnnorm,Real.norm_of_nonneg hr.le,hε,L]
    ring
  · have hε : (ε:ℝ) = 3*14680064*(Precision.q B K)⁻¹^9*Precision.a B K := rfl
    change (rCost:ℝ) = _
    dsimp only [rCost]
    simp only [NNReal.coe_mul,coe_nnnorm,hε,L]
    ring

#print axioms local_scaled_read_stage
end
end ColdStartV13.VisitScaledActualReadStage
