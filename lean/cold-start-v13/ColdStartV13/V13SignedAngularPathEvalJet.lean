import ColdStartV13.V13SignedAngularFiberJets
import ColdStartV13.V13SignedAngularAdjointRegularity
open Set Filter
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.SignedAngularFiberJets
namespace ColdStartV13.SignedAngularPathEvalJet
noncomputable section
universe u
variable {X Y:Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Evaluation of a path-valued Fréchet differential, as a single
bounded linear path operator. Finite-dimensionality is used only
for continuity of the path at a fixed differential. -/
def evalPathDerivative : (X→L[ℝ] C(UnitInterval,Y))→ₗ[ℝ] C(UnitInterval,X→L[ℝ]Y) :=
    { toFun:=fun (L:X→L[ℝ] C(UnitInterval,Y))=>⟨fun u=>(ContinuousMap.evalCLM ℝ u).comp L,
        continuous_clm_apply.mpr (fun v=>(L v).continuous)⟩
      map_add':=fun L M=>by
        ext1 u
        apply ContinuousLinearMap.ext
        intro v
        exact map_add (ContinuousMap.evalCLM ℝ u) (L v) (M v)
      map_smul':=fun c L=>by
        ext1 u
        apply ContinuousLinearMap.ext
        intro v
        exact map_smul (ContinuousMap.evalCLM ℝ u) c (L v) }

theorem evalPathDerivative_bound (L:X→L[ℝ] C(UnitInterval,Y)):
    ‖evalPathDerivative L‖≤1*‖L‖:=by
  rw [one_mul]
  apply (ContinuousMap.norm_le (evalPathDerivative L) (norm_nonneg L)).mpr
  intro u
  change ‖(ContinuousMap.evalCLM ℝ u).comp L‖≤‖L‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) ?_
  intro w
  exact ((L w).norm_coe_le_norm u).trans (L.le_opNorm w)

set_option backward.isDefEq.respectTransparency false in
/-- All finite fiber derivatives of a smooth path-valued map are
jointly continuous in path time and the seed variables. -/
theorem evaluation_jet (n:ℕ) (F:X→C(UnitInterval,Y)) (hF:ContDiff ℝ n F):
    FiberCN n (fun (u:UnitInterval) x=>F x u):=by
  induction n generalizing Y with
  | zero =>
    exact (fiber_zero_iff _).mpr (continuous_eval.comp ((hF.continuous.comp continuous_snd).prodMk continuous_fst))
  | succ n ih =>
    refine (fiber_succ_iff n _).mpr ⟨
      continuous_eval.comp ((hF.continuous.comp continuous_snd).prodMk continuous_fst),
      fun u=>((ContinuousMap.evalCLM ℝ u):C(UnitInterval,Y)→L[ℝ]Y).differentiable.comp
        (hF.differentiable (by exact_mod_cast Nat.succ_ne_zero n)),?_⟩
    let F₁:=fun x=>evalPathDerivative (fderiv ℝ F x)
    have hF₁:ContDiff ℝ n F₁:=by
      have hG:IsBoundedLinearMap ℝ (fun L:(X→L[ℝ]C(UnitInterval,Y))=>evalPathDerivative L):=
        ⟨⟨fun L M=>evalPathDerivative.map_add L M,fun c L=>evalPathDerivative.map_smul c L⟩,
          ⟨1,zero_lt_one,evalPathDerivative_bound⟩⟩
      exact hG.contDiff.comp (hF.fderiv_right (m:=n) (by norm_num))
    have he(u:UnitInterval)(x:X):fderiv ℝ (fun x=>F x u) x=F₁ x u:=by
      let E:C(UnitInterval,Y)→L[ℝ]Y:=ContinuousMap.evalCLM ℝ u
      change fderiv ℝ (E ∘ F) x=E.comp (fderiv ℝ F x)
      exact (E.hasFDerivAt.comp x ((hF.differentiable (by exact_mod_cast Nat.succ_ne_zero n) x).hasFDerivAt)).fderiv
    simp_rw [he]
    exact ih F₁ hF₁
end
end ColdStartV13.SignedAngularPathEvalJet
#print axioms ColdStartV13.SignedAngularPathEvalJet.evaluation_jet

