import ColdStartV13.VisitStackNativeFixedCap

namespace ColdStartV13.VisitStackActualFixedProbe
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeFixedCap ColdStartV13.VisitStackNativeDisplacementCap
open ColdStartV13.VisitStackFixedInputPrice ColdStartV13.VisitStackFixedReadJet
open ColdStartV13.VisitPositionFixedStackChart ColdStartV13.VisitStackPhysicalJetField
open scoped NNReal ContDiff
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n

/-- Fix the genuine original observed array in a C³ native
chronological chart. Both the positional perturbation of the raw
tape and the exact primitive-read probe retain explicit quantitative
bounds inherited from the same small chart. -/
theorem true_probe (R : Radii n) (P : Program E n) (hP : KnownFibres P)
    (hR : unitRadii R) (hW : weightsOk (scaled R P)) {T : NNReal}
    (hT : (T:ℝ)≤1/2) (hL : LipschitzWith T (mixedDisp R P)) :
    ∃ e : E×A≃E×A,
      (∀ z,(e z).1=z.1) ∧ (∀ z,(e z).2=observedArray P z) ∧
      ContDiff ℝ 3 e ∧ ContDiff ℝ 3 e.symm ∧
      ∀ (x : E) (a' : A),
        let α := fun y=>input e y a'
        let ρ := fun y=>nativeRead R P (y,α y)
        ContDiff ℝ 3 α ∧ (∀ y,observedArray P (y,α y)=a') ∧
          ‖fderiv ℝ α x‖≤2*T ∧
          ‖fderiv ℝ ρ x‖≤(2+2*(n:ℝ))*(1+2*T) := by
  obtain ⟨e,hpos,hObs,he,hi⟩ := native_equiv P hP
  refine ⟨e,hpos,hObs,he,hi,?_⟩
  intro x a' α ρ
  have hEq : (fun y : E×A=>(e y).2-y.2)=(fun y=>observedArray P y-y.2) := by
    funext y
    rw [hObs]
  have hNative : LipschitzWith T (fun y : E×A=>(e y).2-y.2) := by
    rw [hEq]
    exact native_lip R P hR hL
  have he₁ := he.of_le (show (1:WithTop ℕ∞)≤3 by norm_num)
  have hi₁ := hi.of_le (show (1:WithTop ℕ∞)≤3 by norm_num)
  have hAlpha : ContDiff ℝ 3 α :=
    (hi.comp (contDiff_id.prodMk (contDiff_const (c:=a')))).snd
  have hs : ∀ y,observedArray P (y,α y)=a' := by
    intro y
    rw [←hObs]
    exact output_input e hpos y a'
  have hcaps := chart_caps e hpos he₁ hi₁ x (input e x a') hNative
  have hBound := (fixed_position_test_map e hpos he₁ hi₁ x a' T.coe_nonneg hT hcaps.1 hcaps.2).1
  refine ⟨hAlpha,hs,hBound,?_⟩
  exact fixed_read_cap R P α a' hR hW x (hAlpha.differentiable (by norm_num) x) hs hBound

#print axioms true_probe
end
end ColdStartV13.VisitStackActualFixedProbe
