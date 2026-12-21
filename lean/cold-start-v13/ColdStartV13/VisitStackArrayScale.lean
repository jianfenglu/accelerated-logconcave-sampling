import ColdStartV13.VisitStackProgramRoutes
import ColdStartV13.VisitStackScaleConjugacy

namespace ColdStartV13.VisitStackArrayScale
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def forward : {n : ℕ}→Radii n→Array E n→L[ℝ]Array E n
  | _, .root => ContinuousLinearMap.id ℝ E
  | n+1, .append R r _ =>
    ((forward R).comp (ContinuousLinearMap.fst ℝ (Array E n) (E×E))).prod
      (r • ContinuousLinearMap.snd ℝ (Array E n) (E×E))

def inverse : {n : ℕ}→Radii n→Array E n→L[ℝ]Array E n
  | _, .root => ContinuousLinearMap.id ℝ E
  | n+1, .append R r _ =>
    ((inverse R).comp (ContinuousLinearMap.fst ℝ (Array E n) (E×E))).prod
      (r⁻¹ • ContinuousLinearMap.snd ℝ (Array E n) (E×E))

theorem backward_forward {n : ℕ} (R : Radii n) (a : Array E n) :
    inverse R (forward R a)=a := by
  induction R with
  | root => rfl
  | append R r hr ih =>
    change (inverse R (forward R a.1),r⁻¹ • (r • a.2))=a
    exact Prod.ext (ih a.1) (inv_smul_smul₀ hr.ne' _)

theorem forward_backward {n : ℕ} (R : Radii n) (a : Array E n) :
    forward R (inverse R a)=a := by
  induction R with
  | root => rfl
  | append R r hr ih =>
    change (forward R (inverse R a.1),r • (r⁻¹ • a.2))=a
    exact Prod.ext (ih a.1) (smul_inv_smul₀ hr.ne' _)

def unitRadii : {n : ℕ}→Radii n→Prop
  | _, .root => True
  | _, .append R r _ => unitRadii R ∧ r≤1

theorem forward_norm_le {n : ℕ} (R : Radii n) (hR : unitRadii R) :
    ‖(forward (E:=E)) R‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [one_mul]
  induction R with
  | root => exact le_rfl
  | append R r hr ih =>
    obtain ⟨hR,hr1⟩ := hR
    change ‖(forward R a.1,r • a.2)‖≤‖a‖
    have hLast : ‖r • a.2‖≤‖a.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact mul_le_of_le_one_left (norm_nonneg _) hr1
    exact max_le_max (ih hR _) hLast

theorem pack_forward {n : ℕ} (R : Radii n) (x : E) (a : Array E n) :
    pack x (forward R a)=scaleTape R (pack x a) := by
  induction R with
  | root => rfl
  | append R r hr ih => exact Prod.ext (ih a.1) rfl

#print axioms forward_norm_le
#print axioms pack_forward
end
end ColdStartV13.VisitStackArrayScale
