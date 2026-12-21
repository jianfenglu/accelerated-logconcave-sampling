import ColdStartV13.VisitStackPhysicalJetField

namespace ColdStartV13.VisitStackFixedReadJet
open ContinuousLinearMap
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackProgramLinearRoutes
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackRoutedSmall ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackRawObservedEquation
open ColdStartV13.GaussianSobolev (V)
noncomputable section
variable {d n : ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "R" => Reads E n

theorem position_route_norm (P : Program E n) (h : weightsOk P) :
    ‖Lx P‖≤2+2*(n:ℝ) ∧ ‖La P‖≤2+2*(n:ℝ) := by
  constructor <;> apply ContinuousLinearMap.opNorm_le_bound _ (by positivity) <;> intro v
  · change ‖allReads P (v,0,0)‖≤_
    have h₀ := inputs_bound P h v 0 0
    simpa only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg v),max_self] using h₀
  · change ‖allReads P (0,v,0)‖≤_
    have h₀ := inputs_bound P h 0 v 0
    simpa only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg v),max_eq_left (norm_nonneg v)] using h₀

/-- Holding the *observed* array fixed eliminates its ancestor
derivative exactly, while preserving the real rescaling of the
raw tape path. No independence or surrogate slot. -/
theorem fixed_read (scale : Radii n) (P : Program E n) (α : E→A) (a' : A)
    (x : E) (hα : DifferentiableAt ℝ α x) (hFixed : ∀ y,observedArray P (y,α y)=a') :
    let p := scaled scale P
    let S : A→L[ℝ]A := forward scale
    HasFDerivAt (fun y=>nativeRead scale P (y,α y))
      (Lx p+((La p).comp S).comp (fderiv ℝ α x)) x := by
  intro p S
  have hEq : (fun y=>nativeRead scale P (y,α y)) =
      (fun y=>Lx p y+La p (S (α y))+Lb p (S a')) := by
    funext y
    change Lx p y+La p (S (α y))+Lb p (S (observedArray P (y,α y)))=_
    rw [hFixed]
  rw [hEq]
  exact ((Lx p).hasFDerivAt.add (((La p).comp S).hasFDerivAt.comp x hα.hasFDerivAt)).add_const _

theorem fixed_read_cap (scale : Radii n) (P : Program E n) (α : E→A) (a' : A)
    (hR : unitRadii scale) (hW : weightsOk (scaled scale P))
    (x : E) (hα : DifferentiableAt ℝ α x) (hFixed : ∀ y,observedArray P (y,α y)=a')
    {ε : ℝ} (hε : ‖fderiv ℝ α x‖≤2*ε) :
    ‖fderiv ℝ (fun y=>nativeRead scale P (y,α y)) x‖≤(2+2*(n:ℝ))*(1+2*ε) := by
  let p := scaled scale P
  let S : A→L[ℝ]A := forward scale
  have hd := (fixed_read scale P α a' x hα hFixed).fderiv
  change fderiv ℝ (fun y=>nativeRead scale P (y,α y)) x =
    Lx p+((La p).comp S).comp (fderiv ℝ α x) at hd
  rw [hd]
  have hn := position_route_norm p hW
  have hS : ‖S‖≤1 := forward_norm_le scale hR
  have hL : ‖(La p).comp S‖≤2+2*(n:ℝ) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hn.2 hS (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  calc
    _ ≤ ‖Lx p‖+‖((La p).comp S).comp (fderiv ℝ α x)‖ := norm_add_le _ _
    _ ≤ (2+2*(n:ℝ))+(2+2*(n:ℝ))*(2*ε) :=
      add_le_add hn.1 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hL hε (norm_nonneg _) (by positivity)))
    _ = _ := by ring

#print axioms fixed_read
#print axioms fixed_read_cap
end
end ColdStartV13.VisitStackFixedReadJet
