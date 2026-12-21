import ColdStartV13.VisitGaussianOffTreeReturnIdentity
import ColdStartV13.VisitStorageBridge
import ColdStartV13.VisitGaussianPostfitThetaReader

namespace ColdStartV13.VisitGaussianPhysicalFitJoin
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.VisitStorageBridge ColdStartV13.VisitValidity ColdStartV13.VisitScales
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeEndG
open ColdStartV13.ComparisonTableTree ColdStartV13.ImplicitRowMap
open Finset
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

/-- A true physical/decoder row has speed c. Auxiliary references can
inherit a stored row at a different speed but their task cannot equal
the physical or decoder task. -/
theorem main_speed (C : Data d) {b : ℕ} {cfg : Config C.p d}
    (h : Live C.A C.k C.s d b cfg) :
    cfg.task≠.auxiliary→cfg.row.speed=1/2 := by
  induction h with
  | root task X Z i => intro _; rfl
  | @reference b cfg cfg' _ a hlookup _ _ =>
    unfold referCfg at hlookup
    cases he:cfg.scope.getRow a with
    | none => simp [he] at hlookup
    | some row =>
      have hx : ({cfg with row:=row,path:=.reference a::cfg.path,task:=.auxiliary} : Config (C.s*C.A) d)=cfg' :=
        by simpa only [he,Option.map_some,Option.some.injEq] using hlookup
      subst cfg'
      intro ht
      exact (ht rfl).elim
  | output _ S G i _ ih => exact ih

theorem main_ratio (C : Data d) {b : ℕ} {cfg : Config C.p d}
    (h : Live C.A C.k C.s d b cfg) (ht : cfg.task≠.auxiliary) :
    R C.q (cfg.row.radius*cfg.row.speed)=C.q^2 := by
  have hA : 90≤C.A := by have := C.hA;omega
  have P := ColdStartV13.VisitCoefficients.fixed_parameters hA C.k16 (rfl : C.k=2^C.s) C.cut
  have hS := (h.ready P (by omega)).current.shape
  have hd := main_speed C h ht
  rw [hd] at hS ⊢
  exact hS.physical P.q_range.1 P.q_range.2

/-- The arbitrary-geometry actual numerical root contraction, when
read in the *native* physical geometry, is precisely the published
comparison local solve. Contraction certificates themselves need not
be definitionally equal. -/
theorem fitted_eq (C : Data d) {r : ℝ} (h : Valid C r (C.q^2) (1/2)) (x : E) (z : E×E) :
    fit C h x z = C.frame.localSolve r (radius_pos C h) h.radius_hi x z.1 z.2 := by
  let A := localMatrix C.p C.q C.L r
  let f := nodeForce C r (C.q^2)
  let v := fit C h x z
  let R₀ := rhs C r (C.q^2) x z
  have hv : residual A f v = R₀ :=
    residual_solve A f (force_lip C h) (budget C h).1 (contracts C h) R₀
  have LP := C.frame.local_force_lip (radius_pos C h) h.radius_hi
  have HC := C.frame.local_row r (radius_pos C h) h.radius_hi
  change v = solve A f LP HC C.frame.local_contract R₀
  exact (solve_residual A f LP HC C.frame.local_contract v).symm.trans
    (congrArg (solve A f LP HC C.frame.local_contract) hv)

theorem fitted_force_eq (C : Data d) {r : ℝ} (h : Valid C r (C.q^2) (1/2))
    (x : E) (z : E×E) (i : Cube C.p) :
    forceFit C h x z i =
      C.frame.force (r*scale C.p (C.q^2) C.L i)
        (C.frame.localSolve r (radius_pos C h) h.radius_hi x z.1 z.2 i) := by
  exact congrArg (fun y : Cube C.p→E=>C.frame.force (r*scale C.p (C.q^2) C.L i) (y i))
    (fitted_eq C h x z)

/-- The original physical updated G reader is the same numerical
endpoint that appears in the arbitrary-geometry return identity.
It is not replaced by the true spare used only in auxiliary returns. -/
theorem fitted_spare_eq (C : Data d) {r : ℝ} (h : Valid C r (C.q^2) (1/2)) (x : E) (z : E×E) :
    fitG C h x z =
      VisitGaussianPostfitThetaReader.fitG C.frame (radius_pos C h) h.radius_hi x 1 (1/2) z := by
  unfold fitG VisitGaussianPostfitThetaReader.fitG ColdStartV13.LocalZeroGainBlock.actualForce
  apply congrArg (fun y : E=>z.2+y)
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun y : E=>ColdStartV13.VisitCoefficients.thetaG C.p r (1/2) (C.q^2) C.L 1 (1/2) i • y)
    (fitted_force_eq C h x z i)

end
end ColdStartV13.VisitGaussianPhysicalFitJoin
#print axioms ColdStartV13.VisitGaussianPhysicalFitJoin.main_ratio
#print axioms ColdStartV13.VisitGaussianPhysicalFitJoin.fitted_eq
#print axioms ColdStartV13.VisitGaussianPhysicalFitJoin.fitted_spare_eq
