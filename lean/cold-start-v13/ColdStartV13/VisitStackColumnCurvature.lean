import ColdStartV13.VisitStackScalarColumn
import ColdStartV13.VisitStackLocalBankMatch

namespace ColdStartV13.VisitStackColumnCurvature
open ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitStackLocalBankMatch
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => Triple (Fin d)

/-- All slots in the physical triple are on the same original
spatial test vector before the propagated correction is added. -/
def scalarTriple (c : ℝ×(ℝ×ℝ)) (z : E) : S :=
  (c.1 • z,c.2.1 • z,c.2.2 • z)

theorem block_form (H : E→L[ℝ]E→L[ℝ]ℝ) (w : V (Option Bool×Fin d)) :
    blockReference (fun v=>H (WithLp.toLp 2 v) (WithLp.toLp 2 v)) w =
      H (projectBlock none w) (projectBlock none w)+
      H (projectBlock (some false) w) (projectBlock (some false) w)+
      H (projectBlock (some true) w) (projectBlock (some true) w) := by
  classical
  unfold blockReference
  simp only [Fintype.sum_option,Fintype.sum_bool]
  have h (j : Option Bool) : WithLp.toLp 2 (fun k=>w (j,k))=projectBlock j w := by
    apply PiLp.ext
    intro k
    exact (projectBlock_apply j w k).symm
  rw [h,h,h]
  ring

/-- Exact scalar square-mass price of the curvature-tested joint
column; no ambient spatial dimension or row's inverse r is inserted
except the explicit normalizer present in the actual argument. -/
theorem physical_column_gram (r : ℝ) (H : E→L[ℝ]E→L[ℝ]ℝ)
    (c : ℝ×(ℝ×ℝ)) (z : E) :
    blockReference (fun v=>H (WithLp.toLp 2 v) (WithLp.toLp 2 v))
      (physicalPack r (scalarTriple c z)) =
      r⁻¹^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  rw [block_form]
  change H (projectBlock none (threeBlock (r⁻¹ • scalarTriple c z)))
       (projectBlock none (threeBlock (r⁻¹ • scalarTriple c z)))+
    H (projectBlock (some false) (threeBlock (r⁻¹ • scalarTriple c z)))
       (projectBlock (some false) (threeBlock (r⁻¹ • scalarTriple c z)))+
    H (projectBlock (some true) (threeBlock (r⁻¹ • scalarTriple c z)))
       (projectBlock (some true) (threeBlock (r⁻¹ • scalarTriple c z)))=_
  rw [threeBlock_none,threeBlock_W,threeBlock_G]
  change H (r⁻¹ • (c.1 • z)) (r⁻¹ • (c.1 • z))+
    H (r⁻¹ • (c.2.1 • z)) (r⁻¹ • (c.2.1 • z))+
    H (r⁻¹ • (c.2.2 • z)) (r⁻¹ • (c.2.2 • z))=_
  simp only [smul_smul,map_smul,smul_apply,smul_eq_mul]
  ring

#print axioms physical_column_gram
end
end ColdStartV13.VisitStackColumnCurvature
