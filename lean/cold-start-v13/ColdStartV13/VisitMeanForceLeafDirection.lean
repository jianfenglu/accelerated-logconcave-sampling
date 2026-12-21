import ColdStartV13.VisitStackPhysicalJetField
import ColdStartV13.VisitStackScalarColumn

/-! V09.07, first native geometric step.  A vertical input direction
through the actual triangular observation program has the manuscript's
bare root-time direction plus the observed-array displacement direction.
The leaf mean-force read has its literal chain-rule velocity before any
conditional projection or precision averaging. -/
namespace ColdStartV13.VisitMeanForceLeafDirection
open ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackProgramLinearRoutes ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackPhysicalJetField ColdStartV13.VisitStackScalarColumn
noncomputable section
variable {d n:ℕ}
local notation "E" => V (Fin d)
local notation "A" => VisitStackProgramRoutes.Array E n
local notation "S" => VisitStackProgramRoutes.Array ℝ n

def rootTime : {n:ℕ}→Program E n→ℝ
  | _, .root t _ => t
  | _, .block P _ _ _ => rootTime P

/-- Only physical output edges: their angular center coefficient is zero. -/
def pureOutput : {n:ℕ}→Program E n→Prop
  | _, .root .. => True
  | _, .block P _ b _ => pureOutput P ∧ b=0

/-- Unit at the initial Gaussian, momentum weights only in each local pair. -/
def momentumColumn : {n:ℕ}→VisitStackProgramRoutes.Array ℝ n→Prop
  | 0,c=>(show ℝ from c)=1
  | _+1,c=>momentumColumn c.1 ∧ c.2.1=0

theorem bare :
    {n:ℕ}→(P:Program E n)→(c:VisitStackProgramRoutes.Array ℝ n)→(z:E)→
    pureOutput P→momentumColumn c→
      Center P (0,colArray c z)=rootTime P • z
  | _, .root t _, c, z, _, h => by
    change (0:E)+t • ((show ℝ from c) • z)=t • z
    change (show ℝ from c)=1 at h
    rw [h,one_smul,zero_add]
  | _, .block P a b _, c, z, hP, hc => by
    change Center P (0,colArray c.1 z)+a • (c.2.1 • z)+b • (c.2.2 • z)=rootTime P • z
    change pureOutput P ∧ b=0 at hP
    change momentumColumn c.1 ∧ c.2.1=0 at hc
    rw [bare P c.1 z hP.1 hc.1,hP.2,hc.2]
    simp only [zero_smul,smul_zero,add_zero]

def leafCenter (P:Program E n) (x:E) (a:A):E :=
  Center P (x,observedArray P (x,a))

theorem center_hasFDerivAt (P:Program E n) (hP:smooth 1 P) (x:E) (a:A):
    HasFDerivAt (leafCenter P x)
      (Center P |>.comp ((0:A→L[ℝ]E).prod (fderiv ℝ (fun w=>observedArray P (x,w)) a))) a:=by
  let O:A→A:=fun w=>observedArray P (x,w)
  have hi:HasFDerivAt (fun w:A=>(x,w)) (ContinuousLinearMap.inr ℝ E A) a:=
    hasFDerivAt_prodMk_right (𝕜:=ℝ) x a
  have hO:DifferentiableAt ℝ O a :=
    ((observed_reg P hP).differentiable one_ne_zero (x,a)).comp a hi.differentiableAt
  have h₀:HasFDerivAt (fun _:A=>x) (0:A→L[ℝ]E) a:=hasFDerivAt_const x a
  exact (Center P).hasFDerivAt.comp a (h₀.prodMk hO.hasFDerivAt)

theorem center_direction (P:Program E n) (hP:smooth 1 P) (x:E) (a v:A):
    fderiv ℝ (leafCenter P x) a v=Center P (0,v)+Center P (0,liftField P v (x,a)):=by
  rw [(center_hasFDerivAt P hP x a).fderiv]
  let O:A→A:=fun w=>observedArray P (x,w)
  let W:A:=liftField P v (x,a)
  have hV:fderiv ℝ O a v=v+W:=by unfold W liftField O; abel
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    _root_.zero_apply]
  change Center P (0,fderiv ℝ O a v)=Center P (0,v)+Center P (0,W)
  rw [hV,show ((0:E),v+W)=((0:E),v)+((0:E),W) by simp,map_add]

theorem physical_center_direction (P:Program E n) (hP:smooth 1 P)
    (hOutput:pureOutput P) (c:S) (hc:momentumColumn c) (x:E) (a:A) (z:E):
    fderiv ℝ (leafCenter P x) a (colArray c z)=
      rootTime P • z+Center P (0,liftField P (colArray c z) (x,a)):=by
  rw [center_direction P hP,bare P c z hOutput hc]

def leafForceRead (P:Program E n) (Q:E→E) (ξ:ℝ) (x:E) (a:A):E :=
  ξ • leafCenter P x a+Q (leafCenter P x a)

theorem force_direction (P:Program E n) (hP:smooth 1 P) (hOutput:pureOutput P)
    (c:S) (hc:momentumColumn c) (Q:E→E) (ξ:ℝ) (x:E) (a:A) (z:E)
    (hQ:DifferentiableAt ℝ Q (leafCenter P x a)):
    let w:=rootTime P • z+Center P (0,liftField P (colArray c z) (x,a))
    fderiv ℝ (leafForceRead P Q ξ x) a (colArray c z)=
      ξ • w+fderiv ℝ Q (leafCenter P x a) w:=by
  intro w
  let D:=fderiv ℝ (leafCenter P x) a
  have hD:HasFDerivAt (leafCenter P x) D a:=
    (center_hasFDerivAt P hP x a).differentiableAt.hasFDerivAt
  have hR:HasFDerivAt (leafForceRead P Q ξ x)
      (ξ • D+(fderiv ℝ Q (leafCenter P x a)).comp D) a:=
    (hD.const_smul ξ).add (hQ.hasFDerivAt.comp a hD)
  rw [hR.fderiv]
  change ξ • D (colArray c z)+fderiv ℝ Q (leafCenter P x a) (D (colArray c z))=
    ξ • w+fderiv ℝ Q (leafCenter P x a) w
  have h:=physical_center_direction P hP hOutput c hc x a z
  change D (colArray c z)=w at h
  rw [h]

end
end ColdStartV13.VisitMeanForceLeafDirection
#print axioms ColdStartV13.VisitMeanForceLeafDirection.bare
#print axioms ColdStartV13.VisitMeanForceLeafDirection.physical_center_direction
#print axioms ColdStartV13.VisitMeanForceLeafDirection.force_direction
