import ColdStartV13.VisitGaussianOffTreeSolve
import ColdStartV13.VisitCoefficientDerivativeStencils

namespace ColdStartV13.VisitGaussianOffTreeClockRenderer
open Set Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitCoefficientDerivativeStencils
noncomputable section

def side (term:Bool):ℝ:=if term then 1 else 0

def rate (p:ℕ) (r R L δ u:ℝ) (b term:Bool) (j:Cube p):ℝ:=
  if b then δ*gRate p u j
  else (if term then 0 else r*gainTimeStripe p R u j)-(δ/(R^2/L))*angleTimeStripe p R u j

theorem wRow (p:ℕ) (r R L δ u:ℝ) (term:Bool) (j:Cube p):
    HasDerivAt (fun t=>thetaW p r δ R L t (side term) (1/2) j)
      (rate p r R L δ u false term j) u:=by
  cases term
  · have hz(t:ℝ):dRow p R t 0 (1/2) j=0:=by
      simp [dRow,tensor,integ,moments,readRow,datumWeight]
    simp only [side,rate,thetaW,Bool.false_eq_true,ite_false,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hz,sub_zero]
    exact (((dRow_hasDerivAt_time p R u j).sub_const _).const_mul r).sub
      ((zdRow_hasDerivAt_time p R u j).const_mul _)
  · simp only [side,rate,thetaW,Bool.false_eq_true,ite_true,ite_false,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have he : (fun t=>r*(dRow p R t 1 (1/2) j-dRow p R 0 1 (1/2) j-
        dRow p R t 1 (1/2) j)) = fun _=>(-r)*(dRow p R 0 1 (1/2) j) := by funext t;ring
    change HasDerivAt ((fun t=>r*(dRow p R t 1 (1/2) j-dRow p R 0 1 (1/2) j-
        dRow p R t 1 (1/2) j)) - fun t=>_ * zdRow p R t j) _ u
    rw [he]
    exact (hasDerivAt_const u _).sub ((zdRow_hasDerivAt_time p R u j).const_mul _)

theorem gRowAt (p:ℕ) (r R L δ u:ℝ) (term:Bool) (j:Cube p):
    HasDerivAt (fun t=>thetaG p r δ R L t (1/2) j) (rate p r R L δ u true term j) u:=by
  simp only [rate,thetaG,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zRow,Pi.zero_apply,
    sub_self,mul_zero,add_zero]
  exact (gRow_hasDerivAt p j u).const_mul δ

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original eight clock ports: one finite tensor for each fitted
center/vertical time derivative, at the original variable speed. -/
def clock (p:ℕ) (r R L δ u:ℝ) (b term:Bool) (z:E×E) (T:Cube p→E):E:=
  if b then z.2+∑j,thetaG p r δ R L u (1/2) j • T j
  else z.1+∑j,thetaW p r δ R L u (side term) (1/2) j • T j

theorem clock_deriv (p:ℕ) (r R L δ u:ℝ) (b term:Bool) (z:E×E) (T:Cube p→E):
    HasDerivAt (fun t=>clock p r R L δ t b term z T) (∑j,rate p r R L δ u b term j • T j) u:=by
  cases b
  · simp only [clock,Bool.false_eq_true,ite_false]
    exact (HasDerivAt.fun_sum (fun j _=>(wRow p r R L δ u term j).smul_const _)).const_add _
  · simp only [clock,ite_true]
    exact (HasDerivAt.fun_sum (fun j _=>(gRowAt p r R L δ u term j).smul_const _)).const_add _

variable [CompleteSpace E]

theorem four (p:ℕ) (hp:1≤p) (F:ℝ→ℝ→ℝ→E) (r R L δ u:ℝ) (b term:Bool):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    let Z:=∫v in (0:ℝ)..1,gradeWeight p R v • interpolateCubeSlopeZ (m^2) m m F u v (1/2)
    let V:=∫v in (0:ℝ)..1,gradeWeight p R v • U p F u v
    let Q:=interpolateCube (m^2) m m F u
    ∑j,rate p r R L δ u b term j • T j=
      if b then δ • (Q 0 (1/2)-Q 1 (1/2))
      else (if term then 0 else r • V)-(δ/(R^2/L)) • Z:=by
  intro m T Z V Q
  cases b
  · cases term
    · simp only [rate,Bool.false_eq_true,ite_false,sub_smul,mul_smul,Finset.sum_sub_distrib,←Finset.smul_sum]
      rw [uslope p hp F R u,zslope p F R u]
    · simp only [rate,Bool.false_eq_true,ite_true,ite_false,zero_sub,neg_smul,mul_smul,Finset.sum_neg_distrib,
        ←Finset.smul_sum]
      rw [zslope p F R u]
  · simp only [rate,ite_true,mul_smul,←Finset.smul_sum]
    rw [gdiff p F u]
end
end ColdStartV13.VisitGaussianOffTreeClockRenderer

#print axioms ColdStartV13.VisitGaussianOffTreeClockRenderer.clock_deriv
#print axioms ColdStartV13.VisitGaussianOffTreeClockRenderer.four
