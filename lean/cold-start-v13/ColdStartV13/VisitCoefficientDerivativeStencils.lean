import ColdStartV13.VisitCoefficientNativePortPipeline
import ColdStartV13.VisitGaussianNativeTensorRows
namespace ColdStartV13.VisitCoefficientDerivativeStencils
open Set Filter Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitLocalPositionClockEnergy ColdStartV13.VisitGaussianNativeTensorRows
open ColdStartV13.VisitCoefficientAllClockRows
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem mid (p:ℕ) (hp:1≤p) (F:ℝ→E):
    gridRead (2^p) (fun j=>mode j (1/2)) F=F (1/2) :=by
  change interpolate (2^p) F (1/2)=_
  rw [←mid_node hp,interpolate_at_node (by positivity) (Nat.div_le_self _ 2)]

def U (p:ℕ) (F:ℝ→ℝ→ℝ→E) (u v:ℝ):E:=
  interpolateSlope ((2^p)^2) (fun t=>interpolate (2^p) (fun b=>F t b (1/2)) v) u

theorem uslope (p:ℕ) (hp:1≤p) (F:ℝ→ℝ→ℝ→E) (R u:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,gainTimeStripe p R u j • T j=(∫v in (0:ℝ)..1,gradeWeight p R v • U p F u v):=by
  intro m T
  let a:=fun j=>modeSlope j u
  let b:=moments (gradeWeight p R) 1
  let c:=fun j=>mode j (1/2)
  change ∑j:Cube p,tensor p (readRow (m^2) a) (readRow m b) (readRow m c) j • T j=_
  rw [sample p F a b c]
  simp only [c,mid p hp]
  rw [gridRead_comm (m^2) m a b]
  rw [←VisitGaussianGridIntegral.read m _ _ (grade_cont p R) 1]
  apply intervalIntegral.integral_congr
  intro v _
  apply congrArg (fun y:E=>gradeWeight p R v • y)
  exact gridRead_comm m (m^2) (fun j=>mode j v) a (fun y t=>F t y (1/2))

theorem zslope (p:ℕ) (F:ℝ→ℝ→ℝ→E) (R u:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,angleTimeStripe p R u j • T j=(∫v in (0:ℝ)..1,gradeWeight p R v •
       interpolateCubeSlopeZ (m^2) m m F u v (1/2)):=by
  intro m T
  let a:=fun j=>mode j u
  let b:=moments (gradeWeight p R) 1
  let c:=fun j=>modeSlope j (1/2)
  change ∑j:Cube p,tensor p (readRow (m^2) a) (readRow m b) (readRow m c) j • T j=_
  rw [sample p F a b c,gridRead_comm (m^2) m a b,←VisitGaussianGridIntegral.read m _ _ (grade_cont p R) 1]
  apply intervalIntegral.integral_congr
  intro v _
  apply congrArg (fun y:E=>gradeWeight p R v • y)
  exact (gridRead_comm (m^2) m a (fun j=>mode j v) (fun t y=>gridRead m c (fun z=>F t y z))).symm.trans (permute (m^2) m m a (fun j=>mode j v) c F)

omit [CompleteSpace E] in
theorem gdiff (p:ℕ) (F:ℝ→ℝ→ℝ→E) (u:ℝ):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    ∑j,gRate p u j • T j=
      interpolateCube (m^2) m m F u 0 (1/2)-interpolateCube (m^2) m m F u 1 (1/2):=by
  intro m T
  have e(v:ℝ):∑j:Cube p,tensor p (value (m^2) u) (value m v) (value m (1/2)) j • T j=interpolateCube (m^2) m m F u v (1/2):=by
    exact (VisitGaussianNativeTensorRows.sample p F (fun j=>mode j u) (fun j=>mode j v) (fun j=>mode j (1/2))).trans (permute (m^2) m m _ _ _ F)
  simp only [gRate,sub_smul,Finset.sum_sub_distrib]
  exact congrArg₂ HSub.hSub (e 0) (e 1)

theorem four (p:ℕ) (hp:1≤p) (F:ℝ→ℝ→ℝ→E) (q L r u:ℝ) (b term:Bool):
    let m:ℕ:=2^p
    let T:=fun j:Cube p=>F (node (m^2) j.1) (node m j.2.1) (node m j.2.2)
    let Z:=∫v in (0:ℝ)..1,gradeWeight p (q^2) v • interpolateCubeSlopeZ (m^2) m m F u v (1/2)
    let V:=∫v in (0:ℝ)..1,gradeWeight p (q^2) v • U p F u v
    let Q:=interpolateCube (m^2) m m F u
    ∑j,coeff p q L r u true b term j • T j=
      (if b then (1/2:ℝ) • (Q 0 (1/2)-Q 1 (1/2))
       else (if term then 0 else r • V)-((1/2:ℝ)/((q^2)^2/L)) • Z):=by
  intro m T Z V Q
  cases b
  · cases term
    · simp only [coeff,ite_true,Bool.false_eq_true,ite_false,wClockRate,sub_smul,mul_smul,Finset.sum_sub_distrib,←Finset.smul_sum]
      rw [uslope p hp F (q^2) u,zslope p F (q^2) u]
    · simp only [coeff,ite_true,Bool.false_eq_true,ite_false,wClockRate,zero_sub,neg_smul,mul_smul,Finset.sum_neg_distrib,←Finset.smul_sum]
      rw [zslope p F (q^2) u]
  · simp only [coeff,ite_true,mul_smul,←Finset.smul_sum]
    rw [gdiff p F u]
end
end ColdStartV13.VisitCoefficientDerivativeStencils
#print axioms ColdStartV13.VisitCoefficientDerivativeStencils.four

