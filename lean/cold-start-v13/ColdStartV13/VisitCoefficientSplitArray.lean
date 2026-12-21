import ColdStartV13.VisitCoefficientExactDisintegration
import ColdStartV13.VisitCoefficientBlockExtraction
/-! Orthogonal split of the literal last spare coordinate and every retained
physical block, with its standard Gaussian product law. -/
namespace ColdStartV13.VisitCoefficientSplitArray
open MeasureTheory ProbabilityTheory Finset Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitFullArraySpareDerivative
open ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d

def keep : Z→L[ℝ]Y := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m×Fin d=>ℝ)).symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.pi (fun j : Fin m×Fin d=>PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin (m+1)×Fin d=>ℝ) (j.1.castSucc,j.2)))

def ins : Y→L[ℝ]Z := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1)×Fin d=>ℝ)).symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.pi (fun j : Fin (m+1)×Fin d=>Fin.lastCases 0
    (fun i : Fin m=>PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin m×Fin d=>ℝ) (i,j.2)) j.1))

def put : X→L[ℝ]Z := includeBlock (Fin.last m)
def spare : Z→L[ℝ]X := projectBlock (Fin.last m)

theorem keep_read (y : Z) (j : Fin m) (i : Fin d) : keep y (j,i)=y (j.castSucc,i) := rfl
theorem ins_read (y : Y) (j : Fin m) (i : Fin d) : ins y (j.castSucc,i)=y (j,i) := by simp [ins]
theorem ins_last (y : Y) (i : Fin d) : ins y (Fin.last m,i)=0 := by simp [ins]
theorem put_cast (y : X) (j : Fin m) (i : Fin d) : put (m:=m) y (j.castSucc,i)=0 := by simp [put]
theorem put_last (y : X) (i : Fin d) : put (m:=m) y (Fin.last m,i)=y i := by simp [put]

theorem ins_adj : (ins (m:=m) (d:=d)).adjoint=keep := by
  ext1 x
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial,
    Fintype.sum_prod_type,Fin.sum_univ_castSucc,ins_read,ins_last,keep_read,mul_zero,sum_const_zero,add_zero]

theorem put_adj : (put (m:=m) (d:=d)).adjoint=spare := by
  ext1 x
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial,
    Fintype.sum_prod_type,Fin.sum_univ_castSucc,put_cast,put_last,mul_zero,sum_const_zero,zero_add]
  rfl

theorem ins_unit : (ins (m:=m) (d:=d)).adjoint.comp ins=ContinuousLinearMap.id ℝ Y := by
  rw [ins_adj];ext y ij;rcases ij with ⟨j,i⟩;exact ins_read _ _ _
theorem put_unit : (put (m:=m) (d:=d)).adjoint.comp put=ContinuousLinearMap.id ℝ X := by
  rw [put_adj];ext y i;exact put_last _ _

theorem erase_last (y : Z) : keep (remainder (put (m:=m) (d:=d)) y)=keep y := by
  ext ij
  rcases ij with ⟨j,i⟩
  change y (j.castSucc,i)-put (put.adjoint y) (j.castSucc,i)=_
  rw [put_cast,sub_zero];rfl

theorem split_std : (stdGaussian Z).map (fun y=>(keep y,spare y))=(stdGaussian Y).prod (stdGaussian X) := by
  have hK : (stdGaussian Z).map keep=stdGaussian Y := ins_adj ▸ projection_stdGaussian _ ins_unit
  have hS : (stdGaussian Z).map spare=stdGaussian X := put_adj ▸ projection_stdGaussian _ put_unit
  have h := (projection_indep_remainder (put (m:=m) (d:=d)) put_unit).comp measurable_id keep.continuous.measurable
  have hkk : (keep (m:=m) (d:=d)) ∘ remainder put = keep := funext erase_last
  simp only [Function.id_comp,put_adj,hkk] at h
  exact (h.symm.map_prod_eq_prod_map_map keep.continuous.aemeasurable spare.continuous.aemeasurable).trans
    (congrArg₂ Measure.prod hK hS)

def coeff (v : Fin m→ℝ) (b r : ℝ) : Fin (m+1)→ℝ := Fin.lastCases r (fun i=>b*v i)
theorem coeff_mass (v : Fin m→ℝ) (hv : (∑ i,v i^2)=1) (b r : ℝ) :
    (∑ i,(coeff v b r i)^2)=b^2+r^2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [coeff,Fin.lastCases_castSucc,Fin.lastCases_last,mul_pow,←mul_sum,hv,mul_one]

theorem exact_read (v : Fin m→ℝ) (β b r : ℝ) (y : Z) :
    normalizedRead β (coeff v b r) y=spareRead b r β ((lift v).adjoint (keep y)) (spare y) := by
  ext i
  simp only [normalizedRead,spareRead,smul_apply,PiLp.smul_apply,smul_eq_mul,PiLp.add_apply,
    adjoint_apply_coord,Fin.sum_univ_castSucc,coeff,Fin.lastCases_castSucc,Fin.lastCases_last,
    keep_read,mul_assoc,←mul_sum]
  rfl
end
end ColdStartV13.VisitCoefficientSplitArray
#print axioms ColdStartV13.VisitCoefficientSplitArray.split_std
#print axioms ColdStartV13.VisitCoefficientSplitArray.exact_read
