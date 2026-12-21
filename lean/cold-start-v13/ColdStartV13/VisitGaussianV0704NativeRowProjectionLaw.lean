import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitSparePhysical
import ColdStartV13.ApproxLMCTransfer
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

namespace ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSpareAttenuation
open ColdStartV13.ComparisonPhysicalDraws
open MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open scoped RealInnerProductSpace

noncomputable section

private theorem read_adjoint {m d : ℕ} (j : Fin m) :
    readBlock (d:=d) j = (lift (d:=d) (basis j)).adjoint := by
  ext z i
  rw [readBlock_apply,basis_adjoint]

private theorem read_lift {m d : ℕ} (e : Fin m→ℝ) (j : Fin m) (p : Space d) :
    readBlock j (lift e p) = e j • p := by
  ext i
  rfl

private theorem read_lift_adjoint {m d : ℕ} (e : Fin m→ℝ) (j : Fin m) (p : Space d) :
    (lift e).adjoint (lift (basis j) p)=e j • p := by
  ext i
  rw [adjoint_apply_coord]
  change (∑ k, e k * lift (basis j) p (k,i))=e j*p i
  simp [lift_apply,basis,mul_ite,ite_mul]

theorem coefficient {m : ℕ} (e : Fin m→ℝ) (he : ∑ k,e k^2=1) (j : Fin m) :
    0≤1-e j^2 ∧ |e j|≤1 := by
  have h := Finset.single_le_sum (f:=fun k=>e k^2) (fun k _=>sq_nonneg (e k))
    (Finset.mem_univ j)
  rw [he] at h
  exact ⟨sub_nonneg.mpr h, abs_le_of_sq_le_sq (by simpa only [one_pow] using h) zero_le_one⟩

/-- Standard marginal of the genuine row before any rank-one replacement. -/
theorem raw_law {m d : ℕ} (j : Fin m) :
    (stdGaussian (ArraySpace m d)).map (readBlock j)=stdGaussian (Space d) := by
  rw [read_adjoint]
  exact projection_stdGaussian _ (lift_isometry _ (basis_unit j))

private theorem char_linear {m d : ℕ} (A : ArraySpace m d→L[ℝ]Space d) (t : Space d) :
    charFun ((stdGaussian (ArraySpace m d)).map A) t =
      charFun (stdGaussian (ArraySpace m d)) (A.adjoint t) := by
  simp only [charFun_apply]
  rw [integral_map A.continuous.aemeasurable (by fun_prop)]
  congr 1
  funext z
  rw [← A.adjoint_inner_right]

/-- Exact rank-one residual law at one physical row; the ambient array
dimension does not enter its covariance. No independence among cached rows
is asserted. -/
theorem residual_law {m d : ℕ} (e : Fin m→ℝ) (he : ∑ k,e k^2=1) (j : Fin m) :
    (stdGaussian (ArraySpace m d)).map ((readBlock (d:=d) j).comp (remainder (lift e))) =
      (stdGaussian (Space d)).map (fun z=>Real.sqrt (1-e j^2) • z) := by
  let J := lift (d:=d) e
  let K := lift (d:=d) (basis j)
  let A := (readBlock (d:=d) j).comp (remainder J)
  let s := Real.sqrt (1-e j^2)
  have hJ := lift_isometry (d:=d) e he
  have hK := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hs : s^2=1-e j^2 := Real.sq_sqrt (coefficient e he j).1
  apply Measure.ext_of_charFun
  funext t
  have hAdj : A.adjoint t = remainder J (K t) := by
    change ((readBlock j).comp (remainder J)).adjoint t=_
    rw [ContinuousLinearMap.adjoint_comp,remainder_selfAdjoint,read_adjoint,
      ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.comp_apply]
  have hNorm : ‖A.adjoint t‖^2=‖s • t‖^2 := by
    rw [hAdj,remainder_normSq J hJ,isometry_normSq K hK]
    have hh : J.adjoint (K t)=e j • t := read_lift_adjoint e j t
    rw [hh,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,hs]
    ring
  change charFun ((stdGaussian (ArraySpace m d)).map A) t =
    charFun ((stdGaussian (Space d)).map (fun z=>s • z)) t
  rw [char_linear,charFun_map_smul,charFun_stdGaussian,charFun_stdGaussian]
  have hC : (↑‖A.adjoint t‖:ℂ)^2=(↑‖s • t‖:ℂ)^2 := by exact_mod_cast hNorm
  rw [hC]

end
end ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy
#print axioms ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.raw_law
#print axioms ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy.residual_law
