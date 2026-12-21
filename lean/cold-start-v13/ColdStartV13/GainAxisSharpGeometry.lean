import ColdStartV13.V13GainPhysicalSolution

/-! The exact single active axis, with signed center kernel
−(rs)² u 1_[0,u] and mass (rs)² (not the coarse two-leg bound 3). -/

open Set MeasureTheory Finset
open scoped NNReal
namespace ColdStartV13.GainAxisSharpGeometry

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.RegSpaceGainAffineBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def column (s : ℝ) (_ : Unit) : C(UnitInterval,ℝ) :=
  ⟨fun u => s*(u:ℝ), continuous_const.mul continuous_subtype_val⟩

def theta (_ : Unit) (s : ℝ) (_ : ℝ) : ℝ := s

def radius (r s : ℝ) : C(UnitInterval,ℝ) :=
  ⟨fun u => r*Real.sqrt (1-(s*(u:ℝ))^2),by fun_prop⟩

def gainWeight (r s : ℝ) (j : Unit) : C(UnitInterval,ℝ) := -(r^2) • column s j

theorem tangent_integrable (s : ℝ) (j : Unit) :
    IntegrableOn (theta j s) (Icc 0 1) volume := integrableOn_const (hs:=by simp [Real.volume_Icc])

theorem columnEnergy_le_one {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (u : UnitInterval) :
    energy (fun j => column s j u) ≤ 1 := by
  unfold energy
  simp only [Fintype.sum_unique,column,ContinuousMap.coe_mk]
  have hsu : 0≤s*(u:ℝ) := mul_nonneg hs.le u.2.1
  have hsu1 : s*(u:ℝ)≤1 := (mul_le_of_le_one_right hs.le u.2.2).trans hs1.le
  exact pow_le_one₀ hsu hsu1

theorem radius_bounds {r s : ℝ} (hr : 0 < r) (hr1 : r≤1) (hs : 0<s) (hs1 : s<1)
    (u : UnitInterval) :
    0<r*Real.sqrt (1-s^2) ∧ r*Real.sqrt (1-s^2)≤radius r s u ∧ radius r s u≤1 := by
  have hss : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hs1) (show 0<1+s by linarith)]
  have hsu : 0≤s*(u:ℝ) := mul_nonneg hs.le u.2.1
  have hsule : s*(u:ℝ)≤s := mul_le_of_le_one_right hs.le u.2.2
  have hsq := pow_le_pow_left₀ hsu hsule 2
  refine ⟨mul_pos hr (Real.sqrt_pos.mpr hss),
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hsq _)) hr.le,?_⟩
  have hv : Real.sqrt (1-(s*(u:ℝ))^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  change r*Real.sqrt (1-(s*(u:ℝ))^2)≤1
  exact ((mul_le_mul_of_nonneg_left hv hr.le).trans_eq (mul_one _)).trans hr1

theorem signedMass_le {r s : ℝ} (hs : 0<s) :
    (∑ j, ‖gainWeight r s j‖ * ∫ u in Icc (0:ℝ) 1, |theta j s u|) ≤ (r*s)^2 := by
  have hg : ‖column s ()‖ ≤ s :=
    (ContinuousMap.norm_le _ hs.le).mpr (fun u => by
      change ‖s*(u:ℝ)‖ ≤ s
      rw [Real.norm_of_nonneg (mul_nonneg hs.le u.2.1)]
      exact mul_le_of_le_one_right hs.le u.2.2)
  have hI : ∫ u in Icc (0:ℝ) 1, |theta () s u| = s := by
    rw [show (fun u => |theta () s u|) = (fun _ : ℝ => s) from
      funext (fun _ => abs_of_pos hs),integral_const,Measure.real,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    norm_num
  simp only [Fintype.sum_unique,hI,gainWeight,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sq_nonneg r)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg r)) hs.le).trans_eq ?_
  ring

omit [DecidableEq ι] in
theorem axisOperator_eval {r s : ℝ} (P : C(UnitInterval,V ι)) (u : UnitInterval) :
    gainOperator (gainWeight r s) (fun j => theta j s) (tangent_integrable s) P u =
      (-(r*s)^2*(u:ℝ)) • ∫ v in Icc (0:ℝ) (u:ℝ), extend P v := by
  simp only [gainOperator,Fintype.sum_unique,ContinuousLinearMap.comp_apply,
    pathScalarMul_eval,prefixCLM_apply,gainWeight,column,ContinuousMap.smul_apply,smul_eq_mul,theta,
    ContinuousMap.coe_mk,integral_smul,smul_smul]
  congr 1
  ring

omit [DecidableEq ι] in
theorem axisAffine_eval {r s : ℝ} (y : GainInput (J:=Unit) (ι:=ι)) (u : UnitInterval) :
    gainAffinePath r (column s) y u =
      r • projectBlock none y + (r*s*(u:ℝ)) • projectBlock (some ()) y := by
  apply PiLp.ext
  intro i
  rw [gainAffinePath_apply]
  simp only [scalarRead_apply,Fintype.sum_option,Fintype.sum_unique,
    gainAffineCoefficients,column,ContinuousMap.coe_mk,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
    projectBlock_apply,mul_assoc]

end
end ColdStartV13.GainAxisSharpGeometry
