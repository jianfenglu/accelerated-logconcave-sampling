import ColdStartV13.GainAxisSharpGeometry
import ColdStartV13.GainAxisAnisotropicKernel
import ColdStartV13.GainAxisIntegratedHessian
import ColdStartV13.ImplicitRowContinuumScale
import ColdStartV13.RegSpaceHessianGram
import ColdStartV13.RegSpaceVolterraEuclidean

open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet

namespace ColdStartV13.GainAxisActualAnisotropic
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.CumulantMajorant ColdStartV13.V13PosteriorForce
open ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowKernelExact ColdStartV13.ImplicitRowGainKernel ColdStartV13.ImplicitRowPathOrderTerms
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowBlockHessian
open ColdStartV13.ImplicitRowKernelBlocks ColdStartV13.ImplicitRowTaylor
open ColdStartV13.ImplicitRowContinuumScale ColdStartV13.ImplicitRowPhysicalScale
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.ImplicitRowStarCML ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.RegSpaceGainAffineBudget ColdStartV13.RegSpaceJointContinuity
open ColdStartV13.RegSpaceVolterraEuclidean ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpaceHessianGram
open ColdStartV13.GainAxisIntegratedHessian ColdStartV13.GainAxisAnisotropicKernel
open scoped ContDiff NNReal

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)

theorem represented_axis_kernel_eq (r s i t : ℝ) :
    gainKernel (gainWeight r s) (fun j=>theta j s) i t=axisKernel r s i t := by
  let u := projIcc (0:ℝ) 1 zero_le_one i
  by_cases ht : t∈Icc (0:ℝ) (u:ℝ)
  · unfold axisKernel gainKernel prefixWeight
    simp only [Fintype.sum_unique,u,ht,indicator_of_mem,gainWeight,column,ContinuousMap.smul_apply,
      smul_eq_mul,ContinuousMap.coe_mk,theta]
    ring
  · unfold axisKernel gainKernel prefixWeight
    simp only [Fintype.sum_unique,u,ht,not_false_eq_true,indicator_of_notMem,mul_zero]

set_option maxHeartbeats 1700000 in
/-- The actual positive-width single-axis kernel uses the integrated
Hessian of its unaltered physical center path. All normalizations are
conjugacies; the kernel and Hessian basepoint remain unchanged. -/
theorem axis_center_hessian_budget {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8)
    (Y Q : X→C(UnitInterval,V ι)) (hY : ContDiff ℝ ω Y) (hQ : ContDiff ℝ ω Q)
    (hEq : ∀ y,Y y-gainAffinePath r (column s) y=
      gainOperator (gainWeight r s) (fun j=>theta j s) (tangent_integrable s) (Q y))
    (hFQ : ∀ y t,extend (Q y) t=posteriorForce (scaledPotential U a)
      (extend (radius r s) t) (extend (Y y) t))
    (out : Option Unit) (x : X) {k : ℕ} (hk' : 0<k) :
    let h := r*Real.sqrt (1-s^2)
    let H := fun w => ∫ t,observationHessian (scaledPotential U a)
      (extend (radius r s) t) (extend (Y x) t) (WithLp.toLp 2 w)/a ∂pathMeasure
    (a*(r*s)^2)*(16*r)^k*h/h^k ∈ budgetSet (rowTensor
      (fun y t=>includeBlock out (extend (Y y) t))
      (fun y t=>includeBlock out (extend (gainAffinePath r (column s) y) t)) x k)
      (fun _ w=>Real.sqrt (blockReference H w)) := by
  intro h H
  let d := gainAffinePath r (column s) (ι:=ι)
  let b := 2*r
  have hb : 0<b := by dsimp [b]; positivity
  have hh : 0<h := (radius_bounds hr hr1 hs hs1 ⟨0,by norm_num⟩).1
  let T := fun v : X=>x+(h/b) • v
  have hT : ContDiff ℝ ω T := by unfold T; fun_prop
  let Yn := fun v=>h⁻¹ • Y (T v)
  let dn := fun v=>h⁻¹ • d (T v)
  let Qn := fun v=>h⁻¹ • Q (T v)
  let P := gainOperator (E:=V ι) (gainWeight r s) (fun j=>theta j s) (tangent_integrable s)
  let Pl := gainOperator (E:=X) (gainWeight r s) (fun j=>theta j s) (tangent_integrable s)
  let G := fun (t : ℝ) j=>column s j (projIcc (0:ℝ) 1 zero_le_one t)
  let η := fun (t : ℝ) j=>gainAffineCoefficients r (G t) j/b
  let z := fun t=>h⁻¹ • scalarRead (gainAffineCoefficients r (G t)) x
  have hYn : ContDiff ℝ ω Yn := (hY.comp hT).const_smul _
  have hdn : ContDiff ℝ ω dn := (d.contDiff.comp hT).const_smul _
  have hQn : ContDiff ℝ ω Qn := (hQ.comp hT).const_smul _
  have hEqn (y : X) : Yn y-dn y=P (Qn y) := by
    have hE := congrArg (fun v : C(UnitInterval,V ι)=>h⁻¹ • v) (hEq (T y))
    calc
      _ = h⁻¹ • (Y (T y)-d (T y)) := (smul_sub h⁻¹ _ _).symm
      _ = h⁻¹ • P (Q (T y)) := hE
      _ = _ := (P.map_smul h⁻¹ _).symm
  let a₀ : NNReal := ⟨a,ha.le⟩
  let F := scaledPotential U a
  let f := normalizedPathForce U a₀ h (radius r s)
  have hFQn (y : X) (t : ℝ) :
      extend (Qn y) t=f t (extend (Yn y) t) := by
    change h⁻¹ • extend (Q (T y)) t =
      h⁻¹ • posteriorForce F (extend (radius r s) t) (h • (h⁻¹ • extend (Y (T y)) t))
    rw [smul_smul,mul_inv_cancel₀ hh.ne',one_smul,hFQ]
  have hη (t : ℝ) : energy (η t)≤1 :=
    gainAffine_scaled_energy r (G t) hr (columnEnergy_le_one hs hs1 (projIcc (0:ℝ) 1 zero_le_one t))
  have hηC (k : Option Unit) : Continuous (fun t=>η t k) := by
    cases k with
    | none =>
      change Continuous (fun _ : ℝ=>r/b)
      exact continuous_const
    | some u =>
      change Continuous (fun t=>(r * extend (column s u) t)/b)
      exact (continuous_const.mul (extend (column s u)).continuous).div_const b
  have hD (t : ℝ) : scalarRead (ι:=ι) (η t) =
      b⁻¹ • scalarRead (gainAffineCoefficients r (G t)) := by
    ext1 y
    apply PiLp.ext
    intro q
    change scalarRead (η t) y q = (b⁻¹ • scalarRead (gainAffineCoefficients r (G t)) y) q
    rw [PiLp.smul_apply,smul_eq_mul,scalarRead_apply,scalarRead_apply,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [η]
    ring
  have hAff (y : X) (t : ℝ) : extend (d y) t=scalarRead (gainAffineCoefficients r (G t)) y :=
    gainAffinePath_apply r (column s) y (projIcc (0:ℝ) 1 zero_le_one t)
  have hAffn (y : X) (t : ℝ) : extend (dn y) t=affineRead (η t) (z t) y := by
    change h⁻¹ • extend (d (x+(h/b) • y)) t=scalarRead (η t) y+z t
    have he : h⁻¹*(h/b)=b⁻¹ := by field_simp
    rw [hAff,hD,map_add,map_smul]
    dsimp [z,G]
    rw [smul_add,smul_smul,he]
    simp only [smul_apply]
    abel
  let ρ := extend (radius r s)
  let y₀ := extend (Y x)
  have hρ (t : ℝ) : h≤ρ t := (radius_bounds hr hr1 hs hs1 (projIcc (0:ℝ) 1 zero_le_one t)).2.1
  have hρ₀ (t : ℝ) : 0<ρ t := hh.trans_le (hρ t)
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hLF := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip
  have hFC : ContDiff ℝ 1 F := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hpc (t : ℝ) : ContDiff ℝ ω (posteriorForce F (ρ t)) :=
    posteriorForce_contDiff F (show 0<a₀ from ha) hFC hLF hZ (hρ₀ t)
  have hfc (t : ℝ) : ContDiff ℝ ω (f t) := by
    let v : V ι→V ι := fun w=>h•w
    exact (((hpc t).comp (show ContDiff ℝ ω v by unfold v; fun_prop)).const_smul _)
  have hpt (t : ℝ) : h • extend (Yn 0) t=y₀ t := by
    change h • (h⁻¹ • extend (Y (x+(h/b) • (0:X))) t)=_
    rw [smul_zero,add_zero,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  have hf' (t : ℝ) : f t=rescale h⁻¹ h (posteriorForce F (ρ t)) 0 := by
    funext y
    change h⁻¹ • posteriorForce (scaledPotential U (a₀:ℝ)) (ρ t) (h • y) =
      h⁻¹ • posteriorForce (scaledPotential U a) (ρ t) (0+h • y)
    rw [zero_add,show (a₀:ℝ)=a from rfl]
  have hJ (n : ℕ) : Continuous (fun t=>jet (f t) (extend (Yn 0) t) n) := by
    have hC := (posteriorForce_jet_joint_continuousOn F hZ n).comp_continuous
      (ρ.continuous.prodMk y₀.continuous) (fun t=>hρ₀ t)
    simp_rw [hf',jet_rescale _ (hpc _),zero_add,hpt]
    exact hC.const_smul (h⁻¹*h^n)
  let E := fun t w=>observationHessian F (ρ t) (y₀ t) (WithLp.toLp 2 w)/a
  have hG (t : ℝ) : ∃ T : V ι→L[ℝ]V ι,∀ w,gramEnergy T w=E t w :=
    posterior_hessian_gram hk (show 0<a₀ from ha) (hρ₀ t) hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode (y₀ t)
  have hC (w : ℝ→V ι) (hw : Continuous w) : Continuous (fun t=>E t (fun i=>w t i)) :=
    (observationHessian_along_continuous F hZ ρ y₀ w ρ.continuous y₀.continuous hw hρ₀).div_const a
  have hForce (j : ℝ) (n : ℕ) (hn : 0<n) :
      allSplits (coeffTensor (jet (f j) (extend (Yn 0) j) n)) (a*(2:ℝ)^n) ∧
      allTests (coeffTensor (jet (f j) (extend (Yn 0) j) n)) (fun _ w=>Real.sqrt (E j w)) (a*(2:ℝ)^n) := by
    have hp := normalized_posteriorForce_anisotropic_caps hk (show 0<a₀ from ha) hh (hρ j)
      hsc (hU.differentiable one_ne_zero) hLip x₀ hmode (extend (Yn 0) j) hn
    have ht := hp.2
    change allTests _ (fun _ w=>Real.sqrt (observationHessian F (ρ j) (h•extend (Yn 0) j) (WithLp.toLp 2 w)/a)) _ at ht
    rw [hpt] at ht
    exact ⟨hp.1,ht⟩
  have hP (v : C(UnitInterval,V ι)) (i : ℝ) :
      P v (projIcc 0 1 zero_le_one i)=∫ t,axisKernel r s i t • extend v t ∂pathMeasure := by
    simpa only [represented_axis_kernel_eq] using
      gainOperator_kernel (gainWeight r s) (fun j=>theta j s) (tangent_integrable s) v i
  have hPl (v : C(UnitInterval,X)) (i : ℝ) :
      Pl v (projIcc 0 1 zero_le_one i)=∫ t,axisKernel r s i t • extend v t ∂pathMeasure := by
    simpa only [represented_axis_kernel_eq] using
      gainOperator_kernel (gainWeight r s) (fun j=>theta j s) (tangent_integrable s) v i
  have hUnit := axis_anisotropic_lifted_kernel out r s P hP Pl hPl
    f Yn dn Qn hYn hdn hQn hfc hEqn hFQn η z hη hηC hAffn 0 ha.le hSmall hJ E hG hC hForce hk'
  let Yp := fun y t=>includeBlock out (extend (Y y) t)
  let dp := fun y t=>includeBlock out (extend (d y) t)
  have hYp (j : ℝ) : ContDiff ℝ ω (fun y=>Yp y j) :=
    extendFamily_contDiff _ ((mapPath (includeBlock (ι:=ι) out)).contDiff.comp hY) j
  have hdp (j : ℝ) : ContDiff ℝ ω (fun y=>dp y j) :=
    extendFamily_contDiff _ ((mapPath (includeBlock (ι:=ι) out)).contDiff.comp d.contDiff) j
  have heY : (fun y t=>includeBlock out (extend (Yn y) t)) = unitRows Yp x h b := by
    funext y t
    exact (includeBlock out).map_smul _ _
  have hed : (fun y t=>includeBlock out (extend (dn y) t)) = unitRows dp x h b := by
    funext y t
    exact (includeBlock out).map_smul _ _
  rw [heY,hed] at hUnit
  have hh' := physical_continuum_row_budget_of_unit Yp dp x hh hb hYp hdp _ k hUnit
  simpa only [b,show (8:ℝ)*(2*r)=16*r by ring] using hh'

end
end ColdStartV13.GainAxisActualAnisotropic

#print axioms ColdStartV13.GainAxisActualAnisotropic.axis_center_hessian_budget
