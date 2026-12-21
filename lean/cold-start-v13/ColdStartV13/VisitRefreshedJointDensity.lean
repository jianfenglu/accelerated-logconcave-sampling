import ColdStartV13.ComparisonMomentStep
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The real post-refresh phase has a strictly positive C² joint
density. Both source noise scales are used: the position scale b and
the momentum scale √ξ/√(1+ξ). Standardization takes place in an actual
Hilbert product, not in the maximum-norm phase space. -/
namespace ColdStartV13.VisitRefreshedJointDensity
open MeasureTheory ProbabilityTheory ColdStartV13.ComparisonMomentStep
open ColdStartV13.HeatTail ColdStartV13.HeatEquation
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
open scoped ENNReal ContDiff MeasureTheory ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

local notation "H" => WithLp (2:ℝ≥0∞) (E×E)
local notation "V" => (volume : Measure E)
local notation "VV" => (Measure.prod (volume : Measure E) (volume : Measure E))

local instance finiteProductHilbert : FiniteDimensional ℝ H :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toLinearEquiv.finiteDimensional

/-- The two independent physical Gaussian draws realize the standard
Gaussian in the underlying Euclidean product. -/
theorem stdGaussian_prod_toLp :
    ((stdGaussian E).prod (stdGaussian E)).map (WithLp.toLp 2) = stdGaussian H := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  have ht := WithLp.prod_norm_sq_eq_of_L2 t
  have htC : (↑‖t‖ : ℂ)^2 = (↑‖(WithLp.ofLp t).1‖ : ℂ)^2+(↑‖(WithLp.ofLp t).2‖ : ℂ)^2 := by
    exact_mod_cast ht
  rw [htC]
  ring

def momentumRefreshScale (ξ : ℝ) : ℝ :=
  (Real.sqrt (1+ξ))⁻¹ * Real.sqrt ξ

theorem momentumRefreshScale_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < momentumRefreshScale ξ := by
  unfold momentumRefreshScale
  positivity

theorem momentumRefreshScale_sq {ξ : ℝ} (hξ : 0 < ξ) :
    momentumRefreshScale ξ ^ 2 = ξ/(1+ξ) := by
  rw [momentumRefreshScale,mul_pow,inv_pow,Real.sq_sqrt (show 0 ≤ 1+ξ by positivity),
    Real.sq_sqrt hξ.le,div_eq_mul_inv,mul_comm]

private def phaseScale (b r : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) : H ≃L[ℝ] E×E :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E E).trans
    ((ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=E) (Units.mk0 b hb)).prodCongr
      (ContinuousLinearEquiv.smulLeft (R₁:=ℝ) (M₁:=E) (Units.mk0 r hr)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem phaseScale_apply (b r : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (z : H) :
    phaseScale b r hb hr z = (b • (WithLp.ofLp z).1,r • (WithLp.ofLp z).2) := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem phaseScale_symm_apply (b r : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) (z : E×E) :
    (phaseScale b r hb hr).symm z = WithLp.toLp 2 (b⁻¹ • z.1,r⁻¹ • z.2) := rfl

/-- Exact reciprocal Haar volume factor in the original phase coordinates. -/
def phaseInvJac (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (b r : ℝ) : ℝ :=
  (b^Module.finrank ℝ E)⁻¹*(r^Module.finrank ℝ E)⁻¹

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem phaseInvJac_pos {b r : ℝ} (hb : 0 < b) (hr : 0 < r) : 0 < phaseInvJac E b r := by
  unfold phaseInvJac
  positivity

private theorem phaseScale_volume {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (volume : Measure H).map (phaseScale b r hb.ne' hr.ne') =
      ENNReal.ofReal (phaseInvJac E b r) • VV := by
  let B := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let M := Prod.map (fun x : E => b • x) (fun x : E => r • x)
  have hM : Measurable M := (measurable_const_smul b).prodMap (measurable_const_smul r)
  have hB : (volume : Measure H).map B = VV :=
    (WithLp.volume_preserving_ofLp E E).map_eq
  change (volume : Measure H).map (M ∘ B) = _
  rw [← Measure.map_map hM B.continuous.measurable,hB,
    ← Measure.map_prod_map V V (measurable_const_smul b) (measurable_const_smul r),
    Measure.map_addHaar_smul V hb.ne',Measure.map_addHaar_smul V hr.ne',
    abs_of_pos (show 0 < (b^Module.finrank ℝ E)⁻¹ by positivity),
    abs_of_pos (show 0 < (r^Module.finrank ℝ E)⁻¹ by positivity),
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,phaseInvJac,
    ENNReal.ofReal_mul (show 0 ≤ (b^Module.finrank ℝ E)⁻¹ by positivity)]

/-- Deterministic latent state in coordinates where both physical
noise scales are one. In particular the momentum factor is α/r with
α=1/√(1+ξ) and r=√ξ/√(1+ξ). -/
def standardizedLatent (b ξ : ℝ) (z : E×E) : H :=
  WithLp.toLp 2 (b⁻¹ • z.1,
    (momentumRefreshScale ξ)⁻¹ • (Real.sqrt (1+ξ))⁻¹ • z.2)

omit [FiniteDimensional ℝ E] in
private theorem standardizedLatent_measurable (b ξ : ℝ) :
    Measurable (standardizedLatent (E:=E) b ξ) := by unfold standardizedLatent; fun_prop

def standardizedLatentLaw (ρ : Measure (E×E)) (b ξ : ℝ) : Measure H :=
  ρ.map (standardizedLatent b ξ)

instance standardizedLatentLaw_probability (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (b ξ : ℝ) :
    IsProbabilityMeasure (standardizedLatentLaw ρ b ξ) :=
  (Measure.isProbabilityMeasure_map_iff (standardizedLatent_measurable (E:=E) b ξ).aemeasurable).2 inferInstance

set_option maxHeartbeats 700000 in
/-- Isotropic unit heat, followed by the actual diagonal rescaling,
is exactly the joint source law of the algorithm. -/
theorem standardized_heat_maps_to_actual (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    (heatLaw (standardizedLatentLaw ρ b ξ) 1).map
      (phaseScale b (momentumRefreshScale ξ) hb.ne' (momentumRefreshScale_pos hξ).ne') =
    noisyPhase ρ b ξ := by
  let r := momentumRefreshScale ξ
  have hr := momentumRefreshScale_pos hξ
  let B := phaseScale (E:=E) b r hb.ne' hr.ne'
  let N := fun z : H×H => z.1+Real.sqrt (1:ℝ) • z.2
  have hN : Measurable N := by unfold N; fun_prop
  let T := standardizedLatent (E:=E) b ξ
  let I := (WithLp.toLp 2 : E×E → H)
  have hT := standardizedLatent_measurable (E:=E) b ξ
  have hI : Measurable I := by unfold I; fun_prop
  have hProd : Measurable (Prod.map T I) := hT.prodMap hI
  change (( ((ρ.map T).prod (stdGaussian H)).map N).map B) = _
  rw [← stdGaussian_prod_toLp (E:=E),Measure.map_prod_map ρ
    ((stdGaussian E).prod (stdGaussian E)) hT hI,
    Measure.map_map hN hProd,Measure.map_map B.continuous.measurable (hN.comp hProd)]
  have he : (B : H→E×E) ∘ (N ∘ Prod.map T I) = physicalNoises b ξ := by
    funext z
    change B (T z.1 + Real.sqrt (1:ℝ) • I z.2) = physicalNoises b ξ z
    rw [Real.sqrt_one,one_smul,map_add]
    change phaseScale b r hb.ne' hr.ne' (T z.1) +
      phaseScale b r hb.ne' hr.ne' (I z.2) = physicalNoises b ξ z
    rw [phaseScale_apply,phaseScale_apply]
    change (b • (b⁻¹ • z.1.1),r • (r⁻¹ • (Real.sqrt (1+ξ))⁻¹ • z.1.2)) +
      (b • z.2.1,r • z.2.2) =
      (z.1.1+b • z.2.1,(Real.sqrt (1+ξ))⁻¹ • (z.1.2+Real.sqrt ξ • z.2.2))
    rw [Prod.mk_add_mk,smul_smul,smul_smul,smul_add,smul_smul,mul_inv_cancel₀ hb.ne',
      mul_inv_cancel₀ hr.ne',one_smul]
    simp only [one_mul,r,momentumRefreshScale,smul_smul]
  rw [he]
  rfl

/-- A canonical continuous joint density, including the literal original
volume factor rather than an unspecified positive normalization. -/
def jointRefreshedDensity (ρ : Measure (E×E)) (b ξ : ℝ) (z : E×E) : ℝ :=
  let r := momentumRefreshScale ξ
  phaseInvJac E b r * density (standardizedLatentLaw ρ b ξ) 1
    (WithLp.toLp 2 (b⁻¹ • z.1,r⁻¹ • z.2))

set_option maxHeartbeats 900000 in
theorem actual_refreshed_joint_density (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    {b ξ : ℝ} (hb : 0 < b) (hξ : 0 < ξ) :
    ContDiff ℝ 2 (jointRefreshedDensity ρ b ξ) ∧
    (∀ z, 0 < jointRefreshedDensity ρ b ξ z) ∧
    noisyPhase ρ b ξ = (VV).withDensity (fun z => ENNReal.ofReal (jointRefreshedDensity ρ b ξ z)) := by
  let r := momentumRefreshScale ξ
  have hr := momentumRefreshScale_pos hξ
  let T := phaseScale (E:=E) b r hb.ne' hr.ne'
  let A := T.toHomeomorph.toMeasurableEquiv
  let P := standardizedLatentLaw ρ b ξ
  let c := phaseInvJac E b r
  let g := density P 1
  have hc : 0 < c := phaseInvJac_pos hb hr
  obtain ⟨hG,hGpos⟩ := gaussian_density_contDiff_pos P (show (0:ℝ)<1 by norm_num)
  have hf : jointRefreshedDensity ρ b ξ = fun z => c*g (T.symm z) := by
    funext z
    rw [phaseScale_symm_apply]
    rfl
  have hUn : heatLaw P 1 = (volume : Measure H).withDensity (fun y => ENNReal.ofReal (g y)) := by
    exact gaussian_observation_density P (show (0:ℝ)<1 by norm_num)
  refine ⟨?_, ?_,?_⟩
  · rw [hf]
    exact ContDiff.const_smul c (hG.comp T.symm.contDiff)
  · rw [hf]
    exact fun z => mul_pos hc (hGpos _)
  · have hTmap := standardized_heat_maps_to_actual ρ hb hξ
    change (heatLaw P 1).map A = noisyPhase ρ b ξ at hTmap
    have hV : (volume : Measure H).map A = ENNReal.ofReal c • VV :=
      phaseScale_volume hb hr
    have hMeas : Measurable (fun y : E×E => ENNReal.ofReal (g (A.symm y))) :=
      (hG.continuous.measurable.comp A.symm.measurable).ennreal_ofReal
    rw [← hTmap,hUn,measurableEquiv_map_withDensity A _ hG.continuous.measurable.ennreal_ofReal,hV,
      withDensity_smul_measure,← withDensity_smul _ hMeas,hf]
    congr 1
    funext z
    rw [Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul hc.le]
    rfl

end
end ColdStartV13.VisitRefreshedJointDensity

open ColdStartV13.VisitRefreshedJointDensity
#print axioms stdGaussian_prod_toLp
#print axioms momentumRefreshScale_sq
#print axioms standardized_heat_maps_to_actual
#print axioms actual_refreshed_joint_density
