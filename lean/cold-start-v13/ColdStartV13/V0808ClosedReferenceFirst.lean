import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedNativeReference
import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitJointPhaseDensityEnvelope
import ColdStartV13.VisitGainScoreEnvelope

/-! First spatial log gradient of the literal closed initial reference.
Only the first score ratio is used; no second-derivative or time price
is claimed by this lemma. -/
namespace ColdStartV13.V0808ClosedReferenceFirst
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.V0808ClosedNativeChart (root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.VisitFamilyPoly
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.FisherHeatPointwise (logDensity logDensity_contDiff)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdDensity_gradient_ratio)
open ColdStartV13.VisitGainScoreEnvelope (logGrad_le)
open ColdStartV13.VisitJointPhaseDensityEnvelope (heat_density_polynomial_spatial_ratios)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace (n+1) d
local notation "S" => X×Y
local notation "I" => Icc (0:ℝ) (1/2)

theorem actual (P : Measure X) [IsProbabilityMeasure P] :
    Family (fun (t : I) (z : S)=>fderiv ℝ (fun w : S=>logRef P (t.val,w)) z) := by
  let v := fun t : I=>1-t.val^2
  have hv (t : I) : v t∈Icc (3/4:ℝ) 1 := by
    obtain ⟨t,h₀,h₁⟩ := t
    constructor <;> dsimp [v] <;>
      nlinarith [sq_nonneg t,mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  have hvP (t : I) : 0<v t := lt_of_lt_of_le (by norm_num) (hv t).1
  let F := ContinuousLinearMap.fst ℝ X Y
  let Z := ContinuousLinearMap.snd ℝ X Y
  let R := root (d:=d) (n:=n)
  let A : I→S→L[ℝ]X := fun t=>F+(t.val • R.adjoint).comp Z
  have hA : Family (fun (t : I) (_ : S)=>A t) := by
    refine Family.param (C:=‖F‖+‖R.adjoint‖*‖Z‖) (by positivity) (fun t=>?_ )
    have ht : ‖t.val‖≤1 := by rw [Real.norm_of_nonneg t.property.1]; linarith [t.property.2]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (opNorm_comp_le _ _).trans ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans_eq
      (one_mul _)) (norm_nonneg _)
  obtain ⟨D,hD,hHeat⟩ := heat_density_polynomial_spatial_ratios P
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3/4:ℝ)≤1)
  let B : I→X→X→L[ℝ]ℝ := fun t x=>fderiv ℝ (logDensity P (v t)) x
  have hB : Family B := by
    refine Family.of_pow D hD.le 1 (fun t x=>?_ )
    obtain ⟨hS,hP⟩ := gaussian_density_contDiff_pos P (hvP t)
    change ‖fderiv ℝ (fun y : X => Real.log (density P (v t) y)) x‖ ≤ D*(1+‖x‖)^1
    simpa only [pow_one] using
      logGrad_le (hS.differentiable (by norm_num)) hP (hHeat (v t) (hv t) x).1
  let G : I→Y→Y→L[ℝ]ℝ := fun _ y=>fderiv ℝ (fun w : Y=>Real.log (stdDensity w)) y
  have hG : Family G := Family.of_pow 1 zero_le_one 1 (fun _ y=>by
    have h := logGrad_le (stdDensity_contDiff.differentiable (by norm_num)) stdDensity_pos
      (stdDensity_gradient_ratio y)
    simpa only [one_mul,pow_one] using (h.trans (le_add_of_nonneg_left zero_le_one)))
  have hAz : Family (fun (t : I) (z : S)=>A t z) := hA.apply Family.id
  have hZz : Family (fun (_ : I) (z : S)=>Z z) := (Family.const Z).apply Family.id
  have hEq (t : I) (z : S) :
      fderiv ℝ (fun w : S=>logRef P (t.val,w)) z =
        (B t (A t z)).comp (A t)+(G t (Z z)).comp Z := by
    have hF : (fun w : S=>logRef P (t.val,w)) =
        (fun w=>logDensity P (v t) (A t w)+Real.log (stdDensity (Z w))) := by
      funext y
      unfold logRef ref logDensity
      exact Real.log_mul ((gaussian_density_contDiff_pos P (hvP t)).2 _).ne'
        (stdDensity_pos _).ne'
    rw [hF]
    have h₁ := (((logDensity_contDiff P (hvP t) 1).differentiable_one (A t z)).hasFDerivAt).comp
      z (A t).hasFDerivAt
    have hGL : Differentiable ℝ (fun w : Y=>Real.log (stdDensity w)) :=
      (stdDensity_contDiff.differentiable (by norm_num)).log (fun w=>(stdDensity_pos w).ne')
    have h₂ := (hGL (Z z)).hasFDerivAt.comp z Z.hasFDerivAt
    exact (h₁.add h₂).fderiv
  simp only [hEq]
  exact ((hB.pull hAz).compCLM hA).add ((hG.pull hZz).compCLM (Family.const Z))

end
end ColdStartV13.V0808ClosedReferenceFirst

#assert_standard_axioms ColdStartV13.V0808ClosedReferenceFirst.actual
#print axioms ColdStartV13.V0808ClosedReferenceFirst.actual
