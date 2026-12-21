import ColdStartV13.V0903OUFibre
import ColdStartV13.V0903RetainedHeat

namespace ColdStartV13.V0903RetainedOU
open Real MeasureTheory ProbabilityTheory InformationTheory Filter Set
open ColdStartV13.HeatTail (heatLaw)
open ColdStartV13.HeatEndpoint (relativeFisher isProbabilityMeasure_heatLaw)
open ColdStartV13.HeatConditionalDissipation (heatJoint)
open ColdStartV13.V0903OUFibre (observe variance law rel)
open ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory Topology
noncomputable section
variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def observed (μ : Measure S) (κ : Kernel S E) (b : ℝ) : Measure (S×E) :=
  ((μ ⊗ₘ κ).prod (stdGaussian E)).map
    (fun z : (S×E)×E=>(z.1.1,observe b (z.1.2,z.2)))

private theorem same (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel S E) [IsMarkovKernel κ] {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    klDiv (observed μ κ b) (ν.prod (stdGaussian E)) =
      klDiv (heatJoint μ κ (variance b)) (ν.prod (heatLaw (stdGaussian E) (variance b))) := by
  let γ := stdGaussian E
  let v := variance b
  let X := heatJoint μ κ v
  let Y := ν.prod (heatLaw γ v)
  let B := Prod.map (id : S→S) (fun x : E=>b • x)
  let C := Prod.map (id : S→S) (fun x : E=>b⁻¹ • x)
  have mB : Measurable B := measurable_id.prodMap (continuous_id.const_smul b).measurable
  have mC : Measurable C := measurable_id.prodMap (continuous_id.const_smul b⁻¹).measurable
  have inv : C ∘ B=id := by
    funext z
    rcases z with ⟨x,y⟩
    change (x,b⁻¹ • (b • y))=(x,y)
    rw [smul_smul,inv_mul_cancel₀ hb.1.ne',one_smul]
  let : IsProbabilityMeasure (heatLaw γ v) := isProbabilityMeasure_heatLaw γ v
  let : IsFiniteMeasure X := inferInstanceAs (IsFiniteMeasure (((μ ⊗ₘ κ).prod γ).map _))
  let : IsFiniteMeasure Y := inferInstanceAs (IsFiniteMeasure (ν.prod (heatLaw γ v)))
  have hγ : (heatLaw γ v).map (fun x=>b • x)=γ :=
    (V0903OUFibre.gain_to_heat γ hb).2.symm.trans (V0903OUFibre.stationary hb)
  have hY : Y.map B=ν.prod γ := by
    rw [show Y.map B=(ν.map id).prod ((heatLaw γ v).map (fun x=>b • x)) from
      (Measure.map_prod_map ν (heatLaw γ v) measurable_id (continuous_id.const_smul b).measurable).symm,
      Measure.map_id,hγ]
  have hv : 0<v := (V0903OUFibre.gain_to_heat γ hb).1
  have he : b*sqrt v=sqrt (1-b^2) := by
    have h : b^2≤1 := by nlinarith [mul_pos (sub_pos.mpr hb.2) (show 0<1+b by linarith [hb.1])]
    apply (sq_eq_sq₀ (mul_nonneg hb.1.le (sqrt_nonneg _)) (sqrt_nonneg _)).mp
    rw [mul_pow,sq_sqrt hv.le,sq_sqrt (sub_nonneg.mpr h)]
    dsimp only [v,V0903OUFibre.variance]
    field_simp [hb.1.ne']
  have hX : X.map B=observed μ κ b := by
    dsimp only [X,heatJoint,observed]
    rw [Measure.map_map mB (by fun_prop)]
    congr 1
    funext z
    change (id z.1.1,b • (z.1.2+sqrt v • z.2))=(z.1.1,b • z.1.2+sqrt (1-b^2) • z.2)
    rw [smul_add,smul_smul,he]; rfl
  have forward := klDiv_map_le X Y mB
  have back := klDiv_map_le (X.map B) (Y.map B) mC
  rw [Measure.map_map mC mB,Measure.map_map mC mB,inv,Measure.map_id,Measure.map_id] at back
  exact hX ▸ hY ▸ forward.antisymm back

/-- Exact retained OU derivative for any original old σ-field disintegrated as
μ ⊗ κ, with the original independent noise. The price is the actual integrated
coordinate-score square under the actual observed law on each fibre. -/
theorem actual (μ ν : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel S E) [IsMarkovKernel κ] (hK : klDiv (μ ⊗ₘ κ) (ν.prod (stdGaussian E))≠⊤)
    {b : ℝ} (hb : b∈Ioo (0:ℝ) 1) :
    let γ := stdGaussian E
    let H := fun t=>klDiv (observed μ κ t) (ν.prod γ)
    let I := fun a=>∫y,‖fderiv ℝ (rel (κ a) b) y‖^2 ∂law (κ a) b
    H b≠⊤ ∧ Integrable I μ ∧ HasDerivAt (fun t=>(H t).toReal)
      (b⁻¹*(∫a,I a ∂μ)) b := by
  intro γ H I
  let v := variance b
  let J := fun a=>relativeFisher (κ a) γ v
  have hv : 0<v := (V0903OUFibre.gain_to_heat γ hb).1
  obtain ⟨hf,hJ,hr⟩ := V0903RetainedHeat.actual μ ν κ hK hv
  have hd : HasDerivAt V0903OUFibre.variance (-2*b⁻¹^3) b := by
    exact (((hasDerivAt_inv hb.1.ne').pow 2).sub_const 1).congr_deriv (by ring)
  let hfun := fun t=>(klDiv (heatJoint μ κ t) (ν.prod (heatLaw γ t))).toReal
  change HasDerivAt hfun (-(∫a,J a ∂μ)/2) v at hr
  have hG : HasDerivAt (hfun ∘ V0903OUFibre.variance) ((-(∫a,J a ∂μ)/2)*(-2*b⁻¹^3)) b := hr.comp b hd
  have hH := hG.congr_of_eventuallyEq (f₁:=fun t=>(H t).toReal)
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hb) (fun t ht=>congrArg ENNReal.toReal (same μ ν κ ht)))
  have hFin : (∫⁻a,klDiv (κ a) γ ∂μ)≠⊤ := by
    have hChain : klDiv (μ ⊗ₘ κ) (ν.prod γ)=klDiv μ ν+∫⁻a,klDiv (κ a) γ ∂μ := by
      rw [←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]; rfl
    exact (ENNReal.add_ne_top.mp (hChain ▸ hK)).2
  have hk := ae_lt_top (Kernel.measurable_klDiv κ (Kernel.const S γ)) hFin
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨u,hu,hExp⟩ := ExponentialSquareMoment.of_gaussian γ
  have ex : Integrable (fun x=>exp (u*‖x-(0:E)‖^2)) γ := by simpa using hExp
  have hEq : I=ᵐ[μ] fun a=>b⁻¹^2*J a := by
    filter_upwards [hk] with a ha
    have h₂ := GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment (κ a) γ ha.ne hu 0 ex
    have h1 := (V0903OUFibre.gain_rate (κ a) h₂ hb).2
    have h2 := (V0903OUFibre.physical_rate (κ a) h₂ hb).2.2.2
    have eq := h1.unique h2
    change b⁻¹^3*(∫x,RelativeDeBruijn.fisherDensity (HeatEquation.density (κ a) v) (HeatEquation.density γ v) x)=b⁻¹*I a at eq
    rw [HeatTail.fisherDensity_integral_eq_heatLaw (κ a) γ hv] at eq
    change b⁻¹^3*J a=b⁻¹*I a at eq
    apply mul_left_cancel₀ (inv_ne_zero hb.1.ne')
    calc
      b⁻¹*I a=b⁻¹^3*J a := eq.symm
      _=_ := by ring
  refine ⟨by rw [show H b=_ from same μ ν κ hb]; exact hf,(hJ.const_mul _).congr hEq.symm,?_⟩
  apply hH.congr_deriv
  rw [integral_congr_ae hEq,integral_const_mul]
  ring

end
end ColdStartV13.V0903RetainedOU
#print axioms ColdStartV13.V0903RetainedOU.actual
