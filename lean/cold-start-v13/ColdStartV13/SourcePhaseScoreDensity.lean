import ColdStartV13.SourcePhaseFisher
import ColdStartV13.KineticEndpointChange
import ColdStartV13.EntropyJacobian
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Canonical density and positional score for the source's retained
heat phase. The Radon–Nikodym version is replaced by a function
differentiable in the position variable, not differentiated directly. -/
namespace ColdStartV13.SourcePhaseScoreDensity
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatNoiseScore
open ColdStartV13.HeatConditionalDissipation ColdStartV13.GibbsCurvature
open ColdStartV13.HeatPosteriorUpper ColdStartV13.EntropyJacobian
open ColdStartV13.SourcePhaseFisher ColdStartV13.SourcePhaseRetained
open scoped ENNReal MeasureTheory ProbabilityTheory
open private ColdStartV13.KineticEndpointChange.joint_density from ColdStartV13.KineticEndpointChange
noncomputable section

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1000000 in
theorem measurable_retained_density (κ : Kernel A E) [IsMarkovKernel κ] {v : ℝ} :
    Measurable (fun z : A×E => density (κ z.1) v z.2) := by
  let η : Kernel (A×E) E := κ.comap (Prod.fst : A×E → A) (measurable_fst (β:=E))
  have hW : Continuous (fun z : E×E => weight v z.1 z.2) := by unfold weight; fun_prop
  have hM : Measurable (fun z : (A×E)×E => weight v z.1.2 z.2) :=
    hW.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hN : StronglyMeasurable (fun z : A×E => normalizer (κ z.1) v z.2) :=
    hM.stronglyMeasurable.integral_kernel_prod_right' (κ:=η)
  exact measurable_const.mul hN.measurable

theorem heatJoint_density_vol (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {v : ℝ} (hv : 0 < v) :
    heatJoint ν κ v = (ν.prod (volume : Measure E)).withDensity
      (fun z : A×E => ENNReal.ofReal (density (κ z.1) v z.2)) := by
  rw [heatJoint_eq_compProd]
  exact ColdStartV13.KineticEndpointChange.joint_density ν (heatKernel v ∘ₖ κ) volume
    ((measurable_retained_density κ).ennreal_ofReal)
    (fun a => by rw [heatKernel_comp_apply,heatLaw_eq_densityLaw (κ a) hv]; rfl)

theorem gradient_fibre_log_ratio (π : Measure E) [IsProbabilityMeasure π] {v : ℝ}
    (hv : 0 < v) {V : E→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) {a : ℝ} (ha : 0 < a) (x : E) :
    gradient (fun y => Real.log (a*density π v y/normalizedDensity V y)) x =
      logDensityScore π v x + gradient V x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hD := gaussian_density_contDiff_pos π hv
  have hDiff := ((hD.1.differentiable (by norm_num) x).hasFDerivAt.log (hD.2 x).ne').differentiableAt
  have he : (fun y => Real.log (a*density π v y/normalizedDensity V y)) =
      fun y => (Real.log (density π v y)+V y)+(Real.log a+Real.log (partition V)) := by
    funext y
    rw [Real.log_div (mul_pos ha (hD.2 y)).ne' (density_positive hV.continuous hIV y).ne',
      Real.log_mul ha.ne' (hD.2 y).ne',log_normalizedDensity hV.continuous hIV]
    ring
  rw [he]
  change (toDual ℝ E).symm (fderiv ℝ
    (fun y => (Real.log (density π v y)+V y)+(Real.log a+Real.log (partition V))) x) = _
  rw [fderiv_add_const]
  have hd : fderiv ℝ (fun y => Real.log (density π v y)+V y) x =
      fderiv ℝ (fun y => Real.log (density π v y)) x + fderiv ℝ V x :=
    fderiv_add hDiff (hV.differentiable_one x)
  rw [hd,map_add]
  rfl

/-- A canonical relative-position score for the actual joint law,
including the unchanged reference momentum law `γ`. -/
theorem retained_phase_log_representative (ν γ : Measure A)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (κ : Kernel A E) [IsMarkovKernel κ] (hν : ν ≪ γ)
    {v : ℝ} (hv : 0 < v) {V : E→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    let J := heatJoint ν κ v
    let Q := γ.prod (gibbs V)
    let R := fun z : A×E => Real.log ((ν.rnDeriv γ z.1).toReal *
      density (κ z.1) v z.2 / normalizedDensity V z.2)
    J ≪ Q ∧ llr J Q =ᵐ[J] R ∧
      ∀ᵐ a ∂ν, ∀ x,
        gradient (fun y => R (a,y)) x = logDensityScore (κ a) v x + gradient V x := by
  intro J Q R
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (γ.prod (gibbs V)))
  let v₀ := (volume : Measure E)
  let base := γ.prod v₀
  let a := fun z : A×E => ν.rnDeriv γ z.1
  let d := fun z : A×E => ENNReal.ofReal (density (κ z.1) v z.2)
  let b := fun z : A×E => ENNReal.ofReal (normalizedDensity V z.2)
  let k := fun z : A×E => a z*d z/b z
  have ha : Measurable a := (Measure.measurable_rnDeriv ν γ).comp measurable_fst
  have hd : Measurable d := (measurable_retained_density κ).ennreal_ofReal
  have hNb : Continuous (normalizedDensity V) := (Real.continuous_exp.comp hV.continuous.neg).div_const _
  have hb : Measurable b := (hNb.measurable.comp measurable_snd).ennreal_ofReal
  have hk : Measurable k := (ha.mul hd).div hb
  have hb₀ (z : A×E) : b z ≠ 0 := (ENNReal.ofReal_pos.mpr (density_positive hV.continuous hIV z.2)).ne'
  have hbFin (z : A×E) : b z ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ : Q = base.withDensity b := by
    unfold Q base b
    rw [gibbs_eq_withDensity,prod_withDensity_right hNb.measurable.ennreal_ofReal]
  have hBase : (ν.prod v₀) = base.withDensity a := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν γ hν]
    exact prod_withDensity_left (Measure.measurable_rnDeriv ν γ)
  have hJ : J = Q.withDensity k := by
    change heatJoint ν κ v = Q.withDensity k
    rw [heatJoint_density_vol ν κ hv,hBase,hQ,← withDensity_mul base ha hd,← withDensity_mul base hb hk]
    congr 1
    ext z
    change a z*d z = b z*(a z*d z/b z)
    rw [mul_comm (b z),ENNReal.div_mul_cancel (hb₀ z) (hbFin z)]
  have hA : J ≪ Q := hJ ▸ withDensity_absolutelyContinuous Q k
  have hK : J.rnDeriv Q =ᵐ[J] k := by
    have he : J.rnDeriv Q =ᵐ[Q] k := by
      rw [hJ]
      exact Measure.rnDeriv_withDensity Q hk
    exact hA.ae_eq he
  refine ⟨hA,?_,?_⟩
  · filter_upwards [hK] with z hz
    unfold llr R
    rw [hz]
    change Real.log (ENNReal.toReal (a z*d z/b z)) = _
    rw [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      ((gaussian_density_contDiff_pos (κ z.1) hv).2 z.2).le]
    rw [ENNReal.toReal_ofReal (density_positive hV.continuous hIV z.2).le]
  · filter_upwards [Measure.rnDeriv_pos hν,hν.ae_le (Measure.rnDeriv_lt_top ν γ)] with x hx hxt y
    exact gradient_fibre_log_ratio (κ x) hv hV hIV (ENNReal.toReal_pos hx.ne' hxt.ne) y

end
end ColdStartV13.SourcePhaseScoreDensity
