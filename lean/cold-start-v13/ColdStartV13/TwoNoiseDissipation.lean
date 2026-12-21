import ColdStartV13.HeatConditionalDissipation
import ColdStartV13.OURefreshConditional
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! The entropy dissipation of both actual independent noises in v13. -/
namespace ColdStartV13.TwoNoiseDissipation
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.HeatConditionalDissipation ColdStartV13.OURefreshConditional
open ColdStartV13.HeatEndpoint ColdStartV13.HeatTail ColdStartV13.GibbsCurvature
open ColdStartV13.TauCetiPort ColdStartV13.OUMarkov ColdStartV13.OUProjection
open scoped ENNReal ProbabilityTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The real momentum refresh coefficient in the manuscript: the usual OU
channel at t=(log(1+ξ))/2 is exactly the displayed normalized update. -/
theorem ouStep_refresh_eq {ξ : ℝ} (hξ : 0 ≤ ξ) (z : E×E) :
    ouStep (Real.log (1+ξ)/2) z = (Real.sqrt (1+ξ))⁻¹ • (z.1 + Real.sqrt ξ • z.2) := by
  let t := Real.log (1+ξ)/2
  have hP : 0 < 1+ξ := by linarith
  have hT : 2*t = Real.log (1+ξ) := by dsimp [t]; ring
  have hE : Real.exp (-(2*t)) = (1+ξ)⁻¹ := by rw [hT,Real.exp_neg,Real.exp_log hP]
  have hC : Real.exp (-t) = (Real.sqrt (1+ξ))⁻¹ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(-t) = -(2*t) by push_cast; ring,
      hE,inv_pow,Real.sq_sqrt hP.le]
  have hR : Real.sqrt (1-Real.exp (-(2*t))) = (Real.sqrt (1+ξ))⁻¹ * Real.sqrt ξ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [hE,Real.sq_sqrt (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))),
      mul_pow,inv_pow,Real.sq_sqrt hP.le,Real.sq_sqrt hξ]
    field_simp
    ring
  rw [ouStep,smul_add,smul_smul,hC,hR]

/-- Intermediate phase-space law, with position first. -/
def positionAfter (μ : Measure E) (κ : Kernel E E) (v : ℝ) : Measure (E×E) :=
  (heatJoint μ κ v).map Prod.swap

instance positionAfter_probability (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (v : ℝ) :
    IsProbabilityMeasure (positionAfter μ κ v) := by
  rw [positionAfter,heatJoint_eq_compProd]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

/-- Output of both independent Gaussian updates. The second is taken over
the genuine disintegration of the intermediate phase-space law. -/
def phaseAfter (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (v ξ : ℝ) : Measure (E×E) :=
  let ρ := positionAfter μ κ v
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  refreshJoint ρ.fst ρ.condKernel (Real.log (1+ξ)/2)

theorem phaseAfter_eq_noise (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E E)
    [IsMarkovKernel κ] (v ξ : ℝ) (hξ : 0 ≤ ξ) :
    phaseAfter μ κ v ξ = ((positionAfter μ κ v).prod (stdGaussian E)).map
      (fun z : (E×E)×E => (z.1.1,(Real.sqrt (1+ξ))⁻¹ • (z.1.2 + Real.sqrt ξ • z.2))) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [phaseAfter,refreshJoint,(positionAfter μ κ v).disintegrate (positionAfter μ κ v).condKernel]
  apply congrArg (fun f : (E×E)×E → E×E => ((positionAfter μ κ v).prod (stdGaussian E)).map f)
  funext z
  rw [ouStep_refresh_eq hξ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem klDiv_map_swap (p q : Measure (E×E)) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    klDiv (p.map Prod.swap) (q.map Prod.swap) = klDiv p q := by
  have h := klDiv_map_le p q measurable_swap
  let : IsFiniteMeasure (p.map Prod.swap) := Measure.isFiniteMeasure_map p Prod.swap
  let : IsFiniteMeasure (q.map Prod.swap) := Measure.isFiniteMeasure_map q Prod.swap
  have h' := klDiv_map_le (p.map Prod.swap) (q.map Prod.swap) measurable_swap
  rw [Measure.map_map measurable_swap measurable_swap,Measure.map_map measurable_swap measurable_swap,
    show (Prod.swap ∘ Prod.swap : E×E → E×E) = id by funext z; cases z; rfl,
    Measure.map_id,Measure.map_id] at h'
  exact le_antisymm h h'

/-- Composition of both actual noise updates. The weighted Fisher term
is v/2 I~, with the true heat-smoothed position law; the conditional
momentum contribution is ξ/(1+ξ) K~ as in the source. -/
theorem two_noise_dissipation [Nontrivial E] (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] {W : E→ℝ} {h v ξ : ℝ}
    (hv : 0 < v) (hW : Continuous W)
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn univ h W) (hξ : 0 ≤ ξ)
    (hFin : klDiv (μ ⊗ₘ κ) ((stdGaussian E).prod (gibbs W)) ≠ ⊤) :
    let q := gibbs W
    let q' := heatLaw q v
    let ρ := positionAfter μ κ v
    let K := klDiv ρ (ρ.fst.prod (stdGaussian E))
    klDiv (phaseAfter μ κ v ξ) (q'.prod (stdGaussian E)) +
      (conditionalHeatFisher μ κ q v + ENNReal.ofReal (ξ/(1+ξ))*K)
      ≤ klDiv (μ ⊗ₘ κ) ((stdGaussian E).prod q) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let q := gibbs W
  let q' := heatLaw q v
  let ρ := positionAfter μ κ v
  let σ := phaseAfter μ κ v ξ
  let K := klDiv ρ (ρ.fst.prod (stdGaussian E))
  let K' := klDiv σ (ρ.fst.prod (stdGaussian E))
  let c := ENNReal.ofReal (1/(1+ξ))
  let d := ENNReal.ofReal (ξ/(1+ξ))
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let : IsProbabilityMeasure q' := isProbabilityMeasure_heatLaw q v
  let : IsProbabilityMeasure (heatJoint μ κ v) := by rw [heatJoint_eq_compProd]; infer_instance
  have hP := conditional_heat_dissipation μ (stdGaussian E) κ hv hW hIW hh hsc hFin
  have hS : klDiv ρ (q'.prod (stdGaussian E)) =
      klDiv (heatJoint μ κ v) ((stdGaussian E).prod q') := by
    dsimp only [ρ,positionAfter]
    rw [← Measure.prod_swap (μ := stdGaussian E) (ν := q')]
    exact klDiv_map_swap _ _
  rw [← hS] at hP
  have hd : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hR : K' ≤ c*K := by
    have hR₀ := conditional_kl_refresh ρ.fst ρ.condKernel hξ
    rw [hd] at hR₀
    exact hR₀
  have hC : c+d = 1 := by
    change ENNReal.ofReal (1/(1+ξ)) + ENNReal.ofReal (ξ/(1+ξ)) = 1
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_div,
      div_self (by positivity),ENNReal.ofReal_one]
  have hK : K'+d*K ≤ K := by
    calc
      _ ≤ c*K+d*K := add_le_add_left hR _
      _ = K := by rw [← add_mul,hC,one_mul]
  have hH : klDiv ρ (q'.prod (stdGaussian E)) = klDiv ρ.fst q'+K := by
    have hx := klDiv_compProd_eq_add ρ.fst q' ρ.condKernel (Kernel.const E (stdGaussian E))
    simpa only [hd,Measure.compProd_const] using hx
  have hH' : klDiv σ (q'.prod (stdGaussian E)) = klDiv ρ.fst q'+K' := by
    have hσ : σ = ρ.fst ⊗ₘ (refreshKernel (Real.log (1+ξ)/2) ∘ₖ ρ.condKernel) :=
      refreshJoint_eq_compProd _ _ _
    have hx := klDiv_compProd_eq_add ρ.fst q'
      (refreshKernel (Real.log (1+ξ)/2) ∘ₖ ρ.condKernel) (Kernel.const E (stdGaussian E))
    simpa only [← hσ,Measure.compProd_const] using hx
  have hRH : klDiv σ (q'.prod (stdGaussian E)) + d*K ≤
      klDiv ρ (q'.prod (stdGaussian E)) := by
    rw [hH,hH',add_assoc]
    exact add_le_add_right hK _
  change klDiv σ (q'.prod (stdGaussian E)) + (conditionalHeatFisher μ κ q v+d*K) ≤ _
  rw [add_comm (conditionalHeatFisher μ κ q v),← add_assoc]
  exact (add_le_add_left hRH _).trans hP

end
end ColdStartV13.TwoNoiseDissipation
