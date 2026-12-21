import ColdStartV13.TwoNoiseDissipation
import ColdStartV13.PositionFisherRefresh
import ColdStartV13.RelativeScoreFisher

/-! v13's two inequalities in (heat), with actual measures and scores. -/
namespace ColdStartV13.V13HeatRule
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.HeatConditionalDissipation ColdStartV13.TwoNoiseDissipation
open ColdStartV13.OURefreshConditional ColdStartV13.HeatNoiseScore
open ColdStartV13.RetainedHeatNoiseScore ColdStartV13.PositionFisherRefresh ColdStartV13.TwoNoiseScoreLaws
open ColdStartV13.TwoNoiseScoreProjection ColdStartV13.RelativeScoreFisher
open ColdStartV13.HeatTail ColdStartV13.HeatEndpoint ColdStartV13.GibbsCurvature
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "Γ" => stdGaussian E
local notation "Ω₀" => (E×E)×E
local notation "Ω" => Ω₀×E

/-- Final actual weighted relative position-score energy. -/
def afterPositionEnergy (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (v ξ : ℝ) (q : Measure E) : ℝ :=
  let p := (ρ.prod Γ).map (preheatLate ξ)
  let : IsFiniteMeasure p := Measure.isFiniteMeasure_map _ _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ∫ z : Ω, ‖logDensityScore (p.condKernel ((latePhase ξ (earlyPhase v z.1,z.2)).2)) v
    (earlyPhase v z.1).1-logDensityScore q v (earlyPhase v z.1).1‖^2 ∂((ρ.prod Γ).prod Γ)

/-- Intermediate actual position-score energy, in a retained-momentum fibre. -/
def intermediatePositionEnergy (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (v : ℝ) (q : Measure E) : ℝ :=
  let u := ρ.map Prod.swap
  let : IsFiniteMeasure u := Measure.isFiniteMeasure_map _ _
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  ∫ z : Ω, ‖logDensityScore (u.condKernel z.1.1.2) v
    (earlyPhase v z.1).1-logDensityScore q v (earlyPhase v z.1).1‖^2 ∂((ρ.prod Γ).prod Γ)

private theorem intermediateEnergy_normalized (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (q : Measure E) [IsProbabilityMeasure q] {v : ℝ} (hv : 0 < v)
    (hI : Integrable (fun z : Ω => ‖logDensityScore ((ρ.map Prod.swap).condKernel z.1.1.2) v
        (earlyPhase v z.1).1-logDensityScore q v (earlyPhase v z.1).1‖^2) ((ρ.prod Γ).prod Γ)) :
    let u := ρ.map Prod.swap
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    conditionalHeatFisher u.fst u.condKernel q v =
      ENNReal.ofReal ((v/2)*intermediatePositionEnergy ρ v q) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let u := ρ.map Prod.swap
  let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let μ := (ρ.prod Γ).prod Γ
  let η := u.condKernel ×ₖ Kernel.const E Γ
  let f := fun z : E×(E×E) => ‖logDensityScore (u.condKernel z.1) v (heatObservation v z.2) -
    logDensityScore q v (heatObservation v z.2)‖^2
  have hD : u.fst ⊗ₘ u.condKernel = u := u.disintegrate u.condKernel
  have hm : μ.map earlyRetainedRealization = u.fst ⊗ₘ η := by
    have hh := compProd_prod_gaussian u.fst u.condKernel
    rw [hD] at hh
    exact (map_earlyRetainedRealization ρ).trans hh
  have hfM : StronglyMeasurable f := by
    have hY : Measurable (heatObservation (E:=E) v) :=
      (continuous_fst.add (continuous_const.smul continuous_snd)).measurable
    have hZ : Measurable (fun z : E×(E×E) => (z.1,heatObservation v z.2)) :=
      measurable_fst.prodMk (hY.comp measurable_snd)
    have h1 := (measurable_conditional_logScore u.condKernel hv).comp_measurable hZ
    have hZ' : Measurable (fun z : E×(E×E) => ((),heatObservation v z.2)) :=
      measurable_const.prodMk (hY.comp measurable_snd)
    have h2 := (measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable hZ'
    exact (h1.sub h2).norm.pow 2
  have hi : Integrable f (u.fst ⊗ₘ η) := by
    rw [← hm]
    exact (integrable_map_measure hfM.aestronglyMeasurable
      earlyRetainedRealization_measurable.aemeasurable).2 hI
  have h := conditionalHeatFisher_eq_jointEnergy u.fst u.condKernel q hv hi
  change conditionalHeatFisher u.fst u.condKernel q v =
      ENNReal.ofReal ((v/2)*(∫ z, f (earlyRetainedRealization z) ∂μ))
  rw [← integral_map earlyRetainedRealization_measurable.aemeasurable hfM.aestronglyMeasurable,hm]
  exact h

private theorem intermediateEnergy_integrable (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hX : Integrable (Prod.fst : E×E→E) ρ) (q : Measure E) [IsProbabilityMeasure q]
    {v : ℝ} (hv : 0 < v)
    (hL : MemLp (rawRelativeScore v (logDensityScore q v)) 2 (ρ.prod Γ)) :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    Integrable (fun z : Ω => ‖logDensityScore ((ρ.map Prod.swap).condKernel z.1.1.2) v
        (earlyPhase v z.1).1-logDensityScore q v (earlyPhase v z.1).1‖^2) ((ρ.prod Γ).prod Γ) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let μ := (ρ.prod Γ).prod Γ
  let Y := earlyPhase (E:=E) v ∘ (Prod.fst : Ω→Ω₀)
  let s := logDensityScore q v
  let a := fun z : Ω => -(Real.sqrt v)⁻¹ • z.1.2
  let r := fun z : Ω => s (Y z).1
  let g := rawRelativeScore v s ∘ (Prod.fst : Ω→Ω₀)
  have hYc : Continuous Y := by unfold Y earlyPhase; fun_prop
  have hY := hYc.measurable
  have hrM : StronglyMeasurable[(inferInstance : MeasurableSpace (E×E)).comap Y] r := by
    have hs : StronglyMeasurable s :=
      (measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable
        (show Measurable (fun x : E => ((),x)) from measurable_const.prodMk measurable_id)
    exact (hs.comp_measurable measurable_fst).comp_measurable
      (measurable_iff_comap_le.mpr le_rfl :
        @Measurable _ _ ((inferInstance : MeasurableSpace (E×E)).comap Y) _ Y)
  have hAi : Integrable a μ :=
    ((show Integrable (id : E→E) Γ from IsGaussian.integrable_id).smul (-(Real.sqrt v)⁻¹)).comp_snd ρ |>.comp_fst Γ
  have hP : MemLp g 2 μ := hL.comp_fst Γ
  have hRi : Integrable r μ := by
    have h := hAi.sub (hP.integrable (by norm_num))
    convert h using 1
    funext z
    change r z = a z - (a z-r z)
    abel
  have hC := condExp_of_stronglyMeasurable hY.comap_le hrM hRi
  have hE := early_absolute_score ρ hX hv
  have hRel := condExp_sub hAi hRi ((inferInstance : MeasurableSpace (E×E)).comap Y)
  rw [hC] at hRel
  have hM := ColdStartV13.OUProjection.memLp_condExp hY.comap_le hP
  have hME := hM.ae_eq (hRel.trans (hE.sub (ae_eq_refl r)))
  exact hME.integrable_norm_pow (p:=2) (by norm_num)

/-- Source eq:heat, including both normalization inequalities. The
input moments and integrability hypotheses are the actual finite
moments/position-score integrability of the manuscript chain. -/
theorem heat_rule_v13
    (ρ : Measure (E×E)) [IsProbabilityMeasure ρ] (hX : Integrable (Prod.fst : E×E→E) ρ)
    {W : E→ℝ} {h b ell ξ : ℝ} (hb₀ : 0 < b) (hell : 0 ≤ ell) (hb : ell/2 ≤ b) (hξ : 0 ≤ ξ)
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hh : 0 ≤ h) (hsc : StrongConvexOn Set.univ h W)
    (hFin : klDiv (ρ.map Prod.swap) ((Γ).prod (gibbs W)) ≠ ⊤)
    (hL : MemLp (rawRelativeScore (b^2) (logDensityScore (gibbs W) (b^2))) 2 (ρ.prod Γ))
    :
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    let u := ρ.map Prod.swap
    let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    let v := b^2
    let q := gibbs W
    let q' := heatLaw q v
    let κ := u.condKernel
    let τ := positionAfter u.fst κ v
    let σ := phaseAfter u.fst κ v ξ
    let Kmid := klDiv τ (τ.fst.prod Γ)
    let Kout := klDiv σ (τ.fst.prod Γ)
    let Imid := intermediatePositionEnergy ρ v q
    let Iout := afterPositionEnergy ρ v ξ q
    let Aₛ := klDiv u ((Γ).prod q)
    let Hout := klDiv σ (q'.prod Γ)
    let Rout := ENNReal.ofReal (ell^2/128*Iout) + ENNReal.ofReal ξ*Kout
    let D := ENNReal.ofReal (v/2*Imid) + ENNReal.ofReal (ξ/(1+ξ))*Kmid
    Rout ≤ D ∧ Hout+D ≤ Aₛ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let u := ρ.map Prod.swap
  let : IsProbabilityMeasure u := (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
  let v := b^2
  let q := gibbs W
  let : IsProbabilityMeasure q := gibbs_probability hIW
  let κ := u.condKernel
  let τ := positionAfter u.fst κ v
  let σ := phaseAfter u.fst κ v ξ
  have hD : u.fst ⊗ₘ κ = u := u.disintegrate κ
  have hv : 0 < v := sq_pos_of_pos hb₀
  have hs : StronglyMeasurable (logDensityScore q v) :=
    (measurable_conditional_logScore (Kernel.const Unit q) hv).comp_measurable
      (show Measurable (fun x : E => ((),x)) from measurable_const.prodMk measurable_id)
  have hPos : afterPositionEnergy ρ v ξ q ≤ intermediatePositionEnergy ρ v q :=
    position_fisher_refresh_le ρ hX ξ hv hs hL
  have hNon : 0 ≤ intermediatePositionEnergy ρ v q := integral_nonneg (fun _ => sq_nonneg _)
  have hMom : klDiv σ (τ.fst.prod Γ) ≤
      ENNReal.ofReal (1/(1+ξ))*klDiv τ (τ.fst.prod Γ) := by
    have hp := conditional_kl_refresh τ.fst τ.condKernel hξ
    rw [τ.disintegrate τ.condKernel] at hp
    exact hp
  have hNorm := intermediateEnergy_normalized ρ q hv (intermediateEnergy_integrable ρ hX q hv hL)
  have hS : klDiv (u.fst ⊗ₘ κ) ((Γ).prod q) ≠ ⊤ := by rw [hD]; exact hFin
  have hK := two_noise_dissipation u.fst κ hv hW hIW hh hsc hξ hS
  dsimp only at hK ⊢
  rw [hD] at hK
  change conditionalHeatFisher u.fst κ q v = _ at hNorm
  rw [hNorm] at hK
  exact ⟨refresh_regularizer_le hPos hNon hell hb hξ hMom rfl,hK⟩

end
end ColdStartV13.V13HeatRule
