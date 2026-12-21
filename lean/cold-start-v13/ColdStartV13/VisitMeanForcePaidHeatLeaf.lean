import ColdStartV13.VisitMeanForceHeatCoupling

namespace ColdStartV13.VisitMeanForceHeatMoment
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatFlowVelocity ColdStartV13.GibbsCurvature
open ColdStartV13.PosteriorFisherEnvelope ColdStartV13.ActualGaussianSubgradient
open ColdStartV13.ShiftedPosteriorEntropy ColdStartV13.VisitMeanForceHeatReference
open ColdStartV13.VisitMeanForceHeatCoupling
open scoped ENNReal
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- Same physical transport cost already ensures the live force is in L².
No separate conditional force integrability assumption is needed once
the reference posterior marginal and the literal RMS cost are available. -/
theorem live_force {μ : Measure Ω} [IsProbabilityMeasure μ] (ρ : Measure E) [IsProbabilityMeasure ρ]
    {s v ξ : ℝ} (hs : 0<s) (hv : 0<v) (hξ : 0<ξ)
    (z : E) (X Y : Ω→E) (hX : Measurable X) (hY : Measurable Y)
    {m : ℝ} {L : NNReal} (hm : 0<m)
    (hSC : StrongConvexOn (univ : Set E) m (heatPotential ρ s))
    (hLip : LipschitzWith L (fderiv ℝ (heatPotential ρ s)))
    (hLaw : μ.map X=posterior (heatLaw ρ s) v z)
    (hCost : MemLp (fun ω=>ξ • Y ω+gradient (heatPotential ρ s) (Y ω)-
      ξ • X ω-gradient (heatPotential ρ s) (X ω)) 2 μ) :
    MemLp (fun ω=>gradient (heatPotential ρ s) (Y ω)) 2 μ := by
  let V := heatPotential ρ s
  let G := fun ω=>gradient V (Y ω)
  let H := fun ω=>gradient V (X ω)
  let C := fun ω=>ξ • Y ω+G ω-ξ • X ω-H ω
  have hvC : ContDiff ℝ 1 V := by
    have hd := gaussian_density_contDiff_pos ρ hs
    exact ((hd.1.log (fun x=>(hd.2 x).ne')).neg).of_le (by norm_num)
  have hVI : Integrable (fun x=>Real.exp (-V x)) (volume : Measure E) := by
    rw [show (fun x=>Real.exp (-V x))=density ρ s from funext (fun x=>by
      change Real.exp (-(-Real.log (density ρ s x)))=density ρ s x
      rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos ρ hs).2 x)])]
    exact density_integrable_volume ρ hs
  have hXL : μ.map X=gibbs (basePosterior V v z) := by
    rw [hLaw,←gibbs_heat ρ hs,actual_base_posterior hVI hv]
  have hX₂ : MemLp X 2 μ := by
    have hh : MemLp (id : E→E) 2 (μ.map X) := hXL.symm ▸ base_posterior_position_memLp hVI hv z
    exact hh.comp_of_map hX.aemeasurable
  have hGrad : LipschitzWith L (gradient V) := by
    have hh : gradient V = (toDual ℝ E).symm ∘ fderiv ℝ V := rfl
    rw [hh]
    simpa only [one_mul] using ((toDual ℝ E).symm.isometry.lipschitzWith.comp hLip)
  let F := fun x=>gradient V x-gradient V 0
  have hF : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun x y=>?_
    simpa only [F,dist_eq_norm,sub_sub_sub_cancel_right] using hGrad.dist_le_mul x y
  have hH : MemLp H 2 μ := by
    have hm := hF.comp_memLp (by simp [F]) hX₂
    have hc : MemLp (fun _ : Ω=>gradient V 0) 2 μ := memLp_const _
    refine MemLp.ae_eq (ae_of_all _ (fun ω=>?_)) (hm.add hc)
    change (gradient V (X ω)-gradient V 0)+gradient V 0=H ω
    exact sub_add_cancel _ _
  have hGM : Measurable G := hGrad.continuous.measurable.comp hY
  have hHM : Measurable H := hGrad.continuous.measurable.comp hX
  have hCN : Integrable (fun ω=>‖C ω‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hCost.aestronglyMeasurable).mp hCost
  have hNC (ω : Ω) : ‖G ω-H ω‖^2≤‖C ω‖^2 := by
    have hconv : ConvexOn ℝ (univ : Set E) V := (hSC.strictConvexOn hm).convexOn
    have hS (y x : E) := support hvC.differentiable_one hconv y x
    have h₁ := hS (X ω) (Y ω)
    have h₂ := hS (Y ω) (X ω)
    change V (X ω) + inner ℝ (H ω) (Y ω-X ω) ≤ V (Y ω) at h₁
    change V (Y ω) + inner ℝ (G ω) (X ω-Y ω) ≤ V (X ω) at h₂
    rw [←neg_sub (Y ω) (X ω),inner_neg_right] at h₂
    have hMon : 0 ≤ inner ℝ (G ω-H ω) (Y ω-X ω) := by
      rw [inner_sub_left]
      linarith only [h₁,h₂]
    have hMon' : 0 ≤ inner ℝ (Y ω-X ω) (G ω-H ω) := by
      rw [show inner ℝ (Y ω-X ω) (G ω-H ω)=inner ℝ (G ω-H ω) (Y ω-X ω) from real_inner_comm _ _]
      exact hMon
    rw [show C ω=ξ • (Y ω-X ω)+(G ω-H ω) by dsimp [C]; rw [smul_sub]; abel,
      norm_add_sq_real,real_inner_smul_left]
    nlinarith only [sq_nonneg ‖ξ • (Y ω-X ω)‖,mul_nonneg hξ.le hMon']
  have hD : MemLp (fun ω=>G ω-H ω) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hGM.sub hHM).aestronglyMeasurable).mpr
    refine hCN.mono' ((hGM.sub hHM).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ (fun ω=>?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hNC ω
  refine MemLp.ae_eq (ae_of_all _ (fun ω=>?_)) (hD.add hH)
  change (G ω-H ω)+H ω=G ω
  exact sub_add_cancel _ _

#print axioms live_force
end
end ColdStartV13.VisitMeanForceHeatMoment

namespace ColdStartV13.VisitMeanForcePaidHeatLeaf
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity ColdStartV13.HeatTail
open ColdStartV13.ScoreAlgebra ColdStartV13.VisitMeanForceHeatCoupling
open scoped ENNReal
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- A positive paid force coupling at one actual observed position and
length suffices for the heat gap itself. An infinite positive bill is
handled as a true extended-value bound, not by replacing the conditional
law or selecting a different measurable optimal coupling. -/
theorem actual {μ : Measure Ω} [IsProbabilityMeasure μ] (ρ : Measure E) [IsProbabilityMeasure ρ]
    {s v ξ : ℝ} (hs : 0<s) (hv : 0<v) (hξ : 0<ξ) (hwindow : 2*ξ*v≤1)
    (z : E) (X Y : Ω→E) (hX : Measurable X) (hY : Measurable Y)
    {m : ℝ} {L : NNReal} (hm : 0<m)
    (hSC : StrongConvexOn (univ : Set E) m (heatPotential ρ s))
    (hLip : LipschitzWith L (fderiv ℝ (heatPotential ρ s)))
    (hLaw : μ.map X=posterior (heatLaw ρ s) v z)
    (B : ℝ≥0∞) (hB : (∫⁻ω,ENNReal.ofReal (‖ξ • Y ω+gradient (heatPotential ρ s) (Y ω)-
      ξ • X ω-gradient (heatPotential ρ s) (X ω)‖^2) ∂μ)≤B) :
    let J := heatPotential ρ (s+v)
    let q := ∫ω,gradient (heatPotential ρ s) (Y ω) ∂μ
    ENNReal.ofReal (ξ*forceGap J z (gradient J z) q ξ)≤B := by
  intro J q
  by_cases hTop : B=⊤
  · simp [hTop]
  let V := heatPotential ρ s
  let C := fun ω=>ξ • Y ω+gradient V (Y ω)-ξ • X ω-gradient V (X ω)
  have hGrad : LipschitzWith L (gradient V) := by
    have he : gradient V=(toDual ℝ E).symm ∘ fderiv ℝ V := rfl
    rw [he]
    simpa only [one_mul] using ((toDual ℝ E).symm.isometry.lipschitzWith.comp hLip)
  have hC : Measurable C :=
    (((measurable_const.smul hY).add (hGrad.continuous.measurable.comp hY)).sub
      (measurable_const.smul hX)).sub (hGrad.continuous.measurable.comp hX)
  have hM : AEStronglyMeasurable (fun ω=>‖C ω‖^2) μ :=
    (hC.norm.pow_const 2).aestronglyMeasurable
  have hP : ∀ᵐ ω ∂μ,0≤‖C ω‖^2 := ae_of_all _ (fun _=>sq_nonneg _)
  have hI : Integrable (fun ω=>‖C ω‖^2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hM hP).mp (ne_top_of_le_ne_top hTop hB)
  have hCost : MemLp C 2 μ :=
    (memLp_two_iff_integrable_sq_norm hC.aestronglyMeasurable).mpr hI
  have hQ : Integrable (fun ω=>gradient V (Y ω)) μ :=
    (VisitMeanForceHeatMoment.live_force ρ hs hv hξ z X Y hX hY hm hSC hLip hLaw hCost).integrable
      (by norm_num : (1:ℝ≥0∞)≤2)
  have h := (leaf ρ hs hv hξ hwindow z X Y hX hY hm hSC hLip hLaw hQ hCost).2
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI hP]
  exact hB

#print axioms actual
end
end ColdStartV13.VisitMeanForcePaidHeatLeaf
