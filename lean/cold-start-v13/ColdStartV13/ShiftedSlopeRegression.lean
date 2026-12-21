import ColdStartV13.ActualShiftedCurrent
import Mathlib.MeasureTheory.Integral.Prod

/-! For a fresh Gaussian observation, the displacement cannot see
the momentum defect except through its conditional mean given X.
This is an identity for the actual probability law; it draws no
extra independence beyond the fresh Gaussian in the source. -/
namespace ColdStartV13.ShiftedSlopeRegression
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.PastShiftedPlane ColdStartV13.ActualMeanSlope ColdStartV13.HeatTail
open ColdStartV13.GaussianPosterior ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableTree ColdStartV13.RandomLengthDisintegration
open ColdStartV13.ActualShiftedCurrent ColdStartV13.GibbsCurvature ColdStartV13.HeatPosteriorUpper
open ColdStartV13.HeatEquation ColdStartV13.EntropyJacobian ColdStartV13.SourceShiftedPlane
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra
open private ColdStartV13.KineticRefreshCurrent.inner_integrable from ColdStartV13.KineticRefreshCurrent
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_conditional_slope (ρ : Measure (E×E)) [IsFiniteMeasure ρ]
    (hs : Integrable (Prod.snd : E×E→E) ρ) (a : E→E)
    (ha : Integrable (fun z : E×E => inner ℝ (z.2) (a z.1)) ρ) :
    (∫ z, inner ℝ (z.2) (a z.1) ∂ρ) =
      ∫ x, inner ℝ (∫ e, e ∂ρ.condKernel x) (a x) ∂ρ.fst := by
  rw [← Measure.integral_condKernel ha]
  apply integral_congr_ae
  filter_upwards [hs.condKernel_ae] with x hx
  calc
    (∫ e, inner ℝ e (a x) ∂ρ.condKernel x) =
        ∫ e, inner ℝ (a x) e ∂ρ.condKernel x :=
      integral_congr_ae (Eventually.of_forall fun e => real_inner_comm _ _)
    _ = inner ℝ (a x) (∫ e, e ∂ρ.condKernel x) := integral_inner (𝕜:=ℝ) hx (a x)
    _ = _ := real_inner_comm _ _

theorem slope_observation_map (ρ : Measure (E×E)) [IsFiniteMeasure ρ]
    (v : ℝ) :
    (ρ.prod (stdGaussian E)).map (fun z : (E×E)×E => z.1.1+Real.sqrt v • z.2) =
      heatLaw ρ.fst v := by
  unfold heatLaw Measure.fst
  rw [← Measure.map_id (μ:=stdGaussian E),
    Measure.map_prod_map ρ (stdGaussian E) measurable_fst measurable_id,
    Measure.map_map (by fun_prop) (measurable_fst.prodMap measurable_id)]
  simp only [Measure.map_id]
  rfl

/-- Direct tower identity under independent Gaussian endpoint noise.
The only input about the displacement is its second moment under the
observed law, including for a Wasserstein-optimal displacement. -/
theorem fresh_gaussian_conditional_slope (ρ : Measure (E×E)) [IsProbabilityMeasure ρ]
    (hs : MemLp (Prod.snd : E×E→E) 2 ρ) (v : ℝ) {dB : E→E}
    (hd : MemLp dB 2 (heatLaw ρ.fst v))
    (hg : MemLp (fun x => ∫ e, e ∂ρ.condKernel x) 2 ρ.fst) :
    (∫ z : (E×E)×E, inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2))
      ∂(ρ.prod (stdGaussian E))) =
      ∫ z : E×E, inner ℝ (∫ e, e ∂ρ.condKernel z.2) (dB z.1)
       ∂(positionJoint ρ.fst v) := by
  let γ := stdGaussian E
  let φ := fun z : (E×E)×E => z.1.1+Real.sqrt v • z.2
  let ψ := fun z : E×E => z.1+Real.sqrt v • z.2
  let G := fun x => ∫ e, e ∂ρ.condKernel x
  have hφ : Measurable φ := by unfold φ; fun_prop
  have hψ : Measurable ψ := by unfold ψ; fun_prop
  have hd₁ : MemLp (dB ∘ φ) 2 (ρ.prod γ) := by
    have hD : MemLp dB 2 ((ρ.prod γ).map φ) := by
      change MemLp dB 2 ((ρ.prod (stdGaussian E)).map (fun z : (E×E)×E => z.1.1+Real.sqrt v • z.2))
      rw [slope_observation_map ρ v]
      exact hd
    exact hD.comp_of_map hφ.aemeasurable
  have hd₂ : MemLp (dB ∘ ψ) 2 (ρ.fst.prod γ) := hd.comp_of_map hψ.aemeasurable
  have h₁ : Integrable (fun z : (E×E)×E => inner ℝ z.1.2 (dB (φ z))) (ρ.prod γ) :=
    ColdStartV13.KineticRefreshCurrent.inner_integrable _ (hs.comp_fst γ) hd₁
  have h₂ : Integrable (fun z : E×E => inner ℝ (G z.1) (dB (ψ z))) (ρ.fst.prod γ) :=
    ColdStartV13.KineticRefreshCurrent.inner_integrable _ (hg.comp_fst γ) hd₂
  have hs₁ : Integrable (Prod.snd : E×E→E) ρ := hs.integrable (by norm_num)
  have myMap : Measurable (fun z : E×E => (ψ z,z.1)) := hψ.prodMk measurable_fst
  have hmap : (ρ.fst.prod γ).map (fun z : E×E => (ψ z,z.1)) = positionJoint ρ.fst v := rfl
  have hmapI : Integrable (fun z : E×E => inner ℝ (G z.2) (dB z.1))
      ((ρ.fst.prod γ).map (fun z : E×E => (ψ z,z.1))) := by
    rw [hmap]
    have hf : MemLp (G ∘ Prod.snd) 2 (positionJoint ρ.fst v) :=
      (show MemLp G 2 ((positionJoint ρ.fst v).map Prod.snd) by
        change MemLp G 2 (positionJoint ρ.fst v).snd
        rw [ShiftedPlaneCurrent.positionJoint_snd]; exact hg).comp_of_map measurable_snd.aemeasurable
    have hw : MemLp (dB ∘ Prod.fst) 2 (positionJoint ρ.fst v) :=
      (show MemLp dB 2 ((positionJoint ρ.fst v).map Prod.fst) by
        change MemLp dB 2 (positionJoint ρ.fst v).fst
        rw [positionJoint_fst]; exact hd).comp_of_map measurable_fst.aemeasurable
    exact ColdStartV13.KineticRefreshCurrent.inner_integrable _ hf hw
  change (∫ z : (E×E)×E, inner ℝ z.1.2 (dB (φ z)) ∂(ρ.prod γ)) = _
  rw [← hmap,integral_map myMap.aemeasurable hmapI.aestronglyMeasurable]
  change _ = ∫ z : E×E, inner ℝ (G z.1) (dB (ψ z)) ∂(ρ.fst.prod γ)
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  apply integral_congr_ae
  filter_upwards [h₁.prod_left_ae] with g hg'
  exact inner_conditional_slope ρ hs₁ (fun x => dB (x+Real.sqrt v • g)) hg'

variable {p d : ℕ} {q L : ℝ}

theorem actual_fresh_gaussian_slope (F : Frame p q L (Space d)) (depth : ℕ)
    (ξ : ℝ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    (v : ℝ) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw (pastPosition F depth ξ j (pastLengths j history)) v)) :
    let μ := pastPosition F depth ξ j (pastLengths j history)
    let ρ := slopeJoint F depth ξ history j
    (∫ z : (Space d×Space d)×Space d,
      inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2)) ∂(ρ.prod (stdGaussian (Space d)))) =
      ∫ z, inner ℝ (meanSlope F depth ξ history j z.2) (dB z.1) ∂(positionJoint μ v) := by
  intro μ ρ
  have hfst : ρ.fst = μ := slopeJoint_fst F depth ξ history j
  have hMp : MemLp (id : Space d×Space d→Space d×Space d) 2 ρ :=
    hasMoment_memLp_two ρ (slopeJoint_hasMoment F depth ξ history j)
  have hm : MemLp (Prod.snd : Space d×Space d→Space d) 2 ρ := by
    apply hMp.norm.mono' continuous_snd.aestronglyMeasurable
    exact Eventually.of_forall fun z => le_max_right _ _
  have hd : MemLp dB 2 (heatLaw ρ.fst v) := by rw [hfst]; exact hdB
  have hg : MemLp (fun x => ∫ e, e ∂ρ.condKernel x) 2 ρ.fst := by
    rw [hfst]; exact meanSlope_memLp F depth ξ history j
  have he := fresh_gaussian_conditional_slope ρ hm v hd hg
  rw [hfst] at he
  exact he

/-- Combined source inequality with the physical momentum-defect
rather than its conditional expectation on the right. The marginal
position Fisher is explicit; replacing it by the joint position
Fisher is a separate projection result. -/
theorem actual_shifted_current_defect (F : Frame p q L (Space d)) (depth : ℕ)
    {ξ : ℝ} (hξ : 0 < ξ) (j : ℕ) (history : ℕ→ℝ×ℝ)
    {V : Space d→ℝ} (hV : ContDiff ℝ 1 V)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {m : ℝ} {C : NNReal} (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith C (fderiv ℝ V)) {v : ℝ} (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {dB : Space d→Space d}
    (hdB : MemLp dB 2 (heatLaw (pastPosition F depth ξ j (pastLengths j history)) v)) :
    let μ := pastPosition F depth ξ j (pastLengths j history)
    let ρ := slopeJoint F depth ξ history j
    let G := meanSlope F depth ξ history j
    ∃ U : Space d→ℝ, ContDiff ℝ 1 U ∧
      Integrable (fun x => Real.exp (-U x)) volume ∧ gibbs U = μ ∧
      DensityTail (normalizedDensity U) ∧
      klDiv μ (gibbs V) ≠ ⊤ ∧ gibbsFisher U V μ ≠ ⊤ ∧
      (klDiv μ (gibbs V)).toReal -
          (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
          v*(gibbsFisher U V μ).toReal ≤
        (∫ y, Real.log (density μ v y/density (gibbs V) v (y-dB y)) ∂(heatLaw μ v)) +
          ∫ z : (Space d×Space d)×Space d,
            inner ℝ z.1.2 (dB (z.1.1+Real.sqrt v • z.2)) ∂(ρ.prod (stdGaussian (Space d))) := by
  intro μ ρ G
  rw [actual_fresh_gaussian_slope F depth ξ j history v hdB]
  exact actual_shifted_current F depth hξ j history hV hIV hm hSC hLip hv hwindow hdB

end
end ColdStartV13.ShiftedSlopeRegression
