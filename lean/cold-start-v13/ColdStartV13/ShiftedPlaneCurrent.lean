import ColdStartV13.PastShiftedPlane
import Mathlib.Probability.Kernel.Disintegration.Integral

/-! Integrate the actual shifted plane at the Gaussian endpoint.
The cross force term, canonical KL and position Fisher are exactly
the quantities entering the discrete-current recurrence. -/
namespace ColdStartV13.ShiftedPlaneCurrent
open MeasureTheory ProbabilityTheory InformationTheory Filter Set InnerProductSpace
open ColdStartV13.PastShiftedPlane ColdStartV13.SourceShiftedPlane
open ColdStartV13.SourcePlaneMomentUse ColdStartV13.SourcePlaneIntegrability
open ColdStartV13.GibbsCurvature ColdStartV13.HeatTail ColdStartV13.HeatPosteriorUpper
open ColdStartV13.HeatEquation ColdStartV13.GaussianPosterior
open ColdStartV13.ShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.EntropyJacobian
open private ColdStartV13.KineticRefreshCurrent.inner_integrable from ColdStartV13.KineticRefreshCurrent
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem positionJoint_snd (p : Measure E) [IsProbabilityMeasure p] (v : ℝ) :
    (positionJoint p v).snd = p := by
  unfold positionJoint observationJoint Measure.snd
  rw [Measure.map_map measurable_snd (by fun_prop)]
  change (p.prod (stdGaussian E)).map Prod.fst = p
  rw [Measure.map_fst_prod,measure_univ,one_smul]

theorem observed_position_memLp (p : Measure E) [IsProbabilityMeasure p]
    (hX : MemLp (id : E→E) 2 p) (v : ℝ) :
    MemLp (id : E→E) 2 (heatLaw p v) := by
  have hG : MemLp (id : E→E) 2 (stdGaussian E) := IsGaussian.memLp_two_id
  have ht : Measurable (fun z : E×E => z.1+Real.sqrt v • z.2) := by fun_prop
  unfold heatLaw
  apply (memLp_map_measure_iff continuous_id.aestronglyMeasurable ht.aemeasurable).2
  exact (hX.comp_fst (stdGaussian E)).add ((hG.comp_snd p).const_smul (Real.sqrt v))

theorem log_density_integrable_on_L2 (p : Measure E) [IsProbabilityMeasure p] {v : ℝ}
    (hv : 0 < v) {μ : Measure E} [IsFiniteMeasure μ] {f : E→E} (hF : MemLp f 2 μ) :
    Integrable (fun x => Real.log (density p v (f x))) μ := by
  obtain ⟨C,hC,hB⟩ := log_density_le_growth p hv (le_refl v)
  have hc : Continuous (fun x : E => Real.log (density p v x)) :=
    (gaussian_density_contDiff_pos p hv).1.continuous.log
      (fun x => ((gaussian_density_contDiff_pos p hv).2 x).ne')
  have hFI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hJ := ((integrable_const (2:ℝ)).add (hFI.const_mul 2)).const_mul C
  refine hJ.mono' (hc.comp_aestronglyMeasurable hF.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  refine (hB v ⟨le_refl _,le_refl _⟩ (f x)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  change (1+‖f x‖)^2 ≤ 2+2*‖f x‖^2
  nlinarith [sq_nonneg (1-‖f x‖)]

/-- Generic integrated form for an actual normalized Gibbs numerator
with the v13 position envelope. The only displacement input is the
ordinary L² shift as a function of the observed position. -/
theorem integrated_shifted_plane {U V : E→ℝ} (hU : ContDiff ℝ 1 U) (hV : ContDiff ℝ 1 V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    (hTail : DensityTail (normalizedDensity U)) {m : ℝ} {L : NNReal}
    (hm : 0 < m) (hSC : StrongConvexOn univ m V)
    (hLip : LipschitzWith L (fderiv ℝ V)) {ξ v : ℝ} (hξ : 0 < ξ) (hv : 0 < v)
    (hwindow : 2*ξ*v ≤ 1) {G w : E→E}
    (hG : MemLp G 2 (gibbs U)) (hW : MemLp w 2 (heatLaw (gibbs U) v)) :
    let μ := gibbs U
    let ν := heatLaw μ v
    let J := positionJoint μ v
    Integrable (fun y => Real.log (density μ v y/density (gibbs V) v (y+w y))) ν ∧
    klDiv μ (gibbs V) ≠ ⊤ ∧
    (klDiv μ (gibbs V)).toReal +
        (∫ z, inner ℝ (G z.2) (w z.1) ∂J) -
        (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
        v*(gibbsFisher U V μ).toReal ≤
      ∫ y, Real.log (density μ v y/density (gibbs V) v (y+w y)) ∂ν := by
  intro μ ν J
  let : IsProbabilityMeasure μ := gibbs_probability hIU
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hIV
  let : IsProbabilityMeasure ν := HeatEndpoint.isProbabilityMeasure_heatLaw μ v
  have hfst : J.fst = ν := positionJoint_fst μ v
  have hsnd : J.snd = μ := positionJoint_snd μ v
  have hmX := gibbs_position_memLp hU.continuous hIU hTail
  have hmY := observed_position_memLp μ hmX v
  have hlog : Integrable (fun y => Real.log (density μ v y/density (gibbs V) v (y+w y))) ν := by
    have h1 := log_density_integrable_on_L2 μ hv hmY
    have hw : MemLp (fun y => y+w y) 2 ν := hmY.add hW
    have h2 := log_density_integrable_on_L2 (gibbs V) hv hw
    refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
    change Real.log (density μ v y) - Real.log (density (gibbs V) v (y+w y)) = _
    exact (Real.log_div ((gaussian_density_contDiff_pos μ hv).2 y).ne'
      ((gaussian_density_contDiff_pos (gibbs V) hv).2 (y+w y)).ne').symm
  have hLR := logRatio_integrable hU hIU hTail hV hLip
  have hLL := hLR.congr (gibbsLogRatio_ae U V hU.continuous hIU hIV).symm
  have hAC : μ ≪ gibbs V :=
    (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hIV)
  have hk := klDiv_ne_top hAC hLL
  have hKL : (klDiv μ (gibbs V)).toReal = ∫ x, gibbsLogRatio U V x ∂μ := by
    rw [toReal_klDiv_of_measure_eq hAC (by simp)]
    exact integral_congr_ae (gibbsLogRatio_ae U V hU.continuous hIU hIV)
  have hgJ : MemLp (G ∘ Prod.snd) 2 J := by
    have h : MemLp G 2 (J.map Prod.snd) := by change MemLp G 2 J.snd; rwa [hsnd]
    exact h.comp_of_map measurable_snd.aemeasurable
  have hwJ : MemLp (w ∘ Prod.fst) 2 J := by
    have h : MemLp w 2 (J.map Prod.fst) := by change MemLp w 2 J.fst; rwa [hfst]
    exact h.comp_of_map measurable_fst.aemeasurable
  have hc : Integrable (fun z => inner ℝ (G z.2) (w z.1)) J :=
    ColdStartV13.KineticRefreshCurrent.inner_integrable _ hgJ hwJ
  have hGap := forceGap_integrable hU hIU hTail hV hm hSC hLip hG ξ
  obtain ⟨hF,hFfin,hFreal⟩ := actual_fisher_finite hU hV hIU hTail hLip
  have hSI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have liftI (f : E→ℝ) (hF : Integrable f μ) : Integrable (fun z : E×E => f z.2) J := by
    have hF' : Integrable f (J.map Prod.snd) := by change Integrable f J.snd; rwa [hsnd]
    exact (integrable_map_measure hF'.aestronglyMeasurable measurable_snd.aemeasurable).1 hF'
  have liftEq (f : E→ℝ) (hF : Integrable f μ) :
      (∫ z : E×E, f z.2 ∂J) = ∫ x, f x ∂μ := by
    have hF' : Integrable f (J.map Prod.snd) := by change Integrable f J.snd; rwa [hsnd]
    rw [← integral_map measurable_snd.aemeasurable hF'.aestronglyMeasurable]
    change (∫ x, f x ∂J.snd) = _
    rw [hsnd]
  let φ := fun z : E×E => conclusionIntegrand U V ξ v z.2 (G z.2) (w z.1)
  have hφ : Integrable φ J :=
    ((liftI _ hLR |>.add hc).sub (liftI _ hGap)).sub ((liftI _ hSI).const_mul v)
  have hφ' : Integrable (fun y => ∫ x, φ (y,x) ∂J.condKernel y) ν := by
    rw [← hfst]
    exact hφ.integral_condKernel
  have heq : (∫ y, ∫ x, φ (y,x) ∂J.condKernel y ∂ν) = ∫ z, φ z ∂J := by
    rw [← hfst]
    exact Measure.integral_condKernel hφ
  have hpay :
      (∫ z, φ z ∂J) = (klDiv μ (gibbs V)).toReal +
        (∫ z, inner ℝ (G z.2) (w z.1) ∂J) -
        (∫ x, forceGap V x (gradient V x) (G x) ξ ∂μ) -
        v*(gibbsFisher U V μ).toReal := by
    let f₁ := fun z : E×E => gibbsLogRatio U V z.2
    let f₂ := fun z : E×E => inner ℝ (G z.2) (w z.1)
    let f₃ := fun z : E×E => forceGap V z.2 (gradient V z.2) (G z.2) ξ
    let f₄ := fun z : E×E => ‖gradient V z.2 - gradient U z.2‖^2
    have h₁ : Integrable f₁ J := liftI _ hLR
    have h₂ : Integrable f₂ J := hc
    have h₃ : Integrable f₃ J := liftI _ hGap
    have h₄ : Integrable f₄ J := liftI _ hSI
    change (∫ z, ((f₁+f₂)-f₃) z - v*f₄ z ∂J) = _
    rw [integral_sub ((h₁.add h₂).sub h₃) (h₄.const_mul v)]
    change (∫ z, (f₁+f₂) z-f₃ z ∂J) - (∫ z, v*f₄ z ∂J) = _
    rw [integral_sub (h₁.add h₂) h₃]
    change (∫ z, f₁ z+f₂ z ∂J) - (∫ z, f₃ z ∂J) - (∫ z, v*f₄ z ∂J) = _
    rw [integral_add h₁ h₂,integral_const_mul]
    simp only [f₁,f₂,f₃,f₄]
    rw [liftEq _ hLR,liftEq _ hGap,liftEq _ hSI,hKL,hFreal]
  refine ⟨hlog,hk,?_⟩
  rw [← hpay,← heq]
  apply integral_mono_ae hφ' hlog
  filter_upwards [canonical_posterior_eq_condKernel μ hv] with y hy
  rw [← hy]
  let Q := posterior μ v y
  let : IsMarkovKernel (posteriorKernel μ (Real.sqrt v)) :=
    posteriorKernel_markov μ (Real.sqrt_pos.mpr hv)
  let : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (posterior μ v y)
    rw [← posteriorKernel_variance μ hv y]
    infer_instance
  have hi : Integrable (fun x => conclusionIntegrand U V ξ v x (G x) (w y)) Q :=
    posterior_integrable_of_prior μ hv y
      (conclusion_integrable_of_slope hU hV hIU hTail hm hSC hLip hG ξ v (w y))
  have hlaw : Q.map id = posterior μ v y := Measure.map_id
  exact shifted_plane_of_source_tails (μ:=Q) hU hV hIU hIV hTail hm hSC hLip
    hv hξ hwindow y (w y) (X:=id) (G:=G) measurable_id hlaw hi

end
end ColdStartV13.ShiftedPlaneCurrent
