import ColdStartV13.VisitWindowLogJet
import ColdStartV13.VisitInitialReferencePDE
namespace ColdStartV13.VisitWindowHeatDiv
open Set Filter MeasureTheory InnerProductSpace
open ColdStartV13.VisitTimeHeatScorePrice ColdStartV13.VisitChartDivergence ColdStartV13.VisitHeatJointLogTransport
open ColdStartV13.HeatEquation ColdStartV13.HeatSpatialJets ColdStartV13.HeatCommutation ColdStartV13.FisherSpatialCalculus
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise
noncomputable section
open scoped Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
set_option maxHeartbeats 650000
theorem heat_diff (P : Measure E) [IsProbabilityMeasure P] {u : ℝ} (hu : 0<u) (x : E) :
    DifferentiableAt ℝ (logHeatRate P u) x := by
  rw [show logHeatRate P u = _ from funext (logHeatRate_eq_moment P hu)]
  have hp : 0 < prefactor E u := by unfold prefactor; positivity
  have hd := (gaussian_density_contDiff_pos P hu).2 x
  have hz : 0 < normalizer P u x := pos_of_mul_pos_right hd hp.le
  have hZ : DifferentiableAt ℝ (normalizer P u) x := by
    have he : normalizer P u=(fun y=> (prefactor E u)⁻¹ * density P u y) := by
      funext y; change _=(prefactor E u)⁻¹*(prefactor E u*normalizer P u y); field_simp [hp.ne']
    rw [he]; exact ((gaussian_density_contDiff_pos P hu).1.differentiable (by norm_num) x).const_mul _
  have hs := (secondIntegral_hasFDerivAt P hu x).differentiableAt
  have hz' : DifferentiableAt ℝ (fun y=>secondIntegral P u y*(normalizer P u y)⁻¹) x := hs.mul ((hasFDerivAt_inv hz.ne').comp x hZ.hasFDerivAt).differentiableAt
  simpa only [div_eq_mul_inv] using (hz'.mul_const ((2*u^2)⁻¹)).sub_const ((Module.finrank ℝ E : ℝ)/(2*u))
theorem heat_D (P : Measure E) [IsProbabilityMeasure P] {u : ℝ} (hu : 0<u) (x : E) :
    fderiv ℝ (logHeatRate P u) x = rate P u x := by
  ext e
  exact (logHeatRate_directional P hu x e).trans (rate_apply P hu x e).symm
theorem div_price (P : Measure E) [IsProbabilityMeasure P] {u : ℝ} (hu : 0<u) (x : E) :
    ‖fderiv ℝ (div (gradient (logDensity P u))) x‖ ≤
    2*‖rate P u x‖ + 2*‖sc P u x‖*‖fderiv ℝ (sc P u) x‖ := by
  let f := logDensity P u
  let Q := (toDual ℝ E).symm
  let B := Q.toContinuousLinearEquiv.toContinuousLinearMap
  let H := fderiv ℝ (sc P u) x
  have he : div (gradient f) = fun y=>2*logHeatRate P u y-sc P u y (Q (sc P u y)) := by
    funext y
    rw [div_gradient (logDensity_contDiff P hu 2),logHeatRate_eq_spatial (stdOrthonormalBasis ℝ E) P hu]
    dsimp only []; rw [grad_self]
    change Δ f y = 2*((Δ f y + sc P u y (Q (sc P u y)))/2)-_
    ring
  have hs : HasFDerivAt (sc P u) H x :=
    ((logDensity_contDiff P hu 2).fderiv_right (m:=1) (by norm_num)).differentiable_one x |>.hasFDerivAt
  have hQ : HasFDerivAt (fun y=>Q (sc P u y)) (B.comp H) x := B.hasFDerivAt.comp x hs
  have hq := hs.clm_apply hQ
  have ht := ((heat_diff P hu x).hasFDerivAt.const_mul 2).sub hq
  rw [he]
  change ‖fderiv ℝ ((fun y=>2*logHeatRate P u y) - (fun y=>sc P u y (Q (sc P u y)))) x‖ ≤ _
  rw [ht.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro e
  change ‖2*fderiv ℝ (logHeatRate P u) x e - (sc P u x (Q (H e)) + H e (Q (sc P u x)))‖ ≤ _
  rw [heat_D P hu x]
  refine (norm_sub_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have he₁ : ‖H e‖ ≤ ‖H‖*‖e‖ := H.le_opNorm e
  have he₂ := (sc P u x).le_opNorm (Q (H e))
  have he₃ := (H e).le_opNorm (Q (sc P u x))
  rw [Q.norm_map] at he₂ he₃
  change _ ≤ (2*‖rate P u x‖+2*‖sc P u x‖*‖H‖)*‖e‖
  calc
    _ ≤ 2*(‖rate P u x‖*‖e‖) + (‖sc P u x‖*(‖H‖*‖e‖)+(‖H‖*‖e‖)*‖sc P u x‖) := by
      exact add_le_add (mul_le_mul_of_nonneg_left ((rate P u x).le_opNorm e) (by norm_num)) (add_le_add
        (he₂.trans (mul_le_mul_of_nonneg_left he₁ (norm_nonneg _))) (he₃.trans (mul_le_mul_of_nonneg_right he₁ (norm_nonneg _))))
    _ = _ := by ring
theorem window (P : Measure E) [IsProbabilityMeasure P] {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ K≥(0:ℝ),∀u∈Icc a b,∀x, ‖fderiv ℝ (div (gradient (logDensity P u))) x‖≤K*(1+‖x‖)^3 := by
  obtain ⟨C,hC,h⟩ := VisitWindowLogJet.window P ha hab
  obtain ⟨M,hM,hm⟩ := VisitTimeHeatScorePrice.window P ha hab
  refine ⟨2*M+2*C*(C+C^2),by positivity,fun u hu x=>?_⟩
  obtain ⟨h₁,h₂⟩ := h u hu x
  refine (div_price P (ha.trans_le hu.1) x).trans ?_
  calc
    _ ≤ 2*(M*(1+‖x‖)^3)+2*(C*(1+‖x‖))*((C+C^2)*(1+‖x‖)^2) := by gcongr; exact hm u hu x
    _ = _ := by ring
end
end ColdStartV13.VisitWindowHeatDiv
#print axioms ColdStartV13.VisitWindowHeatDiv.window
