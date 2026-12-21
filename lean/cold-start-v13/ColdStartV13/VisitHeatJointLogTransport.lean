import ColdStartV13.FisherHeatPointwise
import ColdStartV13.HeatMomentJoint
import ColdStartV13.VisitAmbientGainPDE
import ColdStartV13.VisitNativeTranslatedReference
namespace ColdStartV13.VisitHeatJointLogTransport
open MeasureTheory ProbabilityTheory InnerProductSpace Filter Set
open ColdStartV13.HeatEquation ColdStartV13.HeatMomentJoint ColdStartV13.HeatSpatialJets
open ColdStartV13.PosteriorMixedJets ColdStartV13.FisherHeatPointwise ColdStartV13.FisherSpatialCalculus
open ColdStartV13.HeatCommutation ColdStartV13.RelativeDeBruijn ColdStartV13.VisitChartDivergence
open scoped Topology RealInnerProductSpace Laplacian
noncomputable section
set_option maxHeartbeats 850000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
theorem log_joint (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (q : ℝ×E) (hq : 0<q.1) :
    ContDiffAt ℝ (n:WithTop ℕ∞) (fun z : ℝ×E => logDensity P z.1 z.2) q := by
  have ho : IsOpen (positiveVariance E) := isOpen_lt continuous_const continuous_fst
  have hM := (spatialMoment_joint_contDiffOn_nat P n Observable.one).contDiffAt (ho.mem_nhds hq)
  have hN : ContDiffAt ℝ (n:WithTop ℕ∞) (fun z : ℝ×E => normalizer P z.1 z.2) q := by
    simpa only [spatialMoment,normalizer,Observable.one,mul_one] using hM
  have hS : ContDiffAt ℝ (n:WithTop ℕ∞) (fun z : ℝ×E => Real.sqrt (2*Real.pi*z.1)) q :=
    (contDiffAt_const.mul contDiffAt_fst).sqrt (by dsimp; positivity)
  have hF : ContDiffAt ℝ (n:WithTop ℕ∞) (fun z : ℝ×E => prefactor E z.1) q :=
    (hS.inv (by dsimp; positivity)).pow _
  exact (hF.mul hN).log ((gaussian_density_contDiff_pos P hq).2 q.2).ne'

omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_diff {f : E→ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (gradient f) :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hf.fderiv_right (m:=1) (by norm_num))).differentiable_one

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem trace_inner (T : E→ₗ[ℝ]E) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    LinearMap.trace ℝ E T = ∑ i,⟪b i,T (b i)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply,T.toMatrix_apply,b.coe_toBasis,b.coe_toBasis_repr_apply,b.repr_apply_apply]
omit [MeasurableSpace E] [BorelSpace E] in
theorem div_gradient {f : E→ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    div (gradient f) x = (Δ f) x := by
  let b := stdOrthonormalBasis ℝ E
  rw [div,trace_inner _ b,laplacian_as_sum b hf]
  apply Finset.sum_congr rfl
  intro i _
  have he : directional f (b i) = fun y => (innerSL ℝ (b i)) (gradient f y) := by
    funext y
    rw [directional,← inner_gradient_left]
    exact real_inner_comm _ _
  change ⟪b i, fderiv ℝ (gradient f) x (b i)⟫_ℝ = fderiv ℝ (directional f (b i)) x (b i)
  rw [he,show fderiv ℝ (fun y => (innerSL ℝ (b i)) (gradient f y)) x =
    (innerSL ℝ (b i)).comp (fderiv ℝ (gradient f) x) from
      ((innerSL ℝ (b i)).hasFDerivAt.comp x (grad_diff hf x).hasFDerivAt).fderiv]
  rfl
omit [MeasurableSpace E] [BorelSpace E] in
theorem grad_self (f : E→ℝ) (x : E) :
    squaredScore (stdOrthonormalBasis ℝ E) f x = fderiv ℝ f x (gradient f x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [← inner_gradient_left,← b.sum_inner_mul_inner]
  unfold squaredScore FisherHeatReaction.dot
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ f x (b i) * fderiv ℝ f x (b i) = _
  rw [← inner_gradient_left,real_inner_comm (b i) (gradient f x)]

theorem log_heat_chain (P : Measure E) [IsProbabilityMeasure P] (t : ℝ) (ht : 0<1-t^2)
    (x a : E) :
    let u := 1-t^2
    let y := x+t • a
    let f := logDensity P u
    HasDerivAt (fun s : ℝ => logDensity P (1-s^2) (x+s • a))
      (-t*(div (gradient f) y + fderiv ℝ f y (gradient f y)) + fderiv ℝ f y a) t := by
  intro u y f
  let g := fun z : ℝ×E => logDensity P z.1 z.2
  let L := fderiv ℝ g (u,y)
  have hL : HasFDerivAt g L (u,y) := ((log_joint P 1 (u,y) ht).differentiableAt (by norm_num)).hasFDerivAt
  have hT₁ : HasDerivAt (fun v : ℝ => (v,y)) (1,0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u y)
  have h₁ := hL.comp_hasDerivAt u hT₁
  have hT := (gaussian_density_heat_PDE P ht y).log ((gaussian_density_contDiff_pos P ht).2 y).ne'
  have htime : L (1,0) = logHeatRate P u y := by
    have h := h₁.unique hT
    change _ = _/2/_ at h
    unfold logHeatRate
    rw [h]; ring
  have h₂ := (hL.comp y (hasFDerivAt_prodMk_right u y)).fderiv
  have hspace : L (0,a) = fderiv ℝ f y a := congrArg (fun B : E→L[ℝ]ℝ => B a) h₂.symm
  have hU : HasDerivAt (fun s : ℝ => 1-s^2) (-(2*t)) t := by
    convert ((hasDerivAt_id t).pow 2).const_sub 1 using 1 <;> simp
  have hY : HasDerivAt (fun s : ℝ => x+s • a) a t := by simpa using ((hasDerivAt_id t).smul_const a).const_add x
  have h := hL.comp_hasDerivAt t (hU.prodMk hY)
  have he : (-(2*t),a) = (-(2*t)) • ((1:ℝ),(0:E)) + (0,a) := by simp
  rw [show L (-(2*t),a) = _ from congrArg L he,map_add,map_smul,htime,hspace,
    logHeatRate_eq_spatial (stdOrthonormalBasis ℝ E) P ht] at h
  change HasDerivAt _ (-(2*t)*(((Δ f) y+squaredScore (stdOrthonormalBasis ℝ E) f y)/2)+_) _ at h
  rw [grad_self,← div_gradient (logDensity_contDiff P ht 2)] at h
  convert h using 1
  · rfl
  change _ = -(2*t)*((div (gradient f) y + fderiv ℝ f y (gradient f y))/2) + fderiv ℝ f y a
  ring
end
end ColdStartV13.VisitHeatJointLogTransport
#print axioms ColdStartV13.VisitHeatJointLogTransport.log_heat_chain
