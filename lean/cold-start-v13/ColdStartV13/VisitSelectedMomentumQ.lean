import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitRetainedLikelihoodBridge
import ColdStartV13.VisitMomentumRegression
import ColdStartV13.VisitMomentumSemigroup

/-! The matrix in the fixed-fibre spectral entropy test is the actual momentum
derivative of the selected relative joint score, not an unrelated Hessian. -/
namespace ColdStartV13.VisitSelectedMomentumQ
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumSemigroup
open ColdStartV13.VisitMomentumForm ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitMomentumClock
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.RetainedWarmLikelihood (ell)
open scoped RealInnerProductSpace ContDiff Gradient
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)

omit [DecidableEq I] in
theorem ell_eq_physical_relative (μ : Measure X) {c p : ℝ}
    (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (y : X) :
    ell μ (absoluteGain c p) y =
      -physicalMomentumPotential μ c p y-Real.log (HeatEquation.prefactor X 1)+‖y‖^2/2 := by
  have hn : 0 ≤ physicalNoiseVariance c p :=
    (by positivity : 0 ≤ 1/(2*p)).trans (physical_noise_lower hc hc' hp)
  unfold ell physicalMomentumPotential
  simp only [HeatEquation.density,HeatEquation.prefactor,HeatEquation.normalizer,HeatEquation.weight,
    smoothedPotential,Real.sq_sqrt hn,norm_sub_rev y,neg_neg]
  rfl

theorem physical_clock_lower_gain {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128)
    (hp : 10≤p) (hpv : p≤v) :
    Real.exp (-ouPrecisionClock c v p)*absoluteGain c v = absoluteGain c p := by
  rw [clock_gain_matches hc hc' hp hpv,←actual_gain_ratio hc' hc hp hpv,
    div_mul_cancel₀ _ (physical_gain_positive hc hc' (hp.trans hpv)).ne']

omit [DecidableEq I] in
private theorem quadratic_fderiv (y : X) :
    HasFDerivAt (fun z : X => ‖z‖^2/2) (innerSL ℝ y) y := by
  have h := (hasFDerivAt_id y).norm_sq.const_mul (1/2:ℝ)
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
    change ‖z‖^2/2 = (1/2:ℝ)*‖z‖^2
    ring)
  refine h'.congr_fderiv ?_
  ext a
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,id_eq,smul_apply,smul_eq_mul]
  ring

private theorem gradient_coord (g : X → ℝ) (z : X) (i : I) :
    (gradient g z) i = partialD i g z := by
  unfold partialD
  rw [← inner_gradient_left, basisDir, EuclideanSpace.inner_single_right]
  simp

theorem momentum_block_q_of_section (G : S → ℝ) (hG : ContDiff ℝ 2 G)
    (x o : X) (W : X → ℝ) (hW : ContDiff ℝ 2 W) (k : ℝ)
    (hsec : ∀ y : X, G (x,y) = k-W y+‖y‖^2/2) :
    momentumBlock (momScore G) (x,o) = toOperator (qCoordinates W o) := by
  let s := fun y : X => momScore G (x,y)
  have hD : DifferentiableAt ℝ (momScore G) (x,o) := (momScore_smooth G hG).differentiable_one _
  have hR : HasFDerivAt (fun y : X => (x,y)) (ColdStartV13.VisitRelativeScoreSlots.right (P:=X)) o :=
    (hasFDerivAt_const x o).prodMk (hasFDerivAt_id o)
  have hs : HasFDerivAt s (momentumBlock (momScore G) (x,o)) o := hD.hasFDerivAt.comp o hR
  have hS (j : I) : (fun y : X => s y j) = relativeMomentumScore W j := by
    funext y
    change (momScore G (x,y)) j = _
    rw [momScore_eq_gradient _ _ (hG.differentiable (by norm_num) _),gradient_coord]
    rw [show (fun z : X => G (x,z)) = (fun z : X => k-W z+‖z‖^2/2) from funext hsec]
    have hQ := (quadratic_fderiv y)
    have hSum := (((hW.differentiable (by norm_num) y).hasFDerivAt.const_sub k).add hQ).fderiv
    change fderiv ℝ (fun z : X => k-W z+‖z‖^2/2) y = _ at hSum
    unfold partialD relativeMomentumScore
    rw [hSum]
    simp [partialD, innerSL_apply_apply, basisDir, EuclideanSpace.inner_single_right]
    ring
  rw [←toOperator_toCoordinates (momentumBlock (momScore G) (x,o))]
  congr 1
  ext ij
  rcases ij with ⟨i,j⟩
  rw [toCoordinates_apply]
  have hco := ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp o hs).fderiv
  change fderiv ℝ (fun y : X => s y i) o = _ at hco
  have hjet := congrArg (fun L : X →L[ℝ] ℝ => L (basisDir j)) hco
  rw [hS] at hjet
  change partialD j (relativeMomentumScore W i) o = momentumBlock (momScore G) (x,o) (basisDir j) i at hjet
  rw [qEntry_score_derivative W hW, qEntry_symmetric W hW j i] at hjet
  rw [EuclideanSpace.basisFun_apply]
  exact hjet.symm
/-- The literal lower score derivative inside the selected clock average equals
the matrix used in the spectral projection estimate, for every fixed position. -/
theorem lower_joint_momentum_block (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ)
    {c p v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (hp : 10≤p) (hpv : p≤v)
    (hG : ContDiff ℝ 2 (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))) (x o : X) :
    momentumBlock (momScore (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))) (x,o) =
      toOperator (qCoordinates (physicalMomentumPotential (κ x) c p) o) := by
  apply momentum_block_q_of_section _ hG _ _ _ (physical_momentum_contDiff (κ x) hc hc' hp)
    (A x-Real.log (HeatEquation.prefactor X 1))
  intro y
  change A x + ell (κ x) _ y = _
  rw [physical_clock_lower_gain hc hc' hp hpv,ell_eq_physical_relative (κ x) hc hc' hp]
  ring

open ColdStartV13.VisitDerivativeBump Set

/-- Exact fixed-position source representation. The bump keeps the original
weight and only needs the permitted-window score smoothness. -/
theorem selected_block_is_physical_Q_average (κ : Kernel X X) [IsMarkovKernel κ]
    (A : X → ℝ) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : a+1≤v)
    (χ : ℝ→ℝ) (x o : X)
    (hG : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))) :
    let w := fun p => momScore (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))
    selectedBlock w c a v χ o x =
      ∫ q : ℝ×X, toOperator (qCoordinates (physicalMomentumPotential (κ x) c q.1)
        (lowerMomentum c v q.1 o q.2)) ∂(bumpLaw a χ).prod (stdGaussian X) := by
  let w := fun p => momScore (Function.uncurry
      (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v)))
  change (∫ q : ℝ×X, retainedBlock w c v o x q ∂(bumpLaw a χ).prod (stdGaussian X)) = _
  apply integral_congr_ae
  have hm : ∀ᵐ q : ℝ×X ∂(bumpLaw a χ).prod (stdGaussian X), q.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=bumpLaw a χ) (ν:=stdGaussian X)).ae (bumpLaw_supported a χ)
  filter_upwards [hm] with q hq
  exact lower_joint_momentum_block κ A hc hc' (ha.trans hq.1) (hq.2.trans hv) (hG _ hq) x _

end
end ColdStartV13.VisitSelectedMomentumQ
