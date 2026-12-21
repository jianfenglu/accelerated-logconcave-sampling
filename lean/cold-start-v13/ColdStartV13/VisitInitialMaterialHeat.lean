import ColdStartV13.GainActualForwardClock
import ColdStartV13.FisherHeatPointwise
import ColdStartV13.HeatFlowVelocity
/-! Physical Burgers cancellation for the material initial Gaussian force jet. -/
namespace ColdStartV13.VisitInitialMaterialHeat
open Filter Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution
open ColdStartV13.CurvatureBridge ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock
open ColdStartV13.FisherHeatPointwise ColdStartV13.FisherSpatialCalculus ColdStartV13.FisherHeatReaction
open ColdStartV13.HeatMixedJets ColdStartV13.FisherHeatTime ColdStartV13.RelativeDeBruijn ColdStartV13.HeatFlowVelocity
open scoped Topology Laplacian NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
variable {ι : Type*} [Fintype ι]

def forceCoord (F : E→ℝ) (u : ℝ) (e y : E) : ℝ :=
  inner ℝ (meanForce (gibbs F) F (Real.sqrt u) y) e

private theorem coord_eq {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F)) (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    {u : ℝ} (hu : 0<u) (e : E) :
    directional (logDensity (gibbs F) u) e = -(forceCoord F u e) := by
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hP : logDensity μ u = -(smoothedPotential μ (Real.sqrt u)) := by
    rw [← heatPotential_eq_smoothed μ hu]
    funext y
    simp only [logDensity,heatPotential,Pi.neg_apply,neg_neg]
  funext y
  have hG : HasGradientAt (smoothedPotential μ (Real.sqrt u))
      (meanForce μ F (Real.sqrt u) y) y := by
    rw [meanForce_eq_gradient_smoothed hF hL hZ (Real.sqrt_pos.mpr hu)]
    exact ((smoothedPotential_contDiff μ (Real.sqrt_pos.mpr hu)).differentiable (by norm_num) y).hasGradientAt
  change fderiv ℝ (logDensity μ u) y e = -inner ℝ (meanForce μ F (Real.sqrt u) y) e
  rw [hP,fderiv_neg,neg_apply,hG.hasFDerivAt.fderiv,toDual_apply_apply]

/-- The tested actual force solves the viscous Burgers equation at all
positive variances, including when the unsmoothed prior is merely C¹. -/
theorem actual_force_variance_derivative {F : E→ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ≥0}
    (hL : LipschitzWith L (gradient F)) (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (b : OrthonormalBasis ι ℝ E) {u : ℝ} (hu : 0<u) (y : E) (i : ι) :
    let f := meanForce (gibbs F) F (Real.sqrt u)
    let P := forceCoord F u (b i)
    HasDerivAt (fun t => forceCoord F t (b i) y)
      ((Δ P y)/2 - fderiv ℝ P y (f y)) u := by
  classical
  intro f P
  let μ := gibbs F
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let l := logDensity μ u
  have hL3 := logDensity_contDiff μ hu 3
  have hC : ∀ j : ι, directional l (b j) = -(forceCoord F u (b j)) :=
    fun j => coord_eq hF hL hZ hu _
  have hx (j : ι) : gradComponents b l y j = -inner ℝ (f y) (b j) := congrFun (hC j) y
  have hh (j : ι) : hessComponents b l y i j = -fderiv ℝ P y (b j) := by
    change fderiv ℝ (directional l (b i)) y (b j) = _
    rw [hC,fderiv_neg]; rfl
  have hact : act (hessComponents b l y) (gradComponents b l y) i =
      fderiv ℝ P y (f y) := by
    unfold act
    simp_rw [hh,hx,neg_mul_neg]
    conv_rhs => rw [← b.sum_repr' (f y),map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,smul_eq_mul,real_inner_comm (f y)]
    ring
  have hLap : directional (Δ l) (b i) y = -(Δ P y) := by
    rw [← laplacian_directional b hL3,hC,laplacian_neg]
    rfl
  have hTan := congrFun (scoreTangent_eq_spatial b μ hu y) i
  change scoreTangent μ u y (b i) = 1/2 * directional (Δ l) (b i) y +
    act (hessComponents b l y) (gradComponents b l y) i at hTan
  rw [hLap,hact] at hTan
  have h := (log_density_directional_time_hasDerivAt μ hu y (b i)).neg
  change HasDerivAt (fun t => -directional (logDensity μ t) (b i) y)
    (-scoreTangent μ u y (b i)) u at h
  apply (h.congr_deriv (by rw [hTan]; ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hu] with t ht
  have he := congrFun (coord_eq hF hL hZ ht (b i)) y
  change forceCoord F t (b i) y = -directional (logDensity μ t) (b i) y
  rw [he]
  simp
set_option maxHeartbeats 1000000 in
/-- Exact first material jet, across the whole normalized root interval,
with its true remaining trace and centered, rather than raw, transport mark.
The alleged leading force intercept cancels pointwise. -/
theorem actual_root_material_derivative {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (b : OrthonormalBasis ι ℝ E) (i : ι)
    (X : E) (A : ℝ→E) {v : ℝ} (hv : (v/2)^2<1) :
    let F := scaledPotential U a
    let g := v/2
    let u := 1-g^2
    let y := X+g • A v
    let f := meanForce (gibbs F) F (Real.sqrt u)
    let P := forceCoord F u (b i)
    HasDerivAt A ((-1/2:ℝ) • f y) v →
    HasDerivAt (fun t => forceCoord F (1-(t/2)^2) (b i) (X+(t/2) • A t))
      ((fderiv ℝ P y (A v + g • f y) - g*(Δ P y))/2) v := by
  intro F g u y f P hA
  have hu : 0<u := sub_pos.mpr hv
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hL : LipschitzWith K (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hZ : Integrable (fun z=>Real.exp (-F z)) (volume : Measure E) := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let Q := fun p : ℝ×E => forceCoord F p.1 (b i) p.2
  let J := fderiv ℝ Q (u,y)
  have hfs := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hp : (Real.sqrt u,y) ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) := ⟨Real.sqrt_pos.mpr hu,mem_univ _⟩
  have hsm : DifferentiableAt ℝ (Function.uncurry (meanForce (gibbs F) F)) (Real.sqrt u,y) :=
    ((hfs.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).differentiableAt one_ne_zero)
  have hQ : DifferentiableAt ℝ Q (u,y) := by
    have hroot : DifferentiableAt ℝ (fun p : ℝ×E => Real.sqrt p.1) (u,y) :=
      differentiableAt_fst.sqrt hu.ne'
    exact (hsm.comp (u,y) (hroot.prodMk differentiableAt_snd)).inner ℝ (differentiableAt_const (b i))
  have hJt : J (1,0) = (Δ P y)/2 - fderiv ℝ P y (f y) := by
    have ht := hQ.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
    exact ht.unique (actual_force_variance_derivative hF hL hZ b hu y i)
  have hJx (w : E) : J (0,w) = fderiv ℝ P y w := by
    have hx := (hQ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)).fderiv
    exact (congrArg (fun H : E→L[ℝ]ℝ => H w) hx).symm
  have hhalf := (hasDerivAt_id v).div_const 2
  have hvar : HasDerivAt (fun t : ℝ => 1-(t/2)^2) (-g) v := by
    exact ((hhalf.pow 2).const_sub 1).congr_deriv (by dsimp [g]; ring)
  have hctr : HasDerivAt (fun t => X+(t/2) • A t)
      ((1/2:ℝ) • A v + g • ((-1/2:ℝ) • f y)) v := by
    exact ((hhalf.smul hA).const_add X).congr_deriv (by dsimp [g]; abel)
  have h := hQ.hasFDerivAt.comp_hasDerivAt v (hvar.prodMk hctr)
  apply h.congr_deriv
  change J (-g, (1/2:ℝ) • A v + g • ((-1/2:ℝ) • f y)) = _
  let w := (1/2:ℝ) • A v + g • ((-1/2:ℝ) • f y)
  have hp : ((-g,w) : ℝ×E) = (-g) • ((1,0) : ℝ×E) + (0,w) := by ext <;> simp
  change J (-g,w) = _
  rw [hp,map_add,map_smul,hJt,hJx]
  simp only [w,map_add,map_smul,smul_eq_mul]
  ring

end
end ColdStartV13.VisitInitialMaterialHeat
