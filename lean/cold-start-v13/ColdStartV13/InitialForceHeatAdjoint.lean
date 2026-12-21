import ColdStartV13.GainHeatTilt

open private ColdStartV13.GainHeatCommutation.posDomain
  ColdStartV13.GainHeatCommutation.dir_slice_center ColdStartV13.GainHeatCommutation.dir_slice_radius
  ColdStartV13.GainHeatCommutation.directional_contDiffOn_open
  ColdStartV13.GainHeatCommutation.pos_dir_comm ColdStartV13.GainHeatCommutation.posDomain_open from ColdStartV13.GainHeatCommutation
open private ColdStartV13.GainHeatTilt.directional_coordinates
  ColdStartV13.GainHeatTilt.weighted_hess_divergence from ColdStartV13.GainHeatTilt

/-! The force (not Hessian) version of the source radial/center
cancellation. One spatial derivative of the heat identity is enough;
the differentiated reaction cancels without a Hessian-square term. -/
namespace ColdStartV13.InitialForceHeatAdjoint
open Set Filter Function MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology Laplacian NNReal
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus ColdStartV13.FisherHeatReaction
open ColdStartV13.GainHeatHessian ColdStartV13.GainHeatCommutation ColdStartV13.GainHeatTilt
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev (V basisDir)
noncomputable section

section Heat
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem directionalSquaredScore (basis : OrthonormalBasis ι ℝ E)
    {P : E→ℝ} (hP : ContDiff ℝ 2 P) (y u : E) :
    directional (squaredScore basis P) u y=
      2*∑ i, directional P (basis i) y * directional (directional P u) (basis i) y := by
  let G := fun i : ι => directional P (basis i)
  have hG (i : ι) : Differentiable ℝ (G i) :=
    (directional_contDiff (n:=1) (by convert hP using 1; norm_num) _).differentiable_one
  have hS : squaredScore basis P = fun y => ∑ i, (G i y)^2 := by
    funext y
    simp [squaredScore,dot,gradComponents,G,pow_two]
  have hPow (i : ι) : Differentiable ℝ (fun w => G i w^2) := (hG i).pow 2
  rw [hS,directional_sum hPow,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [directional_sq (hG i)]
  unfold G
  rw [directional_directional_symm hP (basis i) u]
  ring

set_option maxHeartbeats 330000 in
/-- Commute the single center test with the radius heat derivative,
using smoothness of the Gaussian-smoothed potential only. -/
theorem smoothedForceTest_radius_heat (basis : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [IsProbabilityMeasure μ] {r : ℝ} (hr : 0<r) (y u : E) :
    let P := smoothedPotential μ r
    let H := directional P u
    HasDerivAt (fun b => directional (smoothedPotential μ b) u y)
      (r*((Δ H) y-2*∑ i, directional P (basis i) y*directional H (basis i) y)) r := by
  intro P H
  let F := fun p : ℝ×E => smoothedPotential μ p.1 p.2
  let S := ColdStartV13.GainHeatCommutation.posDomain (E:=E)
  have hFS : S=ColdStartV13.HeatMomentJoint.positiveVariance E := by
    ext p
    simp [S,ColdStartV13.GainHeatCommutation.posDomain,ColdStartV13.HeatMomentJoint.positiveVariance]
  have hF (n : ℕ) : ContDiffOn ℝ (n:WithTop ℕ∞) F S := by
    rw [hFS]
    exact ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ n
  have hP (n : ℕ) : ContDiff ℝ (n:WithTop ℕ∞) P := by
    have hC : ContDiff ℝ (n:WithTop ℕ∞) (fun x : E => (r,x)) := contDiff_const.prodMk contDiff_id
    have hmap : MapsTo (fun x : E => (r,x)) univ S := fun _ _ => ⟨hr,mem_univ _⟩
    exact contDiffOn_univ.mp ((hF n).comp hC.contDiffOn hmap)
  have hDf (p : ℝ×E) : ContDiffOn ℝ 1 (dir F p) S :=
    ColdStartV13.GainHeatCommutation.directional_contDiffOn_open
      (ColdStartV13.GainHeatCommutation.posDomain_open (E:=E)) (n:=1) (hF 2) p
  have hD := ColdStartV13.GainHeatCommutation.dir_slice_radius hr (hDf (0,u)) y
  have he : (fun b => directional (smoothedPotential μ b) u y)=ᶠ[𝓝 r]
      (fun b => dir F (0,u) (b,y)) := by
    filter_upwards [Ioi_mem_nhds hr] with b hb
    exact ColdStartV13.GainHeatCommutation.dir_slice_center hb (hF 1) y u
  refine (hD.congr_of_eventuallyEq he).congr_deriv ?_
  rw [ColdStartV13.GainHeatCommutation.pos_dir_comm (hF 2) (0,u) (1,0)
    (r,y) (show (r,y)∈S from ⟨hr,mem_univ _⟩)]
  rw [← ColdStartV13.GainHeatCommutation.dir_slice_center hr (hDf (1,0)) y u]
  have heat (z : E) :
      dir F (1,0) (r,z)=r*((Δ P) z-squaredScore basis P z) :=
    (ColdStartV13.GainHeatCommutation.dir_slice_radius hr (hF 1) z).unique
      (smoothedPotential_radius_heat basis μ hr z)
  rw [funext heat]
  have hP₃ := hP 3
  have hLap : ContDiff ℝ 1 (Δ P) := by
    rw [laplacian_as_sum basis (hP 2)]
    exact ContDiff.sum fun i _ => directional_contDiff (n:=1)
      (directional_contDiff (n:=2) (by convert hP₃ using 1; norm_num) _) _
  have hSq : ContDiff ℝ 1 (squaredScore basis P) :=
    squaredScore_contDiff (n:=1) basis (hP 2)
  change directional (fun z=>r*((Δ P)-squaredScore basis P) z) u y=_
  rw [directional_const_mul (hLap.differentiable_one.sub hSq.differentiable_one)]
  change r*directional (fun z => (Δ P) z-squaredScore basis P z) u y=_
  rw [directional_sub hLap.differentiable_one hSq.differentiable_one]
  change r*(directional (Δ P) u y-directional (squaredScore basis P) u y)=_
  rw [directionalSquaredScore basis (hP 2),←laplacian_directional basis hP₃ u]

set_option maxHeartbeats 240000 in
/-- The directional heat derivative is that of the paper's actual
posterior mean force, for a merely C¹,¹ original target. -/
theorem actual_forceTest_radius_heat (basis : OrthonormalBasis ι ℝ E)
    {U : E→ℝ} {κ a r : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (y u : E) :
    let F := scaledPotential U a
    let μ := gibbs F
    let P := smoothedPotential μ r
    let H := directional P u
    HasDerivAt (fun b => inner ℝ (meanForce μ F b y) u)
      (r*((Δ H) y-2*∑ i, directional P (basis i) y*directional H (basis i) y)) r := by
  intro F μ P H
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  refine (smoothedForceTest_radius_heat basis μ hr y u).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with b hb
  rw [meanForce_eq_gradient_smoothed hF hGL hZ hb y,inner_gradient_left]
  rfl

end Heat

section Tilt
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 550000 in
/-- Minimal time-weighted literal physical derivative expression.
The exact Bayesian heat term and true gain-center velocity combine
to the weighted Gaussian adjoint, with no residual reaction term. -/
theorem actual_force_weighted_time_divergence
    {U : V ι→ℝ} {κ a r t : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (ht : 0≤t) (ht1 : t<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x z u : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*Real.sqrt (1-t^2)
    let c := r*t
    let y := x+c • z
    let P := smoothedPotential μ ρ
    let H := directional P u
    let Q := meanForce μ F ρ y
    let R := fun b => inner ℝ (meanForce μ F b y) u
    t*((-r*t/Real.sqrt (1-t^2))*deriv R ρ + directional H (r • z+c • (-r • Q)) y)=
      ColdStartV13.WeightedRowBochner.divergence (tiltPotential P x c) (tiltGrad H x c) z := by
  intro F μ ρ c y P H Q R
  let basis := EuclideanSpace.basisFun ι ℝ
  have hp : 0<1-t^2 := by
    nlinarith [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  have hρ : 0<ρ := mul_pos hr (Real.sqrt_pos.mpr hp)
  have hR := (actual_forceTest_radius_heat basis hk ha hρ hU hsc hLip x₀ hmode y u).deriv
  have hBeq (i : ι) : basis i=basisDir i := EuclideanSpace.basisFun_apply ι ℝ i
  simp only [hBeq] at hR
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hScale : ContDiff ℝ 1 (fun w : V ι => Real.sqrt a • w) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hQ : Q=gradient P y := meanForce_eq_gradient_smoothed hF hGL hZ hρ y
  have hQi (i : ι) : Q.ofLp i=directional P (basisDir i) y := by
    have hi : inner ℝ Q (basisDir i)=Q.ofLp i := by
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← hi,hQ,inner_gradient_left]
    rfl
  have hP : ContDiff ℝ 3 P := by
    let G := fun p : ℝ×V ι => smoothedPotential μ p.1 p.2
    have hG := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 3
    have hC : ContDiff ℝ 3 (fun w : V ι => (ρ,w)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun w : V ι => (ρ,w)) univ
        (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hG.comp hC.contDiffOn hMap)
  have hH : ContDiff ℝ 2 H :=
    directional_contDiff (n:=2) (by convert hP using 1; norm_num) u
  have hDiv := ColdStartV13.GainHeatTilt.weighted_hess_divergence P H
    (hP.differentiable (by norm_num)) hH x z c
  have hDir : directional H (r • z+c • (-r • Q)) y =
      r*directional H z y-c*r*∑ i : ι, directional P (basisDir i) y*directional H (basisDir i) y := by
    unfold directional
    simp only [map_add,map_smul,smul_eq_mul]
    change r*directional H z y+c*(-r*directional H Q y)=_
    rw [ColdStartV13.GainHeatTilt.directional_coordinates H y Q]
    simp_rw [hQi]
    simp only [directional]
    ring
  change deriv R ρ=ρ*((Δ H) y-2*∑ i : ι,
    directional P (basisDir i) y*directional H (basisDir i) y) at hR
  rw [hDir,hDiv,hR]
  have hscale : (-r*t/Real.sqrt (1-t^2))*ρ=-(r*r*t) := by
    dsimp [ρ]
    rw [mul_comm r (Real.sqrt (1-t^2)),←mul_assoc,
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
    ring
  rw [←mul_assoc,hscale]
  dsimp [c]
  ring

set_option maxHeartbeats 380000 in
/-- Direct physical time consumer on the genuine scalar observation
path, with the exact force and phase center. Dividing by a positive t
gives the manuscript's unweighted identity. -/
theorem actual_axis_tested_deriv_time_weighted
    {U : V ι→ℝ} {κ a r t : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r)
    (ht : 0≤t) (ht1 : t<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (x u : V ι) (A : ℝ→V ι)
    (hA : HasDerivAt A (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
      (r*Real.sqrt (1-t^2)) (x+(r*t) • A t)) t) :
    let F := scaledPotential U a
    let μ := gibbs F
    let ρ := r*Real.sqrt (1-t^2)
    let c := r*t
    let P := smoothedPotential μ ρ
    let H := directional P u
    let C := fun v => x+(r*v) • A v
    let Q := fun v => inner ℝ (meanForce μ F (r*Real.sqrt (1-v^2)) (C v)) u
    t*deriv Q t =
      ColdStartV13.WeightedRowBochner.divergence (tiltPotential P x c) (tiltGrad H x c) (A t) := by
  intro F μ ρ c P H C Q
  let f := meanForce μ F
  let y := C t
  let ar := fun v : ℝ => r*Real.sqrt (1-v^2)
  let dr := -r*t/Real.sqrt (1-t^2)
  let dC := r • A t+c • (-r • f ρ y)
  let R := fun b => inner ℝ (f b y) u
  let L := fun p : ℝ×V ι => inner ℝ (f p.1 p.2) u
  let J := fderiv ℝ L (ρ,y)
  have hp : 0<1-t^2 := by
    nlinarith [mul_pos (show 0<1-t by linarith) (show 0<1+t by linarith)]
  have hρ : 0<ρ := mul_pos hr (Real.sqrt_pos.mpr hp)
  have hdρ : HasDerivAt ar dr t := by
    have h1 : HasDerivAt (fun v : ℝ => 1-v^2) (-(2*t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub 1
    have h2 := (h1.sqrt hp.ne').const_mul r
    refine h2.congr_deriv ?_
    dsimp [dr]
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  have hdC : HasDerivAt C dC t := by
    have h := (((hasDerivAt_id t).const_mul r).smul hA).const_add x
    change HasDerivAt C ((r*t) • (-r • f ρ y)+(r*1) • A t) t at h
    simpa only [dC,c,mul_one,add_comm] using h
  have hJ : HasFDerivAt L J (ρ,y) := by
    let l : V ι→L[ℝ]ℝ := toDual ℝ (V ι) u
    have he : L=l ∘ uncurry f := by
      funext p
      change inner ℝ (f p.1 p.2) u=inner ℝ u (f p.1 p.2)
      exact real_inner_comm ..
    have hC := ColdStartV13.GainActualForwardClock.actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
    have hPt : (ρ,y)∈Ioi (0:ℝ) ×ˢ (univ : Set (V ι)) := ⟨hρ,mem_univ _⟩
    have hD := ((hC (ρ,y) hPt).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)).differentiableAt one_ne_zero
    have hL : DifferentiableAt ℝ L (ρ,y) := by rw [he]; exact l.differentiableAt.comp _ hD
    exact hL.hasFDerivAt
  have hQ : HasDerivAt Q (J (dr,dC)) t := by
    change HasDerivAt (L ∘ fun w => (ar w,C w)) _ t
    exact hJ.comp_hasDerivAt t (hdρ.prodMk hdC)
  have hJR : J (1,0)=deriv R ρ := by
    have h := hJ.comp_hasDerivAt ρ ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ y))
    exact h.deriv.symm
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hScale : ContDiff ℝ 1 (fun w : V ι => Real.sqrt a • w) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hHS : (fun w=>L (ρ,w))=H := by
    funext w
    change inner ℝ (meanForce μ F ρ w) u=directional P u w
    rw [meanForce_eq_gradient_smoothed hF hGL hZ hρ w,inner_gradient_left]
    rfl
  have hJC : J (0,dC)=directional H dC y := by
    have h := hJ.comp y (hasFDerivAt_prodMk_right (𝕜:=ℝ) ρ y)
    change HasFDerivAt (fun z=>L (ρ,z)) _ y at h
    rw [hHS] at h
    exact (congrArg (fun D : V ι→L[ℝ]ℝ => D dC) h.fderiv).symm
  have hp2 : (dr,dC)=dr • ((1:ℝ),(0:V ι))+(0,dC) := by
    ext <;> simp
  rw [hQ.deriv,hp2,map_add,map_smul,smul_eq_mul,hJR,hJC]
  exact actual_force_weighted_time_divergence hk ha hr ht ht1 hU hsc hLip x₀ hmode x (A t) u

end Tilt
end
end ColdStartV13.InitialForceHeatAdjoint

#print axioms ColdStartV13.InitialForceHeatAdjoint.smoothedForceTest_radius_heat
#print axioms ColdStartV13.InitialForceHeatAdjoint.actual_forceTest_radius_heat
#print axioms ColdStartV13.InitialForceHeatAdjoint.actual_force_weighted_time_divergence
#print axioms ColdStartV13.InitialForceHeatAdjoint.actual_axis_tested_deriv_time_weighted
