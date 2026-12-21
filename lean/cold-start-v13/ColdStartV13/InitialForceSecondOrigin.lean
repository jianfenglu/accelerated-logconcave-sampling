import ColdStartV13.InitialAxisParameter
import ColdStartV13.InitialForceHeatAdjoint
import ColdStartV13.GainClockGaussianQuadratic
import ColdStartV13.GainHeatSpatialEnergy

/-! Initial second derivative: at zero gain the nonlinear heat drift
cancels the center acceleration. The actual second derivative is a
centered quadratic chaos on the original Gaussian tape. -/
namespace ColdStartV13.InitialForceSecondOrigin
open Set Filter Function MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology ENNReal NNReal Laplacian RealInnerProductSpace
open ColdStartV13.InitialAxisL2Fit ColdStartV13.InitialAxisOriginalProfile ColdStartV13.InitialAxisParameter
open ColdStartV13.InitialForceHeatAdjoint ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus ColdStartV13.GainHeatSpatialEnergy
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GainClockGaussianQuadratic (row row_eq affine_quadratic_gaussian_energy)
open private directional_coordinates from ColdStartV13.GainHeatTilt
open ColdStartV13.GaussianSobolevGrowth
open private growth_finset_sum from ColdStartV13.GaussianSobolevGrowth
open private row_growth row_contDiff from ColdStartV13.GainClockGaussianQuadratic
open private basisDir_sum from ColdStartV13.ImplicitRowStarCML

noncomputable section

section Chain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private def radiusSpeed (v : ℝ) := -(v/(4*rad v))

private theorem radiusSpeed_zero_hasDerivAt : HasDerivAt radiusSpeed (-(1/4:ℝ)) 0 := by
  have hR : HasDerivAt rad 0 0 := by
    simpa [rad] using (radius_exact (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num)).2.1
  have h := ((hasDerivAt_id (0:ℝ)).div (hR.const_mul 4) (by norm_num [rad])).neg
  convert h using 1
  · rfl
  · norm_num [rad,id_eq]

set_option maxHeartbeats 850000 in
/-- The exact second chain rule at the endpoint, evaluated on the
original half-time scalar axis. Both moving center terms are genuine. -/
theorem initial_tested_second_chain_zero {U : E→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (p : E×E) (u : E) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let Q := fun v => axisForceRead U a A Prod.fst Prod.snd v p
    let G := fun q : ℝ×E => inner ℝ (f q.1 q.2) u
    let Z := ((0:ℝ),(1/2:ℝ) • p.2)
    let S := ((-(1/4:ℝ)),(-(1/2:ℝ)) • f 1 p.1)
    HasDerivWithinAt (fun v=>deriv (fun w=>inner ℝ (Q w) u) v)
      ((fderiv ℝ (fderiv ℝ G) (1,p.1) Z) Z + fderiv ℝ G (1,p.1) S)
      (Icc (0:ℝ) 1) 0 := by
  intro F f Q G Z S
  let T := Icc (0:ℝ) 1
  let B := fun v => (rad v,axisCenter A Prod.fst Prod.snd v p)
  let X := fun v : ℝ => A (v/2) 0 p.1 p.2
  let C := fun v => (radiusSpeed v,(1/2:ℝ) • X v-(v/4) • Q v)
  have h0 : (0:ℝ)∈T := by simp [T]
  have hP (v : ℝ) (hv : v∈T) :=
    actual_initial_force_hasDerivAt hk ha hU hsc hLip x₀ hmode hb he A hDt p hv
  have hB (v : ℝ) (hv : v∈T) : HasDerivAt B (C v) v :=
    ((radius_exact hv).2.1).prodMk (hP v hv).2.1
  have hB0 : B 0=(1,p.1) := by simp [B,rad,axisCenter]
  have hC0 : C 0=Z := by simp [C,radiusSpeed,X,hA₀,Z]
  have hQ0 : Q 0=f 1 p.1 := by simp [Q,axisForceRead,axisCenter,f,F]
  have hC' : HasDerivAt C S 0 := by
    have hX : HasDerivAt X (-(1/2:ℝ) • Q 0) 0 := (hP 0 h0).1
    have hQ := (hP 0 h0).2.2
    have hy := (hX.const_smul (1/2:ℝ)).sub
      (((hasDerivAt_id (0:ℝ)).div_const 4).smul hQ)
    have hY : HasDerivAt (fun v => (1/2:ℝ) • X v-(v/4) • Q v) (-(1/2:ℝ) • Q 0) 0 := by
      refine hy.congr_deriv ?_
      simp only [id_eq,zero_div,zero_smul,zero_add,smul_smul]
      change (((1/2:ℝ)*(-(1/2:ℝ))) • Q 0-(1/4:ℝ) • Q 0) = _
      rw [← sub_smul]
      norm_num
    simpa only [S,hQ0] using radiusSpeed_zero_hasDerivAt.prodMk hY
  have hG (v : ℝ) (hv : v∈T) : ContDiffAt ℝ 2 G (B v) := by
    have hρ : 0<rad v :=
      (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3/4)).trans_le (radius_exact hv).1
    have hFb := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
    have hPt : B v∈Ioi (0:ℝ) ×ˢ (univ : Set E) := ⟨hρ,mem_univ _⟩
    have hFbp := (hFb (B v) hPt).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)
    rw [show G=(toDual ℝ E u) ∘ uncurry f from funext fun _ => real_inner_comm ..]
    exact (toDual ℝ E u).contDiff.contDiffAt.comp (B v) hFbp
  have hq : (fun w=>inner ℝ (Q w) u) = G ∘ B := by
    funext w
    rfl
  have hfirst (v : ℝ) (hv : v∈T) :
      deriv (fun w=>inner ℝ (Q w) u) v = fderiv ℝ G (B v) (C v) := by
    rw [hq]
    exact (((hG v hv).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt v
      (hB v hv)).deriv
  have hD := ((hG 0 h0).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hD2 := (hD.hasFDerivAt.comp_hasDerivAt 0 (hB 0 h0)).clm_apply hC'
  have hD3 := hD2.hasDerivWithinAt (s:=T)
  simp only [Function.comp_apply,hB0,hC0] at hD3
  exact hD3.congr_of_mem hfirst h0

end Chain

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
set_option maxHeartbeats 650000 in
/-- Hessian entry of a scalar slice, fully expanded into its bilinear
Fréchet derivative. No regularity is assumed at zero radius. -/
private theorem directionalHess_pair {H : V ι→ℝ} (hH : ContDiff ℝ 2 H)
    (x z w : V ι) :
    fderiv ℝ (fderiv ℝ H) x z w = directional (directional H w) z x := by
  let L := ContinuousLinearMap.apply ℝ ℝ w
  have hd := ((hH.fderiv_right (m:=1) (by norm_num)).differentiable_one x).hasFDerivAt
  have h := (L.hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (directional H w) x = _ at h
  rw [directional,h]
  rfl

set_option maxHeartbeats 900000 in
/-- The endpoint second derivative of tested force is the centered
quadratic of the true smoothed directional potential. In particular
the mean acceleration and the nonlinear heat drift cancel exactly. -/
theorem initial_tested_second_is_centered {U : V ι→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→V ι→V ι→V ι) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (x z u : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let H := directional (smoothedPotential μ 1) u
    let q := fun v => inner ℝ (axisForceRead U a A Prod.fst Prod.snd v (x,z)) u
    HasDerivWithinAt (deriv q)
      ((1/4:ℝ)*(directional (directional H z) z x - (Δ H) x)) (Icc (0:ℝ) 1) 0 := by
  intro F μ H q
  let P := smoothedPotential μ 1
  let f := meanForce μ F
  let G := fun q : ℝ×V ι => inner ℝ (f q.1 q.2) u
  let J : V ι→ℝ×V ι := fun y => (1,y)
  let z' := ((0:ℝ),z)
  let Q := f 1 x
  let E := fderiv ℝ G ((1:ℝ),x)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hScale : ContDiff ℝ 1 (fun y : V ι => Real.sqrt a • y) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hScale
  have hGL : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hPH : (G ∘ J) = H := by
    funext y
    change inner ℝ (meanForce (gibbs F) F 1 y) u = directional P u y
    rw [meanForce_eq_gradient_smoothed hF hGL hZ one_pos y,inner_gradient_left]
    rfl
  have hG (y : V ι) : ContDiffAt ℝ 2 G (J y) := by
    have hFb := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
    have hp : J y∈Ioi (0:ℝ) ×ˢ (univ : Set (V ι)) :=
      ⟨by change (0:ℝ)<1; exact one_pos,mem_univ _⟩
    have hd := (hFb (J y) hp).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)
    rw [show G=(toDual ℝ (V ι) u) ∘ uncurry f from funext fun _=>real_inner_comm ..]
    exact (toDual ℝ (V ι) u).contDiff.contDiffAt.comp (J y) hd
  have hE (y w : V ι) : fderiv ℝ G (J y) (0,w) = directional H w y := by
    have h := ((hG y).differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) (1:ℝ) y)
    change HasFDerivAt (G ∘ J) _ y at h
    rw [hPH] at h
    exact (congrArg (fun L : V ι→L[ℝ]ℝ => L w) h.fderiv).symm
  have hEE : fderiv ℝ (fderiv ℝ G) (J x) z' z' = directional (directional H z) z x := by
    let L := ContinuousLinearMap.apply ℝ ℝ z'
    have hD := ((hG x).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
    have h := hD.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜:=ℝ) (1:ℝ) x)
    have h' := L.hasFDerivAt.comp x h
    change HasFDerivAt (fun y => fderiv ℝ G (J y) z') _ x at h'
    rw [show (fun y=>fderiv ℝ G (J y) z') = directional H z from funext fun y => hE y z] at h'
    exact (congrArg (fun D : V ι→L[ℝ]ℝ => D z) h'.fderiv).symm
  have hQ : Q=gradient P x := meanForce_eq_gradient_smoothed hF hGL hZ one_pos x
  have hQi (i : ι) : Q.ofLp i=directional P (basisDir i) x := by
    have hi : inner ℝ Q (basisDir i)=Q.ofLp i := by
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← hi,hQ,inner_gradient_left]
    rfl
  have hsum : (∑ i : ι, directional P (basisDir i) x*directional H (basisDir i) x) =
      directional H Q x := by
    rw [directional_coordinates H x Q]
    simp_rw [hQi]
  have hR : E (1,0) = (Δ H) x-2*directional H Q x := by
    have hF' := ((hG x).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 1
      ((hasDerivAt_id (1:ℝ)).prodMk (hasDerivAt_const (1:ℝ) x))
    have hRd := (actual_forceTest_radius_heat (EuclideanSpace.basisFun ι ℝ)
      hk ha (r:=1) one_pos hU hsc hLip x₀ hmode x u).deriv
    simp only [EuclideanSpace.basisFun_apply,one_mul] at hRd
    change deriv (fun b=>inner ℝ (f b x) u) 1 = (Δ H) x-2*∑ i : ι,
      directional P (basisDir i) x*directional H (basisDir i) x at hRd
    have hd : HasDerivAt (fun b=>inner ℝ (f b x) u) (E (1,0)) 1 := hF'
    rwa [hd.deriv,hsum] at hRd
  have hS : E ((-(1/4:ℝ)),(-(1/2:ℝ)) • Q) = -(1/4:ℝ)*(Δ H) x := by
    rw [show ((-(1/4:ℝ)),(-(1/2:ℝ)) • Q) =
      (-(1/4:ℝ)) • ((1:ℝ),(0:V ι)) + (-(1/2:ℝ)) • ((0:ℝ),Q) by ext <;> simp,
      map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hR,show E (0,Q)=directional H Q x from hE x Q]
    ring
  have hZz : ((0:ℝ),(1/2:ℝ) • z)=(1/2:ℝ) • z' := by ext <;> simp [z']
  have h2 := initial_tested_second_chain_zero hk ha hU hsc hLip x₀ hmode hb he A hA₀ hDt (x,z) u
  refine h2.congr_deriv ?_
  change (fderiv ℝ (fderiv ℝ G) (J x) ((0:ℝ),(1/2:ℝ) • z)) ((0:ℝ),(1/2:ℝ) • z)
    + E ((-(1/4:ℝ)),(-(1/2:ℝ)) • Q) = _
  simp only [hS,hZz,map_smul,smul_apply,smul_eq_mul,hEE]
  ring


set_option maxHeartbeats 1000000 in
/-- Actual (not postulated) conditional second-order force energy on
the original Gaussian input. The tested Hessian price is preserved. -/
theorem initial_tested_second_origin_gaussian_energy {U : V ι→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→V ι→V ι→V ι) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (x u : V ι) :
    let F := scaledPotential U a
    let T := Icc (0:ℝ) 1
    let q := fun z v => inner ℝ (axisForceRead U a A Prod.fst Prod.snd v (x,z)) u
    let D₂ := fun z => derivWithin (deriv (q z)) T 0
    MemLp D₂ 2 (stdGaussian (V ι)) ∧
    (∫ z, (D₂ z)^2 ∂stdGaussian (V ι)) ≤
      8*a*ColdStartV13.V13PosteriorForce.observationHessian F 1 x u := by
  intro F T q D₂
  let μ := gibbs F
  let H := directional (smoothedPotential μ 1) u
  let B := fderiv ℝ (fderiv ℝ H) x
  let C := fun i j : ι => directional (directional H (basisDir i)) (basisDir j) x
  let c := -(∑ i, C i i)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hZ
  have hP : ContDiff ℝ 3 (smoothedPotential μ 1) := by
    have hJ := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 3
    have hS : ContDiff ℝ 3 (fun q : V ι => ((1:ℝ),q)) := contDiff_const.prodMk contDiff_id
    have hM : MapsTo (fun q : V ι => ((1:ℝ),q)) univ
        (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => show (0:ℝ)<1 from one_pos
    exact contDiffOn_univ.mp (hJ.comp hS.contDiffOn hM)
  have hH : ContDiff ℝ 2 H :=
    directional_contDiff (n:=2) (by convert hP using 1; norm_num) u
  have hQuadr (z : V ι) :
      directional (directional H z) z x = ∑ i, z i*row C i z := by
    rw [← directionalHess_pair hH x z z]
    change B z z = _
    have hrow (i : ι) : B z (basisDir i) = row C i z := by
      rw [row_eq]
      calc
        _ = B (∑ j, z j • basisDir j) (basisDir i) :=
          congrArg (fun z => B z (basisDir i)) (basisDir_sum z).symm
        _ = ∑ j, z j * B (basisDir j) (basisDir i) := by
          simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul]
        _ = _ := by
          apply sum_congr rfl
          intro j _
          rw [show B (basisDir j) (basisDir i)=C i j from directionalHess_pair hH x _ _]
          exact mul_comm ..
    calc
      _ = B z (∑ i, z i • basisDir i) := congrArg (B z) (basisDir_sum z).symm
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,hrow]
  have hTrace : -(Δ H) x = c := by
    rw [laplacian_as_sum (EuclideanSpace.basisFun ι ℝ) hH]
    simp only [c,C,EuclideanSpace.basisFun_apply]
    rfl
  have hD (z : V ι) : D₂ z = (1/4:ℝ)*(c+∑ i, z i*row C i z) := by
    have h := (initial_tested_second_is_centered hk ha hU hsc hLip x₀ hmode hb he A hA₀ hDt x z u
      ).derivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp))
    change D₂ z = (1/4:ℝ)*(directional (directional H z) z x - (Δ H) x) at h
    rw [h,hQuadr,sub_eq_add_neg,hTrace,add_comm]
  have hC (i j : ι) : C i j = C j i :=
    congrFun (directional_directional_symm hH (basisDir i) (basisDir j)) x
  have hCprod : (∑ i, ∑ j, C i j*C j i) = ∑ i, ∑ j, (C i j)^2 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [show C j i = C i j from hC j i,pow_two]
  have hG : PolyGrowth (fun z => c+∑ i, z i*row C i z) :=
    (growth_const c).add (growth_finset_sum univ _ fun i _ =>
      (growth_coord i).mul (row_growth C i).value)
  have hCont : Continuous (fun z => c+∑ i, z i*row C i z) :=
    continuous_const.add (continuous_finsetSum univ fun i _ =>
      (EuclideanSpace.proj i).continuous.mul (row_contDiff C i (n:=1)).continuous)
  refine ⟨?_,?_⟩
  · rw [funext hD,←ColdStartV13.GaussianSobolev.gaussian_eq_stdGaussian]
    exact (hG.memLp_two hCont.measurable).const_mul _
  · have hEst : (∑ i, ∑ j, (C i j)^2) ≤ (64*a)*
        ColdStartV13.V13PosteriorForce.observationHessian F 1 x u := by
      simpa only [C,ColdStartV13.GainHeatHessian.hessEntry,one_pow,div_one] using
        (v13_tested_hessian_spatial_energies hk ha (ρ:=1) one_pos le_rfl hU hsc hLip x₀ hmode x u).1
    calc
      _ = (1/8:ℝ)*(∑ i, ∑ j, (C i j)^2) := by
        simp_rw [hD,mul_pow]
        rw [integral_const_mul,affine_quadratic_gaussian_energy,hCprod]
        simp only [c,neg_add_cancel,zero_pow (by norm_num : (2:ℕ)≠0),zero_add]
        ring
      _ ≤ _ := by linarith only [hEst]

end
end ColdStartV13.InitialForceSecondOrigin
