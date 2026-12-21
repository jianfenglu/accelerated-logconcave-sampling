import ColdStartV13.InitialAxisParameter
import ColdStartV13.InitialForceTimeL2
import ColdStartV13.ClockSliceL2

/-! Time differentiability of the actual tested initial force on the
original independent product tape. Dominating slopes do not require any
higher-order time derivative or a compact truncation of the tape. -/
namespace ColdStartV13.InitialForceLpDerivative
open Set Filter Function MeasureTheory ProbabilityTheory InnerProductSpace Finset
open scoped Topology ENNReal NNReal Laplacian
open ColdStartV13.InitialAxisL2Fit ColdStartV13.InitialAxisOriginalProfile ColdStartV13.InitialAxisParameter
open ColdStartV13.InitialForceHeatAdjoint ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ForceMixing ColdStartV13.GainHeatTilt
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherSpatialCalculus ColdStartV13.GainHeatSpatialEnergy
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockSliceL2
open private weighted_hess_divergence directional_coordinates from ColdStartV13.GainHeatTilt

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1100000 in
/-- Exact spatial bounds used only to dominate the normalized time slopes. -/
theorem tested_spatial_and_trace_bound {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y u : V ι) :
    let F := scaledPotential U a
    let P := smoothedPotential (gibbs F) ρ
    let H := directional P u
    (∀ z, ‖directional H z y‖ ≤ a*‖u‖*‖z‖) ∧
      ‖(Δ H) y‖ ≤ (8*a/ρ)*‖u‖*Fintype.card ι := by
  intro F P H
  let μ := gibbs F
  let f := meanForce μ F ρ
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hSc : ContDiff ℝ 1 (fun q : V ι => Real.sqrt a • q) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hSc
  have hG : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hP : ContDiff ℝ 3 P := by
    have hJ := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 3
    have hS : ContDiff ℝ 3 (fun q : V ι => (ρ,q)) := contDiff_const.prodMk contDiff_id
    have hM : MapsTo (fun q : V ι => (ρ,q)) univ
        (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hJ.comp hS.contDiffOn hM)
  have hH : ContDiff ℝ 2 H :=
    directional_contDiff (n:=2) (by convert hP using 1; norm_num) u
  have hfu : H = (toDual ℝ (V ι) u) ∘ f := by
    funext q
    change directional P u q = inner ℝ u (meanForce μ F ρ q)
    rw [meanForce_eq_gradient_smoothed hF hG hZ hρ q,real_inner_comm,inner_gradient_left]
    rfl
  have hfL : LipschitzWith K f :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode ρ hρ hρ1
  have hfD : DifferentiableAt ℝ f y := by
    rw [show f = gradient P from funext (meanForce_eq_gradient_smoothed hF hG hZ hρ)]
    exact ((toDual ℝ (V ι)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt).comp y
      ((hP.fderiv_right (m:=1) (by norm_num)).differentiable_one y)
  constructor
  · intro z
    unfold directional
    rw [hfu, ((toDual ℝ (V ι) u).hasFDerivAt.comp y hfD.hasFDerivAt).fderiv]
    change ‖inner ℝ u (fderiv ℝ f y z)‖ ≤ _
    calc
      _ ≤ ‖u‖ * ‖fderiv ℝ f y z‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (a*‖z‖) := mul_le_mul_of_nonneg_left
        (((fderiv ℝ f y).le_opNorm z).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hfL) (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  · let L (i j : ι) := directional (directional H (basisDir i)) (basisDir j) y
    have hB := (v13_tested_hessian_spatial_energies hk ha hρ hρ1 hU hsc hLip x₀ hmode y u).1
    change (∑ i, ∑ j, (L i j)^2) ≤ (64*a/ρ^2) * _ at hB
    have hHP := (ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature hk ha hρ hρ1
      hsc (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1
    have hQ : ColdStartV13.V13PosteriorForce.observationHessian F ρ y u ≤ a*‖u‖^2 :=
      (hHP y u).2
    have hSq (i : ι) : (L i i)^2 ≤ ((8*a/ρ)*‖u‖)^2 := calc
      _ ≤ ∑ j, (L i j)^2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)
      _ ≤ ∑ j, ∑ k, (L j k)^2 := single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
        (mem_univ i)
      _ ≤ (64*a/ρ^2) * (a*‖u‖^2) := hB.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
      _ = _ := by field_simp; ring
    have hEq : (Δ H) y = ∑ i, L i i := by
      rw [laplacian_as_sum (EuclideanSpace.basisFun ι ℝ) hH]
      simp only [L,EuclideanSpace.basisFun_apply]
      rfl
    rw [hEq]
    calc
      _ ≤ ∑ i, ‖L i i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, (8*a/ρ)*‖u‖ := sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact abs_le_of_sq_le_sq (hSq i) (by positivity)
      _ = _ := by simp [mul_comm]

set_option maxHeartbeats 1000000 in
/-- The physical half-axis derivative has a pointwise affine envelope on
the original input position and original standard-Gaussian coordinate. -/
theorem initial_tested_time_has_envelope {U : V ι→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (ha1 : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hAC : Continuous (fun p : Joint (V ι) => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (u : V ι) :
    let Q := axisForceRead U a A (Prod.fst : V ι×V ι→V ι) Prod.snd
    let q := fun v p => inner ℝ (Q v p) u
    ∃ D ≥ (0:ℝ), ∀ p,
      let B := 2*(D+a*(‖p.1‖+‖p.2‖/2))
      (∀ v∈Icc (0:ℝ) 1, ‖Q v p‖≤B) ∧
      (∀ v∈Ioo (0:ℝ) 1, HasDerivAt (fun w => q w p) (deriv (fun w => q w p) v) v ∧
        ‖deriv (fun w => q w p) v‖ ≤ a*‖u‖*(‖p.2‖+B+4*Fintype.card ι)) := by
  intro Q q
  obtain ⟨_,D,hD,hB⟩ := axis_envelope hk ha ha1 hU hsc hLip x₀ hmode hb he A hAC hA₀ hDt
  refine ⟨D,hD,fun p => ⟨fun v hv => hB v hv p,?_⟩⟩
  let B := 2*(D+a*(‖p.1‖+‖p.2‖/2))
  let Gv := fun v : ℝ => A (v/2) 0 p.1 p.2
  have hPath (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :=
    actual_initial_force_hasDerivAt hk ha hU hsc hLip x₀ hmode hb he A hDt p hv
  have hAB (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ‖Gv v‖ ≤ ‖p.2‖+B/2 := by
    have h' := Convex.norm_image_sub_le_of_norm_deriv_le (f:=Gv)
      (fun s hs => (hPath s hs).1.differentiableAt) (C:=B/2) (fun s hs => by
        rw [(hPath s hs).1.deriv,norm_smul]
        norm_num only [Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
        have hp : ‖axisForceRead U a A Prod.fst Prod.snd s p‖ ≤ B := hB s hs p
        linarith only [hp]) (convex_Icc (0:ℝ) 1) (show (0:ℝ)∈Set.Icc (0:ℝ) 1 by norm_num) hv
    have hG0 : Gv 0=p.2 := by simp [Gv,hA₀]
    rw [hG0,sub_zero,Real.norm_of_nonneg hv.1] at h'
    have hBn : 0≤B := by dsimp [B]; positivity
    have hh : ‖Gv v-p.2‖≤B/2 := h'.trans (mul_le_of_le_one_right (by positivity) hv.2)
    exact (norm_le_norm_sub_add (Gv v) p.2).trans
      ((add_le_add hh (le_rfl : ‖p.2‖≤‖p.2‖)).trans_eq (add_comm ..))
  intro v hv
  have hv' := Ioo_subset_Icc_self hv
  let F := scaledPotential U a
  let μ := gibbs F
  let ρ := rad v
  let z := Gv v
  let y := axisCenter A Prod.fst Prod.snd v p
  let P := smoothedPotential μ ρ
  let H := directional P u
  let h := fun s : ℝ => q s p
  have hd : DifferentiableAt ℝ h v := by
    have hq := (hPath v hv').2.2.differentiableAt
    change DifferentiableAt ℝ (fun s => inner ℝ (Q s p) u) v
    exact ((toDual ℝ (V ι) u).differentiableAt.comp v hq).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => real_inner_comm ..)
  refine ⟨hd.hasDerivAt,?_⟩
  have hρ1 : ρ≤1 := Real.sqrt_le_one.mpr (by nlinarith : 1-(v/2)^2≤1)
  have hρhalf : 1/2≤ρ := (Real.le_sqrt_of_sq_le (by norm_num : (1/2:ℝ)^2≤3/4)).trans (radius_exact hv').1
  have hρ : 0<ρ := by linarith
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hSc : ContDiff ℝ 1 (fun q : V ι => Real.sqrt a • q) := by fun_prop
  have hF : ContDiff ℝ 1 F := hU.comp hSc
  have hG : LipschitzWith K (gradient F) :=
    ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hP : ContDiff ℝ 3 P := by
    have hJ := ColdStartV13.HeatMomentJoint.smoothed_potential_joint_contDiffOn μ 3
    have hS : ContDiff ℝ 3 (fun q : V ι => (ρ,q)) := contDiff_const.prodMk contDiff_id
    have hM : MapsTo (fun q : V ι => (ρ,q)) univ
        (ColdStartV13.HeatMomentJoint.positiveVariance (V ι)) := fun _ _ => hρ
    exact contDiffOn_univ.mp (hJ.comp hS.contDiffOn hM)
  have hH : ContDiff ℝ 2 H :=
    directional_contDiff (n:=2) (by convert hP using 1; norm_num) u
  let t := v/2
  let α := fun s : ℝ => A s 0 p.1 p.2
  let raw := fun s : ℝ => inner ℝ (meanForce μ F (Real.sqrt (1-s^2)) (p.1+s • α s)) u
  have ht : 0<t := by dsimp [t]; linarith [hv.1]
  have ht1 : t<1 := by dsimp [t]; linarith [hv.2]
  have htI : t∈Ioo (-b) b := ⟨by linarith,by dsimp [t]; linarith [hv.2]⟩
  have hα : HasDerivAt α (-(1:ℝ) • meanForce μ F (1*Real.sqrt (1-t^2)) (p.1+(1*t) • α t)) t := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),sub_zero] using hDt t htI 0 (by simpa using he.le) p.1 p.2
  have hRawD : DifferentiableAt ℝ raw t := by
    have hR : DifferentiableAt ℝ (fun s : ℝ => Real.sqrt (1-s^2)) t := by
      apply DifferentiableAt.sqrt (by fun_prop)
      nlinarith [mul_pos (sub_pos.mpr ht1) (show 0<1+t by linarith)]
    have hCenter : DifferentiableAt ℝ (fun s : ℝ => p.1+s • α s) t :=
      (differentiableAt_id.smul hα.differentiableAt).const_add _
    have hFc := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
    have hPt : (ρ,y)∈Ioi (0:ℝ) ×ˢ (univ : Set (V ι)) := ⟨hρ,mem_univ _⟩
    have hFD := ((hFc (ρ,y) hPt).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)).differentiableAt one_ne_zero
    exact ((toDual ℝ (V ι) u).differentiableAt.comp t
      (hFD.comp t (hR.prodMk hCenter))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => real_inner_comm ..)
  have hRescale : deriv h v = (1/2)*deriv raw t := by
    have hi := hRawD.hasDerivAt.scomp v ((hasDerivAt_id v).div_const 2)
    simp only [id_eq,one_div,smul_eq_mul] at hi
    have hh : h = raw ∘ (fun s : ℝ => s/2) := by
      funext s
      change inner ℝ (meanForce μ F (Real.sqrt (1-(s/2)^2))
        (p.1+(s/2) • α (s/2))) u = _
      rfl
    rw [hh]
    simpa only [one_div] using hi.deriv
  have hDiv := actual_axis_tested_deriv_time_weighted hk ha (r:=1) (by norm_num) ht.le ht1
    hU hsc hLip x₀ hmode p.1 u α hα
  simp only [one_mul] at hDiv
  change t*deriv raw t = ColdStartV13.WeightedRowBochner.divergence
    (tiltPotential P p.1 t) (tiltGrad H p.1 t) z at hDiv
  rw [weighted_hess_divergence P H (hP.differentiable (by norm_num)) hH p.1 z t] at hDiv
  change t*deriv raw t = t*directional H z y +
    t^2*(∑ i : ι, directional P (basisDir i) y*directional H (basisDir i) y) -t^2*(Δ H) y at hDiv
  have hQy : Q v p = gradient P y := meanForce_eq_gradient_smoothed hF hG hZ hρ y
  have hCoord (i : ι) : (Q v p).ofLp i=directional P (basisDir i) y := by
    have hi : inner ℝ (Q v p) (basisDir i)=(Q v p).ofLp i := by
      unfold basisDir
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [← hi,hQy,inner_gradient_left]
    rfl
  have hSum : (∑ i : ι, directional P (basisDir i) y*directional H (basisDir i) y) =
      directional H (Q v p) y := by rw [directional_coordinates H y (Q v p)]; simp_rw [hCoord]
  rw [hSum] at hDiv
  have hEq : deriv h v = (1/2)*directional H z y +
      (v/4)*directional H (Q v p) y-(v/4)*(Δ H) y := by
    have hcan : deriv raw t = directional H z y + t*directional H (Q v p) y-t*(Δ H) y := by
      apply mul_left_cancel₀ ht.ne'
      linear_combination hDiv
    rw [hRescale,hcan]
    dsimp [t]
    ring
  have hs := tested_spatial_and_trace_bound hk ha hρ hρ1 hU hsc hLip x₀ hmode y u
  have htr : ‖(Δ H) y‖ ≤ (16*a)*‖u‖*Fintype.card ι := by
    refine hs.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (Nat.cast_nonneg _))
    exact (div_le_iff₀ hρ).mpr (by nlinarith [mul_le_mul_of_nonneg_left hρhalf ha.le])
  have hQn : ‖Q v p‖≤B := hB v hv' p
  have hz : ‖z‖ ≤ ‖p.2‖+B/2 := hAB v hv'
  have hBnon : 0≤B := by dsimp [B]; positivity
  change ‖deriv h v‖ ≤ _
  rw [hEq]
  calc
    _ ≤ ‖(1/2)*directional H z y‖ + ‖(v/4)*directional H (Q v p) y‖ + ‖(v/4)*(Δ H) y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (1/2)*(a*‖u‖*(‖p.2‖+B/2)) + (1/4)*(a*‖u‖*B) + (1/4)*((16*a)*‖u‖*Fintype.card ι) := by
      simp only [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),
        Real.norm_of_nonneg (by linarith [hv.1] : 0≤v/4)]
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ((hs.1 z).trans (mul_le_mul_of_nonneg_left hz (by positivity)))
          (by norm_num))
        (mul_le_mul (by linarith [hv.2]) ((hs.1 _).trans (mul_le_mul_of_nonneg_left hQn (by positivity)))
          (norm_nonneg _) (by norm_num)))
        (mul_le_mul (by linarith [hv.2]) htr (norm_nonneg _) (by norm_num))
    _ ≤ a*‖u‖*(‖p.2‖+B+4*Fintype.card ι) := by
      nlinarith only [mul_nonneg (show 0≤a*‖u‖ by positivity)
        (show 0≤(‖p.2‖+B)/2 by positivity)]

omit [DecidableEq ι] in
private theorem measurable_test {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω→V ι} (hf : Measurable f) (u : V ι) :
    Measurable (fun p => inner ℝ (f p) u) := by
  have he : (fun p => inner ℝ (f p) u) = (toDual ℝ (V ι) u) ∘ f :=
    funext fun p => real_inner_comm ..
  rw [he]
  exact (toDual ℝ (V ι) u).continuous.measurable.comp hf


omit [DecidableEq ι] in
private theorem measurable_test_slices {Ω : Type*} [MeasurableSpace Ω]
    (Q : ℝ→Ω→V ι) (hQ : Measurable (uncurry Q)) (u : V ι) (v : ℝ) :
    Measurable (fun p => inner ℝ (Q v p) u) := by
  let φ : Ω→ℝ×Ω := fun p => (v,p)
  have hφ : Measurable φ := measurable_const.prodMk measurable_id
  have hq : Measurable (Q v) := by
    change Measurable (uncurry Q ∘ φ)
    exact hQ.comp hφ
  exact measurable_test hq u

set_option maxHeartbeats 600000 in
private theorem scalar_L2_of_dominated_profile {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : ℝ→Ω→ℝ) (hqM : ∀ v, Measurable (q v))
    (B C : Ω→ℝ) (hB : MemLp B 2 μ) (hC : MemLp C 2 μ)
    (hQb : ∀ v∈Icc (0:ℝ) 1, ∀ p, ‖q v p‖≤B p)
    (hE : ∀ p, ∀ v∈Ioo (0:ℝ) 1,
      HasDerivAt (fun w=>q w p) (deriv (fun w=>q w p) v) v ∧
      ‖deriv (fun w=>q w p) v‖ ≤ C p) :
    ∃ P : ℝ→Lp ℝ 2 μ, (∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[μ] q v) ∧
      ∀ v∈Ioo (0:ℝ) 1, ∃ hd : MemLp (fun p=>deriv (fun s => q s p) v) 2 μ,
        HasDerivAt P (hd.toLp (fun p=>deriv (fun s => q s p) v)) v := by
  let f := fun v => if v∈Icc (0:ℝ) 1 then q v else 0
  have hfM (v : ℝ) : Measurable (f v) := by
    by_cases hv : v∈Icc (0:ℝ) 1
    · simp only [f,ite_eq_left hv]
      exact hqM v
    · simp only [f,ite_eq_right hv,Pi.zero_def]
      exact measurable_const
  have hf (v : ℝ) : MemLp (f v) 2 μ := by
    by_cases hv : v∈Icc (0:ℝ) 1
    · apply hB.mono' (hfM v).aestronglyMeasurable
      exact ae_of_all _ fun p => by
        rw [show f v p = q v p from by simp only [f,ite_eq_left hv]]
        exact hQb v hv p
    · simpa only [f,ite_eq_right hv] using (MemLp.zero : MemLp (0 : Ω→ℝ) 2 μ)
  refine ⟨fun v => (hf v).toLp (f v),fun v hv => ?_,?_⟩
  · simpa only [f,ite_eq_left hv] using (hf v).coeFn_toLp
  · intro t ht
    have hF (v : ℝ) (hv : v∈Ioo (0:ℝ) 1) (p : Ω) :
        HasDerivAt (fun w=>f w p) (deriv (fun w=>q w p) v) v := by
      apply (hE p v hv).1.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hv] with w hw
      simp only [f,ite_eq_left (Ioo_subset_Icc_self hw)]
    let g := fun p => deriv (fun w=>q w p) t
    have hg : Measurable g := by
      apply measurable_of_tendsto_metrizable' (𝓝[≠] t)
        (f:=fun v p => slope (fun w=>f w p) t v)
      · intro v
        simp only [slope_def_module]
        change Measurable ((v-t)⁻¹ • (f v-f t))
        exact ((hfM v).sub (hfM t)).const_smul _
      · exact tendsto_pi_nhds.mpr fun p => (hF t ht p).tendsto_slope
    have hg₂ : MemLp g 2 μ := hC.mono' hg.aestronglyMeasurable (ae_of_all _ fun p =>
      (hE p t ht).2)
    refine ⟨hg₂, toLp_hasDerivAt_of_dominated_slope hf hg₂ (fun p => (2*C p)^2) ?_ ?_
      (ae_of_all _ (hF t ht))⟩
    · exact (memLp_two_iff_integrable_sq ((hC.const_mul 2).aestronglyMeasurable)).1 (hC.const_mul 2)
    · filter_upwards [(nhdsWithin_le_nhds : (𝓝[≠] t)≤𝓝 t) (isOpen_Ioo.mem_nhds ht),
        (self_mem_nhdsWithin : ({t} : Set ℝ)ᶜ ∈ 𝓝[≠] t)] with v hv hne
      exact ae_of_all _ fun p => by
        have hF' (w : ℝ) (hw : w∈Ioo (0:ℝ) 1) :
            ‖deriv (fun v=>f v p) w‖≤C p := by
          rw [(hF w hw p).deriv]
          exact (hE p w hw).2
        have hMV := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w hw => (hF w hw p).differentiableAt) hF' (convex_Ioo (0:ℝ) 1) ht hv
        have hS : ‖slope (fun v=>f v p) t v‖≤C p := by
          rw [slope_def_module,norm_smul,norm_inv]
          refine (mul_le_mul_of_nonneg_left hMV (by positivity)).trans_eq ?_
          rw [mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)),mul_one]
        have hTot := (norm_sub_le (slope (fun v=>f v p) t v) (g p)).trans
          (add_le_add hS ((hE p t ht).2))
        exact pow_le_pow_left₀ (norm_nonneg _) (hTot.trans_eq (by ring_nf)) _


set_option maxHeartbeats 600000 in
/-- The canonical product-tape representatives of the original tested
force are Fréchet differentiable in L² at each interior normalized time. -/
theorem actual_initial_tested_force_L2_hasDerivAt {U : V ι→ℝ} {κ a b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (ha1 : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hAC : Continuous (fun p : Joint (V ι) => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (u : V ι) (m : Measure (V ι)) [IsProbabilityMeasure m] (hm : MemLp (id : V ι→V ι) 2 m) :
    let Q := axisForceRead U a A (Prod.fst : V ι×V ι→V ι) Prod.snd
    let q := fun v p => inner ℝ (Q v p) u
    let μ := m.prod (stdGaussian (V ι))
    ∃ P : ℝ→Lp ℝ 2 μ,
      (∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[μ] q v) ∧
      ∀ v∈Ioo (0:ℝ) 1, ∃ hd : MemLp (fun p=>deriv (fun s => q s p) v) 2 μ,
        HasDerivAt P (hd.toLp (fun p=>deriv (fun s => q s p) v)) v := by
  classical
  intro Q q μ
  obtain ⟨D,hD,hE⟩ := initial_tested_time_has_envelope hk ha ha1 hU hsc hLip x₀ hmode hb he A hAC hA₀ hDt u
  let B := fun p : V ι×V ι => 2*(D+a*(‖p.1‖+‖p.2‖/2))
  let C := fun p : V ι×V ι => a*‖u‖*(‖p.2‖+B p+4*Fintype.card ι)
  have hX : MemLp (Prod.fst : V ι×V ι→V ι) 2 μ := hm.comp_fst _
  have hG : MemLp (Prod.snd : V ι×V ι→V ι) 2 μ := IsGaussian.memLp_two_id.comp_snd _
  have hB : MemLp B 2 μ := by
    have h' := ((memLp_const (μ:=μ) (p:=2) D).add
      ((hX.norm.add (hG.norm.const_smul ((2:ℝ)⁻¹))).const_smul a)).const_smul (2:ℝ)
    change MemLp (fun p : V ι×V ι => (2:ℝ) • (D+a • (‖p.1‖+(2:ℝ)⁻¹ • ‖p.2‖))) 2 μ at h'
    simpa only [B,smul_eq_mul,div_eq_mul_inv,mul_comm ((2:ℝ)⁻¹)] using h'
  have hC : MemLp C 2 μ :=
    ((hG.norm.add hB).add (memLp_const _)).const_mul _
  have hQ : Measurable (uncurry Q) :=
    (initial_axis_joint hk ha hU hsc hLip x₀ hmode A hAC).measurable
  refine scalar_L2_of_dominated_profile μ q (measurable_test_slices Q hQ u) (fun p => B p*‖u‖) C
    (hB.mul_const ‖u‖) hC ?_ ?_
  · intro v hv p
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hE p).1 v hv) (norm_nonneg _))
  · intro p v hv
    exact (hE p).2 v hv

end
end ColdStartV13.InitialForceLpDerivative
