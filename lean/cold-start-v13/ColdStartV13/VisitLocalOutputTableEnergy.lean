import ColdStartV13.VisitLocalMomentumTableEnergy
import ColdStartV13.LocalOutputClockEnergy
import ColdStartV13.ObservationDerivatives

/-!
# The physical output read in the fitted local residual

This is the central-angle terminal-gain row of the same ordered
comparison table. Both marks are differentiated in their Hilbert
product while keeping the entering center fixed. The two tested cuts
charge only the physical table and terminal posterior Hessians.
-/
open private ColdStartV13.VisitCoefficients.thetaW_bound ColdStartV13.VisitCoefficients.sizes_le from ColdStartV13.VisitCoefficients
namespace ColdStartV13.VisitLocalOutputTableEnergy

open Set Finset MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.GaussianConvolution ColdStartV13.ObservationDerivatives
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitLocalMomentumTableEnergy
open scoped ContDiff InnerProduct NNReal

noncomputable section

variable {ι : Type} [Fintype ι]
variable {p : ℕ} {q L r : ℝ}

def outputCentre (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) : V ι :=
  x+(r*endpoint (q^2)) • fittedC F hr hr1 u (x,WithLp.ofLp A)

def tableEnergy (μ : Measure (V ι)) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (A : Marks (V ι)) (w : V ι) : ℝ :=
  ∑ j, smoothHessian μ (r*scale p (q^2) L j) (localFibreY F hr hr1 x A j) w w

def outputEnergy (μ : Measure (V ι)) (F : Frame p q L (V ι)) (hr : 0<r) (hr1 : r≤1)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) (w : V ι) : ℝ :=
  smoothHessian μ (r*q^2) (outputCentre F hr hr1 x u A) w w

theorem actual_output_centre_at_node (hp : 1≤p) (F : Frame p q L (V ι)) (hr : 0<r)
    (hr1 : r≤1) (x : V ι) (A : Marks (V ι)) (i : Clock p) :
    localFibreY F hr hr1 x A (outIndex i)=
      outputCentre F hr hr1 x (ColdStartV13.Quadrature.node ((2^p)^2) i) A := by
  let j := outIndex i
  obtain ⟨ht,hθ⟩ := out_coords hp i (q^2) L
  have h := F.localSolve_eq r hr hr1 x A.fst A.snd j
  change tAt p (q^2) j = endpoint (q^2) at ht
  change θAt p (q^2) L j = 0 at hθ
  have hA (k : Cube p) : localMatrix p q L r j k = (r*endpoint (q^2)) *
      thetaW p r (1/2) (q^2) L (ColdStartV13.Quadrature.node ((2^p)^2) i) 1 (1/2) k := by
    change (r*tAt p (q^2) j)*thetaW p r (1/2) (q^2) L
      (ColdStartV13.Quadrature.node ((2^p)^2) j.1) (ColdStartV13.Quadrature.node (2^p) j.2.1)
      (ColdStartV13.Quadrature.node (2^p) j.2.2) k +
      (r*θAt p (q^2) L j)*thetaG p r (1/2) (q^2) L
      (ColdStartV13.Quadrature.node ((2^p)^2) j.1) (ColdStartV13.Quadrature.node (2^p) j.2.2) k = _
    rw [ht,hθ,mul_zero,zero_mul,add_zero]
    change _ * thetaW p r (1/2) (q^2) L (ColdStartV13.Quadrature.node ((2^p)^2) i)
      (ColdStartV13.Quadrature.node (2^p) (2^p)) (ColdStartV13.Quadrature.node (2^p) (2^p/2)) k = _
    rw [last_node,mid_node hp]
  have hRF : localRight p q L r x A.fst A.snd j = x+(r*endpoint (q^2)) • A.fst := by
    simp [localRight,ht,hθ]
  change F.localSolve r hr hr1 x A.fst A.snd j = _
  rw [h,hRF,outputCentre,fittedC]
  simp only [hA,mul_smul,← Finset.smul_sum,smul_add,add_assoc]
  rfl

set_option maxHeartbeats 850000 in
private theorem actual_spatial_force_adjoint_eq {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hρ : 0<ρ)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (y : V ι) :
    let F := scaledPotential U a
    let μ := gibbs F
    let D := fderiv ℝ (meanForce μ F ρ) y
    D.adjoint = D := by
  intro F μ D
  let P := smoothedPotential μ ρ
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_id.const_smul (Real.sqrt a))
  have hL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero)
    hLip (⟨a,ha.le⟩:NNReal)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode
    (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let _ : IsProbabilityMeasure μ := gibbs_probability hZ
  have hP : ContDiff ℝ 2 P := smoothedPotential_contDiff μ hρ
  have he := (meanForce_hasFDerivAt hF hL hZ hρ y).fderiv
  apply (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_).adjoint_eq
  intro v w
  change inner ℝ ((fderiv ℝ (meanForce μ F ρ) y) v) w =
    inner ℝ v ((fderiv ℝ (meanForce μ F ρ) y) w)
  rw [he]
  change inner ℝ ((toDual ℝ (V ι)).symm ((fderiv ℝ (fderiv ℝ P) y) v)) w =
    inner ℝ v ((toDual ℝ (V ι)).symm ((fderiv ℝ (fderiv ℝ P) y) w))
  rw [toDual_symm_apply,real_inner_comm ((toDual ℝ (V ι)).symm _) v,toDual_symm_apply]
  exact hP.contDiffAt.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) v w

def pureOutputReadSize (p : ℕ) (q L r u : ℝ) : ℝ :=
  4*r * ∑ j, |thetaW p r (1/2) (q^2) L u 1 (1/2) j|

set_option maxHeartbeats 2300000 in
/-- Literal derivative of F′ for the fitted central-angle terminal read:
the position mark splits into its unchanged W input and the actual
implicit force correction. No extra derivative cap is assumed. -/
theorem actual_fitted_output_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (x : V ι) (u : ℝ) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := tableEnergy μ F hr hr1 x A
    let P := outputEnergy μ F hr hr1 x u A
    let D := fderiv ℝ (fun B : Marks (V ι) => outForce F r x (fittedC F hr hr1 u (x,WithLp.ofLp B))) A
    let C := r*(1+pureOutputReadSize p q L r u * a)
    ‖D‖≤C*a ∧
      (∀ v : Marks (V ι), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd+P v.fst+P v.snd))) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*P w)) := by
  intro μ H P D C
  let f := outForce F r x
  let Y := fun B : Marks (V ι)=>fittedC F hr hr1 u (x,WithLp.ofLp B)
  let c := thetaW p r (1/2) (q^2) L u 1 (1/2)
  let Q := fun B : Marks (V ι)=>∑ j,c j • localFibreQ F hr hr1 x B j
  let B₁ := WithLp.fstL 2 ℝ (V ι) (V ι)
  let Qd := fderiv ℝ Q A
  let J := fderiv ℝ f (Y A)
  let C₀ := pureOutputReadSize p q L r u
  have hC₀ : 0≤C₀ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have hQ (j : Cube p) : ContDiff ℝ 1 (fun B : Marks (V ι)=>localFibreQ F hr hr1 x B j) := by
    have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
      rw [hForce]
      exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
    exact (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp
      (contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ (V ι) (V ι)).contDiff)
  have hc : Y=fun B=>B₁ B+Q B := rfl
  have hY : HasFDerivAt Y (B₁+Qd) A := by
    rw [hc]
    exact B₁.hasFDerivAt.add ((ContDiff.sum (fun j _=>(hQ j).const_smul (c j))).differentiable one_ne_zero A).hasFDerivAt
  let ρ := r*q^2
  let b := r*endpoint (q^2)
  let Z := outputCentre F hr hr1 x u A
  let G := meanForce μ (scaledPotential U a) ρ
  let T := fderiv ℝ G Z
  have hρ : 0<ρ := mul_pos hr (sq_pos_of_pos F.q_pos)
  have hρ1 : ρ≤1 := (mul_le_of_le_one_right hr.le (F.q_ceil.trans (by norm_num))).trans hr1
  have hb : 0≤b := mul_nonneg hr.le (Real.sqrt_nonneg _)
  have hbr : b≤r := mul_le_of_le_one_right hr.le (endpoint_le_one _)
  have hf : HasFDerivAt f (b • T) (Y A) := by
    have he : f = fun w => G (x+b • w) := by funext w; simp only [f,outForce,hForce,G,ρ,b,μ]
    rw [he]
    have hh := ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode ρ hρ 1
    have hd := ((hh.differentiable one_ne_zero Z).hasFDerivAt.comp (Y A)
      (((hasFDerivAt_id (𝕜:=ℝ) (Y A)).const_smul b).const_add x))
    apply hd.congr_fderiv
    ext1 v
    exact T.map_smul b v
  have hJD : J=b • T := hf.fderiv
  have hL := GainActualForwardClock.actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode ρ hρ hρ1
  have hJ : ‖J‖≤r*a := by
    have hh := ((ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode ρ hρ 1).differentiable one_ne_zero Z).hasFDerivAt.le_of_lipschitz hL
    rw [hJD,norm_smul,Real.norm_of_nonneg hb]
    exact mul_le_mul hbr hh (norm_nonneg _) hr.le
  have hJs : J.adjoint=J := by
    rw [hJD,map_smulₛₗ]
    rw [show T.adjoint=T from actual_spatial_force_adjoint_eq hk ha hρ hU hsc hLip x₀ hmode Z]
    rfl
  have hP (w : V ι) : 0≤P w := by
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha hρ hρ1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 Z w).1
  have hHp (w : V ι) : 0≤H w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc (hU.differentiable one_ne_zero)
        hLip x₀ hmode).2.1 (localFibreY F hr hr1 x A j) w).1
  have hJa (w : V ι) : ‖J.adjoint w‖≤r*Real.sqrt (a*P w) := by
    have hh := LocalOutputClockEnergy.actual_outForce_adjoint_energy hk ha hr hr1 hU hsc hLip x₀ hmode
      F hForce x (Y A) w
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt (mul_nonneg ha.le (hP w))]
    calc
      _ ≤ a*r^2*P w := hh
      _ = _ := by ring
  have hY₀ : ‖B₁‖≤1 := opNorm_le_bound _ zero_le_one fun v => by
    simpa only [B₁,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (V ι) v
  have hQc := physical_local_read_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode F hForce hLipA hSmall x c A
  have hQn : ‖Qd‖≤C₀*a := hQc.1
  have hQv (v : Marks (V ι)) : ‖Qd v‖≤C₀*Real.sqrt (a*(H v.fst+H v.snd)) := hQc.2.1 v
  have hDn : ‖B₁+Qd‖≤1+C₀*a := (norm_add_le _ _).trans (add_le_add hY₀ hQn)
  have hD : D=J.comp (B₁+Qd) := (hf.comp A hY).fderiv.trans (by rw [hJD])
  have hC : C=r*(1+C₀*a) := rfl
  refine ⟨?_,?_,?_⟩
  · rw [hD,hC]
    exact (opNorm_comp_le _ _).trans ((mul_le_mul hJ hDn (norm_nonneg _) (by positivity)).trans_eq (by ring))
  · intro v
    let e := Real.sqrt (a*(H v.fst+H v.snd+P v.fst+P v.snd))
    have hv₁ : Real.sqrt (a*P v.fst)≤e := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith only [hHp v.fst,hHp v.snd,hP v.snd]) ha.le)
    have hv₂ : Real.sqrt (a*(H v.fst+H v.snd))≤e := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith only [hP v.fst,hP v.snd]) ha.le)
    rw [hD,hC,comp_apply,add_apply,map_add]
    refine (norm_add_le _ _).trans ?_
    have h₁ : ‖J (B₁ v)‖≤r*e := by
      rw [← hJs]
      exact (hJa v.fst).trans (mul_le_mul_of_nonneg_left hv₁ hr.le)
    have h₂ : ‖J (Qd v)‖≤r*a*(C₀*e) := ((J).le_opNorm _).trans
      (mul_le_mul hJ ((hQv v).trans (mul_le_mul_of_nonneg_left hv₂ hC₀)) (norm_nonneg _) (by positivity))
    exact (add_le_add h₁ h₂).trans_eq (by change _=r*(1+C₀*a)*e; ring)
  · intro w
    rw [hD,hC,adjoint_comp,comp_apply]
    have hDna : ‖(B₁+Qd).adjoint‖≤1+C₀*a := by simpa only [LinearIsometryEquiv.norm_map] using hDn
    exact (((B₁+Qd).adjoint).le_opNorm _).trans
      ((mul_le_mul hDna (hJa w) (norm_nonneg _) (by positivity)).trans_eq (by ring))


private theorem half_neg_sub {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] (v w : B) :
    ‖(-(1/2:ℝ)) • v-w‖≤‖v‖/2+‖w‖ := by
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  ring

set_option maxHeartbeats 1300000 in
/-- Weighted derivative of the complete fitted Rloc coefficient. The
two true contributions are the terminal F′ and the integrated G clock;
the input force has zero mark derivative since the entering x is fixed. -/
theorem actual_fitted_residual_first_energy {U : V ι→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x)
    (F : Frame p q L (V ι))
    (hForce : ∀ t,F.force t=meanForce (gibbs (scaledPotential U a)) (scaledPotential U a) t)
    (hLipA : (F.lip:ℝ)≤a) (hSmall : a*(F.localBound:ℝ)≤1/2)
    (x : V ι) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (A : Marks (V ι)) :
    let μ := gibbs (scaledPotential U a)
    let H := fun w=>tableEnergy μ F hr hr1 x A w + outputEnergy μ F hr hr1 x u A w
    let D := fderiv ℝ (fun B : Marks (V ι) => localResidual F hr hr1 u (x,WithLp.ofLp B)) A
    let C := r*(1+pureOutputReadSize p q L r u * a)/2+32*r*(Fintype.card (Cube p):ℝ)
    ‖D‖≤C*a ∧
      (∀ v : Marks (V ι), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V ι, ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro μ H D C
  let R := fun B : Marks (V ι)=>outForce F r x (fittedC F hr hr1 u (x,WithLp.ofLp B))
  let G := fun B : Marks (V ι)=>deriv (fun t=>fittedG F hr hr1 t (x,WithLp.ofLp B)) u
  let P := outputEnergy μ F hr hr1 x u A
  let T := tableEnergy μ F hr hr1 x A
  let Rd := fderiv ℝ R A
  let Gd := fderiv ℝ G A
  let C₁ := r*(1+pureOutputReadSize p q L r u * a)
  let C₂ := 32*r*(Fintype.card (Cube p):ℝ)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 1 (F.force t) := by
    rw [hForce]
    exact ClockTableHessian.actual_physical_force_smooth hk ha hU hsc hLip x₀ hmode t ht 1
  have hQ (j : Cube p) : ContDiff ℝ 1 (fun B : Marks (V ι)=>localFibreQ F hr hr1 x B j) :=
    (actualForce_contDiff F hr hr1 hF one_ne_zero j).comp
      (contDiff_const.prodMk (WithLp.prodContinuousLinearEquiv 2 ℝ (V ι) (V ι)).contDiff)
  have hρ : 0<r*q^2 := mul_pos hr (sq_pos_of_pos F.q_pos)
  have hρ1 : r*q^2≤1 := (mul_le_of_le_one_right hr.le (F.q_ceil.trans (by norm_num))).trans hr1
  have hR : ContDiff ℝ 1 R := by
    change ContDiff ℝ 1 (fun B=> F.force (r*q^2)
      (x+(r*endpoint (q^2)) •
        ((WithLp.fstL 2 ℝ (V ι) (V ι)) B + ∑ j,thetaW p r (1/2) (q^2) L u 1 (1/2) j •
          localFibreQ F hr hr1 x B j)))
    apply (hF _ hρ hρ1).comp
    exact contDiff_const.add (((WithLp.fstL 2 ℝ (V ι) (V ι)).contDiff.add
      (ContDiff.sum fun j _ => (hQ j).const_smul _)).const_smul _)
  have hG : ContDiff ℝ 1 G := by
    have he : G = fun B : Marks (V ι) => (1/2:ℝ) • ∑ j, gRate p u j • localFibreQ F hr hr1 x B j := by
      funext B
      exact (fittedG_hasDerivAt F hr hr1 u (x,WithLp.ofLp B)).deriv
    rw [he]
    exact (ContDiff.sum fun j _ => (hQ j).const_smul _).const_smul _
  have h₀ : D = -(1/2:ℝ) • Rd - Gd := by
    have he : (fun B : Marks (V ι) => localResidual F hr hr1 u (x,WithLp.ofLp B)) =
      fun B => (1/2:ℝ) • (F.force r x-R B)-G B := rfl
    rw [show D = fderiv ℝ (fun B : Marks (V ι) => localResidual F hr hr1 u (x,WithLp.ofLp B)) A from rfl,he]
    have hd := ((((hR.differentiable one_ne_zero A).hasFDerivAt.const_sub (F.force r x)).const_smul (1/2:ℝ)).sub
      (hG.differentiable one_ne_zero A).hasFDerivAt).fderiv
    change fderiv ℝ (fun B => (1/2:ℝ) • (F.force r x-R B)-G B) A = (1/2:ℝ) • (-Rd)-Gd at hd
    exact hd.trans (congrArg (fun J : Marks (V ι)→L[ℝ]V ι=>J-Gd)
      ((smul_neg (1/2:ℝ) Rd).trans (neg_smul (1/2:ℝ) Rd).symm))
  have ho := actual_fitted_output_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F hForce hLipA hSmall x u A
  have hg := physical_fitted_momentum_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F hForce hLipA hSmall x hu A
  have hO₁ : ‖Rd‖≤C₁*a := ho.1
  have hG₁ : ‖Gd‖≤C₂*a := hg.1
  have hO₂ (v : Marks (V ι)) : ‖Rd v‖≤C₁*Real.sqrt (a*(T v.fst+T v.snd+P v.fst+P v.snd)) := ho.2.1 v
  have hG₂ (v : Marks (V ι)) : ‖Gd v‖≤C₂*Real.sqrt (a*(T v.fst+T v.snd)) := hg.2.1 v
  have hO₃ (w : V ι) : ‖Rd.adjoint w‖≤C₁*Real.sqrt (a*P w) := ho.2.2 w
  have hG₃ (w : V ι) : ‖Gd.adjoint w‖≤C₂*Real.sqrt (a*T w) := hg.2.2 w
  have hP (w : V ι) : 0≤P w :=
    (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha hρ hρ1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode).2.1 (outputCentre F hr hr1 x u A) w).1
  have hT (w : V ι) : 0≤T w := by
    apply Finset.sum_nonneg
    intro j _
    have hs := scale_bounds (p:=p) (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor j
    have hi : r*scale p (q^2) L j≤1 := (mul_le_of_le_one_right hr.le hs.2).trans hr1
    exact (show 0≤a/(κ+a)*‖w‖^2 by positivity).trans
      ((v13_normalized_posterior_curvature hk ha (mul_pos hr hs.1) hi hsc (hU.differentiable one_ne_zero)
        hLip x₀ hmode).2.1 (localFibreY F hr hr1 x A j) w).1
  have hC₁ : 0≤C₁ := by
    have h : 0≤pureOutputReadSize p q L r u :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
    dsimp only [C₁]
    positivity
  have hC₂ : 0≤C₂ := by dsimp only [C₂]; positivity
  have hC : C=C₁/2+C₂ := rfl
  refine ⟨?_,?_,?_⟩
  · rw [h₀,hC]
    exact (half_neg_sub Rd Gd).trans ((add_le_add (div_le_div_of_nonneg_right hO₁ (show (0:ℝ)≤2 by norm_num)) hG₁).trans_eq (by ring))
  · intro v
    let e := Real.sqrt (a*(H v.fst+H v.snd))
    have hv₁ : Real.sqrt (a*(T v.fst+T v.snd+P v.fst+P v.snd))=e := by
      congr 2
      change _= (T v.fst+P v.fst)+(T v.snd+P v.snd)
      ring
    have hv₂ : Real.sqrt (a*(T v.fst+T v.snd))≤e :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (show T v.fst+T v.snd≤(T v.fst+P v.fst)+(T v.snd+P v.snd) by
          linarith only [hP v.fst,hP v.snd]) ha.le)
    rw [h₀,hC,sub_apply,smul_apply]
    have hb₁ : ‖Rd v‖≤C₁*e := by rw [← hv₁]; exact hO₂ v
    have hb₂ : ‖Gd v‖≤C₂*e := (hG₂ v).trans (mul_le_mul_of_nonneg_left hv₂ hC₂)
    calc
      _ ≤ ‖Rd v‖/2+‖Gd v‖ := half_neg_sub _ _
      _ ≤ C₁*e/2+C₂*e := add_le_add (div_le_div_of_nonneg_right hb₁ (by norm_num)) hb₂
      _ = (C₁/2+C₂)*e := by ring
  · intro w
    let e := Real.sqrt (a*H w)
    have hv₁ : Real.sqrt (a*P w)≤e :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hT w)) ha.le)
    have hv₂ : Real.sqrt (a*T w)≤e :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hP w)) ha.le)
    let Adj := (ContinuousLinearMap.adjoint :
      (Marks (V ι)→L[ℝ] V ι) ≃ₗᵢ[ℝ] (V ι→L[ℝ] Marks (V ι)))
    have he : D.adjoint = -(1/2:ℝ) • Rd.adjoint-Gd.adjoint := by
      change Adj D=_
      rw [h₀,map_sub,map_smul]
    rw [he,hC,sub_apply,smul_apply]
    have hb₁ : ‖Rd.adjoint w‖≤C₁*e := (hO₃ w).trans (mul_le_mul_of_nonneg_left hv₁ hC₁)
    have hb₂ : ‖Gd.adjoint w‖≤C₂*e := (hG₃ w).trans (mul_le_mul_of_nonneg_left hv₂ hC₂)
    calc
      _ ≤ ‖Rd.adjoint w‖/2+‖Gd.adjoint w‖ := half_neg_sub _ _
      _ ≤ C₁*e/2+C₂*e := add_le_add (div_le_div_of_nonneg_right hb₁ (by norm_num)) hb₂
      _ = (C₁/2+C₂)*e := by ring


set_option maxHeartbeats 900000 in
theorem pureOutputRow_l1_le {p : ℕ} {q L r u : ℝ}
    (hr : 0<r) (hr1 : r≤1) (hq : 0<q) (hQ : q^2≤1/2) (hL : 2≤L)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p (q^2) ≤ L)
    (hM : L^3 ≤ √(↑(2^p:ℕ):ℝ)) (hu : u∈Icc (0:ℝ) 1) :
    (∑ j : Cube p, |thetaW p r (1/2) (q^2) L u 1 (1/2) j|) ≤ rowBound p q := by
  have hL' : 0<L := by linarith
  obtain ⟨s1,s2,_,_⟩ := ColdStartV13.VisitCoefficients.sizes_le (sq_pos_of_pos hq) hQ hL hM
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hmid : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have hW := ColdStartV13.VisitCoefficients.thetaW_bound hr.le (by norm_num : (0:ℝ)≤1/2)
    (sq_pos_of_pos hq) hL' hα hu h1 hmid
  have hRW : normRow (thetaW p r (1/2) (q^2) L u 1 (1/2)) ≤ 112/q^4 := by
    apply hW.trans
    have h₁ : r*(24*L/√(↑(2^p:ℕ):ℝ)) ≤ 24*(1/((q^2)^2*L)) := by
      calc
        _ ≤ 24*L/√(↑(2^p:ℕ):ℝ) := mul_le_of_le_one_left (by positivity) hr1
        _ = 24*(L/√(↑(2^p:ℕ):ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left s1 (by norm_num)
    have h₂ : (1/2)/((q^2)^2/L)*(16*L/√(↑(2^p:ℕ):ℝ)) ≤
        8*(1/((q^2)^2*L)) := by
      convert mul_le_mul_of_nonneg_left s2 (show (0:ℝ)≤8 by norm_num) using 1
      ring
    refine (add_le_add h₁ h₂).trans ?_
    rw [show (q^2)^2 = q^4 by ring]
    have hQL : q^4≤q^4*L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1≤L by linarith) (show 0≤q^4 by positivity)
    calc
      _ = 32*(1/(q^4*L)) := by ring
      _ ≤ 32*(1/q^4) := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hQL) (by norm_num)
      _ ≤ _ := by rw [mul_one_div]; gcongr; norm_num
  unfold rowBound
  exact (Finset.sum_le_sum fun j _ => (abs_coordinate_le_row _ j).trans hRW).trans_eq (by simp)

set_option maxHeartbeats 1800000 in
/-- Exact scheduled Rloc, without extra hypotheses on the signed table,
posteriors, or derivative test weights. Both cuts use the same literal
physical Hessian sum. -/
theorem scheduled_fitted_residual_first_energy {A K s d : ℕ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : V (Fin d)→ℝ} {κ : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (x : V (Fin d)) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) (Z : Marks (V (Fin d))) :
    let _p := s*A
    let a := Precision.a A K
    let q := Precision.q A K
    let _L := (Precision.bits A K s:ℝ)
    let F := ScheduledComparisonLaw.posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let μ := gibbs (scaledPotential U a)
    let H := fun w=>tableEnergy μ F hr hr1 x Z w + outputEnergy μ F hr hr1 x u Z w
    let D := fderiv ℝ (fun B : Marks (V (Fin d)) => localResidual F hr hr1 u (x,WithLp.ofLp B)) Z
    let C := 257*r*q⁻¹
    ‖D‖≤C*a ∧
      (∀ v : Marks (V (Fin d)), ‖D v‖≤C*Real.sqrt (a*(H v.fst+H v.snd))) ∧
      (∀ w : V (Fin d), ‖D.adjoint w‖≤C*Real.sqrt (a*H w)) := by
  intro p a q L F μ H D C
  have ha : 0<a := Precision.a_pos (by omega)
  let f := fun t=>meanForce μ (scaledPotential U a) t
  have hBoth : F.force=f ∧ (F.lip:ℝ)=a ∧ (F.localBound:ℝ)=rowBound p q := by
    unfold F ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hA hK hdy hCut = hData
    rcases hData with ⟨hp,hq,hQ,hL,hα,hM,hcon⟩
    exact ⟨rfl,rfl,rfl⟩
  have hRow := LocalZeroGainCoordinates.scheduled_local_residual_constant hA hK hdy hCut
  have hSmall : a*(F.localBound:ℝ)≤1/2 := by rw [hBoth.2.2]; exact hRow.trans (by norm_num)
  have h := actual_fitted_residual_first_energy hk ha hr hr1 hU hsc hLip x₀ hmode
    F (congrFun hBoth.1) hBoth.2.1.le hSmall x hu Z
  dsimp only at h
  obtain ⟨_,hq,hq2,hL,hα,hM,_⟩ := scheduled_row_inputs hA hK hdy hCut
  have hqQ : q^2≤1/2 := F.q_ceil
  have hRows := pureOutputRow_l1_le hr hr1 hq hqQ hL hα hM hu
  have hC₁ : r*(1+pureOutputReadSize p q L r u * a)/2≤r := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRows (show 0≤4*r by positivity)) ha.le
    change pureOutputReadSize p q L r u*a ≤ _ at hh
    have hh' := mul_le_mul_of_nonneg_left hRow (show 0≤4*r by positivity)
    have hw : pureOutputReadSize p q L r u*a≤1 := by linarith only [hh,hh',hr1]
    nlinarith only [mul_le_mul_of_nonneg_left hw hr.le]
  have hCard : (Fintype.card (Cube p):ℝ)≤8*(Precision.n A K:ℝ) := by
    have e : (2^p:ℕ)^4=Precision.n A K := by unfold p Precision.n; rw [Precision.M₀_dyadic hdy]
    exact_mod_cast (card_cube_le p).trans_eq (congrArg (8*·) e)
  have hnq : (Precision.n A K:ℝ) ≤ q⁻¹ := by
    change (Precision.n A K:ℝ) ≤ (((Precision.n A K:ℝ)^K)⁻¹)⁻¹
    rw [inv_inv]
    have hn : 1≤Precision.n A K := by
      unfold Precision.n Precision.M₀
      exact Nat.one_le_pow 4 _ (Nat.one_le_pow A K (by omega))
    simpa only [pow_one] using pow_le_pow_right₀ (show (1:ℝ)≤Precision.n A K by exact_mod_cast hn)
      (show 1≤K by omega)
  have hC₂ : 32*r*(Fintype.card (Cube p):ℝ)≤256*r*q⁻¹ := by
    have he := mul_le_mul_of_nonneg_left (hCard.trans (mul_le_mul_of_nonneg_left hnq (by norm_num)))
      (show 0≤32*r by positivity)
    exact he.trans_eq (by ring)
  have hC : r*(1+pureOutputReadSize p q L r u * a)/2+32*r*(Fintype.card (Cube p):ℝ)≤C := by
    have hr' : r≤r*q⁻¹ := by
      have hi := (one_le_inv₀ hq).mpr (hq2.trans (by norm_num))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hr.le
    exact (add_le_add (hC₁.trans hr') hC₂).trans_eq (by dsimp only [C]; ring)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hC ha.le),
    fun v=>(h.2.1 v).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _)),
    fun w=>(h.2.2 w).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))⟩

end
end ColdStartV13.VisitLocalOutputTableEnergy

#print axioms ColdStartV13.VisitLocalOutputTableEnergy.actual_output_centre_at_node
#print axioms ColdStartV13.VisitLocalOutputTableEnergy.actual_fitted_output_first_energy

#print axioms ColdStartV13.VisitLocalOutputTableEnergy.actual_fitted_residual_first_energy

#print axioms ColdStartV13.VisitLocalOutputTableEnergy.pureOutputRow_l1_le
#print axioms ColdStartV13.VisitLocalOutputTableEnergy.scheduled_fitted_residual_first_energy
