import ColdStartV13.HorizontalGainAdjoint
import ColdStartV13.GainWeakTime
import ColdStartV13.GainFlowJoint
import ColdStartV13.GainSkewRegularity
import ColdStartV13.GainActualForwardClock

/-! Physical one-gain derivative on the interior of the normalized
horizontal leg, for any actual conditional center and width. -/
namespace ColdStartV13.PhysicalHorizontalAdjoint
open Set MeasureTheory ProbabilityTheory InnerProductSpace Filter
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal ColdStartV13.GainSkewScalar
open ColdStartV13.GainSkewRegularity ColdStartV13.GainWeakTime ColdStartV13.GainFlowJoint
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainCenterField ColdStartV13.GibbsCurvature
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock ColdStartV13.GaussianConvolution
open ColdStartV13.ObservationDerivatives ColdStartV13.HorizontalGainAdjoint ColdStartV13.CurvatureBridge
open scoped NNReal Topology ContDiff

open private pairForce_axis actualVelocity_axis deriv_axisGain from ColdStartV13.GainSkewScalar

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "Γ" => stdGaussian W

set_option maxHeartbeats 1250000 in
theorem actual_scalar_gain_pointwise {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (x : W) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    ∃ A : W×W→ℝ→W,
      (∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
    ∃ φ : ℝ→(W≃W), (∀ t∈Icc 0 s,∀ w,φ t w=A (x,w) t) ∧
      ∀ t∈Ioo 0 s,∀ w h,
        let C := fun j z =>
          (r • (fderiv ℝ (φ t).symm (φ t z))
            ((fderiv ℝ (f (r*Real.sqrt (1-t^2))) (x+(r*t) • (φ t z))) h)) j
        HasDerivAt (fun u=>inner ℝ (axisForce μ F r x u (A (x,w) u)) h)
          (divergence C w) t := by
  intro F μ f
  let S := Ioo (0:ℝ) s
  let P := S×ˢ(Set.univ:Set W)
  have hP : IsOpen P := isOpen_Ioo.prod isOpen_univ
  obtain ⟨A,hA,_,_,hAeq⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  choose e he heC heI hrest using fun t (ht : t∈Icc 0 s) => hAeq t ht x
  let φ : ℝ→(W≃W) := fun t=>if ht : t∈Icc 0 s then e t ht else Equiv.refl W
  have hφ (t : ℝ) (ht : t∈Icc 0 s) : φ t=e t ht := dite_eq_left ht
  have hφA (t : ℝ) (ht : t∈Icc 0 s) (w : W) : φ t w=A (x,w) t := by
    rw [hφ t ht]
    exact he t ht w
  have hAxis : ContDiff ℝ 1 axisGain := contDiff_id.prodMk contDiff_const
  have hDisk (t : ℝ) (ht : t∈Icc 0 s) : axisGain t∈disk := by
    change t^2+(0:ℝ)^2<1
    nlinarith [mul_pos (show 0<1-t by linarith [ht.2,hs1]) (show 0<1+t by linarith [ht.1])]
  have hz : axisGain (0:ℝ)=0 := rfl
  obtain ⟨Φ,hΦ,hWeak⟩ := v13_gain_weak_force_time_derivative hk ha hr hr1 hU hsc hLip
    x₀ hmode axisGain hAxis hs hDisk hz x
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  let L : ℝ≥0 := (2:ℝ≥0)*‖r‖₊^2*aN*‖((1:ℝ),(0:ℝ))‖₊
  have hL (t : ℝ) (ht : t∈Icc 0 s) : LipschitzWith L (actualVelocity μ F r x axisGain t) := by
    rw [show actualVelocity μ F r x axisGain t =
      (fun z => (-(r • pairForce μ F r x (axisGain t) z),0)) from by
        funext z
        simp [actualVelocity,deriv_axisGain]]
    simpa [L,aN,F,μ] using
      v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk t ht) ((1:ℝ),(0:ℝ))
  let path := fun (z : W×W) (t : ℝ)=>(A (x,z.1) t,z.2)
  have hPath (z : W×W) : path z 0=z ∧ ∀ t∈Icc 0 s,
      HasDerivWithinAt (path z) (actualVelocity μ F r x axisGain t (path z t)) (Icc 0 s) t := by
    refine ⟨Prod.ext (hA (x,z.1)).1 rfl,fun t ht=>?_⟩
    rw [actualVelocity_axis]
    exact ((hA (x,z.1)).2 t ht).prodMk (hasDerivWithinAt_const t (Icc 0 s) z.2)
  have hΦPath (t : ℝ) (ht : t∈Icc 0 s) (z : W×W) : Φ t z=path z t :=
    forward_paths_agree (actualVelocity μ F r x axisGain) hL (fun z t=>Φ t z) path
      (fun z=>⟨(hΦ z).1,(hPath z).1⟩) (fun z=>(hΦ z).2) (fun z=>(hPath z).2) z ht
  have hInvSplit (t : ℝ) (ht : t∈Icc 0 s) (z : W×W) :
      (Φ t).symm z=((φ t).symm z.1,z.2) := by
    apply (Φ t).injective
    rw [(Φ t).apply_symm_apply,hΦPath t ht]
    change z=(A (x,(φ t).symm z.1) t,z.2)
    rw [← hφA t ht,(φ t).apply_symm_apply]
  obtain ⟨α,_,hα,_,_,_,_,_,hαC⟩ := v13_gain_flow_jointC1 hk ha hr hr1 hU hsc hLip
    x₀ hmode x axisGain hAxis hs hDisk
  have hαPath (t : ℝ) (ht : t∈Icc 0 s) (z : W×W) : α z t=path z t :=
    forward_paths_agree (actualVelocity μ F r x axisGain) hL α path
      (fun z=>⟨(hα z).1,(hPath z).1⟩) (fun z=>(hα z).2) (fun z=>(hPath z).2) z ht
  have hAC : ContDiffOn ℝ 1 (fun p : ℝ×W=>A (x,p.2) p.1) P := by
    let l := fun p : ℝ×W=>(p.1,(p.2,(0:W)))
    have hl : ContDiff ℝ 1 l := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hlM : MapsTo l P (S×ˢ(Set.univ:Set (W×W))) := fun p hp=>⟨hp.1,mem_univ _⟩
    have hh := contDiff_fst.comp_contDiffOn (hαC.comp hl.contDiffOn hlM)
    refine hh.congr (fun p hp=>?_ )
    change A (x,p.2) p.1=(α (p.2,0) p.1).1
    rw [hαPath p.1 (Ioo_subset_Icc_self hp.1)]
  let radius := fun t : ℝ=>r*Real.sqrt (1-t^2)
  have hsqrt (t : ℝ) (ht : t∈Icc 0 s) : 0<1-t^2 := by
    nlinarith [mul_pos (show 0<1-t by linarith [ht.2,hs1]) (show 0<1+t by linarith [ht.1])]
  have hRad (t : ℝ) (ht : t∈Icc 0 s) : 0<radius t :=
    mul_pos hr (Real.sqrt_pos.mpr (hsqrt t ht))
  have hRadiusC : ContDiffOn ℝ 1 (fun p : ℝ×W=>radius p.1) P := by
    have hC : ContDiff ℝ 1 (fun p : ℝ×W=>1-p.1^2) := contDiff_const.sub (contDiff_fst.pow _)
    exact contDiffOn_const.mul (hC.contDiffOn.sqrt (fun p hp=>(hsqrt p.1 (Ioo_subset_Icc_self hp.1)).ne'))
  have hF1 : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ)×ˢ(Set.univ:Set W)) := by
    exact (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1).of_le (by simp)
  have hF2 : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ)×ˢ(Set.univ:Set W)) := by
    exact (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2).of_le (by simp)
  let cMap : W→L[ℝ]W := Real.sqrt a • ContinuousLinearMap.id ℝ W
  have hF : ContDiff ℝ 1 F := by
    change ContDiff ℝ 1 (U ∘ cMap)
    exact hU.comp cMap.contDiff
  have hLipF : LipschitzWith aN (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip aN
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let Y := fun p : ℝ×W=>x+(r*p.1) • A (x,p.2) p.1
  have hYC : ContDiffOn ℝ 1 Y P :=
    contDiffOn_const.add ((contDiff_const.mul contDiff_fst).contDiffOn.smul hAC)
  have hYP : MapsTo (fun p : ℝ×W=>(radius p.1,Y p)) P (Ioi (0:ℝ)×ˢ(Set.univ:Set W)) :=
    fun p hp=>⟨hRad p.1 (Ioo_subset_Icc_self hp.1),mem_univ _⟩
  let pack := fun p : ℝ×W=>(radius p.1,Y p)
  have hPack : ContDiffOn ℝ 1 pack P := hRadiusC.prodMk hYC
  have hQComp : ContDiffOn ℝ 1 ((Function.uncurry f) ∘ pack) P :=
    hF1.comp hPack hYP
  have hQC : ContDiffOn ℝ 1 (fun p : ℝ×W=>axisForce μ F r x p.1 (A (x,p.2) p.1)) P := by
    simpa only [Function.comp_def,Function.uncurry,axisForce,pack,radius,Y,f] using hQComp
  refine ⟨A,hA,φ,hφA,fun t ht w h=>?_⟩
  have hti : t∈Icc 0 s := Ioo_subset_Icc_self ht
  have hCφ : ContDiff ℝ 2 (φ t) := by rw [hφ t hti]; exact heC t hti
  have hIφ : ContDiff ℝ 2 (φ t).symm := by rw [hφ t hti]; exact heI t hti
  let qArg := fun z : W=>(radius t,z)
  have hArg : ContDiff ℝ 2 qArg := contDiff_const.prodMk contDiff_id
  have hArgM : MapsTo qArg Set.univ (Ioi (0:ℝ)×ˢ(Set.univ:Set W)) :=
    fun z _=>⟨hRad t hti,mem_univ _⟩
  have hQArg := hF2.comp hArg.contDiffOn hArgM
  have hft : ContDiff ℝ 2 (f (radius t)) := by
    apply contDiffOn_univ.mp
    simpa only [Function.comp_def,Function.uncurry,qArg] using hQArg
  let center := fun z : W=>x+(r*t) • (φ t z)
  let J := fun z : W=>fderiv ℝ (φ t).symm (φ t z)
  let V := fun z : W=>r • J z (fderiv ℝ (f (radius t)) (center z) h)
  let cScale : W→L[ℝ]W := (r*t) • ContinuousLinearMap.id ℝ W
  have hCenter : ContDiff ℝ 2 center := by
    change ContDiff ℝ 2 (fun z : W=> x+cScale (φ t z))
    exact contDiff_const.add (cScale.contDiff.comp hCφ)
  have hV : ContDiff ℝ 1 V := by
    have hJc : ContDiff ℝ 1 J :=
      (hIφ.fderiv_right (m:=1) (by norm_num)).comp (hCφ.of_le (by norm_num))
    have hHv₁ : ContDiff ℝ 1 (fun z=>fderiv ℝ (f (radius t)) (center z)) :=
      (hft.fderiv_right (m:=1) (by norm_num)).comp (hCenter.of_le (by norm_num))
    have hHv₂ : ContDiff ℝ 1 (fun z=>fderiv ℝ (f (radius t)) (center z) h) :=
      hHv₁.clm_apply (contDiff_const (c:=h))
    have hV₁ : ContDiff ℝ 1 (fun z=>J z (fderiv ℝ (f (radius t)) (center z) h)) :=
      hJc.clm_apply hHv₂
    let Scl : W→L[ℝ]W := r • ContinuousLinearMap.id ℝ W
    exact Scl.contDiff.comp hV₁
  let q := fun u z=>inner ℝ (axisForce μ F r x u (A (x,z) u)) h
  let Ih : W→L[ℝ]ℝ := innerSL ℝ h
  have hq : ContDiffOn ℝ 1 (Function.uncurry q) P := by
    have heq : Function.uncurry q =
        Ih ∘ (fun p : ℝ×W=>axisForce μ F r x p.1 (A (x,p.2) p.1)) := by
      funext p
      change ⟪axisForce μ F r x p.1 (A (x,p.2) p.1),h⟫_ℝ =
        Ih (axisForce μ F r x p.1 (A (x,p.2) p.1))
      exact real_inner_comm h (axisForce μ F r x p.1 (A (x,p.2) p.1))
    rw [heq]
    exact Ih.contDiff.comp_contDiffOn hQC
  have hWeakV (ψ : W×W→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
      HasDerivAt (fun u=>∫ z,ψ z*q u z.1 ∂(Measure.prod Γ Γ))
        (∫ z,fderiv ℝ ψ z (V z.1,0) ∂(Measure.prod Γ Γ)) t := by
    have hWeak' := hWeak t ht ψ hψ hψs h
    have hEq (z : W×W) :
        -((fderiv ℝ (Φ t).symm (Φ t z))
          ((centerJacobian μ r (axisGain t) (deriv axisGain t) (x,Φ t z)) h)) =
          (V z.1,0) := by
      have hJA : (fderiv ℝ (Φ t).symm (Φ t z)) =
          ((J z.1).comp (ContinuousLinearMap.fst ℝ W W)).prod
            (ContinuousLinearMap.snd ℝ W W) := by
        have h1 : (Φ t z).1=φ t z.1 := by rw [hΦPath t hti]; exact (hφA t hti z.1).symm
        have hJ' : HasFDerivAt (φ t).symm (J z.1) (Φ t z).1 := by
          rw [h1]
          exact (hIφ.differentiable (by norm_num) _).hasFDerivAt
        have h1' := hJ'.comp (Φ t z) (ContinuousLinearMap.fst ℝ W W).hasFDerivAt
        exact ((h1'.prodMk (ContinuousLinearMap.snd ℝ W W).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall (hInvSplit t hti))).fderiv
      have hH := (meanForce_hasFDerivAt hF hLipF hZ (hRad t hti) (center z.1)).fderiv
      have hCZ : liftedCenter r (axisGain t) (x,Φ t z)=center z.1 := by
        rw [hΦPath t hti]
        simp [center,liftedCenter,centerLinear,axisGain,path,hφA t hti]
      have hRZ : r*GainPath.radius (axisGain t)=radius t := by
        simp [GainPath.radius,axisGain,radius]
      have hHval : (toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap
          ((fderiv ℝ (fderiv ℝ (smoothedPotential μ (radius t))) (center z.1)) h) =
          (fderiv ℝ (f (radius t)) (center z.1)) h :=
        DFunLike.congr_fun hH.symm h
      rw [hJA]
      simp only [centerJacobian,hCZ,hRZ,ContinuousLinearMap.comp_apply]
      rw [hHval,deriv_axisGain]
      simp [V,velocityLinear]
    have hDE :
        (∫ z,fderiv ℝ ψ z (V z.1,0) ∂(Measure.prod Γ Γ)) =
        ∫ z,fderiv ℝ ψ z
          (-((fderiv ℝ (Φ t).symm (Φ t z))
            ((centerJacobian μ r (axisGain t) (deriv axisGain t) (x,Φ t z)) h))) ∂(Measure.prod Γ Γ) :=
      integral_congr_ae (ae_of_all _ (fun z=>congrArg (fun y : W×W=>fderiv ℝ ψ z y) (hEq z).symm))
    apply (hWeak'.congr_deriv hDE.symm).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    apply integral_congr_ae
    refine ae_of_all _ (fun z=>?_ )
    change ψ z*q u z.1 = ψ z*inner ℝ (pairForce μ F r x (axisGain u) (Φ u z)) h
    simp only [pairForce_axis,hΦPath u (Ioo_subset_Icc_self hu),path,q]
  exact horizontal_pointwise_from_weak isOpen_Ioo ht q V hq hV hWeakV w

end
end ColdStartV13.PhysicalHorizontalAdjoint

#print axioms ColdStartV13.PhysicalHorizontalAdjoint.actual_scalar_gain_pointwise
