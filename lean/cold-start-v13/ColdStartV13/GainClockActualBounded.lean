import ColdStartV13.GainClockNativeMark
import ColdStartV13.GainScalarWeakColumn
import ColdStartV13.GainClockPointwiseColumn
import ColdStartV13.GainActualClockAll
import ColdStartV13.GainAxisForceScalarCaps
import ColdStartV13.GainAxisNativeHessianCaps
import ColdStartV13.GainAxisNativeAdjointCaps
import ColdStartV13.GainAxisNativeJacobianSmooth
import ColdStartV13.GainAxisInverseOperator
import ColdStartV13.GainClockBasicCaps
import ColdStartV13.GainClockCoefficientAssembly

/-! Actual second-clock quantitative reduction under the original
prior assumptions, with remaining explicit physical split envelopes. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology
namespace ColdStartV13.GainClockActualBounded

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockJets ColdStartV13.GainClockSecond
open ColdStartV13.GainClockSecondEnergy ColdStartV13.GainClockSecondIntegrated
open ColdStartV13.GainClockNativeMark ColdStartV13.GainActualClockAll
open ColdStartV13.GainClockPointwiseColumn ColdStartV13.GainScalarWeakColumn
open ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock ColdStartV13.GainForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainAxisForceScalarCaps ColdStartV13.GainAxisNativeHessianCaps
open ColdStartV13.GainAxisNativeAdjointCaps ColdStartV13.GainAxisNativeJacobianSmooth
open ColdStartV13.GainAxisNativeJacobian ColdStartV13.GainAxisPhysicalWitness
open ColdStartV13.GainAxisInverseOperator ColdStartV13.GainClockBasicCaps
open ColdStartV13.GainClockCoefficientAssembly ColdStartV13.GainAxisAdjointCoordinates
open ColdStartV13.GainClockInverseVariation ColdStartV13.GainClockInverseHSCap
open ColdStartV13.CumulantMajorant ColdStartV13.GainSkewRegularity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3700000 in
/-- Dimension-free pure second clock over the exact invariant Gaussian
orbit. No global second-derivative growth assumption on the clock
coefficients is used. The squared prefactor δ⁴ is exact. -/
theorem v13_actual_second_clock_bound {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (hSmall : a*(r*s)^2≤1/8) (x : V ι) (δ : ℝ) (hδ : 0 < δ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := stdGaussian (V ι)
    ∃ A : V ι×V ι→ℝ→V ι, ∃ φ : V ι≃V ι, (∀ w, φ w = A (x,w) s) ∧
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
      let Q := fun (t : ℝ) (w : V ι) => axisForce μ F r x t (A (x,w) t)
      let B := fun w => meanForce μ F r x - Q s w
      let Vel := skewVelocity δ M B
      ∃ Ψ : ℝ→(V ι×V ι)→(V ι×V ι),
        (∀ p, Ψ 0 p = p) ∧
        (∀ u ∈ Icc 0 1, ∀ p, HasDerivAt (fun v => Ψ v p) (Vel (Ψ u p)) u) ∧
        (∀ u ∈ Icc 0 1, Measure.map (Ψ u) (Γ.prod Γ) = Γ.prod Γ) ∧
        ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 1, ∀ h : V ι,
          let q := fun w => innerSL ℝ h (Q t w)
          let R := Real.sqrt (1-s^2)
          let iOp := Real.exp (a*r^2*s)
          let mOp := iOp*(r*a*s)
          let d := 512*a*r*s/R
          let e := 512*a*r^2*s/R
          let g := 32*a*r*‖h‖
          let z := 2048*a*r/R*‖h‖
          let U₂ := 2*iOp^2*(d^2+e^2*mOp^2)
          let Bk := mOp*g
          let Dk2 := 2*(mOp^2*z^2+U₂*g^2)
          let E2 := U₂*Bk^2
          (∫ p, (iteratedDerivWithin 2 (fun v => q (Ψ v p).1) (Icc 0 1) u)^2 ∂(Γ.prod Γ)) ≤
            δ^4*(mOp^2*Bk^2+2*E2+4*mOp^2*Dk2) := by
  intro F μ Γ
  obtain ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,hVC,hQC⟩ := v13_actual_clock_all_jets 3 hk ha hr hr1 hU hsc
    hLip x₀ hmode hs hs1 x δ hδ
  obtain ⟨P,hP,_,hW⟩ := v13_scalar_weak_col_divergence hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  have hsS : s ∈ Icc 0 s := right_mem_Icc.mpr hs.le
  obtain ⟨φ',hφ',_,_,hWeak⟩ := hW s hsS x
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (meanForce μ F q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have hPA (p : V ι×V ι) : P p s = A p s :=
    axis_paths_agree P A (meanForce μ F) hr hs hs1 K hK hP hA p s hsS
  have hφφ : φ' = φ := Equiv.ext (fun w => (hφ' w).trans ((hPA (x,w)).trans (hφ w).symm))
  have hDer : ∀ w, (fun b => P (b,w) s) = fun b => A (b,w) s :=
    fun w => funext (fun b => hPA (b,w))
  simp_rw [hφφ,hDer] at hWeak
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
  let Q := fun (t : ℝ) (w : V ι) => axisForce μ F r x t (A (x,w) t)
  let S := fun w => Q s w - meanForce μ F r x
  let Vel := skewVelocity δ M (fun w => -S w)
  let m := mCoord M
  have hVel : ContDiff ℝ 3 Vel := by
    unfold Vel S
    simp only [neg_sub]
    exact hVC
  have hM (j : ι) : ContDiff ℝ 3 (fun w => M w (basisDir j)) := by
    have h := (contDiff_const (c:=δ⁻¹)).smul (contDiff_fst.comp
      (hVel.comp (contDiff_id.prodMk (contDiff_const (c:=basisDir j)))))
    have heq (w : V ι) : δ⁻¹ • (Vel (w,basisDir j)).1 = M w (basisDir j) := by
      change δ⁻¹ • (δ • M w (basisDir j)) = _
      rw [smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
    change ContDiff ℝ 3 (fun w => δ⁻¹ • (Vel (w,basisDir j)).1) at h
    rw [show (fun w => δ⁻¹ • (Vel (w,basisDir j)).1) = _ from funext heq] at h
    exact h
  have hm (i j : ι) : ContDiff ℝ 3 (m i j) := by
    change ContDiff ℝ 3 ((EuclideanSpace.proj (𝕜:=ℝ) i) ∘ (fun w => M w (basisDir j)))
    exact (EuclideanSpace.proj i).contDiff.comp (hM j)
  have hS (w : V ι) (j : ι) : S w j = skewColDivergence m j w := by
    have hSc : Continuous (fun w => S w j) :=
      (EuclideanSpace.proj j).continuous.comp ((hQC s hsS).1.continuous.sub continuous_const)
    have hColWeak (ψ : V ι→ℝ) (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
        (∫ w, ψ w*S w j ∂Γ) = ∫ w, ∑ i, m i j w*partialD i ψ w ∂Γ := by
      have h := hWeak ψ hψ hψs (basisDir j)
      have hInner (w : V ι) : inner ℝ (axisForce μ F r x s (φ w)-meanForce μ F r x) (basisDir j) =
          S w j := by rw [hφ]; simp [S,Q,basisDir,EuclideanSpace.inner_single_right]
      change (∫ w, ψ w * inner ℝ (axisForce μ F r x s (φ w)-meanForce μ F r x)
        (basisDir j) ∂Γ) = ∫ w, fderiv ℝ ψ w (M w (basisDir j)) ∂Γ at h
      simp_rw [hInner] at h
      rw [h]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      change fderiv ℝ ψ w (M w (basisDir j)) = _
      nth_rw 1 [← basisDir_sum (M w (basisDir j))]
      simp only [map_sum,map_smul,smul_eq_mul,m,mCoord,partialD]
    exact congrFun (column_pointwise_of_weak (fun i => m i j) (fun w => S w j)
      (fun i => (hm i j).of_le (by norm_num)) hSc hColWeak) w
  have hΨ' (u : ℝ) (hu : u ∈ Icc 0 1) (p : V ι×V ι) :
      HasDerivAt (fun v => Ψ v p) (Vel (Ψ u p)) u := by
    unfold Vel S
    simp only [neg_sub]
    exact hΨ u hu p
  refine ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,fun t ht u hu h => ?_⟩
  let q := fun w => innerSL ℝ h (Q t w)
  let k := kCoord M q
  have hq : ContDiff ℝ 3 q := (innerSL ℝ h).contDiff.comp (hQC t ht).1
  have hq₂ : ContDiff ℝ 2 q := hq.of_le (by norm_num)
  have hq₂' : ContDiff ℝ ((2:ℕ):WithTop ℕ∞) (fun p : (V ι×V ι) => q p.1) :=
    hq₂.comp contDiff_fst
  have hVel₁ : ContDiff ℝ ((2-1:ℕ):WithTop ℕ∞) Vel := hVel.of_le (by norm_num)
  have hMfull : ContDiff ℝ 2 M :=
    contDiff_of_columns (n:=2) M (fun i=>(hM i).of_le (by norm_num))
  let G := fun x w : V ι => A (x,w) s
  let J := nativeJac G (some ()) x
  let C := nativeJac G none x
  let I := fun w => fderiv ℝ φ.symm (φ w)
  let iOp := Real.exp (a*r^2*s)
  let mOp := iOp*(r*a*s)
  let R := Real.sqrt (1-s^2)
  let d := 512*a*r*s/R
  let e := 512*a*r^2*s/R
  let g := 32*a*r*‖h‖
  let z := 2048*a*r/R*‖h‖
  have hAc : ∀ p, A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • meanForce μ F (r*Real.sqrt (1-t^2)) (p.1+(r*t) • A p t)) (Icc 0 s) t := hA
  have hG : ContDiff ℝ 2 (padded G none) :=
    (actual_axis_solution_tests hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall A hAc none).1.of_le
      (by norm_num)
  have hJ (w : V ι) : DifferentiableAt ℝ J w :=
    native_jacobian_differentiable G none (some ()) x w hG
  have hC (w : V ι) : DifferentiableAt ℝ C w :=
    native_jacobian_differentiable G none none x w hG
  obtain ⟨P',hP',_,_,hφs⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  obtain ⟨φ',hφ'P,hφ'C,hφ'IC,_,_,_⟩ := hφs s hsS x
  have hp := axis_paths_agree A P' (meanForce μ F) hr hs hs1 K hK hAc
    (show ∀ p, P' p 0 = p.2 ∧ ∀ t ∈ Icc 0 s,
      HasDerivWithinAt (P' p) (-r • meanForce μ F (r*Real.sqrt (1-t^2))
        (p.1+(r*t) • P' p t)) (Icc 0 s) t from hP')
  have hφφ' : φ = φ' := Equiv.ext (fun w => (hφ w).trans ((hp (x,w) s hsS).trans (hφ'P w).symm))
  have hInvPair (w : V ι) :
      (I w).comp (J w)=ContinuousLinearMap.id ℝ (V ι) ∧
        (J w).comp (I w)=ContinuousLinearMap.id ℝ (V ι) := by
    have hφC : ContDiff ℝ 2 (⇑φ : V ι→V ι) := hφφ'.symm ▸ hφ'C
    have hφIC : ContDiff ℝ 2 (⇑φ.symm : V ι→V ι) := hφφ'.symm ▸ hφ'IC
    have H := equiv_fderiv_inverse_pair φ w (hφC.differentiable (by norm_num) w)
      (hφIC.differentiable (by norm_num) (φ w))
    have hJφ : fderiv ℝ (⇑φ : V ι→V ι) w=J w := by
      rw [funext hφ]
      rfl
    rw [hJφ] at H
    exact H
  have hMrel (w : V ι) : (J w).comp (M w) = -C w := by
    change (J w).comp (-(I w).comp (C w)) = -C w
    rw [ContinuousLinearMap.comp_neg,← ContinuousLinearMap.comp_assoc,
      (hInvPair w).2,ContinuousLinearMap.id_comp]
  have hIbd : ∀ w,‖I w‖ ≤ iOp :=
    actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x A hA φ hφ
  have hMbd : ∀ w,‖M w‖ ≤ mOp :=
    (v13_axis_clock_basic_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x A hA φ hφ).1
  have hC₁ (w v : V ι) : ∑ l,‖fderiv ℝ C w (basisDir l) v‖^2≤d^2*‖v‖^2 := by
    simp_rw [← energy_coord_eq_sq_norm]
    unfold energy
    rw [Finset.sum_comm]
    exact (actual_native_axis_hessian_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall A hAc x w v).1
  have hJ₁ (w v : V ι) : ∑ l,‖fderiv ℝ J w (basisDir l) v‖^2≤e^2*‖v‖^2 := by
    simp_rw [← energy_coord_eq_sq_norm]
    unfold energy
    rw [Finset.sum_comm]
    exact (actual_native_axis_hessian_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall A hAc x w v).2
  have hC₂ (w v : V ι) : ∑ l,‖(fderiv ℝ C w (basisDir l)).adjoint v‖^2≤d^2*‖v‖^2 := by
    rw [adjoint_coordinate_hs,← energy_coord_eq_sq_norm v]
    exact (actual_native_axis_adjoint_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall A hAc x w v).1
  have hJ₂ (w v : V ι) : ∑ l,‖(fderiv ℝ J w (basisDir l)).adjoint v‖^2≤e^2*‖v‖^2 := by
    rw [adjoint_coordinate_hs,← energy_coord_eq_sq_norm v]
    exact (actual_native_axis_adjoint_caps hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall A hAc x w v).2
  obtain ⟨_,_,hGbd,hZbd⟩ := actual_axis_tested_scalar_force hk ha hr hr1 hU hsc hLip x₀ hmode
    hs hs1 hSmall A hA x h t ht
  have hI := bounded_inverse_clock_mark J I C M q hJ hC hMfull hq hMrel (fun w=>(hInvPair w).1)
    (b:=iOp) (m:=mOp) (d:=d) (e:=e) (g:=g) (z:=z)
    (by dsimp [iOp]; positivity) (by dsimp [mOp,iOp]; positivity) 
    hIbd hMbd hC₁ hJ₁ hC₂ hJ₂ hGbd hZbd
  have hFreeze := clockJet_square_of_invariant Vel (fun p => q p.1) (Γ.prod Γ) (by norm_num)
    Ψ hΨ' hΨm 2 hVel₁ hq₂' hu
  have heq (p : V ι×V ι) : clockJet Vel (fun p => q p.1) 2 p =
      δ^2 * mark m k p.1 p.2 :=
    clockJet_two_native_mark δ M S q (fun j => (hM j).of_le (by norm_num)) hq₂ hS p
  have hInt : (∫ p, ‖clockJet Vel (fun p => q p.1) 2 p‖^2 ∂(Γ.prod Γ)) =
      δ^4 * ∫ p, (mark m k p.1 p.2)^2 ∂(Γ.prod Γ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change ‖clockJet Vel (fun p => q p.1) 2 p‖^2 = δ^4*(mark m k p.1 p.2)^2
    rw [heq,Real.norm_eq_abs,sq_abs]
    ring
  change (∫ p, (iteratedDerivWithin 2 (fun v => q (Ψ v p).1) (Icc 0 1) u)^2 ∂(Γ.prod Γ)) ≤ _
  simp only [Real.norm_eq_abs,sq_abs] at hFreeze
  have hRestart : (∫ p, (iteratedDerivWithin 2 (fun v => q (Ψ v p).1) (Icc 0 1) u)^2
      ∂(Γ.prod Γ)) = δ^4 * ∫ p, (mark m k p.1 p.2)^2 ∂(Γ.prod Γ) := by
    exact hFreeze.trans (by simpa only [Real.norm_eq_abs,sq_abs] using hInt)
  rw [hRestart]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

end
end ColdStartV13.GainClockActualBounded
