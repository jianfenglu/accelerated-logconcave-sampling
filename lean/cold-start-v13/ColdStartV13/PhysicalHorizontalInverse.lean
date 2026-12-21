import ColdStartV13.PhysicalHorizontalGrade
import ColdStartV13.GainAxisInverseOperator
import ColdStartV13.GainClockInverseVariation
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! The actual horizontal inverse evolves with the posterior Hessian,
including zero gain. This is the conditioned one-active-row instance
of Appendix A's inverse symbol, obtained from the true variational ODE. -/
namespace ColdStartV13.PhysicalHorizontalInverse
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianObservationTwo
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainGlobal
open ColdStartV13.GainFlowJoint ColdStartV13.GainFieldLipschitz ColdStartV13.GainWeakTime
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GainForwardClock ColdStartV13.GainActualForwardClock
open ColdStartV13.GainAxisInverseOperator ColdStartV13.GainClockInverseVariation
open ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.GainAngleRead ColdStartV13.HorizontalConditionalScale
open scoped NNReal Topology

open private actualVelocity_axis deriv_axisGain from ColdStartV13.GainSkewScalar

noncomputable section
variable {ι : Type*} [Fintype ι]
local notation "W" => V ι

set_option maxHeartbeats 1500000 in
theorem actual_axis_inverse_gain_jet {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x w : W) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let H := fun t => fderiv ℝ (f (r*Real.sqrt (1-t^2))) (x+(r*t) • A (x,w) t)
    let J := fun t => (fderiv ℝ (fun q => A (x,q) t) w).inverse
    J 0 = ContinuousLinearMap.id ℝ W ∧
    ∀ t∈Icc 0 s, (∀ φ : W≃W, (∀ q, φ q=A (x,q) t) →
      J t=fderiv ℝ φ.symm (φ w)) ∧ ‖J t‖≤Real.exp (a*r^2*s) ∧
      HasDerivWithinAt J ((r^2*t) • ((J t).comp (H t))) (Icc 0 s) t ∧
      ‖(r^2*t) • ((J t).comp (H t))‖≤a*r^2*t*Real.exp (a*r^2*s) := by
  intro F f H J
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K : ℝ≥0 := 2*‖r‖₊^2*a₀*‖((1:ℝ),(0:ℝ))‖₊
  have hDisk (t : ℝ) (ht : t∈Icc 0 s) : axisGain t∈disk := by
    change t^2+(0:ℝ)^2<1
    nlinarith [mul_pos (sub_pos.mpr (ht.2.trans_lt hs1)) (show 0<1+t by linarith [ht.1])]
  have hVel (t : ℝ) (ht : t∈Icc 0 s) : LipschitzWith K
      (actualVelocity (gibbs F) F r x axisGain t) := by
    rw [show actualVelocity (gibbs F) F r x axisGain t =
      (fun z => (-(r • pairForce (gibbs F) F r x (axisGain t) z),0)) from by
        funext z
        simp [actualVelocity,deriv_axisGain]]
    simpa [K,a₀,F] using
      v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk t ht)
        ((1:ℝ),(0:ℝ))
  let Γ := fun (z : W×W) (t : ℝ)=>(A (x,z.1) t,z.2)
  have hΓ (z : W×W) : Γ z 0=z ∧ ∀ t∈Icc 0 s,
      HasDerivWithinAt (Γ z) (actualVelocity (gibbs F) F r x axisGain t (Γ z t))
        (Icc 0 s) t := by
    refine ⟨Prod.ext (hA (x,z.1)).1 rfl,fun t ht=>?_⟩
    rw [actualVelocity_axis]
    exact ((hA (x,z.1)).2 t ht).prodMk (hasDerivWithinAt_const t (Icc 0 s) z.2)
  have hAxis : ContDiff ℝ 1 axisGain := contDiff_id.prodMk contDiff_const
  obtain ⟨α,D,hα,_,_,hD,_,hFder,_⟩ :=
    v13_gain_flow_jointC1 hk ha hr hr1 hU hsc hLip x₀ hmode x axisGain hAxis hs hDisk
  have hEq (t : ℝ) (ht : t∈Icc 0 s) (z : W×W) : α z t=Γ z t :=
    forward_paths_agree (actualVelocity (gibbs F) F r x axisGain) hVel α Γ
      (fun z=>⟨(hα z).1,(hΓ z).1⟩) (fun z=>(hα z).2) (fun z=>(hΓ z).2) z ht
  let T := fun t=>fderiv ℝ (fun q=>A (x,q) t) w
  let P := fst ℝ W W
  let I := inl ℝ W W
  have hT (t : ℝ) (ht : t∈Icc 0 s) : T t=P.comp ((D (w,0) t).comp I) := by
    have h := P.hasFDerivAt.comp w ((hFder t ht (w,0)).comp w I.hasFDerivAt)
    change HasFDerivAt (fun q=>P (α (I q) t)) _ w at h
    have he : (fun q=>P (α (I q) t))=(fun q=>A (x,q) t) := by
      funext q
      rw [hEq t ht]
      rfl
    rw [he] at h
    exact h.fderiv
  have h0 : T 0 = ContinuousLinearMap.id ℝ W := by
    change fderiv ℝ (fun q=>A (x,q) 0) w=_
    rw [show (fun q=>A (x,q) 0)=id from funext (fun q=>(hA (x,q)).1),fderiv_id]
  have h0J : J 0=ContinuousLinearMap.id ℝ W := by
    change (T 0).inverse=_
    rw [h0,← ringInverse_eq_inverse]
    exact Ring.inverse_one (W→L[ℝ]W)
  obtain ⟨B,hB,_,_,hBφ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  let aN : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0<q) (hqr : q≤r) : LipschitzWith aN (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have hAB (t : ℝ) (ht : t∈Icc 0 s) (p : W×W) : A p t=B p t :=
    axis_paths_agree A B f hr hs hs1 aN hK hA hB p t ht
  refine ⟨h0J,fun t ht=>?_⟩
  have hRad : 0<r*Real.sqrt (1-t^2) := mul_pos hr (Real.sqrt_pos.mpr (by
    nlinarith [mul_pos (sub_pos.mpr (ht.2.trans_lt hs1)) (show 0<1+t by linarith [ht.1])]))
  have hRad1 : r*Real.sqrt (1-t^2)≤1 :=
    (mul_le_of_le_one_right hr.le (Real.sqrt_le_one.mpr (by nlinarith))).trans hr1
  let radius := r*Real.sqrt (1-t^2)
  have hfD : Differentiable ℝ (f radius) := by
    let S := Ioi (0:ℝ)×ˢ(Set.univ:Set W)
    have hsm : ContDiffOn ℝ 1 (Function.uncurry f) S :=
      actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
    exact (contDiffOn_univ.mp (hsm.comp (contDiff_const.prodMk (g:=id) contDiff_id).contDiffOn
      (fun q _=>⟨hRad,mem_univ q⟩))).differentiable one_ne_zero
  have hForce (z : W×W) :
      HasFDerivAt (actualVelocity (gibbs F) F r x axisGain t)
        ((-(r^2*t)) • I.comp ((fderiv ℝ (f radius) (x+(r*t) • z.1)).comp P)) z := by
    have hC : HasFDerivAt (fun q : W×W=>x+(r*t) • q.1) ((r*t) • P) z :=
      (P.hasFDerivAt.const_smul (r*t)).const_add x
    have h := ((-r • I).hasFDerivAt.comp z ((hfD (x+(r*t) • z.1)).hasFDerivAt.comp z hC))
    have hv : actualVelocity (gibbs F) F r x axisGain t =
        (⇑(-r • I) ∘ f radius ∘ fun q : W×W=>x+(r*t) • q.1) := by
      funext q
      rw [actualVelocity_axis]
      simp [axisForce,I,radius,Function.comp_def,f]
    rw [hv]
    simpa only [smul_comp,comp_smul,smul_smul,
      show r*t*(-r)=-(r^2*t) by ring] using h
  have hkpos : 0<κ := zero_lt_one.trans_le hk
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hkpos) hsc hU.continuous x₀ hmode)
  have hF : ContDiff ℝ 1 F := by
    let S : W→L[ℝ]W := Real.sqrt a • ContinuousLinearMap.id ℝ W
    change ContDiff ℝ 1 (U ∘ S)
    exact hU.comp S.contDiff
  have hFL : LipschitzWith aN (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip aN
  let z := α (w,0) t
  have hDiffD := (gainField_hasFDerivAt_space hF hFL hZ x hr axisGain t (hDisk t ht) z).fderiv
  have hEqD := hDiffD.symm.trans (hForce z).fderiv
  have hTd : HasDerivWithinAt T ((-(r^2*t)) • ((H t).comp (T t))) (Icc 0 s) t := by
    have hd := (hasDerivWithinAt_const t (Icc 0 s) P).clm_comp
      ((hD (w,0) t ht).clm_comp (hasDerivWithinAt_const t (Icc 0 s) I))
    simp only [zero_comp,comp_zero,zero_add,add_zero] at hd
    have he : P.comp (((fieldJacobian (gibbs F) x r (axisGain t) (deriv axisGain t) z).comp
        (D (w,0) t)).comp I)= (-(r^2*t)) • ((H t).comp (T t)) := by
      rw [hEqD,hT t ht]
      dsimp [z]
      rw [hEq t ht]
      ext y
      simp [P,I,H,Γ,radius,comp_apply,smul_apply]
    change HasDerivWithinAt _ _ _ t at hd
    rw [he] at hd
    exact hd.congr_of_mem (fun u hu=>(hT u hu)) ht
  obtain ⟨φ,hψ,hψc,hψi,_⟩ := hBφ t ht x
  have hφ (q : W) : φ q=A (x,q) t := (hψ q).trans (hAB t ht (x,q)).symm
  have hφc : Differentiable ℝ φ := hψc.differentiable (by norm_num)
  have hφi : Differentiable ℝ φ.symm := hψi.differentiable (by norm_num)
  let L := fderiv ℝ φ.symm (φ w)
  have hTf : fderiv ℝ φ w=T t := by rw [show (⇑φ : W→W)=(fun q=>A (x,q) t) from funext hφ]
  obtain ⟨hLT,hTL⟩ := equiv_fderiv_inverse_pair φ w (hφc w) (hφi (φ w))
  rw [hTf] at hLT hTL
  let u : (W→L[ℝ]W)ˣ := ⟨T t,L,hTL,hLT⟩
  have he : (↑u : W→L[ℝ]W)=T t := rfl
  have hJE : J t=(↑u⁻¹:W→L[ℝ]W) := by
    change (T t).inverse=_
    rw [← ringInverse_eq_inverse,← he,Ring.inverse_unit]
  have hJL : J t=L := hJE
  have hJNorm : ‖J t‖≤Real.exp (a*r^2*s) := by
    rw [hJL]
    by_cases hpos : 0<t
    · have hPart (p : W×W) : A p 0=p.2 ∧ ∀ u∈Icc 0 t,
          HasDerivWithinAt (A p) (-r • axisForce (gibbs F) F r p.1 u (A p u)) (Icc 0 t) u :=
          ⟨(hA p).1,fun u hu=>((hA p).2 u (Icc_subset_Icc_right ht.2 hu)).mono
            (Icc_subset_Icc_right ht.2)⟩
      exact (actual_axis_inverse_operator hk ha hr hr1 hU hsc hLip x₀ hmode hpos
        (ht.2.trans_lt hs1) x A hPart φ hφ w).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    · have ht0 : t=0 := le_antisymm (le_of_not_gt hpos) ht.1
      rw [← hJL,ht0,h0J]
      exact ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp (by positivity))
  have hJd : HasDerivWithinAt J ((r^2*t) • ((J t).comp (H t))) (Icc 0 s) t := by
    have h := (hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivWithinAt_of_eq t hTd he
    change HasDerivWithinAt (fun u=>(T u).inverse) _ _ t
    rw [← ringInverse_eq_inverse]
    refine h.congr_deriv ?_
    simp only [neg_apply,mulLeftRight_apply,ContinuousLinearMap.mul_def,comp_smul,smul_comp,
      ← hJE,comp_assoc]
    have hTJ : (T t).comp (J t)=ContinuousLinearMap.id ℝ W := by rw [hJL,hTL]
    ext q
    have heq : T t (J t q)=q := congrArg (fun M : W→L[ℝ]W=>M q) hTJ
    simp only [neg_apply,smul_apply,comp_apply,heq,neg_smul,neg_neg]
  have hHNorm : ‖H t‖≤a := norm_fderiv_le_of_lipschitz ℝ
    (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ hRad hRad1)
  refine ⟨fun ψ hψ=>?_,hJNorm,hJd,?_⟩
  · have heq : ψ=φ := Equiv.ext (fun q=>(hψ q).trans (hφ q).symm)
    rw [heq]
    exact hJL
  have htR : 0≤r^2*t := mul_nonneg (sq_nonneg _) ht.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg htR]
  calc
    _ ≤ (r^2*t)*(‖J t‖*‖H t‖) :=
      mul_le_mul_of_nonneg_left ((J t).opNorm_comp_le _) htR
    _ ≤ (r^2*t)*(Real.exp (a*r^2*s)*a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hJNorm hHNorm (norm_nonneg _) (by positivity))
        htR
    _ = a*r^2*t*Real.exp (a*r^2*s) := by ring

set_option maxHeartbeats 1200000 in
/-- The actual graded two-leg family, on the complete closed interpolation
interval. The inverse of the horizontal W column is taken at the original
Gaussian input, not at an independent sample. -/
theorem actual_ordered_inverse_gain_jet {U : W→ℝ} {κ a r R L b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hR : 0<R) (hR1 : R≤1/2)
    (hL : 2≤L) (hb : endpoint R<b)
    (A : ℝ→ℝ→W→W→W)
    (hA₀ : ∀ θ x w,A 0 θ x w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ x w,
      HasDerivAt (fun u=>A u θ x w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (x+(r*t) • A t θ x w)) t)
    (p : ℕ) (x w g : W) {z : ℝ} (hz : z∈Icc (0:ℝ) 1)
    (hθ : |tilt R L z|≤e) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let θ := tilt R L z
    let c := Real.sqrt (1-θ^2)
    let r₁ := r*c
    let s := endpoint R/c
    let t := fun v=>time p R v/c
    let B := fun v q=>orderedRead A r x q g (time p R v) θ
    let J := fun v=>(fderiv ℝ (B v) w).inverse
    let H := fun v=>fderiv ℝ (f (r*Real.sqrt (1-(time p R v)^2-θ^2)))
      (shiftedCenter A r x g θ+(r*time p R v) • B v w)
    let J' := fun v=>((gradeWeight p R v/c)*(r₁^2*t v)) • ((J v).comp (H v))
    J 0=ContinuousLinearMap.id ℝ W ∧ J' 0=0 ∧
    ∀ v∈Icc (0:ℝ) 1, HasDerivWithinAt J (J' v) (Icc (0:ℝ) 1) v ∧
      ‖J v‖≤Real.exp (a*r₁^2*s) ∧
      ‖J' v‖≤|gradeWeight p R v/c| * (a*r₁^2*t v*Real.exp (a*r₁^2*s)) := by
  intro F f θ c r₁ s t B J H J'
  let T := endpoint R
  have hTp : 0<T := Real.sqrt_pos.mpr (by nlinarith)
  have hΘ : |θ|≤R^2/L := tilt_abs (by linarith) hz.1 hz.2
  have hGeom (q : ℝ) (hq : q∈Icc 0 T) : Geometry R L q θ :=
    ⟨hR,hR1,hL,hq.1,hq.2,hΘ⟩
  obtain ⟨hc,hc1,_,hs1,_,_,_,_,_⟩ := conditioned_horizontal_scale
    (hGeom T ⟨hTp.le,le_rfl⟩) (r:=r)
  have hs : 0<s := div_pos hTp hc
  have hr₁ : 0<r₁ := mul_pos hr hc
  have hr₁hi : r₁≤1 := (mul_le_of_le_one_right hr.le hc1).trans hr1
  have hWidth (q : ℝ) (hq : q∈Icc 0 T) :
      r₁*Real.sqrt (1-(q/c)^2)=r*Real.sqrt (1-q^2-θ^2) :=
    (conditioned_horizontal_scale (hGeom q hq) (r:=r)).2.2.2.2.2.2.2.1
  have hrT (q : ℝ) : r₁*(q/c)=r*q := by
    change (r*c)*(q/c)=r*q
    rw [mul_assoc,← mul_div_assoc,mul_comm c q,mul_div_cancel_right₀ _ hc.ne']
  have hcT (q : ℝ) : c*(q/c)=q := by
    rw [← mul_div_assoc,mul_comm c q,mul_div_cancel_right₀ _ hc.ne']
  have hcap (q : ℝ) (hq : q∈Icc 0 s) : c*q∈Icc 0 T :=
    ⟨mul_nonneg hc.le hq.1,(mul_le_mul_of_nonneg_left hq.2 hc.le).trans_eq (hcT T)⟩
  let A₁ := fun (j : W×W) (u : ℝ)=>A (c*u) θ j.1 j.2
  have hA₁ (j : W×W) : A₁ j 0=j.2 ∧ ∀ u∈Icc 0 s,HasDerivWithinAt (A₁ j)
      (-r₁ • axisForce (gibbs F) F r₁ j.1 u (A₁ j u)) (Icc 0 s) u := by
    refine ⟨by simp [A₁,hA₀],fun u hu=>?_⟩
    have htu : c*u∈Icc 0 T := hcap u hu
    have hti : c*u∈Ioo (-b) b := ⟨by linarith [htu.1,hTp,hb],htu.2.trans_lt hb⟩
    have hSc : HasDerivAt (fun v : ℝ=>c*v) c u := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul c
    have h := (hDt (c*u) hti θ hθ j.1 j.2).scomp u hSc
    have hcu : c*u/c=u := mul_div_cancel_left₀ u hc.ne'
    have hwidth := hWidth (c*u) htu
    rw [hcu] at hwidth
    have hctr := hrT (c*u)
    rw [hcu] at hctr
    have h' : HasDerivAt (A₁ j)
        (c • (-r • f (r*Real.sqrt (1-(c*u)^2-θ^2)) (j.1+(r*(c*u)) • A₁ j u))) u := h
    rw [← hwidth,← hctr,smul_smul,mul_neg,mul_comm c r] at h'
    exact h'.hasDerivWithinAt
  let y := shiftedCenter A r x g θ
  let J₁ := fun u=>(fderiv ℝ (fun q=>A₁ (y,q) u) w).inverse
  let H₁ := fun u=>fderiv ℝ (f (r₁*Real.sqrt (1-u^2))) (y+(r₁*u) • A₁ (y,w) u)
  obtain ⟨hJ₀,hJ⟩ := actual_axis_inverse_gain_jet hk ha hr₁ hr₁hi hU hsc hLip x₀ hmode
    hs hs1 A₁ hA₁ y w
  have hTime (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : time p R v∈Icc 0 T :=
    time_bounds p R hv.1 hv.2
  have ht : MapsTo t (Icc (0:ℝ) 1) (Icc 0 s) :=
    fun v hv=>⟨div_nonneg (hTime v hv).1 hc.le,div_le_div_of_nonneg_right (hTime v hv).2 hc.le⟩
  have hRead (v : ℝ) (q : W) : B v q=A₁ (y,q) (t v) := by
    change A (time p R v) θ y q=A (c*(time p R v/c)) θ y q
    rw [hcT]
  have hInv (v : ℝ) : J v=J₁ (t v) := by
    change (fderiv ℝ (B v) w).inverse=(fderiv ℝ (fun q=>A₁ (y,q) (t v)) w).inverse
    rw [funext (hRead v)]
  have hH (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : H v=H₁ (t v) := by
    change fderiv ℝ (f (r*Real.sqrt (1-(time p R v)^2-θ^2))) (y+(r*time p R v) • B v w) =
      fderiv ℝ (f (r₁*Real.sqrt (1-(time p R v/c)^2))) (y+(r₁*(time p R v/c)) • A₁ (y,w) (t v))
    rw [hRead,hrT,hWidth _ (hTime v hv)]
  have hZ : t 0=0 := by simp [t,time]
  have hJ'0 : J' 0=0 := by
    change ((gradeWeight p R 0/c)*(r₁^2*t 0)) • ((J 0).comp (H 0))=0
    rw [hZ,mul_zero,mul_zero]
    apply ContinuousLinearMap.ext
    intro q
    change (0:ℝ) • (((J 0).comp (H 0)) q) = 0
    exact zero_smul ℝ _
  refine ⟨by rw [hInv,hZ]; exact hJ₀,hJ'0,fun v hv=>?_⟩
  obtain ⟨_,hN,hD,hBnd⟩ := hJ (t v) (ht hv)
  have hG : HasDerivAt t (gradeWeight p R v/c) v := (grade_deriv p R v).div_const c
  have h' := hD.scomp v hG.hasDerivWithinAt ht
  have heq : J' v=(gradeWeight p R v/c) • ((r₁^2*t v) • (J₁ (t v)).comp (H₁ (t v))) := by
    rw [smul_smul]
    change ((gradeWeight p R v/c)*(r₁^2*t v)) • ((J v).comp (H v))=_
    rw [hInv,hH v hv]
  refine ⟨?_,by rw [hInv]; exact hN,?_⟩
  · rw [heq]
    exact h'.congr_of_mem (fun u _=>hInv u) hv
  · rw [heq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hBnd (abs_nonneg _)

end
end ColdStartV13.PhysicalHorizontalInverse

#print axioms ColdStartV13.PhysicalHorizontalInverse.actual_axis_inverse_gain_jet

#print axioms ColdStartV13.PhysicalHorizontalInverse.actual_ordered_inverse_gain_jet
