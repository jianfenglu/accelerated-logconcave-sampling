import ColdStartV13.GainForwardClock
import ColdStartV13.GainSkewFlow
import ColdStartV13.GainSkewRead
import ColdStartV13.HeatMomentJoint

/-! Manuscript §3 Equation (forward-clock), with its actual skew orbit and
ordered two-gain posterior force. All clocks and derivatives below are
classical; no differentiability of an assumed oracle is used. -/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace Metric
open scoped Topology NNReal
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainForwardClock
open ColdStartV13.GainSkewRead ColdStartV13.GainSkewScalar ColdStartV13.GainSkewRegularity
open ColdStartV13.GainSkewFlow ColdStartV13.HeatMomentJoint
open ColdStartV13.ForceMixing ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.CurvatureBridge ColdStartV13.GainFieldLipschitz

open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz

namespace ColdStartV13.GainActualForwardClock

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 800000 in
theorem actual_meanForce_joint_smooth {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (n : ℕ) :
    let F := scaledPotential U a
    ContDiffOn ℝ (n:WithTop ℕ∞) (Function.uncurry (meanForce (gibbs F) F))
      (Ioi (0:ℝ) ×ˢ (univ : Set E)) := by
  intro F
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hL : LipschitzWith K (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  let R := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hR : ContDiff ℝ (n:WithTop ℕ∞) R := R.contDiff
  have hs : Ioi (0:ℝ) ×ˢ (univ : Set E) = positiveVariance E := by
    ext q
    simp [positiveVariance]
  rw [hs]
  refine (hR.comp_contDiffOn (smoothed_center_deriv_joint_contDiffOn (gibbs F) n)).congr (fun q hq => ?_)
  exact (meanForce_eq_gradient_smoothed hF hL hZ hq q.2)

set_option maxHeartbeats 800000 in
theorem actual_meanForce_lipschitz {U : E→ℝ} {κ a : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) :
    let F := scaledPotential U a
    ∀ q, 0 < q → q ≤ 1 → LipschitzWith (⟨a,ha.le⟩:ℝ≥0) (meanForce (gibbs F) F q) := by
  intro F q hq hq1
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hZ := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hL : LipschitzWith K (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip K
  have hcurv := ColdStartV13.SmoothGibbsCurvature.v13_normalized_posterior_curvature
    hk ha hq hq1 hsc (hU.differentiable one_ne_zero) hLip x₀ hmode
  have hG := gradient_lipschitz_of_bounds (smoothedPotential_contDiff (gibbs F) hq)
    (show 0 ≤ a/(κ+a) by positivity) ha.le hcurv.2.1
  have he : meanForce (gibbs F) F q = gradient (smoothedPotential (gibbs F) q) :=
    funext (meanForce_eq_gradient_smoothed hF hL hZ hq)
  rwa [he]

set_option maxHeartbeats 1000000 in
/-- Exact local forward clock for the given normalized target. The same
Gaussian-preserving skew orbit supplies both observation coordinates.
The term being integrated really is the angular derivative of the
ordered two-leg force impulse. -/
theorem v13_actual_forward_clock {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (x : E) (δ : ℝ) (hδ : 0 < δ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let f := meanForce μ F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ e b : ℝ, 0 < e ∧ s < b ∧
      ∃ A : ℝ→ℝ→E→E→E, ∃ φ : E≃E, ∃ Ψ : ℝ→(E×E)→(E×E),
        (∀ w, φ w = A s 0 x w) ∧
        (∀ θ y w, A 0 θ y w = w) ∧
        (∀ t ∈ Ioo (-b) b, ∀ θ, |θ| ≤ e → ∀ y w,
          HasDerivAt (fun v => A v θ y w)
            (-r • f (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t) ∧
        (∀ z, Ψ 0 z = z) ∧
        (∀ t ∈ Icc 0 1, Measure.map (Ψ t) Γ = Γ) ∧
        let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y => A s 0 y w) x))
        (∀ t ∈ Icc 0 1, ∀ z, HasDerivAt (fun u => Ψ u z)
          (δ • (M (Ψ t z).1 (Ψ t z).2,f r x - axisForce μ F r x s (φ (Ψ t z).1))) t) ∧
        let Q := fun (u : ℝ) (z : E×E) =>
          orderedForce A f r x (Ψ u z).1 (Ψ u z).2
        let D := fun (u : ℝ) (z : E×E) (θ : ℝ) => ∫ t in (0:ℝ)..s, Q u z t θ
        (∀ z u t, t ∈ Icc 0 s →
          HasDerivAt (Q u z t)
            (r • fderiv ℝ (fun y => f (r*Real.sqrt (1-t^2)) (y+(r*t) • A t 0 y (Ψ u z).1))
              x (Ψ u z).2) 0) ∧
        (∀ z u, HasDerivAt (D u z)
          (-(fderiv ℝ (fun y => A s 0 y (Ψ u z).1) x) (Ψ u z).2) 0) ∧
        (∀ z u, A s 0 x (Ψ u z).1 = (Ψ u z).1-r • D u z 0) ∧
        (∀ z u, u ∈ Icc 0 1 →
          A s 0 x (Ψ u z).1 = A s 0 x z.1 + δ • (∫ v in (0:ℝ)..u, deriv (D v z) 0)) := by
  intro F μ f Γ
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0 < q) (hqR : q ≤ r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqR.trans hr1)
  obtain ⟨e,b,he,hb,A,hAC,hA₀,hAe,hPos,hDt⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  obtain ⟨P,φ,hφ,hP,Ψ,hΨ₀,hΨd,hΨm,_⟩ := v13_scalar_skew_gaussian_flow hk ha hr hr1
    hU hsc hLip x₀ hmode hs hs1 x δ hδ
  let B := fun (p : E×E) (t : ℝ) => A t 0 p.1 p.2
  have hB (p : E×E) : B p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (B p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2,fun t ht => ?_⟩
    have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0
      (show |(0:ℝ)| ≤ e by simpa using he.le) p.1 p.2
    simpa [B] using hh.hasDerivWithinAt (s:=Icc 0 s)
  have hP' : ∀ p, P p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (P p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • P p t)) (Icc 0 s) t := hP
  have hPB (p : E×E) (t : ℝ) (ht : t ∈ Icc 0 s) : P p t = B p t :=
    axis_paths_agree P B f hr hs hs1 K hK hP' hB p t ht
  have hsS : s ∈ Icc 0 s := right_mem_Icc.mpr hs.le
  have hBs : (fun p => P p s) = fun p => A s 0 p.1 p.2 := funext (fun p => hPB p s hsS)
  have hφ' (w : E) : φ w = A s 0 x w := (hφ w).trans (hPB (x,w) s hsS)
  have hrφC : ContDiff ℝ 1 (⇑φ : E→E) ∧ ContDiff ℝ 1 (⇑φ.symm : E→E) := by
    obtain ⟨P',hP',_,_,hφs⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    obtain ⟨φ',hφ'P,hφ'C,hφ'IC,_,_,_⟩ := hφs s hsS x
    have hp := axis_paths_agree P P' f hr hs hs1 K hK hP (show ∀ p, P' p 0 = p.2 ∧ ∀ t ∈ Icc 0 s,
      HasDerivWithinAt (P' p) (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • P' p t)) (Icc 0 s) t from hP')
    have hEq : φ = φ' := Equiv.ext (fun w => (hφ w).trans ((hp (x,w) s hsS).trans (hφ'P w).symm))
    rw [hEq]
    exact ⟨hφ'C.of_le (by norm_num),hφ'IC.of_le (by norm_num)⟩
  let DX := fun (w : E) => fderiv ℝ (fun y => A s 0 y w) x
  let M := fun (w : E) => -((fderiv ℝ φ.symm (φ w)).comp (DX w))
  let Q := fun (u : ℝ) (z : E×E) => orderedForce A f r x (Ψ u z).1 (Ψ u z).2
  let D := fun (u : ℝ) (z : E×E) (θ : ℝ) => ∫ t in (0:ℝ)..s, Q u z t θ
  have hM (w : E) : DX w = fderiv ℝ (fun y => P (y,w) s) x := by
    have hEq : (fun y => P (y,w) s) = fun y => A s 0 y w := funext
      (fun y => congrFun hBs (y,w))
    simp [hEq,DX]
  have hΨ (u : ℝ) (hu : u ∈ Icc 0 1) (z : E×E) :
      HasDerivAt (fun v => Ψ v z)
        (δ • (M (Ψ u z).1 (Ψ u z).2,f r x-axisForce μ F r x s (φ (Ψ u z).1))) u := by
    rw [show M (Ψ u z).1 = -((fderiv ℝ φ.symm (φ (Ψ u z).1)).comp
      (fderiv ℝ (fun y => P (y,(Ψ u z).1) s) x)) from by dsimp [M]; rw [hM]]
    exact hΨd u hu z
  have hD (z : E×E) (u : ℝ) : HasDerivAt (D u z) (-(DX (Ψ u z).1) (Ψ u z).2) 0 :=
    angleImpulse_hasDerivAt A f hr hs hb he hf hAC hA₀ hAe hPos hDt x (Ψ u z).1 (Ψ u z).2
  refine ⟨e,b,he,hb,A,φ,Ψ,hφ',hA₀,hDt,hΨ₀,hΨm,hΨ,?_,hD,?_,?_⟩
  · intro z u t ht
    exact ordered_force_hasDerivAt A f hr hs hs1 hb hf hAC hA₀ hAe ht x (Ψ u z).1 (Ψ u z).2
  · intro z u
    have hh := angleImpulse_eq_endpoint A f hr hs hb hf hAC hA₀ hPos hDt x (Ψ u z).1 (Ψ u z).2
      (θ:=0) (by simpa using he.le)
    have hD₀ : D u z 0 = (-r)⁻¹ • (A s 0 x (Ψ u z).1 - (Ψ u z).1) := by
      simpa [D,Q,angleImpulse,orderedRead,shiftedCenter] using hh
    change A s 0 x (Ψ u z).1 = (Ψ u z).1-r • D u z 0
    rw [hD₀,smul_smul,inv_neg,mul_neg,mul_inv_cancel₀ hr.ne',neg_one_smul]
    abel
  · intro z u hu
    let W := fun v => (Ψ v z).1
    let G := fun v => (Ψ v z).2
    let C := fun v => A s 0 x (W v)
    let L := fun v => -(DX (W v)) (G v)
    have hD' (v : ℝ) : deriv (D v z) 0 = L v := (hD z v).deriv
    have hCd (v : ℝ) (hv : v ∈ Icc 0 1) : HasDerivAt C (δ • L v) v := by
      have hW := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt v (hΨ v hv z)
      have hh := skew_endpoint_read_derivative (fun p : E×E => A s 0 p.1 p.2) x φ
        hrφC.1 hrφC.2 hφ' δ W G hW
      simpa only [C,L,DX,smul_neg,neg_smul] using hh
    obtain ⟨P',hP',hP'C,_,_⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    have hPB' := axis_paths_agree P' B f hr hs hs1 K hK hP' hB
    have hCglob : ContDiff ℝ 1 (fun p : E×E => A s 0 p.1 p.2) := by
      have hm : (fun p => P' p s) = fun p : E×E => A s 0 p.1 p.2 :=
        funext (fun p => hPB' p s hsS)
      rw [← hm]
      exact (hP'C s hsS).of_le (by norm_num)
    have hDX : Continuous DX := by
      have hEq (w : E) : DX w = (fderiv ℝ (fun p : E×E => A s 0 p.1 p.2) (x,w)).comp
          (ContinuousLinearMap.inl ℝ E E) := by
        have hd := (hCglob.differentiable one_ne_zero (x,w)).hasFDerivAt
        have hc := hd.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)
        exact hc.fderiv
      rw [show DX = fun w => (fderiv ℝ (fun p : E×E => A s 0 p.1 p.2) (x,w)).comp
        (ContinuousLinearMap.inl ℝ E E) from funext hEq]
      exact ((contDiff_one_iff_fderiv.mp hCglob).2.comp (continuous_const.prodMk continuous_id)).clm_comp
        continuous_const
    have hU1 : Icc 0 u ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hu.2
    have hΨC : ContinuousOn (fun v => Ψ v z) (Icc 0 1) :=
      fun v hv => (hΨ v hv z).continuousAt.continuousWithinAt
    have hLC : ContinuousOn L (Icc 0 u) := by
      have h := (hDX.comp_continuousOn (continuous_fst.comp_continuousOn hΨC)).clm_apply
        (continuous_snd.comp_continuousOn hΨC)
      exact (show ContinuousOn (fun v => -(DX (W v) (G v))) (Icc 0 1) from h.neg).mono hU1
    have hC : ContinuousOn C (Icc 0 u) :=
      fun v hv => (hCd v (hU1 hv)).continuousAt.continuousWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hC
      (fun v hv => hCd v (hU1 (Ioo_subset_Icc_self hv))) ((hLC.intervalIntegrable_of_Icc hu.1).smul δ)
    rw [intervalIntegral.integral_smul] at hFTC
    have hC₀ : C 0 = A s 0 x z.1 := by simp [C,W,hΨ₀]
    rw [hC₀] at hFTC
    change C u = A s 0 x z.1 + δ • (∫ v in (0:ℝ)..u, deriv (D v z) 0)
    simp_rw [hD']
    exact eq_add_of_sub_eq' hFTC.symm

end
end ColdStartV13.GainActualForwardClock
